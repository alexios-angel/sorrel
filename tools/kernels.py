#!/usr/bin/env -S uv run
"""Turns the kernels in kernels/*.mlir into Rust and OpenCL C. With --check it only compares.

A kernel says what one number of the result is, inside one `scf.parallel`. A value that depends on a
parallel index becomes an array with one place for each lane, and Rust's compiler makes vector
instructions of such arrays. The others stay single numbers. How many lanes there are is left open:
whoever calls the function says it, to suit the registers of the processor. The idea is from Pharr
and Mark, "ispc: A SPMD Compiler for High-Performance CPU Programming", 2012.

A GPU runs OpenCL C. There the lanes of the first index are the places of one vector, and those of
the second index are work items, which the GPU's compiler puts into registers side by side.
"""

import argparse
import re
import subprocess
import sys
from collections.abc import Iterable
from pathlib import Path

from xdsl.context import Context
from xdsl.dialects import arith, builtin, func, memref, scf
from xdsl.ir import Block, Operation, SSAValue
from xdsl.parser import Parser

ROOT = Path(__file__).resolve().parent.parent
RUST = ROOT / "crates/sorrel-word/src/generated"
OPENCL = ROOT / "crates/sorrel-opencl/src/generated"

TYPES = {"i32": "u32", "i64": "u64", "index": "usize"}

# How each operation is written for one lane. Anything else in a kernel is refused.
OPERATIONS = {
    "arith.addi": "{a}.wrapping_add({b})",
    "arith.muli": "{a}.wrapping_mul({b})",
    "arith.subi": "{a}.wrapping_sub({b})",
    "arith.andi": "{a} & {b}",
    "arith.minui": "{a}.min({b})",
    "arith.shrsi": "(({a} as i64) >> {b}) as u64",
    "arith.extui": "{a} as {type}",
    "arith.trunci": "{a} as {type}",
    "arith.mului_extended": "((u128::from({a}) * u128::from({b})) >> 64) as u64",
}


# The same in OpenCL C, where {n} is the number of places in a vector, or nothing. `mul_hi` is the
# only one that doesn't take a vector and a number together.
OPENCL_TYPES = {"i32": "uint", "i64": "ulong", "index": "size_t"}
OPENCL_OPERATIONS = {
    "arith.addi": "{a} + {b}",
    "arith.muli": "{a} * {b}",
    "arith.subi": "{a} - {b}",
    "arith.andi": "{a} & {b}",
    "arith.minui": "min({a}, {b})",
    "arith.shrsi": "as_ulong{n}(as_long{n}({a}) >> {b})",
    "arith.extui": "convert_{type}({a})",
    "arith.trunci": "convert_{type}({a})",
    "arith.mului_extended": "mul_hi((ulong{n})({a}), (ulong{n})({b}))",
}


class Printer:
    """Walks a kernel and writes one line of Rust for each operation."""

    def __init__(self, function: func.FuncOp) -> None:
        """Start with a kernel. The ends of the parallel indices name the numbers of lanes."""
        self.function = function
        self.parallel = next(op for op in function.walk() if isinstance(op, scf.ParallelOp))
        self.lanes = [str(end.name_hint).upper() for end in self.parallel.upperBound]
        self.names: dict[SSAValue, str] = {}
        self.depends: dict[SSAValue, frozenset[int]] = {}
        self.lines: list[str] = []

    def define(self, value: SSAValue, name: str, depends: Iterable[int]) -> None:
        """Remember what a value is called, and on which of the parallel indices it depends."""
        self.names[value], self.depends[value] = name, frozenset(depends)

    def in_lanes(self, text: str, depends: Iterable[int], form: str) -> str:
        """Wrap a text once for each index: `form` has {text}, {index} and {lanes}."""
        for index in sorted(depends, reverse=True):
            text = form.format(text=text, index="ij"[index], lanes=self.lanes[index])
        return text

    def type_of(self, value: SSAValue, depends: Iterable[int]) -> str:
        """The Rust type of a value."""
        return self.in_lanes(TYPES[str(value.type)], depends, "[{text}; {lanes}]")

    def one_lane(self, value: SSAValue) -> str:
        """How a value is written inside of a loop over the lanes."""
        lanes = sorted(self.depends[value])
        return self.names[value] + "".join(f"[{'ij'[index]}]" for index in lanes)

    def assign(self, value: SSAValue, text: str, depends: frozenset[int]) -> None:
        """Give a value its name."""
        name = str(value.name_hint)
        self.define(value, name, depends)
        self.lines.append(f"let {name}: {self.type_of(value, depends)} = {text};")

    def block(self, block: Block) -> None:
        """Write all operations of a block."""
        for op in block.ops:
            if isinstance(op, scf.ForOp):
                self.loop(op)
            elif isinstance(op, memref.StoreOp):
                self.store(op)
            elif not isinstance(op, scf.YieldOp | scf.ReduceOp):
                self.compute(op)

    def store(self, op: memref.StoreOp) -> None:
        """Write the result, which is a whole tile."""
        self.lines.append(f"*{self.names[op.memref]} = {self.names[op.value]};")

    def compute(self, op: Operation) -> None:
        """Write one operation for all lanes at once."""
        operands = op.indices if isinstance(op, memref.LoadOp) else op.operands
        depends = frozenset().union(*(self.depends[operand] for operand in operands))
        if isinstance(op, memref.LoadOp):
            return self.assign(op.results[0], self.load(op), depends)
        if op.name == "arith.mului_extended" and list(op.results[0].uses):
            sys.exit("kernels: the lower half of arith.mului_extended is not supported")
        self.assign(op.results[-1], self.calculation(op, depends), depends)

    def load(self, op: memref.LoadOp) -> str:
        """An entry of an array. The last index is a lane, so this is a whole row of the array."""
        return self.names[op.memref] + "".join(f"[{self.names[i]}]" for i in op.indices[:-1])

    def calculation(self, op: Operation, depends: frozenset[int]) -> str:
        """The value of one operation in all lanes."""
        texts = dict(zip("ab", (self.one_lane(operand) for operand in op.operands), strict=False))
        text = form_of(op, OPERATIONS).format(**texts, type=TYPES[str(op.results[-1].type)])
        return self.in_lanes(text, depends, "from_fn(|{index}| {text})")

    def loop(self, op: scf.ForOp) -> None:
        """Write a loop. What it carries depends on every lane."""
        counter, *carried = op.body.block.args
        self.define(counter, str(counter.name_hint), [])
        for value, start in zip(carried, op.iter_args, strict=True):
            self.begin(value, start)
        self.lines.append(self.head(*(self.names[value] for value in (counter, op.lb, op.ub))))
        self.block(op.body.block)
        last = op.body.block.last_op
        assert isinstance(last, scf.YieldOp)
        for value, result, following in zip(carried, op.results, last.operands, strict=True):
            self.lines.append(f"{self.names[value]} = {self.names[following]};")
            self.define(result, self.names[value], self.depends[value])
        self.lines.append("}")

    def head(self, counter: str, first: str, end: str) -> str:
        """The first line of a loop."""
        return f"for {counter} in {first}..{end} {{"

    def begin(self, value: SSAValue, start: SSAValue) -> None:
        """Declare what a loop carries, with its first value in every lane."""
        every = frozenset(range(len(self.lanes)))
        self.define(value, str(value.name_hint), every)
        first = self.in_lanes(self.names[start], every - self.depends[start], "[{text}; {lanes}]")
        self.lines.append(f"let mut {self.names[value]}: {self.type_of(value, every)} = {first};")

    def arguments(self) -> str:
        """The arguments of the function. The numbers of rows and columns are part of the types."""
        rows, columns = self.lanes
        left, right, out, _, _, *numbers = (self.names[value] for value in self.function.args)
        lists = [
            f"{left}: &[[u32; {rows}]]",
            f"{right}: &[[u32; {columns}]]",
            f"{out}: &mut [[u32; {columns}]; {rows}]",
        ]
        return ", ".join(lists + [f"{x}: {'usize' if x == 'runs' else 'u64'}" for x in numbers])

    def text(self) -> str:
        """The whole function."""
        self.body()
        lanes = ", ".join(f"const {lanes}: usize" for lanes in self.lanes)
        head = f"pub(crate) fn {self.function.sym_name.data}<{lanes}>({self.arguments()}) {{"
        return "\n".join([head, *self.lines, "}"]) + "\n"

    def body(self) -> None:
        """Write everything inside of the function."""
        for index, value in enumerate(self.parallel.body.block.args):
            self.define(value, "ij"[index], [index])
        for value in self.function.args:
            self.define(value, str(value.name_hint), [])
        for op in self.function.body.block.ops:
            if isinstance(op, arith.ConstantOp):
                assert isinstance(op.value, builtin.IntegerAttr)
                self.define(op.result, str(op.value.value.data), [])
        self.block(self.parallel.body.block)


class OpenclPrinter(Printer):
    """Writes OpenCL C. Each tile has its own part of the lists, and a work item does one column."""

    ROWS, COLUMNS = 4, 16

    def width(self, depends: Iterable[int]) -> str:
        """The number at the end of the type of a vector."""
        return str(self.ROWS) if 0 in depends else ""

    def type_of(self, value: SSAValue, depends: Iterable[int]) -> str:
        """The type of a value."""
        return OPENCL_TYPES[str(value.type)] + self.width(depends)

    def one_lane(self, value: SSAValue) -> str:
        """How a value is written, which is for all lanes at once here."""
        return self.names[value]

    def assign(self, value: SSAValue, text: str, depends: frozenset[int]) -> None:
        """Give a value its name."""
        name = str(value.name_hint)
        self.define(value, name, depends)
        self.lines.append(f"{self.type_of(value, depends)} {name} = {text};")

    def load(self, op: memref.LoadOp) -> str:
        """An entry, or a vector if the last index is the one of the rows."""
        place, lane = op.indices
        name, row = self.names[op.memref], self.names[place]
        if self.depends[lane] == {0}:
            return f"vload{self.ROWS}({row}, {name})"
        return f"{name}[{row} * {self.COLUMNS} + {self.names[lane]}]"

    def store(self, op: memref.StoreOp) -> None:
        """Write the column of this work item."""
        name, value = self.names[op.memref], self.names[op.value]
        for row in range(self.ROWS):
            place = f"{row * self.COLUMNS} + {self.names[op.indices[1]]}"
            self.lines.append(f"{name}[{place}] = {value}.s{row};")

    def calculation(self, op: Operation, depends: frozenset[int]) -> str:
        """The value of one operation."""
        texts = dict(zip("ab", (self.names[operand] for operand in op.operands), strict=False))
        name = self.type_of(op.results[-1], depends)
        return form_of(op, OPENCL_OPERATIONS).format(**texts, type=name, n=self.width(depends))

    def head(self, counter: str, first: str, end: str) -> str:
        """The first line of a loop."""
        return f"for (size_t {counter} = {first}; {counter} < {end}; {counter}++) {{"

    def begin(self, value: SSAValue, start: SSAValue) -> None:
        """Declare what a loop carries. A single number fills the whole vector."""
        self.assign(value, self.names[start], frozenset({0, 1}))

    def text(self) -> str:
        """The whole function."""
        left, right, out, _, _, *numbers = (str(x.name_hint) for x in self.function.args)
        self.lines = [
            f"const size_t j = get_global_id(0) % {self.COLUMNS};",
            f"const size_t across = get_global_id(0) / {self.COLUMNS}, down = get_global_id(1);",
            f"{left} += down * runs * {8 * self.ROWS};",
            f"{right} += across * runs * {8 * self.COLUMNS};",
            f"{out} += (down * tiles + across) * {self.ROWS * self.COLUMNS};",
        ]
        self.body()
        lists = [f"global const uint *restrict {left}", f"global const uint *restrict {right}",
                 f"global uint *restrict {out}",
                 *(f"ulong {name}" for name in ["tiles", *numbers])]  # fmt: skip
        space = ",\n" + " " * len(start := f"kernel void {self.function.sym_name.data}(")
        return indented([f"{start}{space.join(lists)}) {{", *self.lines, "}"])


def form_of(op: Operation, known: dict[str, str]) -> str:
    """How an operation is written."""
    return known.get(op.name) or sys.exit(f"kernels: {op.name} is not supported")


def indented(lines: list[str]) -> str:
    """The lines with four spaces for each open brace."""
    depth, out = 0, []
    for line in lines:
        depth -= line == "}"
        out.append("    " * depth + line)
        depth += line.endswith("{")
    return "\n".join(out) + "\n"


def spell_out(text: str) -> str:
    """Write the long form of `scf.parallel`, because xDSL 0.81 can't read the short one."""
    head = re.search(r"scf\.parallel \((.*?)\) = \((.*?)\) to \((.*?)\) step \((.*?)\) \{", text)
    if not head:
        sys.exit("kernels: every kernel needs one scf.parallel")
    indices, *bounds = head.groups()
    names = [name.strip() for name in indices.split(",")]
    count = len(names)
    sizes = f"operandSegmentSizes = array<i32: {count}, {count}, {count}, 0>"
    arguments = ", ".join(f"{name}: index" for name in names)
    long = f'"scf.parallel"({", ".join(bounds)}) <{{{sizes}}}> ({{\n^bb0({arguments}):'
    end = f'"scf.reduce"() : () -> ()\n}}) : ({", ".join(["index"] * 3 * count)}) -> ()'
    return re.sub(r"scf\.reduce\s*\}", lambda _: end, text.replace(head[0], long))


def read(path: Path) -> func.FuncOp:
    """The function in a file."""
    context = Context()
    for dialect in (arith.Arith, builtin.Builtin, func.Func, memref.MemRef, scf.Scf):
        context.load_dialect(dialect)
    module = Parser(context, spell_out(path.read_text())).parse_module()
    module.verify()
    return next(op for op in module.walk() if isinstance(op, func.FuncOp))


def opencl(path: Path) -> str:
    """One kernel as OpenCL C."""
    note = f"// Written by tools/kernels.py from kernels/{path.name}. Change that, not this file."
    return f"{note}\n{OpenclPrinter(read(path)).text()}"


def rust(path: Path) -> str:
    """One kernel as Rust."""
    parts = [
        f"//! Written by tools/kernels.py from kernels/{path.name}. Change that, not this file.\n",
        "use core::array::from_fn;\n",
        Printer(read(path)).text(),
    ]
    command = ["rustfmt", "--edition", "2024", "--config-path", str(ROOT / "rustfmt.toml")]
    done = subprocess.run(command, input="\n".join(parts), text=True, stdout=subprocess.PIPE)
    return done.stdout if done.returncode == 0 else sys.exit("kernels: rustfmt failed")


def write(target: Path, text: str, only_check: bool) -> None:
    """Write a file, or stop if it is not what it should be."""
    if not only_check:
        target.write_text(text)
    elif not target.exists() or target.read_text() != text:
        sys.exit(f"kernels: {target.relative_to(ROOT)} doesn't match its kernel")


def main() -> None:
    """Write or check two files for each kernel."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="fail if a file is out of date")
    options = parser.parse_args()
    for path in sorted((ROOT / "kernels").glob("*.mlir")):
        write(RUST / f"{path.stem}.rs", rust(path), options.check)
        write(OPENCL / f"{path.stem}.cl", opencl(path), options.check)


if __name__ == "__main__":
    main()
