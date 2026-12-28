"""Runs in the judges' container: asks random questions, and prints JSON for every few hundred."""

import argparse
import faulthandler
import json
import sys
from collections import Counter
from collections.abc import Callable, Iterator
from concurrent.futures import ProcessPoolExecutor, as_completed
from fractions import Fraction
from typing import Any, NamedTuple

import sorrel
from operations import AREAS, Operation, with_mistake
from systems import Argument, CannotAsk, Flint, Pari, Sorrel, is_too_long_for_pari
from values import Dice, Ring

sys.set_int_max_str_digits(0)
OURS, FLINT, PARI = Sorrel(), Flint(), Pari()
# No single operation is meant to take this long.
SECONDS = 120


class Question(NamedTuple):
    """An operation with its arguments."""

    operation: Operation
    ring: Ring
    arguments: list[Argument]

    def __str__(self) -> str:
        """The question in a form that a person can read."""
        values = ", ".join(str(value) for _, value in self.arguments)
        return f"{self.operation.name} over {tuple(self.ring)}: {shorten(values)}"


class Answers(NamedTuple):
    """What everybody said. None: this judge wasn't asked. "error": there is no answer."""

    ours: Any
    flint: Any
    pari: Any

    def verdict(self) -> str:
        """Whether Sorrel is right."""
        judges = [answer for answer in (self.flint, self.pari) if answer is not None]
        if not judges:
            return "nobody was asked"
        if judges[0] != judges[-1]:
            return "the judges differ"
        if isinstance(self.ours, str) and self.ours.startswith("refused"):
            return self.ours
        return "right" if self.ours == judges[0] else "wrong"

    def kind(self) -> str:
        """What a smaller question must have in common with the first one: how it goes wrong."""
        says = self.ours if isinstance(self.ours, str) else "a value"
        return f"{self.verdict()}: {says[:20]}"


def shorten(text: str) -> str:
    """The beginning and the end of a long text."""
    return text if len(text) < 600 else f"{text[:400]} ... {text[-150:]}"


def attempt(ask: Callable[[], Any]) -> Any:  # noqa: ANN401
    """An answer of Sorrel, also when it is an error."""
    try:
        return ask()
    except sorrel.Unsupported as error:
        return f"refused: {error}"
    except (ArithmeticError, ValueError):
        return "error"
    except BaseException as error:
        # A panic in Rust isn't an Exception.
        if isinstance(error, KeyboardInterrupt):
            raise
        return f"crash: {type(error).__name__}: {error}"


def ask_sorrel(question: Question) -> Any:  # noqa: ANN401
    """The answer of Sorrel. The process ends when that takes far too long."""
    operation, ring, arguments = question
    faulthandler.dump_traceback_later(SECONDS, exit=True)
    objects = [OURS.make(ring, x) for x in arguments]
    answer = attempt(lambda: OURS.plain(operation.sorrel(*objects)))
    faulthandler.cancel_dump_traceback_later()
    return answer


def ask_flint(question: Question) -> Any:  # noqa: ANN401
    """The answer of python-flint."""
    operation, ring, arguments = question
    function = operation.sorrel if operation.flint is True else operation.flint
    if not callable(function):
        return None
    try:
        return FLINT.plain(function(*(FLINT.make(ring, x) for x in arguments)))
    except CannotAsk:
        return None
    except (ArithmeticError, ValueError):
        return "error"


def ask_pari(questions: list[Question]) -> list[Any]:
    """The answers of PARI, all at once."""
    texts = [
        PARI.question(ring, arguments, operation.pari)
        if operation.pari and not is_too_long_for_pari(ring, arguments)
        else None
        for operation, ring, arguments in questions
    ]
    replies = iter(PARI.ask([text for text in texts if text]))
    return [next(replies) if text else None for text in texts]


def ask_all(questions: list[Question]) -> list[Answers]:
    """Ask everybody."""
    paris = ask_pari(questions)
    return [
        Answers(ask_sorrel(question), ask_flint(question), pari)
        for question, pari in zip(questions, paris, strict=True)
    ]


def smaller(value: Any) -> Iterator[Any]:  # noqa: ANN401
    """The same value with one of its numbers made smaller."""
    if isinstance(value, tuple):
        yield from (
            (*value[:i], less, *value[i + 1 :])
            for i, entry in enumerate(value)
            for less in smaller(entry)
        )
    elif isinstance(value, Fraction):
        yield from (Fraction(top, value.denominator) for top in smaller(value.numerator))
        yield from (Fraction(value.numerator, low or 1) for low in smaller(value.denominator))
    elif value:
        size, sign = abs(value), 1 if value > 0 else -1
        half = size.bit_length() // 2
        # A long number loses its lowest bit that is set. Steps of one would take for ever.
        least = size - 1 if size < 100 else size & (size - 1)
        less = {0, 1, size // 2, 1 << (size.bit_length() - 1), size >> half << half, least}
        yield from (sign * number for number in sorted(less - {size}))


def shrink(question: Question, answers: Answers) -> tuple[Question, Answers]:
    """Look for the same fault among small questions, and then make the numbers smaller."""
    operation, kind = question.operation, answers.kind()

    def first(questions: list[Question]) -> tuple[Question, Answers] | None:
        pairs = zip(questions, ask_all(questions), strict=True)
        return next((pair for pair in pairs if pair[1].kind() == kind), None)

    for bits in range(1, 14):
        tries = [operation.question(Dice(f"{bits} {i}"), 1 << bits) for i in range(400)]
        if found := first([Question(operation, *each) for each in tries]):
            question, answers = found
            break
    for _ in range(200):
        tries = [
            question._replace(arguments=[*question.arguments[:i], (kind_of, less),
                                         *question.arguments[i + 1 :]])
            for i, (kind_of, value) in enumerate(question.arguments) for less in smaller(value)
        ]  # fmt: skip
        found = first(tries[:400])
        if not found:
            break
        question, answers = found
    return question, answers


def make_questions(area: str, seed: str, count: int, is_planted: bool) -> list[Question]:
    """So many random questions from one area."""
    operations = AREAS[area]
    if is_planted:
        operations = [with_mistake(area, operation) for operation in operations]
    dice = Dice(seed)
    chosen = [dice.choice(operations) for _ in range(count)]
    return [Question(operation, *operation.question(dice)) for operation in chosen]


def batch(area: str, seed: str, count: int, is_planted: bool) -> dict[str, Any]:
    """Ask so many questions from one area, and explain the first that has a wrong answer."""
    faulthandler.enable()
    questions = make_questions(area, seed, count, is_planted)
    answers = ask_all(questions)
    verdicts = Counter(answer.verdict() for answer in answers)
    faults = [(q, a) for q, a in zip(questions, answers, strict=True)
              if a.verdict() != "right" and not a.verdict().startswith("refused")]  # fmt: skip
    text = ""
    if faults:
        question, reply = shrink(*faults[0])
        lines = [f"{name}: {shorten(str(x))}" for name, x in reply._asdict().items()]
        text = "\n    ".join([f"{reply.verdict()}: {question}", *lines])
    return {
        "area": area,
        "seed": seed,
        "verdicts": verdicts,
        "flint": sum(answer.flint is not None for answer in answers),
        "pari": sum(answer.pari is not None for answer in answers),
        "operations": Counter(question.operation.name for question in questions),
        "fault": text,
    }


def main() -> None:
    """Share the questions out among a few processes."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("areas", nargs="+")
    parser.add_argument("--count", type=int, default=1000, help="questions for each area")
    parser.add_argument("--seed", default="0")
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--planted", action="store_true", help="make two mistakes on purpose")
    options = parser.parse_args()
    size = 250
    tasks = [
        (area, f"{options.seed} {area} {start}", min(size, options.count - start), options.planted)
        for start in range(0, options.count, size)
        for area in options.areas
    ]
    with ProcessPoolExecutor(options.jobs) as pool:
        for done in as_completed([pool.submit(batch, *task) for task in tasks]):
            print(json.dumps(done.result()), flush=True)


if __name__ == "__main__":
    main()
