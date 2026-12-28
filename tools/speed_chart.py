#!/usr/bin/env -S uv run
"""Draws docs/speed.svg from what ./bench printed: a row for each area, a dot for each benchmark.

./bench --setting best > target/bench.txt
tools/speed_chart.py target/bench.txt
"""

import argparse
import math
from pathlib import Path

CHART = Path(__file__).resolve().parent.parent / "docs" / "speed.svg"

# From one 200th of the judge's time to 20 times as long, on a logarithmic scale.
LEFT, RIGHT, SMALLEST, LARGEST = 235, 875, 1 / 200, 20
TOP, ROW, DOT = 128, 36, 5

INK, QUIET, LINE, CARD, DOTS = "#e8eddc", "#a9b8a4", "#2c3d31", "#131f18", "#f4683f"
FONTS = 'ui-sans-serif, system-ui, "Segoe UI", Roboto, Helvetica, Arial, sans-serif'

# A few dots at both ends get a name, on this side of the dot.
NAMES = {
    "to-decimal-65536": ("start", "to decimal text"),
    "poly-multiply-1000-qq": ("start", "with fractions"),
    "field-mul-2^8": ("end", "products in GF(2^8)"),
    "matrix-mod-multiply-4096-1": ("start", "modulo 2"),
    "call-numpy-in": ("start", "NumPy arrays"),
}


def read(text: str) -> dict[str, dict[str, float]]:
    """How many times as long each benchmark takes, by its area. Only the first setting counts."""
    areas: dict[str, dict[str, float]] = {}
    for line in text.split("| Area |")[0].splitlines():
        cells = [cell.strip() for cell in line.split("|")[1:-1]]
        if cells and cells[0].startswith("**"):
            row = areas.setdefault(cells[0].strip("*"), {})
        elif len(cells) > 3 and cells[3].replace(".", "", 1).isdigit():
            row[cells[0]] = float(cells[3])
    return areas


def across(times: float) -> float:
    """Where a number of times is on the scale."""
    part = math.log(times / SMALLEST) / math.log(LARGEST / SMALLEST)
    return round(LEFT + part * (RIGHT - LEFT), 1)


def text(x: float, y: float, words: str, anchor: str = "start", look: str = "quiet") -> str:
    """One line of text."""
    return f'<text class="{look}" x="{x}" y="{y}" text-anchor="{anchor}">{words}</text>'


def dots(row: dict[str, float], y: float) -> list[str]:
    """The dots of one area. Where two would meet, one of them moves up or down."""
    drawn, taken = [], []
    for name, times in sorted(row.items(), key=lambda item: item[1]):
        x = across(times)
        free = (dy for dy in (0, -10, 10) if all(math.dist((x, dy), at) >= 2 * DOT for at in taken))
        taken.append((x, next(free, 0)))
        drawn.append(f'<circle cx="{x}" cy="{y + taken[-1][1]}" r="{DOT + 1}"/>')
        if name in NAMES:
            side, words = NAMES[name]
            drawn.append(text(x + (12 if side == "start" else -12), y + 5, words, side, "name"))
    return drawn


def draw(areas: dict[str, dict[str, float]]) -> str:
    """The whole picture."""
    bottom = TOP + ROW * len(areas)
    lines = [
        text(32, 44, "How long Sorrel takes, compared with FLINT", look="title"),
        text(32, 70, "Each dot is one benchmark on one thread. Further left is faster."),
        text(1048, TOP - 14, "at most twice as long", "end"),
        text(across(1) - 8, TOP - 14, "as fast", "end"),
        text(across(2) + 8, TOP - 14, "twice as long"),
    ]
    for times, name in ((0.01, "1/100"), (0.1, "1/10"), (1, "1"), (10, "10 times as long")):
        lines.append(f'<path class="grid" d="M{across(times)} {TOP}V{bottom}"/>')
        lines.append(text(across(times), bottom + 24, name, "middle"))
    lines += [f'<path class="mark" d="M{across(times)} {TOP - 26}V{bottom}"/>' for times in (1, 2)]
    for number, (area, row) in enumerate(areas.items()):
        y = TOP + ROW * number + ROW // 2
        within = sum(times <= 2 for times in row.values())
        lines += [text(32, y + 5, area, look="area"), *dots(row, y)]
        lines.append(text(1048, y + 5, f"{within} of {len(row)}", "end", "area"))
    return PICTURE.format(height=bottom + 48, style=STYLE, card=CARD, lines="\n  ".join(lines))


STYLE = f"""
    text {{ font: 15px {FONTS}; fill: {QUIET} }}
    .title {{ font-size: 22px; font-weight: 600; fill: {INK} }}
    .area {{ fill: {INK} }}
    .name {{ font-size: 14px }}
    .grid {{ stroke: {LINE} }}
    .mark {{ stroke: {QUIET}; stroke-width: 1.5; stroke-dasharray: 6 4 }}
    circle {{ fill: {DOTS}; stroke: {CARD}; stroke-width: 2 }}
  """

PICTURE = """\
<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1080 {height}" role="img"
     aria-labelledby="title">
  <title id="title">How long each benchmark takes in Sorrel, compared with FLINT</title>
  <!-- Written by tools/speed_chart.py. -->
  <style>{style}</style>
  <rect width="1080" height="{height}" rx="18" fill="{card}"/>
  {lines}
</svg>
"""


def main() -> None:
    """Draws the picture."""
    parser = argparse.ArgumentParser(description=__doc__.partition("\n")[0])
    parser.add_argument("output", type=Path, help="what ./bench printed")
    CHART.write_text(draw(read(parser.parse_args().output.read_text())))


if __name__ == "__main__":
    main()
