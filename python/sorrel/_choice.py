"""Takes the fastest build that this processor can run, if the package has more than one.

`tools/wheels.py` puts the build for any x86-64 processor in the usual place, and the one that needs
AVX2 into the folder `x86-64-v3`. The first one is loaded in any case, because it knows how to ask
the processor. Then the other one takes its place, before anything has been computed.
"""

import importlib
import os
import sys
from pathlib import Path

import sorrel
from sorrel import _native

folder = Path(__file__).parent / _native.best_build()
if folder.is_dir() and os.environ.get("SORREL_BUILD") != "x86-64":
    sorrel.__path__.insert(0, str(folder))
    del sys.modules["sorrel._native"]
    importlib.import_module("sorrel._native")
