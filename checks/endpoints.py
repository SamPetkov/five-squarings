"""Independent exact-integer check of the optimizer's twelve endpoints.

Reads only the 33-node data and the two public base tables. For a check
independent of the elementary symmetric recurrence, elementary sums here
are evaluated by enumerating the subsets of the sixteen repeated roots.
"""
from pathlib import Path
from itertools import combinations
from math import prod
import re, hashlib, sys

base = Path(__file__).resolve().parent.parent / "lean"
D = 1 << 224
S = 1 << 64


def table(source, name):
    text = source.split(f"def {name} : Fin 6 → Fin 18 → ℕ :=", 1)[1]
    nums = [int(x) for x in re.findall(r"\d+", text.split("]]", 1)[0])]
    assert len(nums) == 108
    return nums[::18]


def extrema(y, Q):
    assert len(y) == 16 and all(0 < x < Q for x in y)
    denom = prod(Q - x for x in y)
    for k in range(6):
        numerator = sum(map(prod, combinations(y, k))) * S * Q ** (16 - k)
        yield numerator // denom, -(-numerator // denom)


def check():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    scalar = (base / "Paper46Scalar.lean").read_text(encoding="utf-8-sig")
    raw = scalar.split("def z0 : Fin 33 → ℤ :=", 1)[1].split("![", 1)[1].split("]", 1)[0]
    z = [int(x) for x in raw.split(",")]
    assert len(z) == 33
    origins = (base / "Paper46Origins.lean").read_text(encoding="utf-8-sig")
    lower = table(origins, "baseLower")
    upper = table(origins, "baseUpper")

    # Use two copies of each of the odd-numbered contacts.
    ys = z[1:16:2] * 2
    lows = [(x * (1 << 24) - (1 << 124)) ** 2 for x in ys]
    highs = [(x * (1 << 24) + (1 << 124)) ** 2 for x in ys]
    assert all(0 < x < y < D * D for x, y in zip(lows, highs))

    # Check before rounding and after the outward division in rootBox.
    for scale, lo, hi in [(D * D, lows, highs),
                          (D, [x // D for x in lows], [-(-x // D) for x in highs])]:
        assert [x for x, y in extrema(lo, scale)] == lower
        assert [y for x, y in extrema(hi, scale)] == upper
        print(f"2^{scale.bit_length() - 1}: twelve integer endpoints agree")

    for k, (l, h) in enumerate(zip(lower, upper)):
        print(f"k = {k}, 2^64 times the signed coefficient lies in [{l}, {h}]")

    for stem in ["Paper46Scalar", "Paper46Factor", "Paper46Origins", "Paper46OptCore", "Paper46Opt"]:
        print(stem, hashlib.sha256((base / f"{stem}.lean").read_bytes()).hexdigest())


if __name__ == "__main__":
    check()
