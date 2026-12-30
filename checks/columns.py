"""Cross-check the eighteen columns of Paper46Origins by direct subset sums.

Only the Python standard library is needed. The two checks use different
precisions for the squares of the dyadic root intervals. No optimization
or floating point arithmetic is used.
"""
from pathlib import Path
from itertools import combinations
from math import prod
from hashlib import sha256
import re

TRIAL = Path(__file__).resolve().parent.parent / "lean"
assert __debug__, "Run with assertions enabled."


def source(module):
    data = (TRIAL / (module + ".lean")).read_bytes()
    print(module, sha256(data).hexdigest())
    return data.decode("utf-8-sig")


s = source("Paper46Scalar")
origins = source("Paper46Origins")


def scalar(name):
    return int(re.search("^def " + name + " : ℤ := ([0-9]+)$", s, re.MULTILINE)[1])


D, shift, radius = map(scalar, ("D", "shift", "radiusNum"))
assert (D, shift, radius) == (2**224, 2**24, 2**124)
z = s.split("def z0 : Fin 33 → ℤ :=")[1].split("![")[1].split("]")[0]
z = [int(n.strip()) for n in z.split(",")]
assert len(z) == 33


def matrix(name):
    text = origins.split("def " + name + " : Fin 6 → Fin 18 → ℕ :=")[1].split("]]")[0]
    values = list(map(int, re.findall("[0-9]+", text)))
    assert len(values) == 6 * 18
    return [values[k:k+18] for k in range(0, 6 * 18, 18)]


lower = matrix("baseLower")
upper = matrix("baseUpper")


def check(scale):
    # Square each root interval, then round outwards at the specified scale.
    step = D**2 // scale
    assert scale*step == D**2
    roots = [(z[j] * shift - radius, z[j] * shift + radius) for j in range(16)] + [(D, D)]
    assert all(0 < a <= b <= D for a, b in roots)
    dyadic = [(a**2 // step, -(-b**2 // step)) for a, b in roots]
    assert all(dyadic[i][1] < dyadic[i+1][0] for i in range(16))
    optimizer = [root for root in dyadic[1::2] for _ in range(2)]
    targets = [optimizer] + [dyadic[:j] + dyadic[j+1:] for j in range(17)]
    checks = 0
    subsets = 0
    for j, column in enumerate(targets):
        assert len(column) == 16
        lo, hi = zip(*column)
        if j == 0:
            den_lower = prod(scale-b for b in hi)
            den_upper = prod(scale-a for a in lo)
        else:
            den_lower = prod(lo)
            den_upper = prod(hi)
        assert 0 < den_lower <= den_upper
        for k in range(6):
            multiplier = 2**64 * scale**(16-k)
            s_lo = s_hi = 0
            for ids in combinations(range(16), k):
                s_lo += prod(lo[i] for i in ids)
                s_hi += prod(hi[i] for i in ids)
                subsets += 1
            L, U = lower[k][j], upper[k][j]
            assert L * den_upper <= s_lo * multiplier < (L+1) * den_upper, (k, j, "low")
            assert (U-1) * den_lower < s_hi * multiplier <= U * den_lower, (k, j, "high")
            checks += 2
    print("scale 2^%d, %d subsets, %d exact directed roundings" %
          (scale.bit_length() - 1, subsets, checks))


for value in (D*D, D):
    check(value)
