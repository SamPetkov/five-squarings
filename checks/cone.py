"""Independent exact checks of the translated cone on Paper 46's two simplices.

Only Python's standard library is needed. No generated number is imported
into Lean. The check is over full endpoint boxes, not over rounded vertices.
"""
from collections import defaultdict
from fractions import Fraction as Q
from math import comb
from pathlib import Path
import re

root = Path(__file__).resolve().parent.parent / "lean"


class Poly(dict):
    """Sparse homogeneous polynomials over the rationals."""
    def __init__(self, source):
        super().__init__((k, c) for k, c in source.items() if c)

    def __add__(self, p):
        v = defaultdict(Q, self)
        for k, c in p.items():
            v[k] += c
        return Poly(v)

    def __rmul__(self, r):
        return Poly({k: r * v for k, v in self.items()})

    def __sub__(self, p):
        return self + (-1) * p

    def __mul__(self, p):
        v = defaultdict(Q)
        for i, a in self.items():
            for j, b in p.items():
                v[tuple(sorted(i + j))] += a * b
        return Poly(v)

    def __pow__(self, n):
        p = Poly({(): Q(1)})
        for _ in range(n):
            p = p * self
        return p


def obstruction(w):
    a, b, c, d, e, f = w
    return (1536*a**3*(b*e+c*d) + 1232*a*b**3*c - 2048*a**4*f
            - 1344*a**2*(b**2*d+b*c**2) - 231*b**5)


def table(file, name, columns):
    src = (root/file).read_text(encoding="utf-8-sig")
    match = re.search(r"(?m)^def "+name+r" .*?:=\s*(.+?)(?:\n\n)", src, re.DOTALL)
    arr = list(map(int, re.findall(r"-?\d+", match.group(1))))
    assert len(arr) == 6 * columns
    return [arr[i*columns:(i+1)*columns] for i in range(6)]


def check_formula():
    vars = [Poly({(j,): Q(1)}) for j in range(6)]
    t = Q(517, 1000)
    w = [sum((comb(16-j, i-j)*(-t)**(i-j) * vars[j] for j in range(i+1)),
             Poly({})) for i in range(6)]
    assert obstruction(vars) == obstruction(w)
    a, x, c, d, e, f = w
    y = c + Q(24,25)*a
    z = d + Q(11,1000)*a + Q(22,25)*x
    u = e - Q(3733,10000)*a + Q(4,5)*y
    ell = 1536*(Q(3733,10000)*x - Q(24,25)*d - Q(11,1000)*y) - 1344*Q(24,25)**2*x - 2048*f
    margin = a*ell - 16*x**2 - 320*y**2 - 4096*z**2 - 36864*u**2
    r3 = Q(1848,125)*a**3 - 1344*a**2*z + 1232*a*x*y - 231*x**3
    assert obstruction(vars) == (a**3*(margin + (4*x+192*u)**2 + (12*y+64*z)**2)
                                  + x**2*r3 + a**2*y**2*(176*a-1344*x))
    assert Q(1848,125) > Q(1344,200) + Q(1232*13*3,100**2) + 231*Q(13,100)**3
    assert 176 > 1344*Q(13,100)
    scale = 31250000000000
    mat = table("Paper46CertifiedCone.lean", "basis", 6)
    assert mat == [[scale*p.get((j,), Q(0)) for j in range(6)] for p in (a,x,y,z,u,ell)]
    print("Both polynomial identities and all 36 frame entries agree exactly.")
    return mat


def check_boxes(mat, kind):
    lo = table("Paper46Witness.lean", kind+"Lower", 18)
    hi = table("Paper46Witness.lean", kind+"Upper", 18)
    residuals = []
    for j in range(18):
        assert all(lo[i][j] <= hi[i][j] for i in range(6))
        pairs = []
        for row in mat:
            terms = [(c*lo[i][j], c*hi[i][j]) for i,c in enumerate(row)]
            pairs.append((sum(map(min,terms)), sum(map(max,terms))))
        a, b = pairs[0][0], pairs[5][0]
        x, y, z, u = [max(-p,q) for p,q in pairs[1:5]]
        assert a > 0 and 100*x <= 13*a and 100*y <= 3*a and 200*z <= a
        delta = a*b - 16*x*x - 320*y*y - 4096*z*z - 36864*u*u
        assert delta > 0
        residuals.append(Q(delta, a*a))
    minimum = min(residuals)
    print(kind, "all 18 pass, smallest certified residual / A_low^2 >",
          f"{minimum * 10**12 // 1}/10^12", "at column", residuals.index(minimum))
    assert minimum > Q(3, 1000)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions required.")
    mat = check_formula()
    for kind in ("slope", "uniform"):
        check_boxes(mat, kind)
