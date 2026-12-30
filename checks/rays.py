"""Independent check of all 204 normalized-ray endpoint inequalities.

Run with Python assertions enabled. Inputs are the integer center and tables
from the Lean files. Every product and polynomial coefficient is an integer.
"""
from pathlib import Path
from math import prod
import re
if not __debug__:
    raise RuntimeError("Enable assertions")
trial= Path(__file__).resolve().parent.parent / "lean"
data=(trial/"Paper46Scalar.lean").read_text(encoding="utf-8-sig")
origins=(trial/"Paper46Origins.lean").read_text(encoding="utf-8-sig")
def positive(name):
    value=re.search(r"def "+name+r" : ℤ := (\d+)",data)
    assert value
    return int(value[1])
D=positive("D")
shift=positive("shift")
radius=positive("radiusNum")
assert (D,shift,radius)==(2**224,2**24,2**124)
q=D*D
centers=[int(v.strip())*shift for v in data.split("def z0 : Fin 33 → ℤ :=",1)[1].split("![",1)[1].split("]",1)[0].split(",")[:16]]
nodes=[((c-radius)**2,(c+radius)**2) for c in centers]+[(q,q)]
assert len(nodes)==17 and all(nodes[i][1]<nodes[i+1][0] for i in range(16))
def table(name):
    arr=[int(w) for w in re.findall(r"\d+",origins.split("def "+name+" : Fin 6 → Fin 18 → ℕ :=",1)[1].split("]]",1)[0])]
    assert len(arr)==108
    return arr
lo=table("baseLower")
hi=table("baseUpper")
def poly(values):
    cs=[1]
    for v in values:
        cs=[a*v+b for a,b in zip([0]+cs,cs+[0])]
    return cs
for i in range(17):
    lower,upper=zip(*(nodes[:i]+nodes[i+1:]))
    ell,u=poly(lower),poly(upper)
    assert prod(lower)==ell[16] and prod(upper)==u[16]
    for k in range(6):
        idx=18*k+i+1
        L=lo[idx]
        H=hi[idx]
        assert L*u[16]*q**k <= 2**64*q**16*ell[k]
        assert 2**64*q**16*u[k] <= H*ell[16]*q**k
        assert L == 2**64*q**16*ell[k]//(u[16]*q**k)
        assert H == -(-2**64*q**16*u[k]//(ell[16]*q**k))
print("All 204 endpoint inequalities passed. Each endpoint is the closest outward integer.")
