"""Independent finite certificate checker for the archived New Hard CRT bound.

No earlier Newton lift or phase search is used. See LOWER_BOUND_PROOF.md
for the elementary valuation argument that turns these checks into a bound.
Requires python-flint; all modular arithmetic is exact.
"""
import json
import sys
from pathlib import Path
from math import prod
from flint import fmpz, __version__
sys.set_int_max_str_digits(100000)
root = Path(__file__).resolve().parents[1]
report = json.loads((root / "audits/20261213_hard6_mixed_newton_tail_word/report.json").read_text())
r = int(report["extended_crt_residue"])
M = int(report["extended_crt_modulus"])
levels = [(2,4096),(3,2048),(5,4096),(7,2048),(13,4096)]
assert M == prod(p**e for p,e in levels)
assert 0 < r < M and r % 48 == 4 and M % 48 == 0
assert r.bit_length()-1 == 37759 and len(str(r)) == 11367

initial = [76,499,4134,37393,228720,1799543]
coeff = [10,-19,532,-5267,8970,-4225]
def extend(xs,n,m=None):
    while len(xs)<n:
        z = sum(a*b for a,b in zip(coeff,reversed(xs[-6:])))
        xs.append(z if m is None else z%m)
    return xs
# Exact small-prefix exclusion; full period of six-coordinate state mod 48.
prefix = extend(initial.copy(),4096)
assert all(prefix)
period = extend([a%48 for a in initial],54,48)
assert period[48:54] == period[:6]
assert [j for j in range(48) if period[j]==0] == [4]

def mul(a,b,q):
    x,y=a; z,w=b
    return ((x*z-y*w)%q,(x*w+y*z)%q)
def gp(a,n,q):
    v=(fmpz(1),fmpz(0))
    a=tuple(fmpz(x)%q for x in a)
    while n:
        if n&1: v=mul(v,a,q)
        a=mul(a,a,q); n//=2
    return v
def vp(n,p):
    k=0
    while n%p==0: n//=p; k+=1
    return k
# Verify initial identity of the Gaussian closed form.
A = B = (1,0)
for n in range(6):
    assert n+68*A[0]+8*B[0]-2*B[1] == initial[n]
    A = (8*A[0]-A[1],A[0]+8*A[1])
    B = (-4*B[0]-7*B[1],7*B[0]-4*B[1])
# Exact characteristic polynomial from conjugate pairs and double root 1.
def pm(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): c[i+j]+=x*y
    return c
assert pm(pm([65,-16,1],[65,8,1]),[1,-2,1]) == [-x for x in reversed(coeff)]+[1]

checks=[]
for p,e in levels:
    q=fmpz(p)**e
    n=r%(48*int(q))
    if p in (2,3,7):
        small=fmpz(p)**(vp(48,p)+1)
        for z in [(8,1),(-4,7)]:
            assert gp(z,48,small)==(1,0)
        x,_=gp((8,1),n,q); z,w=gp((-4,7),n,q)
        assert (r+68*x+8*z-2*w)%q==0
    else:
        i=fmpz({5:2,13:5}[p])
        precision=1
        while precision<e:
            precision=min(2*precision,e)
            mod=fmpz(p)**precision
            i=(i-(i*i+1)*pow(2*i,-1,mod))%mod
        assert (i*i+1)%q==0
        A,Ab=8+i,8-i
        B,Bb=-4+7*i,-4-7*i
        if p==5:
            assert A%p==B%p==0
            a,b,c=Ab,Bb,4-i
        else:
            assert A%p==Bb%p==0
            a,b,c=Ab,B,4+i
        assert a%p and b%p
        assert pow(a,48,p)==pow(b,48,p)==1
        assert (r+34*pow(a,n,q)+c*pow(b,n,q))%q==0
    checks.append({"prime":p,"precision":e,"period_lift_seed":True,"residue_zero":True})
    print(f"p={p} precision={e} PASS",flush=True)
out={"status":"PASS","flint":__version__,"prefix_exact_through":4095,
     "gate_modulus":48,"gate_residue":4,"crt_modulus_factorization":True,
     "least_residue_digits":len(str(r)),"least_residue_log2_floor":r.bit_length()-1,
     "checks":checks,"scope":"finite exact premises of the independent elementary proof; not Lean reflection"}
(root/"independent-check/verification.json").write_text(json.dumps(out,indent=2)+"\n")
print(json.dumps(out,indent=2))