"""Co-rotating phase decomposition and independent 2/3/7-adic intersection.
Original order-six recurrence unchanged. Exact modular arithmetic.
"""
from pathlib import Path
from math import gcd,log2
from fractions import Fraction as Q
from time import perf_counter
import json
A=(8,1);B=(-4,7)
def mul(a,b,m):
    x,y=a;z,w=b
    return (x*z-y*w)%m,(x*w+y*z)%m
def pw(a,n,m):
    z=(1,0)
    while n:
        if n&1:z=mul(z,a,m)
        n//=2
        if n:a=mul(a,a,m)
    return z
def f(n,m):
    x,y=pw(A,n,m);z,w=pw(B,n,m)
    return (68*x+8*z-2*w+n)%m
def vp(n,p):
    k=0
    while n%p==0:n//=p;k+=1
    return k
def lift(p,K):
    k=vp(48,p);c=4;rows=[];t0=perf_counter()
    assert f(c,p**k)==0
    assert pw(A,48,p**(k+1))==pw(B,48,p**(k+1))==(1,0)
    while k<K:
        e=min(K,2*k+2);q=p**k;M=p**e;h=48*p**(k-vp(48,p))
        F=f(c,M);D=(f(c+h,M)-F)%M
        assert F%q==D%q==0 and gcd(D//q,p)==1
        t=(-F//q*pow(D//q,-1,M//q))%(M//q)
        c+=t*h
        assert 0<=c<48*p**(e-vp(48,p))
        assert f(c,M)==0
        rows.append(dict(k=k,e=e,center=str(c),correction=str(t),slope=str(D)))
        k=e
    return dict(p=p,K=K,residue=str(c%p**K),center=str(c),rounds=len(rows),seconds=perf_counter()-t0,trace=rows)
# Exact co-rotating identity:
# P/(34XY+...): T(Y)=-Y^-1 * (1+cbar*Y/34)/(1+c*Y^-1/34).
# phase correction 2 arg(1+cbar*Y/34); uniformly <=2 arcsin(sqrt17/34).
# sqrt17/34 < 1/8; arcsin(r) <= r/sqrt(1-r^2) < 1/sqrt63;
# correction < 2/sqrt63 < 0.252. Analytic identity for all |Y|=1.
assert 17*64<34*34
assert Q(252,1000)**2*63>4
# Taylor remainder of 2 Im log(1+z) after d terms <=
# 2*r^(d+1)/((d+1)*(1-r)) < 16/(7*(d+1)*8^(d+1)).
# This controlled approximation alone is not a Diophantine lower bound.
p7=json.loads((Path(__file__).resolve().parents[1]/"20261212_hard6_moving_center"/"report.json").read_text())
old=next(r for r in p7["rows"] if r["case"]=="new_hard")["ranges"][-1]
K7=old["K"];r7=int(old["least_candidate"]);assert r7%48==4 and f(r7,7**K7)==0
cases=[]
for p,K in [(2,4096),(3,2048)]:
    z=lift(p,K);cases.append(z)
    print("LIFT",json.dumps({k:v for k,v in z.items() if k not in ("trace","center","residue")}),flush=True)
# Combine independent prime-power constraints. CRT construction and
# original recurrence verification separately at each prime power.
c=0;M=1
for p,K,r in [(2,4096,int(cases[0]["residue"])),(3,2048,int(cases[1]["residue"])),(7,K7,r7)]:
    q=p**K
    c+=M*((r-c)*pow(M,-1,q)%q);M*=q
    assert c%q==r%q
assert 0<c<M and c%48==4
assert f(c,2**4096)==f(c,3**2048)==f(c,7**K7)==0
# Every ordinary zero lies in c + M Z by the global isometry on the gate.
# Hence c is the least possible nonnegative zero, not a confirmed zero.
out=dict(phase_correction_upper=0.252,prime_power_constraints=[{"prime":2,"power":4096},{"prime":3,"power":2048},{"prime":7,"power":K7}],
    combined_period_bits=M.bit_length(),least_candidate_bits=c.bit_length(),
    zero_free_below_power_of_two=c.bit_length()-1,least_candidate=str(c),combined_period=str(M),
    lifts=cases,upper_bound_found=False,lean_verified=False,
    proof="For p=2,3,7, A^48 and B^48 are 1 modulo p^(v_p(48)+1), checked exactly. For h divisible by 48, binomial lifting gives A^h,B^h=1 modulo p^(v_p(h)+1) (negative h use inverses since norm 65 is a unit). Thus F(n+h)-F(n)=h modulo p^(v_p(h)+1). On the gate each prime-power root class is unique. At a block step h with valuation k, the second and higher binomial terms vanish modulo p^(2k+2), so F(c+t*h)=F(c)+t*(F(c+h)-F(c)) at that precision for nonnegative integers t. This gives exact unique block correction. CRT combines the constraints; no index enumeration.",
    limitations="All-moduli compatibility remains possible. New finite lower bound, no unconditional upper bound or formal Lean validation. Phase correction exact, bounded but nonconstant; truncation does not establish separation. No claim of novelty.")
Path(__file__).with_name("report.json").write_text(json.dumps(out,indent=2))
print("RESULT",json.dumps({k:v for k,v in out.items() if k not in ("least_candidate","combined_period","lifts","proof")}),flush=True)

