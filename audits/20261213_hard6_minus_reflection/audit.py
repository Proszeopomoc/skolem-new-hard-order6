"""Minus reflection and symmetric CRT root certificate for hard6 semiprime gaps."""
from pathlib import Path
from math import gcd
from itertools import product
from time import perf_counter
import json
P=Path(__file__).resolve().parents[1]
old=json.loads((P/'20261213_hard6_corotating_crt'/'report.json').read_text())
c=int(old['least_candidate']);M=int(old['combined_period'])
for q,r in [(5,4),(13,6)]:
    c+=M*((r-c)*pow(M,-1,q)%q);M*=q
a,H=c//4,M//4
mods=[(2,4094),(3,2048),(7,732),(5,1),(13,1)]
assert H==2**4094*3**2048*7**732*5*13
def mul(a,b,m=None):
    x,y=a;z,w=b;t=x*z-y*w,x*w+y*z
    return t if m is None else tuple(v%m for v in t)
def pw(a,n,m=None):
    r=(1,0)
    while n:
        if n&1:r=mul(a,r,m)
        a=mul(a,a,m);n//=2
    return r
def S(n,m=None):
    x,y=pw((8,1),abs(n),m);z,w=pw((-4,7),abs(n),m)
    v=68*x+8*z+(2 if n<0 else -2)*w
    return v if m is None else v%m
# Exact reverse zero obstruction for all negative integer indices.
# F(-j)=S(-j)/65^j-j. At a zero S(-j) divisible by both 5 and 13.
# The complete nonnegative-exponent tails modulo 5 and 13 have periods 4,12.
for p,L in [(5,4),(13,12)]:
    for v in [(8,1),(-4,7)]:assert pw(v,1+L,p)==pw(v,1,p)
assert [r for r in range(1,5) if S(-r,5)==0]==[4]
assert [r for r in range(1,13) if S(-r,13)==0]==[3]
# Thus j=0 mod4 and j=3 mod12 impossible.
# Solve x^2=A mod p^K as a union of classes (r mod T).
# For a nonunit square root, compress the free high digits into reduced T.
def hensel(r,k,K,p,F,D):
    assert F(r)%p**k==0 and D(r)%p!=0
    while k<K:
        e=min(2*k,K);q=p**e
        r=(r-F(r)*pow(D(r),-1,q))%q;k=e
    assert F(r)%p**K==0
    return r
def roots(A,p,K):
    Q=p**K;A%=Q
    if A==0:return [0],p**((K+1)//2)
    s=0
    while A%p==0:A//=p;s+=1
    if s%2:return [],1
    h=s//2;j=K-s
    if p==2:
        if j<=2:
            rr=[r for r in range(1,2**j,2) if (r*r-A)%2**j==0]
        elif A%8!=1:return [],1
        else:
            b=(A-1)//4
            rr=[]
            for t in (0,1):
                t=hensel(t,1,j-2,2,lambda x:x*x+x-b,lambda x:2*x+1)
                r=1+2*t
                rr.extend([r,r+2**(j-1)])
    else:
        rr=[hensel(r,1,j,p,lambda x:x*x-A,lambda x:2*x) for r in range(1,p) if r*r%p==A%p]
    T=p**(K-h);rr=sorted(set(p**h*r%T for r in rr))
    assert all((r*r-A*p**s)%Q==0 for r in rr)
    return rr,T
def combine(x,m,rr,T):
    assert gcd(m,T)==1
    return [v+m*((r-v)*pow(m,-1,T)%T) for v in x for r in rr],m*T
# Exhaustive independent small-root test, including nonunits and zero.
checks=0
for p,K in [(2,8),(3,5),(5,3),(7,3)]:
    Q=p**K
    for A in range(Q):
        rr,T=roots(A,p,K)
        assert [x for x in range(Q) if x*x%Q==A]==[x for x in range(Q) if x%T in rr]
        checks+=1
# n=4*p*q, d=q-p. midpoint x=p+d/2, x^2=a+(d/2)^2 mod H.
# Given both prime bounds, the midpoint has a finite upper limit.
# Use negative and positive exponents simultaneously, both possible eps.
rows=[];t0=perf_counter();first=None
for d in range(12,1201,12):
    Cminus=abs(S(-4*(d-1)));Cplus=abs(S(4*(d+1)))
    assert Cminus and Cplus
    # eps=+1: p|Cplus, q|Cminus; eps=-1: p|Cminus,q|Cplus.
    # In either case p<=min(Cplus,Cminus) or p<=Cplus-d.
    # Use conservative separate exact upper bounds for p.
    ubplus=min(Cplus,Cminus-d)
    ubminus=min(Cminus,Cplus-d)
    ub=max(ubplus,ubminus)
    if ub<2 or 4*ub*(ub+d)<2**9396:
        rows.append(dict(d=d,status="magnitude"));continue
    rr=[0];T=1;reason=None
    for p,K in [(5,1),(13,1),(2,4094),(3,2048),(7,732)]:
        r,Q=roots(a+(d//2)**2,p,K)
        if not r:
            reason=p;break
        rr,T=combine(rr,T,r,Q)
    if reason is not None:
        rows.append(dict(d=d,status="nonsquare",prime=reason));continue
    # Minimum positive p in the compressed residue class, at least 2.
    candidates=[(v-d//2)%T for v in rr]
    candidates=[v if v>=2 else v+T for v in candidates]
    low=min(candidates)
    assert all((v*(v+d)-a)%T==0 for v in candidates)
    status="midpoint" if low>ub else "not_excluded"
    rows.append(dict(d=d,status=status,root_classes=len(rr),modulus_bits=T.bit_length(),lower_bits=low.bit_length(),upper_bits=ub.bit_length()))
    if status=="not_excluded":
        first=d;break
assert first is not None
from collections import Counter
out=dict(reverse_negative_integer_zeros_excluded=True,reverse_mod5="j=0 mod4",reverse_mod13="j=3 mod12",
    small_root_exhaustive_controls=checks,previous_semiprime_min_gap=396,new_semiprime_min_gap=first,
    status_counts=dict(Counter(x["status"] for x in rows)),records=rows,elapsed_seconds=perf_counter()-t0,
    upper_bound_found=False,lean_verified=False,
    proof="For j>0 reverse the Gaussian bases: F(-j)=S(-j)/65^j-j. A zero forces S(-j)=0 mod5 and mod13, impossible by the full finite cycles. This is the natural rational extension, not a second forward zero. For semiprime cofactor m=p*q with d=q-p, earlier proof gives p|Cplus,q|Cminus or vice versa, so p<=max(min(Cplus,Cminus-d),min(Cminus,Cplus-d)). Meanwhile p+d/2 satisfies the square congruence from the stored CRT certificate. Exact prime-power root extraction by Hensel and CRT gives a union of necessary residue classes, and their smallest p>=2 gives a lower bound. For every d before the first survivor, magnitude, nonsquare or incompatible lower/upper bounds exclude the entire gap class. All d are multiples of 12.",
    limitations="No claim that first surviving gap is realizable. No upper bound on d or global index; arbitrary multifactor cofactors not covered. No implication from negative-index nonvanishing to positive-index nonvanishing. New proof not checked in Lean.")
Path(__file__).with_name('report.json').write_text(json.dumps(out,indent=2))
print(json.dumps({k:v for k,v in out.items() if k not in ("records","proof")}),flush=True)

