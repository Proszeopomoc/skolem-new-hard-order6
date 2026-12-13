"""Index-dependent prime support and exponent restrictions for unchanged hard6.
Exact finite certificates + general proof; no global index upper bound.
"""
from pathlib import Path
from math import gcd,isqrt
from time import perf_counter
import json
A=(8,1);B=(-4,7)
def mul(a,b,m=None):
    x,y=a;z,w=b;t=x*z-y*w,x*w+y*z
    return t if m is None else tuple(c%m for c in t)
def pw(a,n,m=None):
    r=(1,0)
    while n:
        if n&1:r=mul(a,r,m)
        a=mul(a,a,m);n//=2
    return r
def S(n,m=None,sgn=-1):
    x,y=pw(A,n,m);z,w=pw(B,n,m)
    r=68*x+8*z+sgn*2*w
    return r if m is None else r%m
def prime(p):
    return p>=2 and all(p%d for d in range(2,isqrt(p)+1))
def phi(n):
    r=n;p=2
    while p*p<=n:
        if n%p==0:
            r=r//p*(p-1)
            while n%p==0:n//=p
        p+=1
    return r if n==1 else r//n*(n-1)
# For p=5,13, the nonunit orbit components vanish for n>=4.
# Direct ring equalities prove periodicity on n=4 mod48 by induction.
for p in (5,13):
    for a in (A,B):assert pw(a,52,p)==pw(a,4,p)
assert S(4,5)==1 and S(4,13)==7
assert 4*8%13==6 and 8 not in {x*x%13 for x in range(13)}
assert S(4)==228716==4*57179 and prime(57179)
assert 57179%12==11
# If m=p^a and n=4m in the gate, p^a=1 mod12, hence also mod4.
# Frobenius in F_p[i] gives S(4p^a)=S(4) mod p.
# Thus p=57179, a even; m square, contradicted modulo 13.
# m=1 is not a zero.
assert S(4)+4==228720
# General cofactor bound: if p^a exactly divides m, write m=p^a*b.
# Frobenius shows p divides S(4b) or its reflected version with +2 Im.
# Both nonzero: exact mod13 cycle at all positive multiples of 4.
for a in (A,B):
    for r in (4,8,12):assert pw(a,r+12,13)==pw(a,r,13)
assert [[S(r,13,sgn) for r in (4,8,12)] for sgn in (-1,1)]==[[7,3,4],[10,6,7]]
# Hence p <= |S(4b) or S_ref(4b)| < 77*65^(2b).
# All primes <=250: characterize p|n and p^2|n on the entire gate.
t0=perf_counter();rows=[];total=0
for p in range(7,251,2):
    if not prime(p) or p==13:continue
    L=p-1 if p%4==1 else p*p-1
    assert pw(A,L,p)==pw(B,L,p)==(1,0)
    period=L//gcd(L,48);a,b=pw(A,4,p),pw(B,4,p);aa,bb=pw(A,48,p),pw(B,48,p)
    hits=[]
    for k in range(period):
        if (68*a[0]+8*b[0]-2*b[1])%p==0:hits.append((4+48*k)%L)
        a,b=mul(a,aa,p),mul(b,bb,p)
    total+=period
    q=p*p
    # If p^2 divides n, pick a representative j divisible by p^2 with j=n mod L.
    # Since each orbit base to L is 1 mod p, its L*p^2 power is 1 mod p^3.
    # Therefore S(n)=S(j) mod p^2; all gate phases exhaust n mod L.
    assert pw(A,L*q,q)==pw(B,L*q,q)==(1,0)
    inv=pow(q,-1,L)
    second=[r for r in hits if S(q*(r*inv%L),q)==0]
    assert not second
    rows.append(dict(prime=p,phase_period=period,first_hits=hits,second_hits=second,
                     exponent_upper=1 if hits else 0))
allowed=[r["prime"] for r in rows if r["first_hits"]]
assert allowed==[19,37,139,149,157,173]
excluded=sorted([3,5,13]+[r["prime"] for r in rows if not r["first_hits"]])
assert len(excluded)==46 and len(rows)==49
# Universal per-prime exponent bound via Teichmuller lifts:
# for p>=7, p!=13, L=p-1 (split) or p^2-1 (inert).
# In the unramified p-adic field Q_p(i), choose root-of-unity lifts of the
# four orbit bases. For a=v_p(n), their n-th powers equal those of the lifts
# modulo p^(a+1). The corresponding sum C of roots of unity with coefficients
# 34,34,4+i,4-i belongs to Z[zeta_L] (4|L). If S(n)=-n, v_p(C)=a,
# so C!=0. Its rational norm is a nonzero integer divisible by p^(f*a),
# f=1 or 2 (local residue degree of the cyclotomic field at p).
# Each conjugate has absolute value <=68+2sqrt17<77, so
# p^(f*a) <= |Norm C| < 77^phi(L). This bounds multiplicity of any fixed p
# but is not a bound on p itself. Proof uses standard cyclotomic/p-adic facts.
out=dict(mod5_index=4,mod13_index=6,mod13_m=8,m_square_excluded=True,
    m_prime_power_excluded=True,prime_power_candidate=57179,prime_power_candidate_excluded=True,
    odd_primes_le_250_excluded=excluded,odd_primes_le_250_not_excluded=allowed,
    odd_prime_square_divisors_le_250_excluded=True,phase_checks=total,
    second_level_checks=sum(len(r["first_hits"]) for r in rows),
    elapsed_seconds=perf_counter()-t0,records=rows,
    general_cofactor_inequality="p < 77*65^(2*b) for m=p^a*b, p prime, gcd(p,b)=1",
    general_exponent_inequality="p^(f*v_p(n)) < 77^phi(L), L=p-1 for p=1 mod4 and p^2-1 for p=3 mod4, f=1 or 2; p>=7, p!=13",
    upper_bound_found=False,lean_verified=False,
    limitations="All exclusions are necessary, not sufficient for a zero. General exponent inequality follows from the mathematical argument in the source, not a finite numerical test or Lean proof. Fixed prime bounds and cofactor restrictions do not bound all possible indices. No change to recurrence and no novelty claim.")
Path(__file__).with_name("report.json").write_text(json.dumps(out,indent=2))
print(json.dumps({k:v for k,v in out.items() if k!="records"}),flush=True)

