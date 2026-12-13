"""Finite-field orbital phase certificate for smooth index exclusion.
Original hard6 unchanged; exact integer arithmetic, no floating point proof.
"""
from pathlib import Path
from math import gcd,isqrt
from time import perf_counter
from collections import Counter
import json

def mul(a,b,m):
    x,y=a;z,w=b
    return (x*z-y*w)%m,(x*w+y*z)%m
def pw(a,n,m):
    r=(1,0)
    while n:
        if n&1:r=mul(a,r,m)
        a=mul(a,a,m);n//=2
    return r
def P(x,y,p):
    a,b=x;c,d=y
    return (34*(a*c-b*d)+4*a-b+4*c+d+34)%p,(34*(a*d+b*c)+a+4*b-c+4*d)%p
def S(n,m):
    x,y=pw((8,1),n,m);z,w=pw((-4,7),n,m)
    return (68*x+8*z-2*w)%m
def ratio(u,p):
    a,b=u;v=pow(a*a+b*b,-1,p)
    return ((a*a-b*b)*v%p,2*a*b*v%p)
def primes(N):
    z=bytearray(b'\1')*(N+1);z[:2]=b'\0\0'
    for p in range(2,isqrt(N)+1):
        if z[p]:z[p*p::p]=b'\0'*((N-p*p)//p+1)
    return [p for p in range(2,N+1) if z[p]]
N=50000
t0=perf_counter();count=0;allow=[];product=1;rows=[];second=0
for p in primes(N):
    if p in (2,3,5,13):continue
    L=p-1 if p%4==1 else p+1
    a,b=ratio((2,-1),p),ratio((3,2),p)
    assert pw(a,L,p)==pw(b,L,p)==(1,0)
    x,y=pw(a,4,p),pw(b,4,p);aa,bb=pw(a,48,p),pw(b,48,p)
    period=L//gcd(L,48);count+=period;hits=[]
    for k in range(period):
        if P(x,y,p)==(0,0):hits.append((4+48*k)%L)
        x,y=mul(x,aa,p),mul(y,bb,p)
    assert x==pw(a,4,p) and y==pw(b,4,p)
    if p<=250:
        oldL=p-1 if p%4==1 else p*p-1
        direct={ (4+48*k)%L for k in range(oldL//gcd(oldL,48)) if S(4+48*k,p)==0 }
        assert direct==set(hits)
    second+=len(hits)
    q=p*p;inv=pow(q,-1,L)
    # Use normalized orbit identity to compare with the original sequence.
    # All r are divisible by 4, so representative j is even.
    hits2=[]
    for r in hits:
        j=q*(r*inv%L)
        assert j%2==0 and j%L==r and j%q==0
        if S(j,q)==0:hits2.append(r)
    assert not hits2
    if hits:allow.append(p);product*=p
    rows.append(dict(p=p,L=L,phase_period=period,first_hits=hits,second_hits=hits2))
assert [p for p in allow if p<=250]==[19,37,139,149,157,173]
assert len(allow)==528 and product.bit_length()==7368
assert count==13928866
# Recover the prior exact CRT lower-bound certificate and check independently
# its stored least candidate against the recurrence and all three moduli.
prior=json.loads((Path(__file__).resolve().parents[1]/"20261213_hard6_corotating_crt"/"report.json").read_text())
c=int(prior["least_candidate"]);M=int(prior["combined_period"])
assert M==2**4096*3**2048*7**732 and 0<c<M and c%48==4
assert all((S(c,q)+c)%q==0 for q in (2**4096,3**2048,7**732))
assert c>=2**9396 and 4*product<2**7370<2**9396
out=dict(prime_limit=N,primes_tested=len(rows),phase_checks=count,second_level_checks=second,
    permitted_odd_primes=len(allow),permitted_primes=allow,excluded_odd_primes=len(rows)-len(allow)+3,
    all_odd_prime_squares_le_limit_excluded=True,maximum_smooth_index_bits=(4*product).bit_length(),
    maximum_smooth_index=str(4*product),known_zero_free_exponent=9396,
    necessary_largest_prime_gt=N,smooth_indices_globally_excluded=True,
    elapsed_seconds=perf_counter()-t0,upper_bound_found=False,lean_verified=False,
    records=rows,
    proof=[
    "For p not 2,5,13, both Gaussian ratios U/conj(U) and V/conj(V) are units. In the split ring F_p x F_p their norm-one subgroup has exponent dividing p-1, and in the inert field F_(p^2) it has exponent dividing p+1, by Frobenius. Exact powering checks this for every enumerated p. For even n, P(X_n,Y_n)=S(n)/(conj(U)*conj(V))^n, a unit multiple, so P vanishes iff S does. Therefore for p dividing n, it suffices to check phases modulo L on the gate n=4 mod48.",
    "Modulo p^2 the two ratio periods divide L*p by binomial lifting. If p^2 divides n, choose j=p^2*(r*(p^2)^(-1) mod L); j is even since 4 divides L and r. Then j=n modulo L*p, so P(X_j,Y_j)=P(X_n,Y_n) modulo p^2. The unit denominator makes S(j)=0 modulo p^2 necessary. Every first-level surviving phase fails this second-level test. Hence each surviving odd prime <=50000 occurs at exponent at most 1.",
    "Earlier gate and mod5/mod13 lemmas exclude 3,5,13 as divisors and give v2(n)=2. If all prime divisors <=50000, n divides 4 times the product of the 528 surviving primes, which is less than 2^7370. Prior CRT certificate excludes every n below 2^9396. Thus every hypothetical zero has a prime divisor >50000. This conclusion covers all smooth indices, not merely a sampled range."
    ],limitations="No bound on large prime divisors, no unconditional upper index bound, no novelty claim. Finite tests are exhaustive phase certificates for the specified primes, not tests of all indices. Relies on earlier proved modular and CRT lemmas; not yet Lean formalized.")
Path(__file__).with_name("report.json").write_text(json.dumps(out,indent=2))
print(json.dumps({k:v for k,v in out.items() if k not in ("records","permitted_primes","maximum_smooth_index","proof")}),flush=True)

