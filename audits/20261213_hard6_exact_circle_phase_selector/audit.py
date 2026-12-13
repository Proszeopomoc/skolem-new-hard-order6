"""Exact phase selection on integer norm circles by fixed congruences.
No new lower bound or effective upper bound."""
from pathlib import Path
from hashlib import sha256
from time import perf_counter
import json
P=Path(__file__).resolve().parents[1]
src=P/'20261213_hard6_adjacent_observation_equation'/'report.json'
assert src.exists()
def mul(a,b):
    x,y=a;z,w=b;return x*z-y*w,x*w+y*z
def pw(a,n):
    r=(1,0)
    while n:
        if n&1:r=mul(r,a)
        a=mul(a,a);n//=2
    return r
def norm(a):return a[0]**2+a[1]**2
def phase(z,sign):
    x,y=z
    return (x+2*y)%5==0 and (x-2*y)%5!=0 and (x+sign*5*y)%13==0 and (x-sign*5*y)%13!=0 and (x%3,y%3)==(2,0)
U=(2,-1);Uc=(2,1);V=(3,2);Vc=(3,-2)
units=[(1,0),(-1,0),(0,1),(0,-1)]
assert mul(U,V)==(8,1)
assert mul((-1,0),mul(U,Vc))==(-4,7)
assert norm(U)==norm(Uc)==5 and norm(V)==norm(Vc)==13
assert all(tuple(v%3 for v in pw(z,48))==(1,0) for z in [(8,1),(-4,7)])
assert all(tuple(v%3 for v in pw(z,4))==(2,0) for z in [(8,1),(-4,7)])
start=perf_counter();actual=0;orient=0;alternative=0;full=0
for n in range(4,4097,48):
    a=pw((8,1),n);b=pw((-4,7),n)
    assert norm(a)==norm(b)==65**n and phase(a,1) and phase(b,-1)
    actual+=2
    for target,sign in [(a,1),(b,-1)]:
        for unit in units:
            assert phase(mul(unit,target),sign)==(unit==(1,0));orient+=1
        # Perturb one of the prime exponents; no orientation chosen by search.
        for j in (0,1,n-1,n):
            for k in (0,1,n-1,n):
                z=mul(mul(pw(U,j),pw(Uc,n-j)),mul(pw(V,k),pw(Vc,n-k)))
                for unit in units:
                    w=mul(unit,z)
                    assert phase(w,sign)==(w==target)
                    alternative+=1
# Exhaust complete small norm circle exponent distributions.
for n in (4,52):
    for j in range(n+1):
        for k in range(n+1):
            z=mul(mul(pw(U,j),pw(Uc,n-j)),mul(pw(V,k),pw(Vc,n-k)))
            assert norm(z)==65**n
            for unit in units:
                w=mul(unit,z)
                assert phase(w,1)==(w==pw((8,1),n))
                assert phase(w,-1)==(w==pw((-4,7),n))
                full+=2
out=dict(original="u_n=68Re(A^n)+8Re(B^n)-2Im(B^n)+n",
    prior_sha256=sha256(src.read_bytes()).hexdigest(),
    exact_system=["n positive, n=4 mod48","a^2+b^2=c^2+d^2=65^n","68*a+8*c-2*d+n=0","phase(a+ib,+1), phase(c+id,-1)"],
    phase_congruences=["x+2*y=0 mod5, x-2*y!=0 mod5","x+sign*5*y=0 mod13, x-sign*5*y!=0 mod13","x=2 mod3, y=0 mod3"],
    equivalence_proved=True,actual_power_checks=actual,unit_checks=orient,alternative_factor_checks=alternative,complete_small_distribution_checks=full,
    lower_bound_increased=False,upper_bound_found=False,lean_verified=False,
    proof=[
    "For any Gaussian integer z=x+iy of norm 65^n, unique factorization in Z[i] implies z=epsilon U^j conj(U)^(n-j) V^k conj(V)^(n-k), with U=2-i,V=3+2i, 0<=j,k<=n, epsilon in {1,-1,i,-i}. No other Gaussian primes divide z. The maps i->2 and i->-2 modulo5 are ring homomorphisms whose kernels correspond to U and conj(U), respectively. Likewise i->5 and i->-5 modulo13 correspond to V and conj(V). The paired zero/nonzero congruences force j=n and k=n for sign +1, or k=0 for sign -1. Thus z is a unit multiple of A^n or B^n, since B=-U conj(V) and n is even.",
    "For n=4 mod48, A^n and B^n are both -1 modulo3, because their 48th powers equal 1 and fourth powers equal -1. Their norms are coprime to3. Multiplication by the four Gaussian units gives four distinct residues. The final congruence therefore fixes epsilon uniquely to the actual phase, with no numerical trigonometry and no comparison of huge phase angles.",
    "Consequently the displayed system is exactly equivalent to the original zero equation on the necessary gate, in both directions. The previous adjacent observation quartic can also be made equivalent by imposing these congruences after reconstructing the unweighted Gaussian coordinates from its square conditions. This replaces the unspecified phase check by a fixed small modulus selector. It does not bound the unknown n: the common squared radius remains 65^n, and the linear equation is still the original constraint expressed on two circles.",
    "The finite checks verify unique unit and prime orientation selection, not a scan of unknown zero indices. No lower or upper index bound is claimed."
    ],elapsed_seconds=perf_counter()-start)
Path(__file__).with_name('report.json').write_text(json.dumps(out,indent=2))
print(json.dumps({k:v for k,v in out.items() if k!='proof'},indent=2),flush=True)

