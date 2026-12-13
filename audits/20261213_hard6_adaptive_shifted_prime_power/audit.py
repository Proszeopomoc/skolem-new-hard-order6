"""Adaptive shifted prime-power Frobenius obstruction.
No numerical lower bound increase; no universal covering claim."""
from pathlib import Path
from math import gcd,isqrt
from hashlib import sha256
from time import perf_counter
import json
P=Path(__file__).resolve().parents[1]
names=['20261213_hard6_former_comparison_energy_summary','20261213_hard6_index_prime_support','20261213_hard6_prime_dependencies','20261213_hard6_finite_filter_barrier']
paths=[P/x/'report.json' for x in names]
for f in paths:assert f.exists(),f
A=(8,1);B=(-4,7)
def mul(a,b,m=None):
    x,y=a;z,w=b;t=(x*z-y*w,x*w+y*z)
    return t if m is None else tuple(v%m for v in t)
def pw(a,n,m=None):
    r=(1,0)
    while n:
        if n&1:r=mul(r,a,m)
        a=mul(a,a,m);n//=2
    return r
def conj(a):return a[0],-a[1]
def S(a,b):return 68*a[0]+8*b[0]-2*b[1]
def numerator(c,b,sg):
    D=65**max(-4*c,0)
    a0=pw(A if c>=0 else conj(A),4*abs(c))
    b0=pw(B if c>=0 else conj(B),4*abs(c))
    return S(mul(a0,pw(A if sg==1 else conj(A),4*b)),mul(b0,pw(B if sg==1 else conj(B),4*b)))+4*c*D
def prime(p):return p>=2 and all(p%d for d in range(2,isqrt(p)+1))
def residues(p,c):
    q=p%780;par=1;seen=set();hits=set()
    while (q,par) not in seen:
        seen.add((q,par))
        if (q+c)%12==1 and (q+c)%5==1 and (q+c)%13==8:
            hits.add(-1 if p%4==3 and par else 1)
        q=q*p%780;par^=1
    return hits
start=perf_counter()
classes=[p for p in range(1,780) if gcd(p,780)==1]+[2,3,5,13]
rows={c:{sg:[p for p in classes if sg in residues(p,c)] for sg in (-1,1)} for c in range(-9,10)}
active=[c for c,r in rows.items() if any(r.values())]
assert active==[-8,-6,0,2]
assert rows[-8]=={-1:[],1:[3]}
assert not rows[0][-1] and not rows[2][1] and not rows[-6][1]
# Known gate excludes n<=4; no fresh index scan.
assert numerator(0,1,1)==4*57179
assert prime(57179) and not residues(57179,0)
assert numerator(2,1,-1)==4082723547508==4*1451*703432727
assert prime(1451) and prime(703432727)
assert not residues(1451,2) and not residues(703432727,2)
# For c=-8, p=3, gate forces exponent even and >=2.
assert pw(A,4,3)==pw(B,4,3)==(2,0)
# 3-adic limit at shifted center -32; A^4,B^4 tend to -1
# when raised to 3^a, modulo 3^(a+1). The old minus branch is rational.
D=65**32
C=-S(pw(conj(A),32),pw(conj(B),32))-32*D
assert C%3==0 and C%9!=0
assert numerator(-8,1,1)%3==0
for a in (2,4,10,22,34,58,100,256):
    mod=3**(a+1);n=4*(3**a-8)
    aa=pw(A,n,mod);bb=pw(B,n,mod)
    assert (D*(S(aa,bb)+n)-(C+4*3**a*D))%mod==0
    assert (S(aa,bb)+n)%3==0 and (S(aa,bb)+n)%9!=0
# c=-6 has a large remaining cofactor: no assertion of primality.
Z=abs(numerator(-6,1,-1))
assert Z==20*38824136522367275753236370123977635146913071
# General cofactor-shift Frobenius identity modulo each sample prime.
# n=4(c+b*p^a) with integer c and positive b, n positive.
controls=0
for p in (3,7,11,17,19,23,37,67,131):
    for c in (-8,-6,-2,0,2,7):
        for b in (1,2,5,13):
            for a in (1,2,4,9):
                n=4*(c+b*p**a)
                if n<=0:continue
                sg=-1 if p%4==3 and a%2 else 1
                F=S(pw(A,n,p),pw(B,n,p))+n
                D=65**max(-4*c,0)
                assert (D*F-numerator(c,b,sg))%p==0
                controls+=1
excluded=[c for c in range(-9,10) if c!=-6]
out=dict(original="u_n=68Re(A^n)+8Re(B^n)-2Im(B^n)+n",
    input_hashes={p.parent.name:sha256(p.read_bytes()).hexdigest() for p in paths},
    adaptive_identity="If n=4(c+b*p^a)>0, p odd and p not 5,13, a>=1, then 65^max(-4*c,0)*u_n = K(c,b,sign) mod p; sign=-1 exactly for p=3 mod4 and a odd.",
    shifted_prime_power_family="n=4(p^a+c)",
    offsets_checked=list(range(-9,10)),active_offsets_after_gate=active,
    globally_excluded_offsets=excluded,unresolved_offsets=[-6],
    offset2_integer=4082723547508,offset2_factors=[2,2,1451,703432727],
    offset_minus8_p=3,offset_minus8_limit_valuation=1,
    offset_minus6_integer=Z,offset_minus6_unproved_cofactor=Z//20,
    residue_classes={str(c):r for c,r in rows.items() if c in active},
    adaptive_modular_controls=controls,valuation_controls=8,
    lower_bound_increased=False,upper_bound_found=False,lean_verified=False,
    proof=[
    "Let m=n/4. The earlier exact gate implies m=1 mod12, m=1 mod5, m=8 mod13. For m=c+b*p^a, Frobenius in the Gaussian residue ring modulo an odd p maps i to i^p, so A^(4*b*p^a), B^(4*b*p^a) are congruent to A^(4*b),B^(4*b) or their conjugates depending on p mod4 and a parity. The offset 4c can be negative: multiply by D=65^max(-4*c,0) to replace both negative Gaussian powers by their conjugate positive powers. Also n=4c mod p. Thus D*u_n is congruent to the integer K(c,b,sg) computed by numerator(). At a zero p divides this fixed integer. For fixed c,b with nonzero K this gives a finite set of possible primes (not a bound on all indices or their exponents).",
    "For b=1, all prime residue classes modulo780 are either coprime to780 or p=2,3,5,13. Iterating the finite state (p^a mod780,a mod2) gives the full compatibility test, not just a finite range of exponents. Over offsets -9..9 only -8,-6,0,2 survive. This also handles p=2,5,13 without invoking Frobenius for the nonunit cases: none occurs among surviving compatible classes. At c=0, the positive sign is required, K=4*57179, and 57179 is prime but none of its powers meets the gate. At c=2 the negative sign is required and K=4082723547508=4*1451*703432727. Both odd factors are primes by complete trial division; neither can meet the power residue gate. Therefore the shifted prime-power family at c=2 is impossible globally.",
    "At c=-8 only p=3 is compatible, with a even and >=2. Both A^4 and B^4 are -1 modulo3. For any z congruent to -1 modulo3, z^(3^a) is -1 modulo3^(a+1) by binomial lifting. Thus for n=4*3^a-32, D*u_n is congruent modulo3^(a+1) to C+4*3^a*D, where D=65^32 and C=-S_ref(32)-32D. Exact integer arithmetic gives v3(C)=1. Since a>=2 and D is a unit, v3(u_n)=1, ruling out all these indices, by an adaptive valuation mechanism closely analogous to the earlier solved sequence.",
    "The remaining offset -6 gives a large cofactor of K whose complete certified prime factorization was not obtained; no exclusion is claimed for that offset. The result excludes 18 of 19 fixed shifted prime-power families, but most are excluded directly by previously known congruences, not by the new Frobenius identity. The two substantive shifted cases are c=2 and c=-8. No general assertion that every m lies in any of these families. No new search over original zero indices and no new lower bound."
    ],elapsed_seconds=perf_counter()-start)
Path(__file__).with_name('report.json').write_text(json.dumps(out,indent=2))
print(json.dumps({k:v for k,v in out.items() if k not in ('proof','input_hashes')},indent=2),flush=True)

