"""Outer circle, integer chord, signed phase filter, and full CRT return barrier.
Original hard6 unchanged. Exact finite checks plus elementary global proofs.
"""
from pathlib import Path
from math import asin,pi,sqrt
from hashlib import sha256
from time import perf_counter
import json,sys
sys.set_int_max_str_digits(100000)
P=Path(__file__).resolve().parents[1]
src=P/'20261213_hard6_geometry_padic_equivalence'/'report.json'
old=json.loads(src.read_text())
r=int(old['least_candidate']);M=int(old['combined_period'])
assert 0<r<M and r%48==4 and M%48==0 and r>=2**34062
def mul(a,b):
    x,y=a;z,w=b;return x*z-y*w,x*w+y*z
def pw(a,n):
    r=(1,0)
    while n:
        if n&1:r=mul(a,r)
        a=mul(a,a);n//=2
    return r
# Re A^n = 3 mod5 because A=0, Abar=1 at i=2 mod5.
assert (8+2)%5==0 and (8-2)%5==1 and pow(2,-1,5)==3
# The integer chord lower bound exceeds n for every even n>=4.
assert 2*65**2-1>4**2
assert 65*4**2>6**2
# For each even n>=4, R(n+2)=65 R(n) and
# 2R(n+2)-1=65*(2R(n)-1)+64 >65*n^2 >(n+2)^2.
# Multiplicative independence of normalized phases on every even step.
# valuations at U, V of A^M/R(M), B^M/R(M) are M/2 times rows below.
matrix=((1,1),(1,-1))
assert matrix[0][0]*matrix[1][1]-matrix[0][1]*matrix[1][0]==-2
t0=perf_counter();checks=0;rows=[]
for n in range(4,4097,48):
    a,b=pw((8,1),n);z,w=pw((-4,7),n);R=65**(n//2)
    assert a*a+b*b==R*R and z*z+w*w==R*R
    assert a%5==3 and abs(b)<=R-1
    assert a*a>=2*R-1>n*n
    X=68*a;Y=8*z-2*w;F=X+Y+n
    assert Y*Y<=68*R*R
    assert (X+n)*X>0
    band=max(abs(X)-n,0)**2<=68*R*R
    signed_band=(X+n)**2<=68*R*R
    signed=signed_band and X*Y<0
    if F==0:assert band and signed
    if signed:assert band
    rows.append((n,band,signed_band,signed,F==0))
    checks+=6
f=1-2*asin(1/sqrt(68))/pi
g=1-asin(1/sqrt(68))/pi
assert 0.922<f<0.923 and 0.961<g<0.962
out=dict(original="u_n=68Re(A^n)+8Re(B^n)-2Im(B^n)+n",
    prior_report_sha256=sha256(src.read_bytes()).hexdigest(),
    integer_chord="Re(A^n)^2 >= 2*65^(n/2)-1 > n^2, even n>=4",
    sign_requirement="At every zero n>=4 even, 68Re(A^n) and 8Re(B^n)-2Im(B^n) have strictly opposite signs",
    exact_filter="(68Re(A^n)+n)^2 <=68*65^n and 68Re(A^n)*(8Re(B^n)-2Im(B^n))<0",
    band_rejected_asymptotic_fraction=f,signed_rejected_asymptotic_fraction=g,
    full_CRT_residue_bits=r.bit_length(),full_CRT_period_bits=M.bit_length(),
    fixed_tolerance_return="For every epsilon in (0,1], limiting density of |S_n|/65^(n/2)<epsilon along the full CRT progression lies between 2epsilon/(68*pi) and 2epsilon/(pi*sqrt(4524))",
    gate_indices=len(rows),unsigned_band_survivors=sum(x[1] for x in rows),shifted_band_survivors=sum(x[2] for x in rows),signed_filter_survivors=sum(x[3] for x in rows),
    signed_filter_indices=[x[0] for x in rows if x[3]],original_zeros=sum(x[4] for x in rows),
    exact_checks=checks,elapsed_seconds=perf_counter()-t0,upper_bound_found=False,lean_verified=False,
    proof=[
    "For every positive n, under the map Z[i] -> F5 with i=2, A=8+i maps to 0 and its conjugate maps to 1. Thus 2 Re(A^n) maps to 1 and Re(A^n)=3 mod5. For even n, R=65^(n/2) is integer and a^2+b^2=R^2 with a nonzero, hence |b|<=R-1 and a^2>=2R-1>n^2 for n>=4 by induction in steps of two. This is the exact lower bound from the larger circle, not an angular approximation.",
    "Set X=68a, Y=8z-2w where B^n=z+iw. At a zero Y=-X-n; since |X|>n, X+n has the sign of X, so XY<0. Also Y^2<=68R^2 by Cauchy-Schwarz, hence (X+n)^2<=68R^2. The signed band is necessary globally, independent of finite controls.",
    "On n=r+Mk, normalized phases (A^n/R, B^n/R) form a rotation on the two-dimensional torus. Its increments are multiplicatively independent: in Q(i), normalized A^M and B^M have valuation vectors (M/2,M/2) and (M/2,-M/2) at U and V. A root of unity has zero valuations, forcing both exponents zero. Weyl equidistribution follows from the geometric sum of each nontrivial Fourier character. This applies to every fixed CRT progression, including the latest 34062-bit lower-bound certificate. In the limit n/R->0, the band |68 cos(theta)|<=sqrt68 has measure 2 asin(1/sqrt68)/pi. For each admitted theta with nonzero cosine, exactly half the second phase circle has the opposite sign. Boundary curves have Haar measure zero; the n/R perturbation tends to zero, so the signed filter survival density is asin(1/sqrt68)/pi. It rejects about 96.13 percent of indices in any fixed progression, not 96 percent of a proof.",
    "For epsilon in (0,1], condition on the second phase. The first projection 68 cos(theta) has density 1/(pi sqrt(68^2-x^2)). The interval centered at minus the second projection has length 2epsilon and is wholly in (-10,10) since sqrt68+1<10. Thus its measure lies between 2epsilon/(68pi) and 2epsilon/(pi sqrt(4524)); average over second phase. Equidistribution gives these positive limiting densities on the CRT progression. Fixed-thickness geometric filters cannot give a finite upper index. They say nothing about hitting the exponentially shrinking required window n/R.",
    "The earlier exact 13-adic contact criterion can be intersected with these geometric conditions, but fixed CRT precision still leaves an infinite progression with the same phase density. The unresolved requirement is uniform arithmetic separation in the shrinking window or an effective digit-gap bound, not a bound on radial position."
    ],
    limitations="No global upper index bound. Percentages are asymptotic densities of necessary filters, not proof completeness. Finite tests cannot decide the shrinking-target problem. New exact chord and sign implications are derived mathematically, not Lean verified. Original recurrence unchanged.")
Path(__file__).with_name('report.json').write_text(json.dumps(out,indent=2))
print(json.dumps({k:v for k,v in out.items() if k not in ('proof','signed_filter_indices')},ensure_ascii=False),flush=True)

