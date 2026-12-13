"""Schur elimination and the exact genus-one orbital family for hard6.
Original recurrence unchanged. All finite certificates use exact integers/rationals.
"""
from pathlib import Path
from fractions import Fraction as Q
from time import perf_counter
import json
def add(a,b):
    return a[0]+b[0],a[1]+b[1]
def neg(a):
    return -a[0],-a[1]
def conj(a):
    return a[0],-a[1]
def scale(a,c):
    return a[0]*c,a[1]*c
def mul(a,b):
    x,y=a;z,w=b
    return x*z-y*w,x*w+y*z
def pw(a,n):
    r=(1,0)
    while n:
        if n&1:r=mul(a,r)
        a=mul(a,a);n//=2
    return r
# Schur identity with a nonzero pivot z1.
# z1=34 A^n, z2=(4+i) B^n, z3=conj(z2), z4=conj(z1).
# det [[z1,z2],[z3,z4]]=1139*65^n.
# (z1+z2)(z1+z3)+det+ n*z1 = z1*F(n).
# Therefore at zero the product divided by A^n is -34n-1139*conj(A)^n.
# This is an equivalent equation, not an elimination of the moving exponential.
# Geometry: A^n=(x,y), B^n=(z,w), R=65^(n/2).
# b=8z-2w, c=2z+8w, b^2+c^2=68R^2.
# t=y/(R+x); x/R=(1-t^2)/(1+t^2).
# At a zero the affine section of the two unit circles is isomorphic
# on this chart to W^2=68R^2(1+t^2)^2-((68R+n)+(n-68R)t^2)^2.
# W=c*(1+t^2). Conversely reconstruct b=-n-68x,
# c=W/(1+t^2), z=(8b+2c)/68, w=(-2b+8c)/68.
# The resulting point lies on both circles and satisfies the linear section.
# Actual orbit powers remain extra constraints.
DELTA=4*136*9248
assert DELTA==5030912
def invariants(lam):
    a=68-(lam-68)**2;b=136-2*(lam**2-68**2);c=68-(lam+68)**2
    D=a*c;delta=b*b-4*D
    assert D==lam**4-9384*lam**2+4556**2
    assert delta==DELTA
    j=16*(b*b+12*D)**3/(D*delta*delta)
    assert j==16*(16*D+delta)**3/(D*delta*delta)
    return a,b,c,D,j
# For 0<lambda<1, both a,c are negative, D>0, Delta>0,
# so quartic has 4 distinct complex roots (none zero), genus one.
# D'(lambda)=4lambda(lambda^2-4692)<0.
# j'(D) has sign 32D-Delta, positive throughout 0<lambda<1.
assert 4556**2-9384>0
assert 32*(4556**2-9384)>DELTA
# lambda(n+2)/lambda(n)=(n+2)/(65n)<1 for n>=4.
# Thus j(lambda(n)) is strictly increasing on the gate, so no two
# such smooth genus-one curves are birational over C.
t0=perf_counter();count=0;prev=None;sample=[]
for n in range(4,4097,48):
    R=65**(n//2)
    A=pw((8,1),n);B=pw((-4,7),n);x,y=A;z,w=B
    assert x*x+y*y==z*z+w*w==R*R
    b,c=8*z-2*w,2*z+8*w
    assert b*b+c*c==68*R*R
    F=68*x+b+n
    Z1=scale(A,34);Z2=mul((4,1),B);Z3=conj(Z2);Z4=conj(Z1)
    det=add(mul(Z1,Z4),neg(mul(Z2,Z3)))
    assert det==(1139*R*R,0)
    assert add(add(mul(add(Z1,Z2),add(Z1,Z3)),det),scale(Z1,n))==scale(Z1,F)
    # Exact quartic residual identity at the actual orbital point.
    assert R+x!=0
    # t=y/(R+x); use homogeneous chart to avoid division of large integers.
    den=R+x;num=y;T=den*den+num*num
    assert 68*R*(den*den-num*num)==68*x*T
    rhs=68*R*R*T*T-((68*R+n)*den*den+(n-68*R)*num*num)**2
    W=c*T
    assert rhs-W*W==(b-(68*x+n))*F*T*T
    lam=Q(n,R)
    assert 0<lam<1
    # j comparison via lambda monotonicity avoids huge rational gcds.
    if prev is not None:assert lam<prev
    prev=lam
    if n in (4,52,100):
        aa,bb,cc,D,j=invariants(lam)
        sample.append(dict(n=n,lambda_n=float(lam),j_approx=float(j)))
    count+=1
# Exact invariant tests at rational synthetic parameters, including limit.
j0=invariants(Q(0))[4]
last=None
for k in range(1,101):
    lam=Q(k,101);a,b,c,D,j=invariants(lam)
    assert a<0 and c<0 and D>0 and b*b-4*D>0
    assert j<j0 and (last is None or j<last)
    last=j
# Counterexample to a geometry-only real exclusion: choose normalized
# B=(1,0), x=-(8+lambda)/68, y=sqrt(1-x^2), for all 0<lambda<1.
# This is not a rational/actual orbital point.
assert Q(9,68)<1
out=dict(schur_exact=True,schur_eliminates_exponential=False,exact_orbital_controls=count,
    invariant_controls=100,quartic_discriminant_factor=DELTA,
    genus_one_for_all_gate_indices=True,pairwise_distinct_j_invariants=True,
    j_limit_numerator=str(j0.numerator),j_limit_denominator=str(j0.denominator),sample=sample,
    elapsed_seconds=perf_counter()-t0,upper_bound_found=False,lean_verified=False,
    proof=[
    "The Schur identity is exact in Z[i]; expansion gives the displayed factorization of F(n). Because z1 is never zero the resulting equation is equivalent to F(n)=0. Its determinant is nonzero and the surviving conjugate power cannot be discarded. The two p-adic inverse functions act in different fields; CRT gives a common finite residue but no cross-derivative relation or equality of their roots as ordinary numbers.",
    "For even n put R=65^(n/2) and normalize the two circles by R. The real affine equation 68x+b+n=0 together with x^2+y^2=R^2 and b^2+c^2=68R^2 yields the displayed quartic by the rational parametrization of the first circle. On the chart R+x!=0 reconstruction is exact, with b fixed by the affine equation. At a hypothetical zero |x|/R <= (sqrt(68)+n/R)/68 <1, so the chart includes every hypothetical zero. The quartic itself does not encode the requirement that both points are the specified n-th powers.",
    "Write lambda=n/R, a=68-(lambda-68)^2, b=9384-2lambda^2, c=68-(lambda+68)^2. The quartic has form a*t^4+b*t^2+c up to square scaling. D=ac=lambda^4-9384lambda^2+4556^2>0 and b^2-4D=5030912>0 for 0<lambda<1. Hence it has four distinct complex roots, so its smooth projective model has genus one. The Jacobian j-invariant is 16*(b^2+12D)^3/(D*(b^2-4D)^2)=16*(16D+DELTA)^3/(D*DELTA^2). This standard binary-quartic invariant applies even if the curve has no rational point. D decreases strictly with lambda, whereas the derivative of j as a function of D is positive since 32D>DELTA. Since lambda decreases strictly with n on the gate, j increases strictly. The curves therefore are not birational to a single fixed elliptic curve over C.",
    "For every real lambda in (0,1), the normalized level equation has real points: take B=(1,0) and x=-(8+lambda)/68, y=sqrt(1-x^2). Thus real circle geometry alone does not exclude the affine level; arithmetic of the synchronized powers is essential."
    ],limitations="No global upper index bound. No uniform rational-point analysis of the varying genus-one family. No claim that all genus-one methods are impossible; distinct j excludes only a fixed birational model. No formal Lean verification of these new results. No novelty claim.")
Path(__file__).with_name('report.json').write_text(json.dumps(out,indent=2))
print(json.dumps({k:v for k,v in out.items() if k not in ('proof','j_limit_numerator','j_limit_denominator')}),flush=True)

