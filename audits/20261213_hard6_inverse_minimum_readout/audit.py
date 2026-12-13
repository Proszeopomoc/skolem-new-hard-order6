"""Inverse readout from minimum center distance: exact norm and rounding.
No search for new candidate indices, no effective upper bound."""
from pathlib import Path
from fractions import Fraction as F
from hashlib import sha256
from time import perf_counter
from math import isqrt
from flint import arb,ctx
import json
ctx.prec=256
P=Path(__file__).resolve().parents[1]
src=P/'20261213_hard6_angle_minimum_speed'/'report.json'
assert src.exists()
def mul(a,b):
    x,y=a;z,w=b;return x*z-y*w,x*w+y*z
def pw(a,n):
    r=(1,0)
    while n:
        if n&1:r=mul(r,a)
        a=mul(a,a);n//=2
    return r
# coefficients of monic quartic for D0=d+sqrt(Q)-sqrt(J)
def quartic(a,t,z):
    d=z-t;Q=a*a+t*t;J=a*a+z*z
    return [d**4-2*(Q+J)*d*d+(Q-J)**2,-4*d**3+4*d*(Q+J),6*d*d-2*(Q+J),-4*d,1]
def exact(a,t,z):
    assert a>0 and z>t>0
    d=z-t;Q=a*a+t*t;J=a*a+z*z
    f=quartic(a,t,z)
    trace=-f[3];norm=f[0]
    assert trace==4*d and norm==-4*a*a*d*d
    assert isqrt(-norm)==2*a*d
    assert 4*isqrt(-norm)//trace==2*a
    return f
start=perf_counter();actual=0;synthetic=0;numeric=0;rounding=0
for n in range(4,4097,48):
    R=65**(n//2)
    x,y=pw((8,1),n);x*=34;y*=34
    c,w=mul((4,1),pw((-4,7),n))
    a=abs(x+c);t,z=sorted([abs(y-w),abs(y+w)])
    Q=a*a+t*t;J=a*a+z*z
    assert Q%3==J%3==2 and Q*J%11==6
    assert isqrt(Q)**2!=Q and isqrt(J)**2!=J and isqrt(Q*J)**2!=Q*J
    exact(a,t,z)
    assert 2*a==abs(68*(x//34)+2*c)
    actual+=1
    # Sufficient rounding error for a hypothetical zero; induction in n+2.
    assert 2*n**3<784*65**n
    exact(n//2,34*R-2,34*R+2);synthetic+=1
# Exact uniform inequalities for e=a/(28R)<1/56
e=F(1,56)
assert 3*(4+2*e*e)<13
assert 2*(1+e*e)<3
assert 2*F(1,2)*e*e<1
# Numerical controls at moderate dimensional scale, including rounding.
for a0 in range(1,17):
    a=arb(a0);R=arb(100+a0)
    for j in range(1,17):
        t=R*(28+arb(j)/16);z=t+R*arb(j)/2
        Q=t*t+a*a;J=z*z+a*a
        p=(a/t).atan();b=(a/z).atan();delta=p-b
        r=2*a*a/(t+z+Q.sqrt()+J.sqrt())
        D=a*a*(z-t)*(1/(Q.sqrt()+t)+1/(J.sqrt()+z))/(Q.sqrt()+J.sqrt())
        ee=a/(28*R)
        K=4*D/delta
        assert 0<K-2*a<a*ee*ee/2
        assert (K+arb(1)/2).floor().unique_fmpz()==2*a0
        for sign in (-1,1):
            u=Q.sqrt()+sign*r;v=J.sqrt()+sign*r
            Xp=u*p+v*b;Ypp=-u*p*p+v*b*b
            W=Xp*Xp+D*Ypp
            assert abs(Xp-2*a)<3*a*ee*ee
            assert abs(W-4*a*a)<16*a*a*ee*ee
            assert abs(W.sqrt()-2*a)<8*a*ee*ee
            for est in (Xp,W.sqrt()):
                assert (est+arb(1)/2).floor().unique_fmpz()==2*a0
                rounding+=1
            numeric+=1
out=dict(original="u_n=68Re(A^n)+8Re(B^n)-2Im(B^n)+n",
    prior_sha256=sha256(src.read_bytes()).hexdigest(),
    inverse_exact="|S|=4*sqrt(-Norm(D0))/Trace(D0)",
    minimal_polynomial="(X-d)^4-2*(Q+J)*(X-d)^2+(Q-J)^2",
    trace="4*d",norm="-4*a^2*d^2",
    inverse_angle="round(4*D0/delta)=n at a hypothetical zero",
    inverse_speed="round(D0*abs(omega))=n at a hypothetical zero",
    inverse_acceleration="round(sqrt(D0*Dpp))=n at a hypothetical zero",
    angle_error_upper="n^3/(12544*65^n)",
    speed_error_upper="3*n^3/(6272*65^n)",
    acceleration_error_upper="n^3/(784*65^n)",
    actual_norm_controls=actual,synthetic_norm_controls=synthetic,synthetic_interval_controls=numeric,rounding_checks=rounding+256,
    upper_bound_found=False,lower_bound_increased=False,lean_verified=False,
    proof=[
    "For every gate index let a=|S|/2, sorted t,z be the positive cap heights, d=z-t>0, Q=a^2+t^2,J=a^2+z^2. The actual modular certificates Q=J=2 mod3 and QJ=6 mod11 imply that Q,J,QJ are nonsquares, so the two square roots generate a biquadratic field. D0=d+sqrt(Q)-sqrt(J) has four distinct conjugates and the displayed quartic is its minimal polynomial. Its trace is 4d and its norm is -4a^2d^2, hence the exact inverse gives |S|, not the index unless the original zero condition holds. For all gate indices this is an identity of the orbit construction.",
    "At a zero a=n/2, R=65^(n/2), e=a/(28R)<1/56. Prior bounds give 1/2<D0/(a delta)<(1+e^2/4)/2, so 0<4D0/delta-2a<a e^2/2. For the chosen q parameter, D0*abs(omega)=X'(0), and each of the two terms in X'/a is between 1-3e^2/2 and 1+e^2. Thus abs(X'-2a)<3a e^2. Also D0<a e, and each summand in Y'' has magnitude at most a(1+e^2)e, giving |Y''|<3ae. Consequently |D0 D''-4a^2|=|X'^2-4a^2+D0Y''|<16a^2e^2. D0 D''>0, so rationalizing the square root gives error <8ae^2. Substitution yields the three error bounds, each <1/2 for every even n>=4 by elementary induction. Rounding therefore recovers n at a zero in three ways.",
    "These inversions require the unnormalized geometric distance (and derivatives with respect to the specified dimensionless q). Scaling all lengths by a positive factor changes the three reconstructed lengths by the same factor; angles alone do not fix that scale. The exact algebraic inverse requires exact trace and norm, which themselves depend on the unknown orbital coordinates. This is a readout identity and not an independent method to find the unknown zero or a bound on n. No candidate search or new exclusion is performed. Synthetic tests validate formulas only."
    ],elapsed_seconds=perf_counter()-start)
Path(__file__).with_name('report.json').write_text(json.dumps(out,indent=2))
print(json.dumps({k:v for k,v in out.items() if k!='proof'},indent=2),flush=True)

