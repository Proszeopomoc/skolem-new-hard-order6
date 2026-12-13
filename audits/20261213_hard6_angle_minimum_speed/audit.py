"""Angle reconstruction of minimum center distance and angular-speed invariant.
No new index search. Equal-radius, fixed-guide model from prior audit."""
from pathlib import Path
from fractions import Fraction as F
from hashlib import sha256
from time import perf_counter
from flint import arb,ctx
import json
ctx.prec=256
P=Path(__file__).resolve().parents[1]
src=P/'20261213_hard6_moving_center_distance'/'report.json'
assert src.exists()
# At zero e=a/(28R)<1/56. Bound each horizontal derivative term:
# 1-3e^2/2 < (sqrt(T^2+a^2)+eps*r)*atan(a/T)/a < 1+e^2.
# Dmin/(a delta) between 1/2 and (1+e^2/4)/2.
# Combining yields 4-7e^2 < |omega(0)| delta < 4+4e^2.
e=F(1,56)
assert (4-6*e*e)/(1+e*e/4)>4-7*e*e
assert 4+4*e*e<4+7*e*e
assert (1+e*e/4)/2<F(501,1000)
def mul(a,b):
    x,y=a;z,w=b;return x*z-y*w,x*w+y*z
def pw(a,n):
    r=(1,0)
    while n:
        if n&1:r=mul(r,a)
        a=mul(a,a);n//=2
    return r
start=perf_counter();actual=0;synthetic=0;angle_checks=0;obs=[]
def test(a,t,z,near):
    global synthetic,angle_checks
    p=(a/t).atan();q=(a/z).atan()
    d=p-q
    R1=(t*t+a*a).sqrt();R2=(z*z+a*a).sqrt()
    r=2*a*a/(t+z+R1+R2)
    # Stable, cancellation-free reconstruction.
    D=a*a*(z-t)*(1/(R1+t)+1/(R2+z))/(R1+R2)
    assert D>0 and d>0
    direct=(R1-t)-(R2-z)
    trig=a*((p/2).sin()/(p/2).cos()-(q/2).sin()/(q/2).cos())
    formula=a*(d/2).sin()/((p/2).cos()*(q/2).cos())
    for v in (direct,trig,formula):assert (D-v).contains(0)
    assert (d.sin()/d.cos()-a*(z-t)/(t*z+a*a)).contains(0)
    angle_checks+=4
    for sign in (-1,1):
        u=R1+sign*r;v=R2+sign*r
        xp=u*p+v*q
        ypp=-u*p*p+v*q*q
        omega=-xp/D
        Dpp=xp*xp/D+ypp
        area_rate=-D*xp/2
        assert (2*area_rate-D*D*omega).contains(0)
        if near:
            ee=a/28
            ratio=D/(a*d)
            k=abs(omega)*d
            assert arb(1)/2<ratio<(1+ee*ee/4)/2
            assert 4-7*ee*ee<k<4+4*ee*ee
            assert arb(7)/2*a*a<D*Dpp<arb(9)/2*a*a
            assert D>a*a*(z-t)/(2*39**2)
            assert D<arb(501)/1000*a*a*(z-t)/28**2
            obs.append(float(k.mid()))
            synthetic+=1
for n in range(4,4097,48):
    R=65**(n//2)
    x,y=pw((8,1),n);c,w=mul((4,1),pw((-4,7),n));x*=34;y*=34
    s=x+c;t=y-w;z=y+w
    assert (s*s+t*t)*(s*s+z*z)%11==6 and t*t!=z*z
    assert 2*s==68*(x//34)+2*c
    assert n<R
    if t*z>0 and s:
        t,z=sorted([abs(t),abs(z)])
        assert t<z
        test(arb(abs(s))/arb(R),arb(t)/arb(R),arb(z)/arb(R),False)
        actual+=1
for i in range(1,17):
    a=arb(i)/40
    for j in range(1,17):
        t=28+arb(j)/16;z=t+arb(j)/2
        assert 28<t<z<39 and (z*z+a*a).sqrt()<39
        test(a,t,z,True)
out=dict(original="u_n=68Re(A^n)+8Re(B^n)-2Im(B^n)+n",
    prior_sha256=sha256(src.read_bytes()).hexdigest(),
    minimum="D0=a*(tan(alpha/2)-tan(beta/2))=a*sin((alpha-beta)/2)/(cos(alpha/2)*cos(beta/2))",
    stable_algebraic_minimum="a^2*(z-t)*(1/(R1+t)+1/(R2+z))/(R1+R2)",
    angle_difference_tangent="tan(delta)=a*(z-t)/(tz+a^2)",
    angular_speed_at_minimum="omega=-((R1+eps*r)*alpha+(R2+eps*r)*beta)/D0",
    distance_acceleration="D''(0)=X'(0)^2/D0+Y''(0)",
    area_rate_relative_vector="2*dArea/dq=D0^2*omega at q=0",
    zero_necessary_ratio="1/2 < D0/(a*delta) < (1+e^2/4)/2, e=a/(28R), R=65^(n/2)",
    zero_necessary_speed_invariant="4-7e^2 < abs(omega)*delta < 4+4e^2",
    zero_necessary_speed_error="abs(abs(omega)*delta-4)<7*n^2/(3136*65^n)",
    zero_necessary_acceleration="(7/2)*a^2 < D0*D''(0) < (9/2)*a^2",
    minimum_distance_bounds="a^2*(z-t)/(2*39^2*R^2) < D0 < 0.501*a^2*(z-t)/(28^2*R^2)",
    actual_orbit_controls=actual,synthetic_spin_controls=synthetic,angle_identity_controls=angle_checks,
    observed_synthetic_invariant_range=[min(obs),max(obs)],
    upper_bound_found=False,lower_bound_increased=False,lean_verified=False,
    proof=[
    "Use previous fixed-guide model: sorted heights 0<t<z, half chord a>0, guide radii R1=sqrt(t^2+a^2), R2=sqrt(z^2+a^2), angles alpha=atan(a/t), beta=atan(a/z), delta=alpha-beta>0. Equal auxiliary radius r=2a^2/(t+z+R1+R2); same offset sign eps. At q=0 the horizontal center separation X=0 and vertical separation Y=D0=(R1-t)-(R2-z)>0. Half-angle identities give the displayed exact formulas. Rationalization yields stable algebraic expression without subtracting large radii. Angle subtraction gives tan(delta)=a(z-t)/(tz+a^2). At a hypothetical zero previous monotonicity theorem makes this the unique minimum of the independently prescribed mathematical paths. Physical disks contact earlier; no claim that overlapping disks can reach this position.",
    "At a hypothetical zero a=n/2, R=65^(n/2), 28R<t<z<39R and guide radii <39R, a<R/2. Define e=a/(28R). Mean value theorem on tan(theta/2), together with tan(alpha/2)<e/2, gives 1/2<D0/(a delta)<(1+e^2/4)/2<0.501. Also delta=integral_t^z a/(T^2+a^2) dT lies between a(z-t)/(39R)^2 and a(z-t)/(28R)^2, yielding the explicit minimum distance bounds. Since z-t=2|Im((4+i)B^n)| is a nonzero even integer on the gate, D0>n^2/(4*39^2*R^2) at a zero. The nonzero condition follows from the mod11 product certificate.",
    "The relative center vector is (X,Y) as in previous audit. At q=0, X'= (R1+eps*r)*alpha+(R2+eps*r)*beta, Y'=0. Angular rate is det((X,Y),(X',Y'))/D^2=-X'/D0, and derivative of signed area swept by relative vector is det/2. For T=t or z, x=a/T<=e, use 1/(1+x^2)<=atan(x)/x<=1 and 1<=sqrt(1+x^2)<=1+x^2/2. Since r<a^2/(56R), r/T<e^2/2, each contribution to X'/a lies strictly between 1-3e^2/2 and 1+e^2. Combine with the ratio bound for D0 to get 4-7e^2<abs(omega)*delta<4+4e^2. Since e^2=n^2/(3136*65^n), the error bound decays exponentially. The derivative is per q, not an absolute physical time: rescaling q changes the angular speed. At q=0 D''=X'^2/D0+Y'', and the previous 7a^2 q<(D^2)'<9a^2 q proof bounds the limiting product with nonstrict endpoints; strictness follows from its uniform rational margins, also checked on synthetic data.",
    "This supplies a stable inverse geometric readout and a nearly constant product of angle difference and angular speed. It is not a new independent constraint: the product follows automatically from the same model for all sufficiently thin chords. No requirement of algebraic integrality or quantized angular speed follows from the recurrence. The minimum, unlike first contact, occurs in the overlapping mathematical continuation, since D0<r/2. No upper bound or further lower bound is claimed."
    ], limitations="Equal radii, same internal/external offset sign and equal fractional progress are auxiliary assumptions. Minimum is in mathematical continuation, not physical non-overlap. Numerical controls are interval checks; no Lean verification.",elapsed_seconds=perf_counter()-start)
Path(__file__).with_name('report.json').write_text(json.dumps(out,indent=2))
print(json.dumps({k:v for k,v in out.items() if k!='proof'},indent=2),flush=True)

