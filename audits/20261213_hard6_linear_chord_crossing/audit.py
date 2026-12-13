"""Centered velocity readout and certified linear-speed / chord crossing localization.
Original hard6 unchanged. Real interpolation of the gated samples, not a physical orbit.
"""
from pathlib import Path
from fractions import Fraction as Q
from time import perf_counter
from flint import arb,ctx
import json
ctx.prec=192
def mul(a,b):
    x,y=a;z,w=b;return x*z-y*w,x*w+y*z
def pw(a,n):
    r=(1,0)
    while n:
        if n&1:r=mul(a,r)
        a=mul(a,a);n//=2
    return r
A=(8,1);B=(-4,7);h=48;Rstep=65**24
aa,ab=pw(A,h),pw(B,h)
ca,sa=(Q(v,Rstep) for v in aa);cb,sb=(Q(v,Rstep) for v in ab)
assert ca*ca+sa*sa==cb*cb+sb*sb==1 and ca!=cb and sa*sb!=0
def parts(n):
    x,y=pw(A,n);z,w=pw(B,n);R=65**(n//2)
    return Q(68*x,R),Q(68*y,R),Q(8*z-2*w,R),Q(2*z+8*w,R)
def S(n):
    p,j,q,k=parts(n);return p+q
# Reconstruction from five samples, including center (four symmetric neighbors).
# The two first differences use minus; two means use plus.
checks=0;t0=perf_counter()
for n in range(100,4097,48):
    s0=S(n);sp=S(n+h);sm=S(n-h);spp=S(n+2*h);smm=S(n-2*h)
    m=(sp+sm)/2;v=(sm-sp)/2;w=(smm-spp)/4
    p=(m-cb*s0)/(ca-cb);q=s0-p
    j=(w-cb*v)/((ca-cb)*sa);k=(ca*v-w)/((ca-cb)*sb)
    assert (p,j,q,k)==parts(n)
    assert p*p+j*j==68**2 and q*q+k*k==68
    R=65**(n//2)
    coords=[R*p/68,R*j/68,R*(8*q+2*k)/68,R*(-2*q+8*k)/68]
    assert all(x.denominator==1 for x in coords)
    assert tuple(map(int,coords))==pw(A,n)+pw(B,n)
    # Exact chord identities at equal normalized radii.
    pn,jn,qn,kn=parts(n+h)
    assert (pn-p)**2+(jn-j)**2==68**2*(2-2*ca)
    assert (qn-q)**2+(kn-k)**2==68*(2-2*cb)
    checks+=5
# Rigorous angular bounds (Arb interval arithmetic); rational inequalities
# below are sufficient independent checks for uniform analytic estimates.
pi=arb.pi()
a0=4*(arb(1)/8).atan()
b0=4*(pi-(arb(7)/4).atan())
alpha=2*pi-48*(arb(1)/8).atan()
beta=8*pi-48*(arb(4)/7).atan()
assert arb(314)/1000<alpha<arb(315)/1000
assert arb(213)/1000<beta<arb(214)/1000
log65=arb(65).log()
assert 1<log65<5
assert a0<pi/2
# lambda(t) = n/R, n=4+48t. For t>=0 it decreases.
# |lambda'| <= (48+120*n)/R <= (48+120*4)/65^2 < 1/8.
assert Q(48+120*4,65**2)<Q(1,8)
assert Q(4,65**2)<Q(1,1000)
# All roots within 0.4 steps of an A-axis center: outside windows
# |68 cos A| >= 68 sin(alpha*0.4) > sqrt(68)+0.001.
x=Q(314,1000)*Q(2,5)
assert 68*(x-x**3/6)>Q(33,4)+Q(1,1000)
assert Q(33,4)**2>68
# Within a window, the projection derivative of the first mode has
# magnitude >=68*0.314*cos(0.315*0.4).
# Subtract maximal second mode and radial term derivatives.
x=Q(315,1000)*Q(2,5)
dom=68*Q(314,1000)*(1-x*x/2)
other=9*Q(214,1000)+Q(1,8)
assert dom-other>19
assert 68*Q(315,1000)+other<24
# The fixed-point map s -> asin((-1)^j*(Q_B(C+s)+lambda)/68)/alpha
# sends [-0.4,0.4] into itself; its Lipschitz constant is <0.1.
# denominator >=68*0.314*sqrt(1-(9/68)^2) > dom-0.1.
# Use an elementary rational lower bound sqrt(1-u^2) >=1-u^2.
assert Q(9,68)<1
den=68*Q(314,1000)*(1-Q(9,68)**2)
assert other*10<den
# All windows are full for t>=0; first center is more than 0.4.
first=(a0+pi/2)/alpha
assert first>arb(2)/5
assert pi/alpha>9
def lam(t):
    n=4+48*t
    return n*(-n*log65/2).exp()
def projB(t):
    phi=b0-beta*t
    return 8*phi.cos()-2*phi.sin()
def f(t):
    return 68*(a0-alpha*t).cos()+projB(t)+lam(t)
def integer_floor(t):
    v=t.floor().unique_fmpz()
    assert v is not None
    return int(v)
# For t=C+s, the sign of cos A is (-1)^(j+1) sin(alpha*s).
# Banach: error after m iterations starting at s=0 <= 0.4*10^-m.
# Each ball-enclosed approximation is compared to the nearest integer.
# This is a finite validation of the localization method, not tail proof.
N=2048
remaining={str(m):0 for m in (0,1,2,4,8)}
survivors=[];direct=0;first_c=None;last_c=None;near_example=None
for j in range(N):
    C=(a0+(j+arb(1)/2)*pi)/alpha
    if first_c is None:first_c=C
    last_c=C
    s=arb(0)
    for m in range(9):
        if m in (0,1,2,4,8):
            t=C+s;err=arb(2)/(5*10**m)
            k=integer_floor(t+arb(1)/2)
            dist=abs(t-k)
            if not dist>err:
                remaining[str(m)]+=1
                if m==8:
                    survivors.append(k)
                    assert abs(f(arb(k)))>0
                    direct+=1
            if m==8 and j<4:
                assert abs(f(t))<24*err
        if m<8:s=(((-1)**j)*(projB(C+s)+lam(C+s))/68).asin()/alpha
    # Independent endpoint sign checks for each full window.
    assert f(C-arb(2)/5)*f(C+arb(2)/5)<0
assert all(remaining[str(x)]>=remaining[str(y)] for x,y in zip((0,1,2,4),(1,2,4,8)))
# Independent scan of integer indices on the covered finite interval.
# All root windows up through j=N-1 included, no partial following window.
stop=integer_floor(last_c+arb(2)/5)
assert (a0+(N+arb(1)/2)*pi)/alpha-arb(2)/5>stop
ref=0
for k in range(stop+1):
    assert abs(f(arb(k)))>0
    ref+=1
out=dict(reconstruction="five samples (center plus four symmetric neighbors)",
    exact_reconstruction_and_chord_checks=checks,
    weighted_linear_speeds=[float((68*alpha).mid()),float((arb(68).sqrt()*beta).mid())],
    chord_lengths_per_gate=[float((arb(2)-2*arb(ca.numerator)/ca.denominator).sqrt().mid()),float((arb(2)-2*arb(cb.numerator)/cb.denominator).sqrt().mid())],
    crossing_window_width=0.8,normalized_derivative_lower_at_window=19,normalized_derivative_upper=24,
    contraction_upper=0.1,root_location_error_after_m="0.4*10^(-m) gate steps",
    tested_crossings=N,remaining_integer_candidates=remaining,final_direct_candidate_checks=direct,
    independent_integer_checks=ref,last_checked_original_index=4+48*stop,
    elapsed_seconds=perf_counter()-t0,upper_bound_found=False,lean_verified=False,
    proof=[
    "For normalized real orbit projections P,J,Q,K, S=P+Q. The central mean m=c_A P+c_B Q, central velocity v=s_A J+s_B K, and next centered velocity w=(S(n-96)-S(n+96))/4=c_A s_A J+c_B s_B K form two invertible systems. Thus P=(m-c_B S)/(c_A-c_B), Q=S-P, J=(w-c_B v)/((c_A-c_B)s_A), K=(c_A v-w)/((c_A-c_B)s_B). The inverse weight matrix gives the original Gaussian coordinates as stated; exact integer membership is verified. This reconstructs the known points from samples, not an independent contradiction at a hypothetical zero.",
    "On the gated interpolation t>=0, n=4+48t, f=68 cos(a0-alpha*t)+8 cos(b0-beta*t)-2 sin(b0-beta*t)+lambda(t). Chord length per unit step is sqrt(2-2cos(step)) for either unit circle. The weighted linear speeds are 68 alpha and sqrt68 beta. The radial correction lambda and its derivative are bounded above by 0.001 and 0.125. The former follows from monotonicity of n/65^(n/2); the latter from the decreasing bound (48+120n)/65^(n/2). For each j>=0, C_j=(a0+(j+1/2)pi)/alpha is a zero of the first projection. Every full zero lies in [C_j-0.4,C_j+0.4], since the first projection dominates the other terms outside these disjoint windows. At endpoints signs differ. Inside each window the first projection has derivative of fixed sign and magnitude at least 68*0.314*(1-(0.315*0.4)^2/2). The others contribute at most 9*0.214+0.125. Hence there is precisely one real crossing per window with absolute slope >19 and <24. Window width <1 gives at most one integer candidate.",
    "The fixed-point map for s=t-C_j is asin((-1)^j*(projB(C_j+s)+lambda(C_j+s))/68)/alpha. It maps the window into itself and its derivative magnitude is bounded by (9*0.214+0.125)/(68*0.314*(1-(9/68)^2))<0.1. Banach contraction yields error <=0.4*10^(-m) starting from zero. Ball arithmetic certifies finite candidate eliminations. These intervals do not give a lower bound on distance of the true crossing to the integer grid for all j."
    ],limitations="The interpolation is of sampled normalized phases; speeds are in gate steps, not physical velocities. The first reconstruction consumes neighboring values and cannot create extra independent constraints from a single zero. Contraction localizes continuous crossings but does not prove that none ever lands exactly on an integer. Finite tests are not a global upper bound; original recurrence unchanged; no Lean verification or novelty claim.")
Path(__file__).with_name('report.json').write_text(json.dumps(out,indent=2))
print(json.dumps({k:v for k,v in out.items() if k!='proof'},ensure_ascii=False),flush=True)

