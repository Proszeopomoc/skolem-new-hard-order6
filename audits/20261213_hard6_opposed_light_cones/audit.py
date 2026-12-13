"""Opposed receivers, exact light-cone difference and luminal limit.
No physical experiment; original hard6 unchanged.
"""
from pathlib import Path
from fractions import Fraction as Q
from flint import arb,ctx
from time import perf_counter
import json
ctx.prec=256
C=299792458;D=100
def mul(a,b):
    x,y=a;z,w=b;return x*z-y*w,x*w+y*z
def pw(a,n):
    r=(1,0)
    while n:
        if n&1:r=mul(r,a)
        a=mul(a,a);n//=2
    return r
def ab(x):return arb(x.numerator)/x.denominator if isinstance(x,Q) else arb(x)
# In the chosen metre scale, source P=(X,Y), receiver sites (+/-D,0).
# X=(u_n-n)/R or u_n/R with known n/R shift.
# Both source positions inside radius 78, receivers outside this disk.
assert 68 < 9**2 and 68+9+Q(1,1000)<78
assert 4*1000<65**2
assert D**2+78**2<127**2
def travel(a,y,v):
    # L=c*tau. Outward radial receiver speed v*c.
    # (1-v^2)L^2-2*v*a*L-(a^2+y^2)=0, positive root.
    return (v*a+(a*a+(1-v*v)*y*y).sqrt())/(1-v*v)
t0=perf_counter();checks=0;rows=[]
speeds=[Q(0),Q(1,2),Q(9,10),Q(99,100),Q(999,1000)]
for n in range(4,4097,48):
    a,b=pw((8,1),n);z,w=pw((-4,7),n);R=65**(n//2)
    assert a*a+b*b==z*z+w*w==R*R
    X=Q(68*a+8*z-2*w+n,R);Y=Q(68*b+2*z+8*w,R)
    assert X*X+Y*Y<78**2
    dplus=(D-X)**2+Y*Y;dminus=(D+X)**2+Y*Y
    assert dminus-dplus==4*D*X
    for v in speeds:
        l=travel(ab(D+X),ab(Y),ab(v));r=travel(ab(D-X),ab(Y),ab(v))
        # Use interval overlap with exact light-cone equation.
        for t,aa in ((l,ab(D+X)),(r,ab(D-X))):
            assert ((1-ab(v)**2)*t*t-2*ab(v)*aa*t-aa*aa-ab(Y)**2).contains(0)
            checks+=1
        if X:
            delta=(l-r)/C
            assert delta>0 if X>0 else delta<0
            assert abs(delta)<2*abs(ab(X))/(C*(1-ab(v)))
            if v==0:assert abs(delta)>arb(200)/127*abs(ab(X))/C
            checks+=2+(v==0)
        else:assert (l-r).contains(0)
        if n==4:rows.append(dict(v_over_c=float(v),left_time_ns=float((l/C*10**9).mid()),right_time_ns=float((r/C*10**9).mid()),difference_ns=float(((l-r)/C*10**9).mid())))
# Example with 100 m initial longitudinal separation, transverse distance 0.
chase=[]
for v in speeds:
    t=Q(D,C)/(1-v)
    chase.append(dict(v_over_c=float(v),catch_microseconds=float(t*10**6)))
# Uniform bound on composite speed, if interpreted as physical source.
pi=arb.pi()
alpha=2*pi-48*(arb(1)/8).atan()
beta=8*pi-48*(arb(4)/7).atan()
dt_old=68*alpha/C
# |lambda'| <= .125 m/gate from prior result. Choose strict margin 0.99c.
dt_safe=(68*alpha+arb(68).sqrt()*beta+arb(1)/8)/(arb(99)/100*C)
assert dt_safe>dt_old
# Real-phase counterexample to extra restrictions: choose a shifted X=0
# with |Y|<78. Every subluminal outward speed gives equal finite travel
# times. This does not claim that an actual Gaussian-power index does so.
for y in [0,1,25,77]:
    for v in speeds:
        a=arb(D);t=travel(a,arb(y),ab(v))
        assert t>0
        assert ((1-ab(v)**2)*t*t-2*ab(v)*a*t-a*a-y*y).contains(0)
out=dict(original="u_n=68Re(A^n)+8Re(B^n)-2Im(B^n)+n",
    receiver_offset_m=D,checked_indices=86,light_cone_controls=checks,
    zero_equivalence="u_n=0 iff tau_left=tau_right for shifted source X=u_n/R and any equal outward receiver speed 0<=v<c",
    static_difference_bounds="(200/127)*|u_n|/(c R) <= |tau_left-tau_right| <= 2*|u_n|/(c R)",
    moving_difference_upper="|tau_left-tau_right| <= 2*|u_n|/(c R*(1-v/c))",
    luminal_limit="no finite interception of either outward receiver at v=c, for every source inside the receiver baseline",
    first_index_example=rows,chase_example=chase,previous_gate_ns=float((dt_old*10**9).mid()),
    safe_gate_ns=float((dt_safe*10**9).mid()),safe_composite_speed_bound_over_c=0.99,
    elapsed_seconds=perf_counter()-t0,upper_bound_found=False,lean_verified=False,
    proof=[
    "For source P=(X,Y) with |P|<78 and receivers at +/-D, D=100, squared distances differ by 4DX. Triangle inequality gives sum>=2D, and concavity of square root gives sum<=2 sqrt(D^2+|P|^2)<254. Thus static time difference is 4DX/(c*(dleft+dright)) and satisfies the stated bounds.",
    "For equal outward receiver speed v=uc, 0<=u<1, put a=D+X or D-X, so a>22. The light-cone equation is (1-u^2)L^2-2uaL-a^2-Y^2=0 with L=c*tau. Its unique positive root is g(a)=(ua+sqrt(a^2+(1-u^2)Y^2))/(1-u^2). Its derivative is strictly positive and <=1/(1-u). Hence g(D+X)=g(D-X) iff X=0, and the difference bound follows by mean value theorem. At u=1 the equation becomes -2aL=a^2+Y^2, which has no nonnegative solution. Both arrivals disappear regardless of whether the recurrence is zero. For transverse coordinate zero, tau=a/(c-v).",
    "The shift X=u_n/R is exactly the original zero condition, not an independent constraint. Unshifted X=(u_n-n)/R gives unequal arrival times at any hypothetical positive zero, with the static difference proportional to n/R. No extra arithmetic restriction follows from choosing c or a common receiver speed.",
    "The previous choice assigned the first virtual orbit speed c, while the sum could exceed c. If the combined source is interpreted as a moving physical position, rescale one gate to (68 alpha+sqrt68 beta+1/8)/(0.99 c) seconds. The uniform derivative bound of the radial shift is 1/8 per gate; triangle inequality guarantees speed <=0.99c. All original sampled positions and zero indices are preserved."
    ],limitations="Ideal flat-spacetime straight light rays, synchronized emission, identical inertial outward receiver speeds, illustrative radii and baseline. No physical measurement, no independent arithmetic information or new upper bound. At c no rest frame or massive receiver. No Lean verification.")
Path(__file__).with_name('report.json').write_text(json.dumps(out,indent=2))
print(json.dumps({k:v for k,v in out.items() if k not in ('proof','first_index_example')},ensure_ascii=False),flush=True)

