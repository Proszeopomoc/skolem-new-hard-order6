"""Opposed inward light cones: first tangency, transverse intersections, and exact null limit.
Original hard6 unchanged; ideal kinematic readout, not physical measurements.
"""
from pathlib import Path
from fractions import Fraction as Q
from flint import arb,ctx
from time import perf_counter
import json
ctx.prec=256
c=299792458;D=100;rho=78
def mul(a,b):
    x,y=a;z,w=b;return x*z-y*w,x*w+y*z
def pw(a,n):
    r=(1,0)
    while n:
        if n&1:r=mul(r,a)
        a=mul(a,a);n//=2
    return r
def ab(x):return arb(x.numerator)/x.denominator if isinstance(x,Q) else arb(x)
# Weighted orbit sum plus real shift lies in annulus 59<|P|<78:
assert 68 < 9**2 and 68-9-Q(1,1000)>58
assert 68 < Q(33,4)**2
assert 68-Q(33,4)-Q(1,1000)>59
assert 68+Q(33,4)+Q(1,1000)<rho
assert Q(4,65**2)<Q(1,1000)
# Equal-time circular wavefronts touch first at origin, then intersect on x=0.
# At any shifted orbital zero, Y abs is >59 and <78, so the first tangency
# cannot be the zero event. The simultaneous arrival must be later.
tlo=arb(D*D+59*59).sqrt()/c
thi=arb(D*D+rho*rho).sqrt()/c
assert tlo>arb(D)/c
def inward(a,y,u):
    # Stable rationalized positive root, including u=1 formally.
    return (a*a+y*y)/((a*a+(1-u*u)*y*y).sqrt()+u*a)
speeds=[Q(0),Q(1,2),Q(9,10),Q(99,100),Q(1)]
checks=0;t0=perf_counter();sample=[]
for n in range(4,4097,48):
    a,b=pw((8,1),n);z,w=pw((-4,7),n);R=65**(n//2)
    assert a*a+b*b==z*z+w*w==R*R
    X=Q(68*a+8*z-2*w+n,R);Y=Q(68*b+2*z+8*w,R)
    assert 59**2<X*X+Y*Y<rho**2
    # Fixed sources launch simultaneously toward P held at its sample position.
    ll=(D+X)**2+Y*Y;rr=(D-X)**2+Y*Y
    assert ll-rr==4*D*X
    for u in speeds:
        l=inward(ab(D+X),ab(Y),ab(u));r=inward(ab(D-X),ab(Y),ab(u))
        for L,A in [(l,ab(D+X)),(r,ab(D-X))]:
            assert ((1-ab(u)**2)*L*L+2*ab(u)*A*L-A*A-ab(Y)**2).contains(0)
            assert L<arb(D+rho)/(1+ab(u))
            checks+=2
        diff=l-r
        assert (diff*((1-ab(u)**2)*(l+r)+2*ab(u)*D)-2*ab(X)*(2*D-ab(u)*(l+r))).contains(0)
        if X:
            assert (diff>0 if X>0 else diff<0)
            assert abs(diff)>arb(11)/89*abs(ab(X))
            checks+=2
        if u==1:
            exact=X*(1-Y*Y/(D*D-X*X))
            assert (diff-ab(exact)).contains(0)
            assert abs(exact)>= (1-Q(rho*rho,D*D))*abs(X)
            assert abs(exact)<=abs(X)
            checks+=3
        checks+=1
        if n==4:sample.append(dict(v_over_c=float(u),left_path_m=float(l.mid()),right_path_m=float(r.mid()),difference_m=float(diff.mid())))
# Analytic relaxed controls: X=0, Y in annulus, no original orbit claim.
for y in (60,68,77):
    T=arb(D*D+y*y).sqrt()/c
    assert T>tlo and T<thi
    assert (c*c*T*T-D*D-y*y).contains(0)
    for u in speeds:
        L=inward(arb(D),arb(y),ab(u))
        assert L>0 and L<arb(D+rho)/(1+ab(u))
        checks+=2
out=dict(original="u_n=68Re(A^n)+8Re(B^n)-2Im(B^n)+n",
    baseline_m=2*D,first_tangency_ns=float((arb(D)/c*10**9).mid()),
    first_tangency_excluded_for_all_gate_indices=True,
    simultaneous_fixed_source_arrival_ns_interval=[float((tlo*10**9).mid()),float((thi*10**9).mid())],
    inward_uniform_length_difference_lower="|L_left-L_right| > (11/89)*|X| for X!=0, 0<=v/c<=1",
    inward_null_limit_exact="L_left-L_right = X*(1-Y^2/(D^2-X^2))",
    inward_null_limit_coefficient_interval=[float(1-Q(rho*rho,D*D)),1.0],
    zero_equivalence="u_n=0 iff X=0 iff equal lengths (equal arrival times) for all symmetric inward speeds, including formal null limit",
    exact_and_ball_controls=checks,checked_gate_indices=86,example_at_n4=sample,elapsed_seconds=perf_counter()-t0,
    upper_bound_found=False,lean_verified=False,
    proof=[
    "The shifted composite position P=(X,Y) is the sum of vectors of radii 68 and sqrt(68) plus a real shift n/65^(n/2)<.001 on the gate. Triangle and reverse triangle inequalities give 59<|P|<78. With fixed simultaneous launch sites (+/-100,0), equal expanding circles first touch only at the origin at D/c. Later their intersections lie on X=0 at Y=+/-sqrt((ct)^2-D^2). At a sampled zero X=0 the annulus forces 59<|Y|<78, so first tangency is impossible but later transverse intersections are allowed. A sample is held fixed during measurement; for a continuously moving source the same simultaneous-event geometry still applies to its position at the event, not at launch.",
    "For symmetric inward inertial receivers launched at +/-D and held source sample P, put u=v/c, a=D+/-X. The null-distance equation is (1-u^2)L^2+2uaL=a^2+Y^2. The unique positive root for 0<=u<=1 is (a^2+Y^2)/(sqrt(a^2+(1-u^2)Y^2)+ua). With L0=(D+rho)/(1+u), uL0<D and the receiver distance at L0 is at most D-uL0+|P|<L0. Since the null equation is strictly increasing for L>=0, L<L0. Subtraction gives (L_l-L_r)*[(1-u^2)(L_l+L_r)+2uD]=2X*[2D-u(L_l+L_r)]. The bracket on the left is positive and <=2(D+rho), and the right bracket is >2(D-u*rho)/(1+u)>=D-rho. Thus the sign equals sign X and abs difference > (D-rho)/(D+rho)*abs X =11/89*abs X. Equality of arrivals gives exactly X=0; no ambiguity at the receiver crossing.",
    "At u=1 the formal null limit is finite, L=(a^2+Y^2)/(2a). Subtracting yields X*(1-Y^2/(D^2-X^2)). Since X^2+Y^2<rho^2<D^2 the multiplier lies in [1-rho^2/D^2,1], which is strictly positive. Hence the limit does not introduce independent arithmetic information. It is not a physically realizable massive receiver.",
    "At an actual zero the simultaneous fixed-site travel length sqrt(D^2+Y^2) is not forced to be rational or integral by the recurrence. Imposing quantization on that length would add an unsupported assumption. No contradiction with the original zero condition follows."
    ],limitations="The light readout is a reformulation, not an independent arithmetic constraint. Tangency at the origin is strictly stronger than equal arrival at a later transverse intersection. No global index upper bound. No physical experiment, no Lean verification, no novelty claim.")
Path(__file__).with_name('report.json').write_text(json.dumps(out,indent=2))
print(json.dumps({k:v for k,v in out.items() if k not in ('proof','example_at_n4')},ensure_ascii=False),flush=True)

