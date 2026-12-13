"""Rolling auxiliary incircle: exact independence and no-slip closure.
No new lower bound; no claim that closure is forced by a zero."""
from pathlib import Path
from fractions import Fraction as F
from hashlib import sha256
from time import perf_counter
from math import isqrt
import json
P=Path(__file__).resolve().parents[1]
src=P/'20261213_hard6_auxiliary_incircle_norm'/'report.json'
assert src.exists()
def mul(a,b,m=None):
    x,y=a;z,w=b;t=(x*z-y*w,x*w+y*z)
    return t if m is None else tuple(v%m for v in t)
def pw(a,n,m=None):
    r=(1,0)
    while n:
        if n&1:r=mul(r,a,m)
        a=mul(a,a,m);n//=2
    return r
def orbit(n,m=None):
    x,y=mul((34,0),pw((8,1),n,m),m)
    c,w=mul((4,1),pw((-4,7),n,m),m)
    return x+c,y-w,y+w
for p in (3,11):
    assert pw((8,1),48,p)==pw((-4,7),48,p)==(1,0)
s,t,z=orbit(4,3);assert (s*s+t*t)%3==(s*s+z*z)%3==2
s,t,z=orbit(4,11);assert (s*s+t*t)*(s*s+z*z)%11==6
# Biquadratic field basis 1,sqrt(Q),sqrt(J),sqrt(QJ).
def qm(v,w,Q,J):
    r=[F(0)]*4
    for i,x in enumerate(v):
        for j,y in enumerate(w):
            r[i^j]+=x*y*(Q if (i&j)&1 else 1)*(J if (i&j)&2 else 1)
    return r
def scale(v,k):return [k*x for x in v]
def add(v,w):return [x+y for x,y in zip(v,w)]
def certify(a,t,z):
    Q=a*a+t*t;J=a*a+z*z;c=t+z;den=2*a*a
    assert a>0 and t>0 and z>0 and t!=z
    # Inverse incircle radius, ratios, exact coefficient rank.
    inv=[F(c,den),F(1,den),F(1,den),F(0)]
    k1=qm([0,1,0,0],inv,Q,J)
    k2=qm([0,0,1,0],inv,Q,J)
    assert k1==[F(Q,den),F(c,den),0,F(1,den)]
    assert k2==[F(J,den),0,F(c,den),F(1,den)]
    assert k1[1]*k2[2]-k1[2]*k2[1]==F(c*c,den*den)>0
    # Test mixed signed windings. Their coefficients of sqrt(Q),sqrt(J)
    # cannot both vanish unless both winding numbers vanish.
    count=0
    for m in (-3,-1,0,1,3):
        for n in (-3,-1,0,1,3):
            if m==n==0:continue
            for sign in (-1,1):
                x=add(scale(k1,m),scale(k2,sign*n))
                assert x[1]!=0 or x[2]!=0
                count+=1
    # Half-angle and full central arc phase rational points on the unit circle.
    for T,N in [(t,Q),(z,J)]:
        re=F(T*T-a*a,N);im=F(2*a*T,N)
        assert re*re+im*im==1 and im>0
        # The phase is neither 0 nor pi modulo 2*pi.
        count+=1
    return count
start=perf_counter();actual=synthetic=checks=0
for n in range(4,4097,48):
    R=65**(n//2)
    s,t,z=orbit(n);a=abs(s)
    Q=a*a+t*t;J=a*a+z*z
    assert Q%3==J%3==2 and Q*J%11==6
    assert isqrt(Q)**2!=Q and isqrt(J)**2!=J and isqrt(Q*J)**2!=Q*J
    if a and t*z>0 and t!=z:
        checks+=certify(a,abs(t),abs(z));actual+=1
    # Hypothetical-zero size bound, not an actual zero.
    assert n<R and 28*R>n*n
    checks+=certify(n//2,34*R-2,34*R+2);synthetic+=1
# Synthetic geometry verifies identities, not the degree-four claim,
# which uses the modular squareclass certificate on actual orbits.
out=dict(original="u_n=68Re(A^n)+8Re(B^n)-2Im(B^n)+n",
    previous_sha256=sha256(src.read_bytes()).hexdigest(),
    local_roll_formula="Delta_spin=(1+R/r)*Delta_theta outside; (1-R/r)*Delta_theta inside",
    incircle="r=2*a^2/(t+z+sqrt(Q)+sqrt(J))",
    rolling_ratios=["(Q+(t+z)*sqrt(Q)+sqrt(QJ))/(2*a^2)","(J+(t+z)*sqrt(J)+sqrt(QJ))/(2*a^2)"],
    rational_independence="1,R1/r,R2/r linearly independent over Q",
    finite_complete_windings_close=False,
    nontrivial_two_arc_accumulated_spin_algebraic_phase=False,
    relative_turns_lower_at_zero="L/(2*pi*r)>112*65^(n/2)/(pi*n) per full minor arc",
    fixed_disk_can_roll_through_intersection_inside_gap=False,
    actual_controls=actual,synthetic_controls=synthetic,exact_coefficient_checks=checks,
    lower_bound_increased=False,upper_bound_found=False,lean_verified=False,
    proof=[
    "On the actual gate, Q,J,QJ are nonsquares by residues modulo3 and11, giving a biquadratic field with basis 1,sqrt(Q),sqrt(J),sqrt(QJ). Let c=t+z>0 after common reflection, a>0. The incircle radius is r=2a^2/(c+sqrt(Q)+sqrt(J)). Multiplication gives the two displayed rolling ratios. Comparing the coefficients of sqrt(Q) and sqrt(J) immediately proves rational linear independence of 1,R1/r,R2/r. It holds for every gate index for which the positive tangent triangle construction exists, including any hypothetical zero.",
    "For no-slip rolling along an oriented circular guide of radius R, the center of the auxiliary wheel follows an offset circle of radius R+r externally or R-r internally (R>r here). Zero velocity of the contact point forces spin in a fixed frame equal to (1+R/r) times the guide angle externally or (1-R/r) internally. The material rotation relative to the moving normal has absolute value R*abs(angle)/r. A full guide revolution corresponds to angle 2*pi; any nontrivial integer combination of full windings on the two guides with fixed internal/external signs gives a noninteger spin turn count by the rational independence. This concerns accumulation of spin on guides; no connecting path is silently assumed.",
    "For the minor arcs phi1=2 atan(a/t), phi2=2 atan(a/z), their complex phases are (t+i*a)^2/Q and (z+i*a)^2/J, nonzero algebraic numbers distinct from 1. Set L1=i*phi1,L2=i*phi2, nonzero logarithms. For signed integer arc traversal counts m1,m2 not both zero, the spin relative to the moving normal is Phi=m1*(R1/r)*phi1+m2*(R2/r)*phi2. If exp(i*Phi) were algebraic, L0=i*Phi would be a logarithm of an algebraic number. Choose a rational basis of the span of L0,L1,L2 from among those logs. Baker's qualitative linear independence theorem says those basis logs are also linearly independent over the algebraic numbers. Expand -L0+m1*(R1/r)*L1+m2*(R2/r)*L2=0 in this basis. By rational independence of 1,R1/r,R2/r, every rational coordinate of each active Li must vanish. This contradicts the nonzero active arc logarithm. Thus the accumulated phase exp(i*Phi) is transcendental. The fixed-frame normal correction is an algebraic phase (integer powers of exp(i*phi1),exp(i*phi2)); it cannot change that conclusion. Additional arbitrary connecting paths could change the phase and are not covered. Same-guide forward-backtracking cancels trivially and is excluded by the nonzero signed counts.",
    "At a zero a=n/2, each minor arc has length at least its chord n, while r<n^2/(224*65^(n/2)). Relative spin in turns on one full minor arc is therefore greater than 112*65^(n/2)/(pi*n). This is a lower bound on revolutions, not an upper bound on the index.",
    "The auxiliary incircle can roll on either guide as an abstract constrained wheel; it need not fit inside the entire curved gap. A positive-radius disk confined to the gap cannot touch the shared endpoint, because its tangent there would have to coincide with both distinct boundary tangents. The wedge width tends to zero there. Therefore a full traversal between endpoints within the gap at fixed radius is not physically or geometrically possible. No forced rolling closure follows from the original recurrence. The transcendence result concerns a constructed auxiliary motion and is not an exclusion of u_n=0."
    ],source="A. Baker, Linear forms in the logarithms of algebraic numbers, Mathematika 13 (1966), 204-216; qualitative logarithm independence theorem.",
    limitations="No forced closed rolling cycle from the original equation. No bound on n follows, no new lower bound, no Lean verification. Synthetic controls verify algebraic coefficient formulas, not squareclasses for synthetic circles.",
    elapsed_seconds=perf_counter()-start)
Path(__file__).with_name('report.json').write_text(json.dumps(out,indent=2))
print(json.dumps({k:v for k,v in out.items() if k!='proof'},indent=2),flush=True)

