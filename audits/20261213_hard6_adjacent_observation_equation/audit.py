"""Eliminate orbital phases using adjacent samples; exact perturbation equation.
No new lower bound or effective upper bound."""
from pathlib import Path
from math import isqrt
from hashlib import sha256
from time import perf_counter
import json
P=Path(__file__).resolve().parents[1]
src=P/'20261213_hard6_circular_propagator_two_observations'/'report.json'
assert src.exists()
def mul(a,b):
    x,y=a;z,w=b;return x*z-y*w,x*w+y*z
def pw(a,n):
    r=(1,0)
    while n:
        if n&1:r=mul(r,a)
        a=mul(a,a);n//=2
    return r
def state(n):
    x,y=pw((8,1),n);v,w=mul((4,1),pw((-4,7),n))
    return 34*x,34*y,v,w
def S(n):
    x,y,v,w=state(n);return 2*(x+v)
def square(v):return v>=0 and isqrt(v)**2==v
start=perf_counter();count=0;recover=0;height=0;signcount=0
for n in range(4,4097,48):
    x,y,v,w=state(n);s=x+v;Q=65**n
    plus,minus=S(n+1),65*S(n-1)
    assert (plus+minus)%4==0 and (minus-plus)%4==0
    M=(plus+minus)//4;J=(minus-plus)//4
    assert M==8*x-4*v and J==y+7*w
    # General chord s. At a hypothetical zero substitute s=-n/2.
    X=M+4*s;V=8*s-M
    assert X==12*x and V==12*v
    A=144*1156*Q-X*X;B=144*17*Q-V*V
    assert A==(12*y)**2 and B==(12*w)**2
    T=144*J*J-A-49*B
    assert T==2016*y*w and T*T==196*A*B
    assert square(A) and square(B)
    # Recover the imaginary coordinates from J and signs, when both nonzero.
    assert y!=0 and w!=0
    candidates={(Y,W) for Y in (-abs(y),abs(y)) for W in (-abs(w),abs(w)) if Y+7*W==J}
    assert (y,w) in candidates
    # Equality of two possible sums requires |y|=7|w|, then J=0.
    if J:
        assert len(candidates)==1;recover+=1
    # Second Gaussian-integer observation M, coefficients 4c_A,-2c_B.
    # H_b=136; independent of c; homogeneous relation lower bound.
    H=136*abs(2*s)+34*abs(M)
    assert 4*H*H*5**n>=13**n
    height+=1
    # If |s|=n/2 then |v|<=sqrt17 R, |x|<5R,
    # |y|>33R and |7w|<29R, so |J|>4R.
    # Conditional bound verified by exact rational constants.
    assert n*n<Q and 17*49<29**2 and 34**2-5**2>33**2
    if abs(s)<=n//2:
        assert J*J>16*Q;signcount+=1
    count+=1
# At even n>=64, 136*n < (13/5)^(n/2)/4.
assert 544**2*64**2*5**64<13**64
assert 13*64>5*66
# Perturbed normalized crossing: F(t)=S/R, lambda=n/R.
# S/R=68 cos(theta)+8 cos(psi)-2 sin(psi); gate step 48.
# Uniform derivative in |F|<=1 between 19,24; derivative of lambda small.
# These exact rational estimates independently support the local shift bound.
from fractions import Fraction as F
al,au,bu=F(314,1000),F(315,1000),F(214,1000)
assert 1-F(10,68)**2>F(98,100)**2
assert 68*al*F(98,100)-F(33,4)*bu>19
assert 68*au+F(33,4)*bu<24
out=dict(original="u_n=68Re(A^n)+8Re(B^n)-2Im(B^n)+n",
    prior_sha256=sha256(src.read_bytes()).hexdigest(),
    adjacent_observations=["M=(S(n+1)+65*S(n-1))/4","J=(65*S(n-1)-S(n+1))/4"],
    zero_equation=dict(Q="65^n",A="166464*Q-(M-2*n)^2",B="2448*Q-(M+4*n)^2",equation="(144*J^2-A-49*B)^2=196*A*B"),
    exact_conditions="A,B nonnegative squares of multiples of 12; M-2n and -M-4n multiples of 12; recover y,w via J=y+7w; compare actual phases.",
    second_observation_bound="136*n+34*abs(M)>=(13/5)^(n/2)/2 at zero",
    zero_necessary_large_observations="abs(M)>(13/5)^(n/2)/136 for n>=64; abs(J)>4*65^(n/2)",
    perturbation="F(t)+lambda(t)=0, F=68cos(theta)+8cos(psi)-2sin(psi), lambda=(4+48t)/65^((4+48t)/2)",
    local_displacement="lambda(t)/24 < |t-t0| < lambda(t)/19, with t0 nearest unshifted crossing, in the same near-zero window",
    exact_orbit_controls=count,unique_reconstruction_controls=recover,height_checks=height,near_zero_actual_controls=signcount,
    lower_bound_increased=False,upper_bound_found=False,lean_verified=False,
    proof=[
    "Set x+iy=34 A^n,v+iw=(4+i)B^n, Q=65^n,s=x+v=S(n)/2. Exact forward and reverse Gaussian rotation gives S(n+1)=2(8x-y-4v-7w), 65 S(n-1)=2(8x+y-4v+7w). Consequently M=8x-4v, J=y+7w. Solving x=(M+4s)/12,v=(8s-M)/12. At zero s=-n/2, giving x=(M-2n)/12,v=(-M-4n)/12. From circle norms x^2+y^2=1156Q,v^2+w^2=17Q, the displayed A,B equal (12y)^2,(12w)^2. Squaring 144J^2-A-49B=2016yw gives the exact quartic. It encodes the two circular norms and adjacent observations with no trigonometric functions.",
    "Conversely, for given n,M,J satisfying the stated divisibility and square conditions, the equation ensures some signs y,w with J=y+7w (take signs according to the squared sum; if J=0 the same argument applies). This constructs integer points on the two prescribed norm circles and s=-n/2. It does not by itself ensure that these are the actual Gaussian powers; that phase check remains essential. Thus the equation is necessary for a zero and equivalent to the local integer circle geometry, not an unconditional solution of the original recurrence.",
    "M is a Gaussian-linear observation with coefficients (136,136,-2(4+i),-2(4-i)), independent of c=(34,34,4+i,4-i), height 136. The prior two-observation theorem gives 136*n+34|M| >= (13/5)^(n/2)/2 at zero. For even n>=64, induction gives 136*n<(13/5)^(n/2)/4, hence |M|>(13/5)^(n/2)/136. Also at zero |x|<5 sqrt(Q) since |v|<=sqrt(17Q) and n<sqrt(Q). Therefore |y|>33 sqrt(Q), |7w|<29 sqrt(Q), so |J|>4 sqrt(Q). Thus the second observation cannot be treated as a small perturbation; the two-observation equation explicitly shows the large scale which remains.",
    "For real gate interpolation t=(n-4)/48 use the two principal circular frequencies from previous audits. Then F(t)=S_normalized and lambda(t)=n/65^(n/2). At zero F=-lambda. On a near-zero window |F|<=1, earlier derivative proof gives 19<|F'|<24. Since lambda<.001 for n>=4, a nearby unshifted root t0 exists on the same monotone branch (extend to the boundary of the window in the direction reducing |F|), and the mean value theorem gives lambda(t)/24<|t-t0|<lambda(t)/19. This is a geometric perturbation equation; it does not prove separation of t0 from integers. It is an alternative description of the original zero.",
    "No new scan for possible indices. All controls are exact Gaussian arithmetic on existing samples. The quartic eliminates the angles, not the unknown n or the phase-selection requirement. No effective upper bound, no new lower bound."
    ],elapsed_seconds=perf_counter()-start)
Path(__file__).with_name('report.json').write_text(json.dumps(out,indent=2))
print(json.dumps({k:v for k,v in out.items() if k!='proof'},indent=2),flush=True)

