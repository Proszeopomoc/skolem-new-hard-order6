"""Four reflected orbital branches, exact chord gaps and angular-time separation.
Original hard6 unchanged; reflected branches are auxiliary, not new input.
"""
from pathlib import Path
from fractions import Fraction as Q
from math import isqrt
from time import perf_counter
import json
def mul(a,b):
    x,y=a;z,w=b;return x*z-y*w,x*w+y*z
def pw(a,n):
    r=(1,0)
    while n:
        if n&1:r=mul(r,a)
        a=mul(a,a);n//=2
    return r
def atan_bounds(x,N=100):
    s=sum(((-1)**j*x**(2*j+1)/(2*j+1) for j in range(N)),Q(0))
    t=s+(-1)**N*x**(2*N+1)/(2*N+1)
    return min(s,t),max(s,t)
a,b=atan_bounds(Q(1,5));c,d=atan_bounds(Q(1,239))
pl,ph=16*a-4*d,16*b-4*c
assert 3<pl<ph<4
a,b=atan_bounds(Q(1,8));al,ah=48*a-2*ph,48*b-2*pl
a,b=atan_bounds(Q(4,7));bl,bh=48*a-8*ph,48*b-8*pl
assert -Q(315,1000)<al<ah<-Q(314,1000)
assert -Q(214,1000)<bl<bh<-Q(213,1000)
# All four normalized branch derivatives are below 24 on gate interpolation.
assert Q(68*315+9*214,1000)<24
assert Q(68*214+9*315,1000)<24
# Adding lambda(t)=n/65^(n/2), n=4+48t, costs <1 on t>=0.
# log(65)<5, n/R decreases on n>=4 (log65>1).
assert Q(48+120*4,65**2)<1
# Exact integer-radius chord separation: if r^2=x^2+y^2,
# y!=0, r integer, then y^2>=2r-1. For even powers used here,
# all nonzero imaginary coordinates satisfy this bound.
# Nonreality of U, U*V, U*conj(V) powers follows from reduction
# i=2 mod5 (value zero, conjugate unit). V: i=5 mod13.
assert (2-2)%5==0 and (2+2)%5!=0
assert (3+2*2)%5!=0 and (3-2*2)%5!=0
assert (3+2*5)%13==0 and (3-2*5)%13!=0
# z +/- 30w and x +/- 30y cannot vanish because 901=17*53
# would then divide 13^n or 5^n; norms are nonzero.
assert 901==17*53
# For even n>=4: 2*5^(n/2)-1>n^2/4, by initial case and induction:
# LHS increases by at least 5 each step; RHS increases by <=9/4.
assert 2*25-1>4 and Q(3,2)**2<5
branches=[(1,1),(1,-1),(-1,1),(-1,-1)]
rows=[];controls=0;t0=perf_counter()
for n in range(4,4097,48):
    x,y=pw((2,-1),n);z,w=pw((3,2),n)
    R=65**(n//2);r=5**(n//2);s=13**(n//2)
    A=pw((8,1),n);B=pw((-4,7),n)
    a,b=A;c,d=B
    assert (a,b)==(x*z-y*w,x*w+y*z)
    assert (c,d)==(x*z+y*w,y*z-x*w)
    assert x*x+y*y==r*r and z*z+w*w==s*s
    assert a*a+b*b==c*c+d*d==R*R
    assert y*y>=2*r-1 and w*w>=2*s-1
    assert b*b>=2*R-1 and d*d>=2*R-1
    F={(u,v):2*(38*x*z+v*x*w-u*y*z-30*u*v*y*w) for u,v in branches}
    assert [F[k] for k in branches]==[68*a+8*c-2*d,68*c+8*a-2*b,68*c+8*a+2*b,68*a+8*c+2*d]
    assert F[1,1]+n==68*a+8*c-2*d+n
    # All six pair differences factor exactly.
    for u,v in branches:
        assert F[-u,v]-F[u,v]==4*u*y*(z+30*v*w)
        assert F[u,-v]-F[u,v]==4*v*w*(30*u*y-x)
        assert F[-u,-v]-F[u,v]==4*(u*y*z-v*x*w)
    gaps=[abs(F[k]-F[l]) for i,k in enumerate(branches) for l in branches[i+1:]]
    assert min(gaps)**2>=16*(2*r-1)
    assert abs(F[-1,-1]-F[1,1])**2>=16*(2*R-1)
    assert min(gaps)>2*n
    controls+=6
    if n in (4,52,100,244):
        rows.append(dict(n=n,min_gap_bits=min(gaps).bit_length(),
            certified_integer_gap_lower=4*isqrt(2*r-1),
            simultaneous_tube_excluded=True))
# Exact chord formula: reflected point has chord length 2|imag|/radius.
# Pairwise branch separation is at least 4 sqrt(2*5^(n/2)-1)/R.
# For original plus full reflection it is 4 sqrt(2R-1)/R.
# At F(n)=0 every auxiliary normalized branch +lambda is separated
# from zero by these gaps; its continuous interpolation is 25-Lipschitz.
# Thus every auxiliary zero time is at distance >= gap/25 from k.
out=dict(angular_step_A_interval=["-0.315","-0.314"],angular_step_B_interval=["-0.214","-0.213"],
    full_normalized_branch_lipschitz=25,gate_controls=controls//6,pairwise_exact_controls=controls,
    all_even_n_ge4_four_branch_separation=True,at_most_one_branch_in_zero_tube=True,
    generic_gap="4*sqrt(2*5^(n/2)-1)/65^(n/2)",
    double_reflection_gap="4*sqrt(2*65^(n/2)-1)/65^(n/2)",
    minimum_reflected_crossing_time_distance="gap/25 (gate steps, conditional on forward zero)",
    samples=rows,elapsed_seconds=perf_counter()-t0,
    proof=[
    "For n even let x+iy=U^n,z+iw=V^n, U=2-i,V=3+2i. For u,v in {+1,-1} set S_uv=2(38xz+v*xw-u*yz-30uv*yw). The original is S_++ + n. Single flips have differences 4u*y*(z+30v*w) and 4v*w*(30u*y-x); double flips have difference 4(u*yz-v*xw). The latter imaginary coordinate belongs, up to sign, to A^n or B^n with norm R^2. The single-flip extra integer factors cannot vanish since 901=17*53 would divide the norm power of 5 or 13. Imaginary coordinates never vanish by the stated modular split-prime argument. Since the radii are integers, each nonzero imaginary coordinate has square at least 2*radius-1. This proves all six pair gaps at least 4 sqrt(2*5^(n/2)-1) and the double-reflection gap at least 4 sqrt(2R-1). By induction all exceed 2n. Hence no two branches lie in the same interval [-n,n], including if both were exact zeros after adding n.",
    "At n=4+48k, normalized A and B have real interpolations using angle increments 48 atan(1/8)-2pi and 48 atan(4/7)-8pi. The Machin formula and alternating arctan series certify the stated rational bounds. Each normalized branch is either 68 cos A + 8 cos B +/-2 sin B or the swapped expression. Its derivative magnitude is <24. Adding lambda(t) costs <1 on t>=0; lambda and 1/R decrease there. At a hypothetical original zero all other full normalized branch values are at least the proved gaps from zero. The mean-value theorem bounds the distance to any continuous zero of those reflected branches by gap/25. This is a relative separation, not a lower bound for the original residual."
    ],upper_bound_found=False,lean_verified=False,
    limitations="No proof that any auxiliary reflected branch must be near zero when the original vanishes; indeed the chord gaps disprove that simple transfer. Reflected branches use +n and are not the natural negative-index recurrence (which has different scaling). No upper bound on the index; no claim of novelty or Lean validation.")
Path(__file__).with_name('report.json').write_text(json.dumps(out,indent=2))
print(json.dumps({k:v for k,v in out.items() if k not in ('proof','samples')},ensure_ascii=False),flush=True)

