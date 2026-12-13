"""Kepler scaling, orbital speed and spatial normal rotation.
Unchanged order six, no new candidate search."""
from pathlib import Path
from hashlib import sha256
from time import perf_counter
from fractions import Fraction as F
from flint import arb,ctx
import json
ctx.prec=256
P=Path(__file__).resolve().parents[1]
src=P/'20261213_hard6_spatial_node_primitive_normal'/'report.json'
assert src.exists()
start=perf_counter()
alpha=2*arb.pi()-48*(arb(1)/8).atan()
beta=8*arb.pi()-48*(arb(4)/7).atan()
assert arb('.314')<alpha<arb('.315') and arb('.213')<beta<arb('.214')
ratio=alpha/beta
rkepler=(ratio.log()*arb(2)/3).exp()
T1=2*arb.pi()/alpha;T2=2*arb.pi()/beta
assert 1<rkepler<2
# At zero |cos(theta)|<5/34; norm of projected unit normal >.98.
assert 1-F(5,34)**2>F(98,100)**2
assert F(98,100)*F(213,1000)>F(208,1000)
assert (F(315,1000)+F(214,1000))/F(98,100)<F(54,100)
def mul(a,b):
    x,y=a;z,w=b;return x*z-y*w,x*w+y*z
def pw(a,n):
    r=(1,0)
    while n:
        if n&1:r=mul(r,a)
        a=mul(a,a);n//=2
    return r
# Gaussian valuations of normalized 48-step rotations: U,V.
# A=UV, B=-U conj(V), 65=U conj(U) V conj(V).
assert mul((2,-1),(3,2))==(8,1)
assert mul((-1,0),mul((2,-1),(3,-2)))==(-4,7)
assert 24*(-24)-24*24==-1152
def cross(a,b):
    x,y,z=a;u,v,w=b
    return (y*w-z*v,z*u-x*w,x*v-y*u)
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def mag(a):return dot(a,a).sqrt()
def check(theta,phi,near=False):
    a,b=theta.cos(),theta.sin()
    v,w=phi.cos(),phi.sin()
    X=(a,b,arb(0));Y=(v,arb(0),w)
    Xp=(alpha*b,-alpha*a,arb(0));Yp=(beta*w,arb(0),-beta*v)
    N=cross(X,Y);Np=add(cross(Xp,Y),cross(X,Yp))
    assert (dot(N,N)-(1-a*a*v*v)).contains(0)
    assert (N[0]*Np[2]-N[2]*Np[0]+beta*b*b).contains(0)
    assert (N[0]*N[0]+N[2]*N[2]-b*b).contains(0)
    speed=mag(cross(N,Np))/dot(N,N)
    if near:
        assert arb('.208')<speed<arb('.54')
    return float(speed.mid())
actual=0;synthetic=0;vals=[]
for n in range(4,4097,48):
    R=65**(n//2)
    a,b=pw((8,1),n);v,w=mul((4,1),pw((-4,7),n))
    theta=arb(b).atan2(arb(a)) if False else None
    # use continuous phase with exact starting angle
    t=(n-4)//48
    th=4*(arb(1)/8).atan()-alpha*t
    ph=4*(arb.pi()-(arb(7)/4).atan())+(arb(1)/4).atan()-beta*t
    assert (th.cos()-arb(a)/R).contains(0)
    assert (ph.sin()-arb(w)/(arb(17).sqrt()*R)).contains(0)
    check(th,ph);actual+=1
for j in range(64):
    ph=2*arb.pi()*j/64
    for s in (arb('0.5'),arb('-0.5'),arb('0.01'),arb('-0.01')):
        th=((s-arb(68).sqrt()*ph.cos())/68).acos()
        for sign in (-1,1):
            vals.append(check(sign*th,ph,True));synthetic+=1
out=dict(original="u_n=68Re(A^n)+8Re(B^n)-2Im(B^n)+n",
    prior_sha256=sha256(src.read_bytes()).hexdigest(),
    angular_frequencies=[float(alpha.mid()),float(beta.mid())],
    periods=[float(T1.mid()),float(T2.mid())],
    weighted_linear_speeds=[float((34*alpha).mid()),float((arb(17).sqrt()*beta).mid())],
    common_mu_required_radius_ratio_B_over_A=float(rkepler.mid()),
    frequency_ratio_transcendental=True,
    algebraic_radius_ratio_common_mu_impossible=True,
    normal_projection="(N_x,N_z)=sin(theta)*(sin(phi),-cos(phi))",
    normal_projected_angular_velocity="-beta where sin(theta)!=0",
    at_zero_normal_angular_speed_bounds="0.208 < |unit_normal_derivative| < 0.54 per gate step",
    actual_controls=actual,synthetic_near_crossing_controls=synthetic,
    observed_synthetic_range=[min(vals),max(vals)],
    lower_bound_increased=False,upper_bound_found=False,lean_verified=False,
    proof=[
    "For the normalized circular interpolation, use alpha=2*pi-48 atan(1/8), beta=8*pi-48 atan(4/7), both positive, with theta'=-alpha and phi'=-beta. The exponentials exp(-i alpha)=A^48/65^24 and exp(-i beta)=B^48/65^24 are algebraic, not roots of unity. Their Gaussian prime valuations at U,V are (24,24),(24,-24), respectively. The determinant is nonzero, proving no rational ratio alpha/beta. If the ratio were algebraic irrational, Gelfond-Schneider applied to exp(-i beta) and exponent alpha/beta, choosing logarithm -i beta, would make exp(-i alpha) transcendental, contradiction. Thus alpha/beta is transcendental.",
    "Kepler's third law for circular orbits of the same gravitational parameter mu is omega^2 r^3=mu; v=omega*r and T=2*pi/omega. To preserve both frequencies in a common-mu circular model one needs rB/rA=(alpha/beta)^(2/3), which is transcendental (otherwise its cube would force the frequency ratio algebraic). This holds for any shared rescaling of time. Consequently no two positive algebraic radii with the given frequencies satisfy that common-mu law. This is an obstruction to the auxiliary physical model, not to the recurrence. Different effective mu or independent physical laws are possible. Changing radii and compensating projection weights also preserves the original recurrence, but adds no independent arithmetic constraint.",
    "For the orthogonal planes let X=(cos theta,sin theta,0), Y=(cos phi,0,sin phi), where phi includes the fixed phase of 4+i. N=X cross Y=(sin theta sin phi,-cos theta sin phi,-sin theta cos phi). Its xz projection has squared length sin^2 theta and determinant with its derivative equals -beta sin^2 theta. Hence that projection rotates at exactly -beta whenever nonzero: one part of the spatial normal motion reproduces the second orbital phase, not a third independent frequency.",
    "At a hypothetical zero previous estimates give |cos theta|<5/34 and |sin theta|>.98. Since |N|<=1 and |N|>=|sin theta|, its unit normal has xz projected length >.98. The norm of its derivative is at least that projected length times beta, since the planar angular rate of that projection is -beta. The derivative of N is X' cross Y+X cross Y', hence norm <=alpha+beta. Normalization gives upper bound (alpha+beta)/|N|. The exact rational inequalities certify .208<|unit_normal_derivative|<.54. This is angular speed per chosen dimensionless gate parameter, not physical seconds.",
    "The speed and third-law incompatibility do not supply a small second Gaussian observation. Actual samples verify phase interpolation and normal identities; synthetic near-crossings verify the bounds, not actual zeros. No candidate exclusion, no effective upper bound and no new lower bound."
    ],sources=["https://science.nasa.gov/solar-system/orbits-and-keplers-laws/","https://encyclopediaofmath.org/wiki/Gel%27fond-Schneider_method"],elapsed_seconds=perf_counter()-start)
Path(__file__).with_name('report.json').write_text(json.dumps(out,indent=2))
print(json.dumps({k:v for k,v in out.items() if k!='proof'},indent=2),flush=True)

