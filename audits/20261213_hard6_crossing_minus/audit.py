"""Minus on crossing positions: certified gap bounds and equidistribution barrier.
Original hard6 unchanged; continuous interpolation on n=4+48t.
"""
from pathlib import Path
from flint import arb,ctx
from time import perf_counter
from hashlib import sha256
import json
ctx.prec=192
P=Path(__file__).resolve().parents[1]
src=P/'20261213_hard6_linear_chord_crossing'/'audit.py'
pi=arb.pi()
a0=4*(arb(1)/8).atan()
b0=4*(pi-(arb(7)/4).atan())
alpha=2*pi-48*(arb(1)/8).atan()
beta=8*pi-48*(arb(4)/7).atan()
T=pi/alpha
delta=pi-beta*T
C0=(a0+pi/2)/alpha
log65=arb(65).log()
amp=arb(68).sqrt()
assert arb(314)/1000<alpha<arb(315)/1000
assert arb(213)/1000<beta<arb(214)/1000
assert C0-arb(2)/5>6
def lam(t):
    n=4+48*t
    return n*(-n*log65/2).exp()
assert lam(arb(6))<arb(10)**(-100)
# On [-.4,.4], root correction s_j is a fixed point of
# asin((8cos(gamma_j-beta*s)-2sin(gamma_j-beta*s)+(-1)^j*lambda(C_j+s))/68)/alpha.
# gamma_j=b0-beta*C_j+j*pi, so its increment is delta.
# arcsin derivative (including division by alpha) < 1/21 on |numerator|<9.
assert 68*alpha*(1-(arb(9)/68)**2).sqrt()>21
assert amp+arb(10)**(-100)<9
# Map contraction for both damped and undamped corrections.
assert (9*beta+arb(1)/8)/21<arb(1)/10
# For all j>=0, h>=1:
# |(t_{j+h}-t_j)-hT| <= (2*sqrt68*|sin(h delta/2)|+2e-100)/(21*.9).
# replace 21*.9=18.9 by 18 to avoid close rational boundaries.
# A positive distance from hT to Z larger than this bound excludes integer pairs.
def floor(x):
    k=x.floor().unique_fmpz()
    assert k is not None
    return int(k)
def dist(x):return abs(x-floor(x+arb(1)/2))
t0=perf_counter()
rows=[]
for h in range(1,4097):
    gap_bound=(2*amp*abs((h*delta/2).sin())+2*arb(10)**(-100))/18
    gap_dist=dist(h*T)
    forbidden=gap_dist>gap_bound
    if not forbidden:assert gap_dist<gap_bound
    rows.append(dict(h=h,excluded=forbidden,grid_distance=float(gap_dist.mid()),correction_bound=float(gap_bound.mid())))
excluded=[r for r in rows if r['excluded']]
best=max(excluded,key=lambda r:r['grid_distance']-r['correction_bound'])
# Finite certified crossing locations. Error after 12 steps <=4e-13.
N=8192
eps=arb(2)/(5*10**12)
counts={str(d):0 for d in (10,100,1000,10000)}
prev=None
observed_min=None;minidx=None
for j in range(N):
    C=C0+j*T
    gamma=b0-beta*C+j*pi
    s=arb(0)
    for it in range(12):
        ph=gamma-beta*s
        s=((8*ph.cos()-2*ph.sin()+(-1)**j*lam(C+s))/68).asin()/alpha
    t=C+s
    dd=dist(t)
    for d in (10,100,1000,10000):
        edge=arb(1)/d
        if dd+eps<edge:counts[str(d)]+=1
        else:assert dd-eps>edge
    if observed_min is None or dd+2*eps<observed_min:
        observed_min=dd;minidx=j
    else:assert dd-2*eps>observed_min
    if prev is not None:
        gap=t-prev
        bound=(2*amp*abs((delta/2).sin())+2*arb(10)**(-100))/18
        assert abs(gap-T)+2*eps<bound
    prev=t
# Independence: if r+s*T+u*delta/(2pi)=0, multiply 2alpha:
# (2r+u)*alpha + 2s*pi - u*beta=0.
# alpha=2pi-48arg(A); beta=8pi-48arg(B) modulo 2pi.
# Thus integer relation between arg(A),arg(B),pi; exponentiating twice
# yields (A/conjA)^m*(B/conjB)^n=1, Gaussian valuations at 2-i,
# 3+2i give m+n=m-n=0, hence all zero.
# NOTE: multiply by 2alpha/pi rather than 2alpha if writing dimensionless.
# Correct relation is (2r+u)*alpha+2s*pi-u*beta=0.
# (C_j mod1, gamma_j mod2pi) equidistributed on torus.
# For undamped fixed point g(gamma), t_j=C_j+g(gamma_j)+o(1).
# The shear (x,gamma)->(x+g(gamma),gamma) preserves product Haar.
# Thus t_j mod1 is uniformly distributed, independent of any continuous
# finite collection of limiting gaps (which depend only on gamma).
# The exponentially small correction from damping does not alter this.
out=dict(source_sha256=sha256(src.read_bytes()).hexdigest(),
    center_step=float(T.mid()),correction_angle_step=float(delta.mid()),
    gap_bound="|(t_(j+h)-t_j)-h*T| <= (2*sqrt(68)*|sin(h*delta/2)|+2e-100)/18",
    tested_lags=len(rows),excluded_integer_pair_lags=len(excluded),strongest_tested=best,
    tested_crossings=N,near_grid_counts=counts,minimum_distance=float(observed_min.mid()),minimum_distance_crossing=minidx,
    equidistribution_of_crossing_fractional_parts=True,
    conditional_independence_of_limiting_finite_gap_signatures=True,
    elapsed_seconds=perf_counter()-t0,upper_bound_found=False,lean_verified=False,
    proof=[
    "The fixed point map from the previous audit is rewritten with gamma_j=b0-beta*C_j+j*pi and C_j=C0+j*T. The signed second mode is absorbed into gamma_j and the radial term gains (-1)^j. For all j, C_j-.4>6, so the radial term is below 10^-100. Both maps have contraction constant <.1 and arcsin divided by alpha is Lipschitz <1/21 for numerator abs<9. Subtract the fixed point equations at j and j+h, bound the phase difference at the same s by the exact chord length 2 sqrt68 |sin(h delta/2)|, and the radial difference by 2e-100. Move the contraction term to the left. The resulting denominator 18.9 is relaxed to 18. If dist(hT,Z) exceeds this bound, no two crossings with that lag can both be integer indices.",
    "For independence, any integer relation r+s*T+u*delta/(2pi)=0 implies (2r+u)*alpha+2s*pi-u*beta=0. Substituting alpha and beta gives an integer relation between arg(A),arg(B),pi. The Gaussian prime valuations of A/conjA and B/conjB at 2-i and 3+2i are linearly independent. Exponentiating twice therefore forces 2r+u=u=0, then s=0. By Kronecker-Weyl, (C_j modulo 1,gamma_j modulo 2pi) is uniformly distributed on the product torus. The undamped fixed point g(gamma) is continuous by uniform contraction, and |s_j-g(gamma_j)| tends to zero as lambda tends to zero. The continuous shear (x,gamma)->(x+g(gamma) modulo 1,gamma) preserves product uniform measure. Hence the fractional parts of actual real crossing times are uniformly distributed; the limiting fraction within any fixed epsilon of integers is 2epsilon for 0<epsilon<1/2. For every fixed finite list of lags, limiting differences t_(j+h)-t_j-hT are continuous functions of gamma alone, so the limiting joint distribution has independent uniform first coordinate. This does not exclude using arithmetically growing lags or exponentially shrinking thresholds.",
    "The 8192 real crossing computations use certified Arb enclosures and the uniform contraction error; finite counts are not used in the global proof."
    ],limitations="No lower bound for distance of a single crossing to integer grid at exponentially shrinking scales. Pair lag exclusions cannot exclude an isolated integer crossing. Uniform distribution for fixed windows does not imply any shrinking-target theorem or existence of exact zeros. Original recurrence unchanged. No novelty or Lean validation.",
    lag_rows=rows)
Path(__file__).with_name('report.json').write_text(json.dumps(out,indent=2))
print(json.dumps({k:v for k,v in out.items() if k not in ('proof','lag_rows','source_sha256')},ensure_ascii=False),flush=True)

