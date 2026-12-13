"""Light-speed reparametrization, sum/difference frequencies and certified return gaps.
The SI scale is illustrative, not a physical experiment or a change to the recurrence.
"""
from pathlib import Path
from flint import arb,ctx
from math import gcd
from time import perf_counter
import json
ctx.prec=384
pi=arb.pi()
alpha=2*pi-48*(arb(1)/8).atan()
beta=8*pi-48*(arb(4)/7).atan()
assert 0<beta<alpha<1
c=299792458
# Choose weighted radii 68 m and sqrt(68) m. First tangent speed c.
# The same time step in both modes preserves integer gate k.
dt=68*alpha/c
vb=arb(68).sqrt()*beta/dt
chordA=136*(alpha/2).sin()
chordB=2*arb(68).sqrt()*(beta/2).sin()
assert vb<c
assert chordA/c<dt and chordB/c<dt
assert abs((vb*dt)/(arb(68).sqrt())-beta)<arb(2)**(-350)
# Exact algebraic verification of multiplicative independence:
# A=(2-i)(3+2i), B=-(2-i)(3-2i).
# Valuation matrix for A/conj(A), B/conj(B) at U and V.
assert 1*(-1)-1*1==-2
def mul(a,b):
    x,y=a;z,w=b;return x*z-y*w,x*w+y*z
assert mul((2,-1),(3,2))==(8,1)
assert mul((2,-1),(3,-2))==(4,-7)
def floor(x):
    k=x.floor().unique_fmpz()
    assert k is not None
    return int(k)
def dist(x):return abs(x-floor(x+arb(1)/2))
def cf(x,cap):
    r=x;pm2,pm1=0,1;qm2,qm1=1,0;rows=[]
    while True:
        a=floor(r);p=a*pm1+pm2;q=a*qm1+qm2
        if q>cap:break
        er=abs(q*x-p)
        rows.append(dict(p=p,q=q,error_turns=float(er.mid())))
        pm2,pm1=pm1,p;qm2,qm1=qm1,q
        r=1/(r-a)
    return rows
t0=perf_counter()
freqs={'A':alpha,'B':beta,'minus':alpha-beta,'plus':alpha+beta}
CFS={s:cf(w/(2*pi),10**12) for s,w in freqs.items()}
# Joint return scan, certified intervals and best pair of normalized chords.
# Sum and difference phases can both be near zero even if each original
# phase is near pi; distinguish both parities via the original distances.
N=100000
best=None;best_h=None;best_phase=None
sumdiff_best=None;sd_h=None;sd_phase=None
for h in range(1,N+1):
    a=dist(h*alpha/(2*pi));b=dist(h*beta/(2*pi))
    d=max(a,b) if a>b else b
    dm=dist(h*(alpha-beta)/(2*pi));dp=dist(h*(alpha+beta)/(2*pi))
    sd=max(dm,dp) if dm>dp else dp
    if best is None or d<best:
        best=d;best_h=h;best_phase=[float(a.mid()),float(b.mid())]
    else:assert d>best
    if sumdiff_best is None or sd<sumdiff_best:
        sumdiff_best=sd;sd_h=h;sd_phase=[float(a.mid()),float(b.mid())]
    else:assert sd>sumdiff_best
# Explicit Baker-Wustholz bound using 3 logs, field degree 2,
# height majorants log(A_i)=6 and coefficient bound 24H+2.
# zeta_A=A/conj(A), zeta_B=B/conj(B), -1.
# Height in conventional multiplicative definition <=65 for each.
# Principal logarithms of zeta_A and zeta_B have abs <=pi;
# 48arg(A),48arg(B) equal 24arg(zeta_A),24arg(zeta_B) mod 2pi.
# Thus dist(k alpha+l beta,2pi Z)=abs(linear form).
# Formula (16*m*d)^(2*(m+2))*prod(log A_i) as cited.
C=(96)**10*6**3
assert C<10**24
# This bounds distances to a fixed target, not the moving zero curve.
out=dict(speed_of_light_m_s=c,chosen_radii_m=[68,float(arb(68).sqrt().mid())],
    gate_duration_ns=float((dt*10**9).mid()),speed_B_m_s=float(vb.mid()),speed_B_over_c=float((vb/c).mid()),
    chord_flight_ns=[float((chordA/c*10**9).mid()),float((chordB/c*10**9).mid())],
    frequencies_rad={k:float(w.mid()) for k,w in freqs.items()},
    continued_fraction_cap=10**12,continued_fractions=CFS,
    joint_return_scan=N,joint_best_h=best_h,joint_best_distance_turns=float(best.mid()),joint_phase_distances=best_phase,
    sumdiff_best_h=sd_h,sumdiff_best_distance_turns=float(sumdiff_best.mid()),sumdiff_original_phase_distances=sd_phase,
    bw_constant=C,bw_safe_exponent=10**24,
    homogeneous_separation="dist(k*alpha+l*beta,2*pi*Z) > (24*(abs(k)+abs(l))+2)^(-10^24) for (k,l) != (0,0)",
    proof=[
    "The change of time coordinate t=dt*k, dt=68*alpha/c, maps the original phase pair at each integer gate to exactly the same pair in seconds. With chosen radii 68 and sqrt68 metres the first tangent speed is c and second speed is sqrt68*beta/dt. Straight chord travel time is length/c, not arc travel time. A common positive scaling cannot create or remove a zero.",
    "The two Gaussian prime valuation vectors of A/conj(A), B/conj(B) are (1,1) and (1,-1) in row convention; determinant -2. Thus no nontrivial integer product is 1, proving rational independence of 1,alpha/(2pi),beta/(2pi). Sum and difference frequencies are independently irrational. The sum/difference transformation has determinant -2, so the two transformed phases equal zero modulo 2pi also at original phase pair (pi,pi); they do not uniquely encode the original pair.",
    "For nonzero (k,l), reduce -24k log(zeta_A)-24l log(zeta_B) by an integer multiple of 2log(-1) so the imaginary part lies in [-pi,pi]. Its absolute value is the stated angular distance and is nonzero by independence. Coefficients are bounded by 24*(abs(k)+abs(l))+2, since both principal arguments have abs <=pi. All three numbers lie in Q(i), heights bounded by 65 (quadratic equations with leading coefficient <=65), use log(A_i)=6. Apply Baker-Wustholz with m=3,d=2 even if one coefficient is zero, or omit it and use a smaller constant. The bound is weaker than 10^24 in the exponent. This is a fixed-target homogeneous result, not a bound for the original moving Mobius target.",
    "Certified Arb intervals are used for each continued-fraction floor and each return comparison. Scan of 100000 gaps and convergents with denominators <=10^12 is finite; no extrapolation of observed minimum."
    ],elapsed_seconds=perf_counter()-t0,upper_bound_found=False,lean_verified=False,
    limitations="Light-speed normalization is kinematic bookkeeping, not a claim that massive objects move at c. No actual physical apparatus, new arithmetic condition, or global bound on a single zero of the original recurrence. The fixed-target logarithmic theorem is external and not formalized here.",
    sources=["https://physics.nist.gov/cuu/Constants/Value/c.html","https://arxiv.org/abs/1307.2779"])
Path(__file__).with_name('report.json').write_text(json.dumps(out,indent=2))
print(json.dumps({k:v for k,v in out.items() if k not in ('proof','continued_fractions','sources')},ensure_ascii=False),flush=True)
print("CF_LAST",[(k,v[-1]) for k,v in CFS.items()],flush=True)

