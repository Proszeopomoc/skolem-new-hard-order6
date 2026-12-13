"""Mirrored circular caps: exact coordinate rectangle, area bounds, inverse uniqueness.
No new lower bound, no candidate search."""
from pathlib import Path
from hashlib import sha256
from time import perf_counter
from fractions import Fraction
from flint import arb,ctx
import json
P=Path(__file__).resolve().parents[1]
names=['20261213_hard6_auxiliary_incircle_norm','20261213_hard6_inverse_minimum_readout','20261213_hard6_dependency_quartic_scale','20261213_hard6_shifted_prime_power_closure']
paths=[P/x/'report.json' for x in names]
for f in paths:assert f.exists(),f
def mul(a,b):
    x,y=a;z,w=b;return x*z-y*w,x*w+y*z
def pw(a,n):
    r=(1,0)
    while n:
        if n&1:r=mul(r,a)
        a=mul(a,a);n//=2
    return r
def cap(a,T,x=0):
    L=a*a-x*x
    return L/((T*T+L).sqrt()+T)
def area(a,T):
    return (T*T+a*a)*(a/T).atan()-a*T
def verify(a0,t0,z0,prec,zero_model=False):
    ctx.prec=prec
    a,t,z=map(arb,(a0,t0,z0))
    ht,hz=cap(a,t),cap(a,z)
    D=ht-hz;assert D>0
    q=ht/a;C=(1+q*q)/(1-q*q)**2
    rho=(area(a,t)-area(a,z))/(2*a*D)
    assert arb(2)/3<rho<2*C/3
    g=lambda x:cap(a,t,x)-cap(a,z,x)
    mid=g(a/2)/D
    assert arb(3)/4<mid<3*C/4
    x=a/arb(3).sqrt()
    rect=(x/a)*g(x)/D
    rmin=2/(3*arb(3).sqrt())
    assert rmin<rect<C*rmin
    if zero_model:
        n=2*a0;R=65**(n//2)
        assert rho-arb(2)/3<arb(n*n)/(4704*R*R)
        assert D<1
    # Exact constant coefficient of monic quartic satisfied by g(x).
    assert a0%2==0
    d=z0-t0
    for xx in (0,a0//2):
        L=a0*a0-xx*xx;Q=t0*t0+L;J=z0*z0+L
        c0=d**4-2*(Q+J)*d*d+(Q-J)**2
        assert c0==-4*L*d*d
        # The real g(x) is a root; interval check after scaling to avoid cancellation.
        X=g(arb(xx));e=(X-d)/z
        assert (e**4-2*(arb(Q)+arb(J))/z**2*e**2+(arb(Q)-arb(J))**2/z**4).contains(0)
    assert 4*(-4*(a0*a0-(a0//2)**2)*d*d)==3*(-4*a0*a0*d*d)
    return float(rho.mid()),float(mid.mid()),float(rect.mid())
start=perf_counter();actual=[];skipped=0;synthetic=[]
for n in range(4,4097,48):
    a,b=pw((8,1),n);v,w=mul((4,1),pw((-4,7),n))
    s=abs(34*a+v);t,z=sorted((abs(34*b-w),abs(34*b+w)))
    if not (0<s<t<z):
        skipped+=1;continue
    actual.append(verify(s,t,z,512))
for n in (4,52,100,148,196,244):
    R=65**(n//2)
    for T,Z in ((29,38),(33,34),(28,39)):
        synthetic.append(verify(n//2,T*R,Z*R,16*n+512,True))
# Exact rational verification of q^2 coefficient bound.
# C-1=(3q²-q⁴)/(1-q²)² <4q² for 0<q²<=1/10.
assert Fraction(3,1)<4*Fraction(9,10)**2
assert 8*4704==3*12544
# Inverse uniqueness: for a fixed a and D, increasing lower height
# increases both rho and the off-center gap ratio. Numerical checks use
# exact rational heights converted to T=(a²-h²)/(2h).
ctx.prec=256
a=arb(1);D=arb(1)/20
prev=None
for j in range(1,19):
    l=arb(j)/25;h=l+D
    t=(1-h*h)/(2*h);z=(1-l*l)/(2*l)
    rho=(area(a,t)-area(a,z))/(2*D)
    g=(cap(a,t,a/2)-cap(a,z,a/2))/D
    if prev:assert rho>prev[0] and g>prev[1]
    prev=(rho,g)
out=dict(original="u_n=68Re(A^n)+8Re(B^n)-2Im(B^n)+n",
    input_hashes={p.parent.name:sha256(p.read_bytes()).hexdigest() for p in paths},
    geometry="f_T(x)=sqrt(T²+a²-x²)-T, g=f_t-f_z, D=g(0)=h_t-h_z, -a<=x<=a, 0<t<z",
    bounding_rectangle="[-a,a] x [0,D] on gap graph",
    area_ratio="rho=(A(t)-A(z))/(2aD), A(T)=(T²+a²) atan(a/T)-aT",
    strict_bounds="2/3 < rho < (2/3)*(1+q²)/(1-q²)², q=h_t/a",
    zero_ratio_bound="0 < rho-2/3 < n²/(4704*65^n)",
    inscribed_rectangle="[-x,x] x [0,g(x)] with 0<x<a; at x=a/sqrt(3), area/(2aD) between 2/(3sqrt(3)) and C*2/(3sqrt(3))",
    off_center_coordinate="at x=a/2, 3/4 < g(x)/D < 3C/4",
    inverse="Given a,D and either rho or g(a/2)/D, the heights h_t,h_z are uniquely determined on 0<h_z<h_t<a; t,z follow algebraically. Measurements not independently given by zero condition.",
    quartic="(X-d)^4-2(Q+J)(X-d)^2+(Q-J)^2=0, d=z-t,Q=t²+a²-x²,J=z²+a²-x²",
    quartic_constant_ratio="c0(a/2)/c0(0)=3/4 exactly; c0(x)=-4(a²-x²)d²; no irreducibility assumed",
    actual_controls=len(actual),actual_skipped=skipped,synthetic_thin_controls=len(synthetic),inverse_monotonic_controls=17,
    actual_ratio_range=[min(r[0] for r in actual),max(r[0] for r in actual)],
    lower_bound_increased=False,upper_bound_found=False,lean_verified=False,
    proof=[
    "For 0<t<z and a>0, g is even, positive inside the interval and zero at endpoints. For 0<x<a, g'=-x/sqrt(t²+a²-x²)+x/sqrt(z²+a²-x²)<0, so g(0) is its maximum, not the minimum distance of the arcs (which share endpoints). D is the midpoint separation previously denoted D_min in the moving-center construction.",
    "Parameterize each arc by its height h=f_T(0), with T=(a²-h²)/(2h) and R=(a²+h²)/(2h), 0<h<a. Set u=x/a, q=h/a, L=sqrt(T²+a²-x²), r=L/R, c=T/R. Direct differentiation gives partial_h f_T(x)=(1-u²)*R*(R+T)/(L*(L+T))=(1-u²)*(1+c)/(r*(r+c)). At any 0<|x|<a the multiplier is strictly between 1 and C(q)=(1+q²)/(1-q²)², using T<L<R. It increases strictly with h: r=sqrt(1-4q²u²/(1+q²)²) decreases with q and c=(1-q²)/(1+q²) decreases; (1+c)/(r*(r+c)) decreases in both r and c for 0<r<1. Hence g(x)/D is the average of this derivative over h_z..h_t and lies strictly between (1-u²) and C(q_t)*(1-u²).",
    "Integrating over x in [-a,a] and dividing by 2a gives the stated strict rho bounds. At a hypothetical zero a=n/2, t>28R0, R0=65^(n/2). Then q_t=h_t/a<a/(2t)<n/(112R0), and q_t²<1/10. Since C-1=(3q²-q⁴)/(1-q²)²<4q², rho-2/3<(8/3)q_t²<n²/(4704*65^n). The mirrored region between the two symmetric figures has area 2*(A(t)-A(z)); the bounding rectangle of the single gap has area 2aD. Ratio of the mirrored area to that single rectangle is 2rho, and ratio to the two bounding rectangles is rho.",
    "The rectangle [-x,x] x [0,g(x)] lies under the gap graph by evenness and monotonicity. The area ratio is (x/a)*(g(x)/D), bounded using the derivative. The limiting parabola (x/a)*(1-(x/a)²) has maximum 2/(3sqrt3) at x=a/sqrt3. Thus the supremum of all such rectangle ratios lies between 2/(3sqrt3) and C*2/(3sqrt3), even though the exact optimizing x may differ. The off-center coordinate x=a/2 yields the stated 3/4 bounds. These rectangles are in the gap graph (lower arc subtracted at each x), not necessarily Euclidean rectangles inside the untransformed thin crescent.",
    "For fixed a,D>0 and h_z in (0,a-D), the derivative at each interior noncentral x is strictly increasing with h. Its interval average over [h_z,h_z+D] increases strictly as h_z increases. Therefore either the off-center gap ratio or its integrated area ratio determines h_z uniquely, and h_t=h_z+D. The two centers follow by the rational inverse formula. This is an injective readout given exact measurements, not a way to compute those measurements from the index independently.",
    "At x=a/2 on the gate, a is even, so x and both centers t,z are integers, including in the conditional zero case a=n/2. For any such integer x, let Q=t²+a²-x²,J=z²+a²-x²,d=z-t. Then g=d+sqrt(Q)-sqrt(J), a root of the displayed monic quartic by double squaring. Its constant coefficient is -4(a²-x²)d², so its values at x=0 and x=a/2 have ratio 3/4 exactly. This is a polynomial constant coefficient, not necessarily a field norm unless irreducibility is separately established. The small gap is an algebraic integer but need not be a rational integer. Thus neither the small rectangle height nor the area ratio is forced to lie on the rational integer lattice, and no contradiction follows.",
    "Actual samples check exact Gaussian input and interval arithmetic on thin cases; synthetic near-zero scale cases check conditional geometric estimates, not actual zeros. No candidate exclusion or upper bound. No Lean formalization."
    ],elapsed_seconds=perf_counter()-start)
Path(__file__).with_name('report.json').write_text(json.dumps(out,indent=2))
print(json.dumps({k:v for k,v in out.items() if k not in ('proof','input_hashes')},indent=2),flush=True)

