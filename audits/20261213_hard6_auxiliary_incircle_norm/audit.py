"""Auxiliary inscribed circles, exact quartic norm and two-arc gap.
No new lower bound or global exclusion."""
from pathlib import Path
from fractions import Fraction as F
from math import isqrt
from hashlib import sha256
from time import perf_counter
import json
P=Path(__file__).resolve().parents[1]
src=P/'20261213_hard6_curvature_cap_dynamics'/'report.json'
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
# Both radii are irrational individually and generate independent square classes.
for p in (3,11):
    assert pw((8,1),48,p)==pw((-4,7),48,p)==(1,0)
s,t,z=orbit(4,3)
assert (s*s+t*t)%3==(s*s+z*z)%3==2
s,t,z=orbit(4,11)
assert ((s*s+t*t)%11,(s*s+z*z)%11)==(9,8)
# Biquadratic exact arithmetic in basis 1,sqrt(Q),sqrt(J),sqrt(QJ).
def qm(v,w,Q,J):
    r=[0]*4
    for i,x in enumerate(v):
        for j,y in enumerate(w):
            r[i^j]+=x*y*(Q if (i&j)&1 else 1)*(J if (i&j)&2 else 1)
    return r
def norm(v,Q,J):
    r=[1,0,0,0]
    for e in range(4):
        r=qm(r,[v[0],v[1]*(-1 if e&1 else 1),v[2]*(-1 if e&2 else 1),v[3]*(-1 if (e==1 or e==2) else 1)],Q,J)
    assert r[1:]==[0,0,0]
    return r[0]
def certify(a,t,z):
    Q=a*a+t*t;J=a*a+z*z;c=t+z
    assert a>0 and t>0 and z>0 and t!=z
    # Inradius r=2*a^2/(c+sqrt(Q)+sqrt(J)).
    v=[c,1,1,0]
    assert norm(v,Q,J)==-4*a*a*c*c
    # Gap-disk radius=(z-t+sqrt(Q)-sqrt(J))/2, t<z.
    if t>z:t,z=z,t;Q,J=J,Q
    assert norm([z-t,1,-1,0],Q,J)==-4*a*a*(z-t)**2
    # Exact coefficients of polynomial for reciprocal inradius denominator.
    # (w-c)^4-2(Q+J)(w-c)^2+(Q-J)^2.
    co=[c**4-2*(Q+J)*c*c+(Q-J)**2, -4*c**3+4*c*(Q+J),6*c*c-2*(Q+J),-4*c,1]
    expected=[-4*a*a*c*c,8*c*(a*a-t*z),4*(t*t+z*z+3*t*z-a*a),-4*c,1]
    assert co==expected
    return 3
start=perf_counter();actual=synthetic=checks=0
for n in range(4,4097,48):
    R=65**(n//2)
    s,t,z=orbit(n);a=abs(s)
    Q=s*s+t*t;J=s*s+z*z
    assert Q%3==J%3==2 and Q*J%11==6
    assert isqrt(Q)**2!=Q and isqrt(J)**2!=J and isqrt(Q*J)**2!=Q*J
    if a and t*z>0 and t!=z:
        checks+=certify(a,abs(t),abs(z));actual+=1
    # Hypothetical-zero size inequalities use only n,R, not an actual zero.
    assert n<R and 28*R>n*n
    assert n**6<50176*R*R
    # Synthetic short chord with both real orbital-sized heights.
    aa=n//2;tt=34*R-2;zz=34*R+2
    checks+=certify(aa,tt,zz);synthetic+=1
    assert 4*aa**6<(tt+zz)**2
out=dict(original="u_n=68Re(A^n)+8Re(B^n)-2Im(B^n)+n",
    prior_report_sha256=sha256(src.read_bytes()).hexdigest(),
    tangent_triangle_inradius="r=2*a^2/(t+z+sqrt(Q)+sqrt(J)), Q=a^2+t^2,J=a^2+z^2",
    largest_gap_disk_radius="g=abs((sqrt(Q)-t)-(sqrt(J)-z))/2",
    squareclass_certificate="Q=J=2 mod3, QJ=6 mod11",
    inradius_algebraic_degree=4,gap_radius_algebraic_degree=4,
    inradius_norm="-4*a^6/(t+z)^2",
    gap_radius_norm="-a^2*(t-z)^2/4",
    at_zero_inradius_upper="n^2/(224*65^(n/2))",
    at_zero_gap_radius_upper="5*n^2/(6272*65^(n/2))",
    at_zero_norm_abs_upper="n^6/(50176*65^n)<1",
    at_zero_inradius_not_algebraic_integer=True,
    actual_controls=actual,synthetic_controls=synthetic,exact_norm_checks=checks,
    lower_bound_increased=False,upper_bound_found=False,lean_verified=False,
    proof=[
    "For the two translated reflected circles write Q=a^2+t^2,J=a^2+z^2, a=|Re(34 A^n+(4+i) B^n)|. At a hypothetical zero a=n/2 and after common reflection t,z>28R, |t-z|<10R, R=65^(n/2). The tangent triangle has vertices (-a,0),(a,0),(a(t-z)/(t+z),2a^2/(t+z)). Its area is 2a^3/(t+z) and its semiperimeter is a*(1+(sqrt(Q)+sqrt(J))/(t+z)). Therefore the ordinary incircle radius is r=2a^2/(t+z+sqrt(Q)+sqrt(J)). Since the denominator is greater than 2(t+z)>112R, r<n^2/(224R). This is an auxiliary circle in the straight tangent triangle, not a new term in the original recurrence.",
    "For t<z the nested cap graphs are f_t(x)=sqrt(Q-x^2)-t and f_z(x)=sqrt(J-x^2)-z on [-a,a]. Their positive difference is largest at x=0, because its derivative is negative for x>0 and the graphs are even. A disk contained in the gap has vertical diameter no larger than this maximum. The circle centered at (0,(f_t(0)+f_z(0))/2) with radius g=(f_t(0)-f_z(0))/2 attains the bound: it is internally tangent to the outer circle and externally tangent to the inner one, and above the common chord. It is the largest disk in the curved gap. Since h_v=sqrt(v^2+a^2)-v<=a^2/(2v), |h'_v|=h_v/sqrt(v^2+a^2)<=a^2/(2v^2), we get g<=|t-z|*a^2/(4 min(t,z)^2)<5*n^2/(6272R) at a zero.",
    "On the gate n=4 mod48 the exact powers modulo 3 and 11 show Q=J=2 mod3 and QJ=6 mod11. Neither Q nor J nor their product is a rational square; hence the field L=Q(sqrt(Q),sqrt(J)) is biquadratic with degree four. Both the sum and difference of the two square roots have four distinct conjugates. Adding rational constants, multiplying by nonzero rational numbers and taking reciprocals preserves the field degree. Consequently the incircle and gap radii have degree exactly four (when the corresponding positive cap construction exists).",
    "Let c=t+z. The four conjugates of c+sqrt(Q)+sqrt(J) have product (c^2-Q-J)^2-4QJ=-4a^2*c^2. Hence Norm_L/Q(r)=(2a^2)^4/(-4a^2*c^2)=-4a^6/c^2. Similarly the norm of the gap radius is -a^2*(t-z)^2/4. At a hypothetical zero 0<abs(Norm(r))<n^6/(50176*R^2)<1 for all even n>=4; the last inequality follows at n=4 and by induction in steps of two. Since a nonzero algebraic integer has nonzero integer field norm, the incircle radius cannot be an algebraic integer at a zero. This quantifies the arithmetic obstruction but does not contradict the original recurrence: no assumption requires that auxiliary radius to be integral.",
    "Finite controls verify exact biquadratic norm identities and modular data on actual orbit pairs and explicitly synthetic short chords. There is no new lower-bound search. The auxiliary circles are geometric constructions, and no new upper index bound follows without an independent condition requiring their radius or scaled norm to be integral."
    ],elapsed_seconds=perf_counter()-start)
Path(__file__).with_name('report.json').write_text(json.dumps(out,indent=2))
print(json.dumps({k:v for k,v in out.items() if k!='proof'},indent=2),flush=True)

