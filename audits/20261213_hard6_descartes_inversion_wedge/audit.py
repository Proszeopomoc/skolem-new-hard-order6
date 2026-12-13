"""Descartes applicability, inversion, nonsquare radius-product and Apollonian wedge.
No new lower bound; no assumption that a rational tangent circle must exist.
"""
from pathlib import Path
from math import isqrt
from fractions import Fraction as F
from hashlib import sha256
from time import perf_counter
import json
P=Path(__file__).resolve().parents[1]
src=P/'20261213_hard6_concave_two_arc_tangents'/'report.json'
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
    s=x+c;t=y-w;z=y+w
    return s,t,z
def norm2(a,b):return a*a+b*b
def inv(x,y):
    den=x*x+y*y
    assert den
    return F(x,den),F(y,den)
t0=perf_counter()
# Exact finite certificate, not a statistical test.
p=11
assert pw((8,1),48,p)==pw((-4,7),48,p)==(1,0)
s,t,z=orbit(4,p)
Q=(s*s+t*t)%p;J=(s*s+z*z)%p
assert (Q,J,Q*J%p)==(9,8,6)
squares=sorted({x*x%p for x in range(p)})
assert 6 not in squares and 8 not in squares
# s != 0 globally on the gate, by S=44 mod48 from prior audit.
assert pw((8,1),48,48)==pw((-4,7),48,48)==(1,0)
assert 2*orbit(4,48)[0]%48==44
# Inversion centered at one chord endpoint A=(-a,0), unit radius.
# The two circles become the lines 2a*u-2t*v=1, 2a*u-2z*v=1.
# For original circle C with rational center (relative to A) and rational
# squared radius r2, inverse center is C/(|C|^2-r2) if denominator !=0.
def circle_inversion_check(a,t):
    # Parametrize original circle through origin with rational direction slope m.
    for m in (-2,-1,0,1,2):
        X=F(2*(a-t*m),1+m*m);Y=m*X
        if X==0:continue
        assert X*X+Y*Y==2*a*X-2*t*Y
        u,v=inv(X,Y)
        assert 2*a*u-2*t*v==1
        assert inv(u,v)==(X,Y)
        yield 1
controls=0;invchecks=0;anglechecks=0;sample=[]
for n in range(4,4097,48):
    R=65**(n//2)
    s,t,z=orbit(n);a=abs(s)
    Q=a*a+t*t;J=a*a+z*z
    assert a and t!=z
    assert Q%11==9 and J%11==8 and Q*J%11==6
    assert isqrt(Q*J)**2!=Q*J
    assert isqrt(J)**2!=J
    # Lines intersect at B'=(1/(2a),0). Their normals are (a,-t),(a,-z).
    u=F(1,2*a)
    assert 2*a*u==1
    assert a*(t-z)!=0
    dot=a*a+t*z;det=a*(t-z)
    assert dot*dot+det*det==Q*J
    # If dot were zero, det^2=QJ, impossible. Hence cos(theta)^2
    # is rational, nonzero, but cos(theta) itself is irrational.
    assert dot!=0
    # Rational-center circles tangent to both original circles (if arbitrary
    # real radius allowed) must have center (+/-a,-t-z).
    for x in (-a,a):
        y=-t-z
        assert x*x+(y+t)**2==J and x*x+(y+z)**2==Q
        # Both squared distances to original centers are interchanged.
        # Neither contact along these center lines can be rational because
        # sqrt(Q/J) is irrational and x != 0.
        controls+=2
    invchecks+=sum(circle_inversion_check(a,t))
    invchecks+=sum(circle_inversion_check(a,z))
    controls+=7;anglechecks+=2
    # Non-vanishing/dot conditions and a certified hypothetical-zero wedge
    # bound rely only on prior integer geometry, not observed near-zeros.
    assert n<R and 28*R>n*n
    if n<=100:sample.append(dict(n=n,Q_mod11=Q%11,J_mod11=J%11,product_mod11=Q*J%11))
out=dict(original="u_n=68Re(A^n)+8Re(B^n)-2Im(B^n)+n",
    prior_report_sha256=sha256(src.read_bytes()).hexdigest(),
    two_circles_squared_radii=["Q=a^2+t^2","J=a^2+z^2"],
    modulus11_certificate=dict(period_divides=48,Q=9,J=8,product=6,squares=squares),
    descartes_directly_applicable=False,
    inverse_lines=["2*a*u-2*t*v=1","2*a*u-2*z*v=1"],
    no_rational_center_and_squared_radius_tangent_circle=True,
    no_two_rational_tangency_points=True,
    rational_center_exceptions="If radius is allowed irrational, only possible centers (+/-a,-t-z); their tangency points are irrational.",
    apollonian_wedge_scale="lambda=(1+sin(theta/2))/(1-sin(theta/2)) for acute angle theta; irrational",
    hypothetical_zero_angle_bound="sin(theta)<5*n/(784*65^(n/2))",
    hypothetical_zero_scale_bound="0<lambda-1<20*n/(784*65^(n/2))",
    exact_modular_and_center_checks=controls,inversion_checks=invchecks,angle_identity_checks=anglechecks,
    samples=sample,upper_bound_found=False,lower_bound_increased=False,lean_verified=False,
    proof=[
    "For every n=4 mod48 define x+iy=34 A^n, c+iw=(4+i)B^n, a=|x+c|, t=y-w, z=y+w. The reflected circles, after translation, have centers (0,-t),(0,-z), common chord endpoints (+/-a,0), and squared radii Q=a^2+t^2,J=a^2+z^2. The exact modular powers A^48=B^48=1 mod11 and evaluation at n=4 give Q=9,J=8,QJ=6 mod11. Since 6 is a nonsquare mod11, QJ is not a square in Q, and neither is Q/J. This also proves Q!=J, hence t!=z. The mod48 gate gives 2(x+c)=44 mod48, hence a>0. The circles intersect at both distinct endpoints, so Descartes requires a different configuration and does not apply directly.",
    "Use unit inversion around A=(-a,0) in coordinates relative to A. The circle equations are X^2+Y^2=2aX-2tY and the version with z. Inversion (u,v)=(X,Y)/(X^2+Y^2) gives the two nonparallel rational lines above. For a circle tangent to both lines, its center is equidistant from them. At a rational point (u,v), the line numerators are rational. If both are nonzero, equality of their distances implies sqrt(Q/J) rational, contradiction. If both vanish, the radius is zero. Thus no positive-radius circle centered at a rational point is tangent to both lines.",
    "A third circle tangent to both original circles cannot pass through A: if it touches either circle at another point, the additional common point A is impossible for distinct tangent circles; if it touches both at A their different tangent lines forbid it. Under inversion it is therefore a circle. A rational center and rational squared radius transform to rational center and rational squared radius by the inversion formula. This is incompatible with the previous paragraph. More generally, if its two tangency points were rational then their inverses would be rational, and the inverse circle center would be the intersection of two nonparallel rational normal lines through those points. That is also impossible. No requirement that such rational tangency points exist is derived from u_n=0.",
    "For a rational third center C and positive radius r (possibly irrational), tangency to the two circles gives rational squared distances D1=Q+r^2+2e1*r*sqrt(Q), D2=J+r^2+2e2*r*sqrt(J), e1,e2 in {+1,-1}. Subtracting shows r*(e1*sqrt(Q)-e2*sqrt(J)) is rational. Since Q!=J, r=k*(e1*sqrt(Q)+e2*sqrt(J)) with nonzero rational k. Rationality of D1 implies 2e1e2*k*(k+1)*sqrt(QJ) rational, so k=-1. Then D1=J,D2=Q. Subtraction of the two squared-distance equations yields center y=-t-z, x^2=a^2. At either candidate center the radius ratio along the center-to-center lines is irrational, so both tangent points are irrational. These are possible locations only, not a claim all orientations give positive radius.",
    "For the acute angle theta between the two inverted lines, the absolute sine is |a(t-z)|/sqrt(QJ), and absolute cosine is |a^2+tz|/sqrt(QJ). The latter is irrational, since its numerator is a nonzero integer (zero would give QJ=[a(t-z)]^2). Hence sin(theta/2) is irrational. A chain of consecutive circles tangent to both sides of that wedge and externally to each other has radii in geometric progression: a circle centered distance L from the vertex along the bisector has radius L*sin(theta/2); external tangency gives L_next-L=sin(theta/2)*(L_next+L), yielding lambda. It cannot be rational. At a hypothetical zero a=n/2 and after common reflection t,z>28R, |t-z|=2|w|<10R. Thus sin(theta)<5n/(784R). Because 0<theta<=pi/2, sin(theta/2)<=sin(theta), and here sin(theta/2)<1/2, so lambda-1=2 sin(theta/2)/(1-sin(theta/2))<4 sin(theta)<20n/(784R). This is an upper bound on the dilation gap, not an upper bound on n.",
    "All identities concern the actual two circles for the unchanged recurrence. The impossibility of rational double tangency explains why the most direct third-circle construction does not deliver the third integer lattice point. The result does not contradict a hypothetical zero itself. No additional candidate indices were excluded."
    ],
    limitations="No proof that a genuine zero forces rational double tangency. The new obstruction blocks this particular route to a lattice triangle; it does not yield an upper bound. No numerical lower-bound increase or Lean formalization.",
    elapsed_seconds=perf_counter()-t0)
Path(__file__).with_name('report.json').write_text(json.dumps(out,indent=2))
print(json.dumps({k:v for k,v in out.items() if k!='proof'},indent=2),flush=True)

