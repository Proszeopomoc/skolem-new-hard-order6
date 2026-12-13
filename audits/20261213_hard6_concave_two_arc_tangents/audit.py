"""Two reflected caps, crossed tangents and inward curved triangle.
No additional lower-index search; exact rational geometry."""
from pathlib import Path
from fractions import Fraction as Q
from math import gcd
from hashlib import sha256
from time import perf_counter
import json
P=Path(__file__).resolve().parents[1]
src=P/'20261213_hard6_arc_lattice_cap'/'report.json'
def mul(a,b):
    x,y=a;z,w=b;return x*z-y*w,x*w+y*z
def pw(a,n):
    r=(1,0)
    while n:
        if n&1:r=mul(r,a)
        a=mul(a,a);n//=2
    return r
def geom(a,t,z):
    # Centers (0,-t),(0,-z); chord from (-a,0) to (a,0).
    # At opposite endpoints, cross the tangents of the two circles.
    X=Q(a*(t-z),t+z);Y=Q(2*a*a,t+z)
    assert t*Y==a*(X+a) and z*Y==a*(a-X)
    assert -a<X<a and Y>0
    assert (X*X+(Y+t)**2)-(a*a+t*t)==(X+a)**2+Y*Y
    assert (X*X+(Y+z)**2)-(a*a+z*z)==(X-a)**2+Y*Y
    # The tangent point is exterior to BOTH disks, not a third point on either.
    assert X*X+(Y+t)**2>a*a+t*t
    assert X*X+(Y+z)**2>a*a+z*z
    assert Q(a*a,max(t,z))<=Y<=Q(a*a,min(t,z))
    assert Y.denominator==(t+z)//gcd(t+z,2*a*a)
    return X,Y
t0=perf_counter();actual=near=synthetic=0
for n in range(4,4097,48):
    R=65**(n//2)
    a,b=pw((8,1),n);d,e=pw((-4,7),n)
    x,y=34*a,34*b
    c,w=mul((4,1),(d,e))
    s=x+c
    T,Z=y-w,y+w
    assert s*s+T*T== (x+c)**2+(y-w)**2
    assert (s*s+Z*Z)-(s*s+T*T)==4*y*w
    assert T+Z==68*b
    assert gcd(b,65)==1
    # At a hypothetical zero |s|=n/2, so |x|<=sqrt17 R+n/2<5R.
    # Hence |y|>33R and |w|<5R; T and Z share sign, |T|,|Z|>28R.
    assert 68*R>n and n< R and 33**2+5**2<34**2
    assert 28*R>n*n and 56*R>n**3
    if abs(s)<=n//2:
        assert T*Z>0 and min(abs(T),abs(Z))>28*R
        if s:geom(abs(s),abs(T),abs(Z));near+=1
    if s and T*Z>0:
        geom(abs(s),abs(T),abs(Z));actual+=1
    # Synthetic short chord with both original imaginary coordinates if
    # they have required size; otherwise use two explicitly synthetic heights.
    t,z=34*R-2,34*R+2
    X,Y=geom(n//2,t,z)
    assert Y<1 and (n//2)*Y<Q(1,2)
    assert Y.denominator>=Q(56*R,n*n//2)
    synthetic+=1
out=dict(original="u_n=68Re(A^n)+8Re(B^n)-2Im(B^n)+n",
    prior_report_sha256=sha256(src.read_bytes()).hexdigest(),
    shared_chord="s=Re(34 A^n+(4+i)B^n); t=Im(34 A^n-conjugation adjustment)=y-w; z=y+w",
    at_zero="a=n/2, reflected cap heights t,z after common sign >28*65^(n/2)",
    crossed_tangent_vertex=["a*(t-z)/(t+z)","2*a^2/(t+z)"],
    tangent_triangle_area="2*a^3/(t+z)",
    necessary_at_zero="0<height<n^2/(112*65^(n/2)); area<n^3/(224*65^(n/2))<1/2",
    height_denominator_lower="denominator >= (t+z)/(2*a^2)>112*65^(n/2)/n^2",
    two_arc_intersection="Exactly the two chord endpoints, because subtraction of circle equations gives Y=0 for t!=z.",
    third_point_forced=False,actual_tangent_controls=actual,near_zero_controls=near,synthetic_controls=synthetic,
    lower_bound_increased=False,upper_bound_found=False,lean_verified=False,
    proof=[
    "Write 34 A^n=x+iy and (4+i)B^n=c+iw. The two reflected chord pairs are s+i(y-w), -s+i(y-w) and s+i(y+w), -s+i(y+w), with s=x+c. At a zero a=|s|=n/2. Since |c|,|w|<=sqrt17 R and n/2<R/2, |x|<5R; then y^2=34^2 R^2-x^2>33^2 R^2, so y-w,y+w have the same sign and absolute values t,z>28R. Translating and possibly reflecting the two pairs puts both chords at A=(-a,0), B=(a,0), with circle centers (0,-t),(0,-z). All translations and reflections preserve the integer lattice.",
    "The minor cap arcs are graphs f_t(X)=sqrt(t^2+a^2-X^2)-t. They lie between the chord and their tangents. For t<z, f_t(X)>f_z(X) in the open chord because differentiation in t gives a strictly negative derivative. The circle equations subtract to 2(t-z)Y=0; for distinct radii/centers there is no third intersection. If t=z the circles coincide and the previous lattice cap argument still applies.",
    "The tangent to the first circle at A is tY=a(X+a); the tangent to the second at B is zY=a(a-X). Solving gives the displayed vertex and area aY. Substituting it into the circle equations gives positive squared excess (X+a)^2+Y^2 and (X-a)^2+Y^2, so it is on neither circle. At a zero, t+z>56R, giving 0<Y<n^2/(112R)<1 and aY<n^3/(224R)<1/2. Therefore it is not an integer lattice point. Indeed the reduced denominator of Y is exactly (t+z)/gcd(t+z,2a^2), greater than 112R/n^2. The same small-height bound applies to each of the individual cap arcs. The two tangent constructions force a rational point with exponentially large denominator rather than a third lattice point.",
    "A triangle with all three sides bowed inward can be constructed inside any nondegenerate straight triangle by choosing sufficiently shallow circular arcs joining its vertices. Its area is the original triangle area minus the three minor segment areas when the removed segments have disjoint interiors. This construction does not by itself constrain the positions of integer vertices: the triangle formed by the two chord endpoints and the tangent intersection already has a nonintegral third vertex. No contradiction follows from its small area.",
    "The exact rational geometry is tested on available actual orbit pairs with same-sign imaginary coordinates, and on synthetic short chords, not on assumed actual zeros. No candidate exclusion or novelty claim."
    ],elapsed_seconds=perf_counter()-t0)
Path(__file__).with_name('report.json').write_text(json.dumps(out,indent=2))
print(json.dumps({k:v for k,v in out.items() if k!='proof'},indent=2),flush=True)

