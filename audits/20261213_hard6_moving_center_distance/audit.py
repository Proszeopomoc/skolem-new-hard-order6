"""Moving center distance and three-wheel contact; no new index search."""
from pathlib import Path
from fractions import Fraction as F
from hashlib import sha256
from time import perf_counter
from flint import arb,ctx
import json
ctx.prec=256
P=Path(__file__).resolve().parents[1]
src=P/'20261213_hard6_opposite_rolling_difference'/'report.json'
assert src.exists()
# All dimensional quantities scaled by R. At a hypothetical zero:
# 0<a<1/2, 28<t<z<39, guide radii<39, z-t<10.
# r<a^2/56 and r>a^2/78. Two identical wheels roll on fixed guides.
# Each horizontal derivative / a is within (0.99,1.01).
h=F(1,56)
assert (1-F(1,112*28))/(1+h*h)*(1-h*h/2)>F(99,100)
assert 1+h*h/2+F(1,112*28)<F(101,100)
assert F(202,100*28)<F(1,13)
# Gap disk g <= (z-t)*a^2/(4*t^2).
assert F(10*78,4*28**2)<F(1,4)
# y0=2g, |y(q)-y0|<=a^2*q^2/26, |y|<a^2/20.
assert F(20,4*28**2)+F(1,26)<F(1,20)
assert 2*(F(198,100)**2-F(1,4*20*13))>7
assert 2*(F(202,100)**2+F(1,4*20*13))<9
# Contact q bounds from D0<r/2, 7/2*a^2*q^2<D^2-D0^2<9/2*a^2*q^2.
assert F(9,10)**2<F(5,6) and F(11,10)**2>F(8,7)
assert F(18,10)**2<F(7,2) and F(22,10)**2>F(32,7)
def mul(a,b):
    x,y=a;z,w=b;return x*z-y*w,x*w+y*z
def pw(a,n):
    r=(1,0)
    while n:
        if n&1:r=mul(r,a)
        a=mul(a,a);n//=2
    return r
start=perf_counter();actual=0;synthetic=0;contacts=0;mins=[];maxs=[]
for n in range(4,4097,48):
    R=65**(n//2)
    a,b=pw((8,1),n);c,d=pw((-4,7),n)
    x,y=34*a,34*b;v,w=mul((4,1),(c,d))
    s=x+v;T=y-w;Z=y+w
    assert 2*s==68*a+8*c-2*d and T+Z==2*y
    assert T*T!=Z*Z # modular QJ nonsquare
    assert (s*s+T*T)*(s*s+Z*Z)%11==6
    assert n<R
    actual+=1
# Synthetic cap controls, no claim of actual zeros.
for i in range(1,9):
    a=arb(i)/20
    for j in range(1,9):
        t=28+arb(j)/8;z=t+arb(j)
        R1=(a*a+t*t).sqrt();R2=(a*a+z*z).sqrt()
        assert 28<t<z<39 and R2<39
        A=(a/t).atan();B=(a/z).atan()
        r=2*a*a/(t+z+R1+R2)
        D0=(R1-t)-(R2-z)
        assert 0<D0<r/2
        for sign in (-1,1):
            u=R1+sign*r;v=R2+sign*r
            def evalq(q):
                X=u*(A*q).sin()+v*(B*q).sin()
                Y=u*(A*q).cos()-v*(B*q).cos()+z-t
                dx=u*A*(A*q).cos()+v*B*(B*q).cos()
                dy=-u*A*(A*q).sin()+v*B*(B*q).sin()
                D2=X*X+Y*Y
                return D2,2*(X*dx+Y*dy)
            for k in range(1,17):
                q=arb(k)/16;D2,dD=evalq(q)
                assert 7*a*a*q<dD<9*a*a*q
                assert D0*D0+arb(7)/2*a*a*q*q<D2<D0*D0+arb(9)/2*a*a*q*q
                synthetic+=1
            for m,lo,hi in [(2,arb('0.9'),arb('1.1')),(4,arb('1.8'),arb('2.2'))]:
                l=lo*r/a;h=hi*r/a
                assert evalq(l)[0]<(m*r)**2<evalq(h)[0]
                contacts+=1
out=dict(original="u_n=68Re(A^n)+8Re(B^n)-2Im(B^n)+n",
    prior_sha256=sha256(src.read_bytes()).hexdigest(),
    center_difference=["X=(R1+eps*r)*sin(A*q)+(R2+eps*r)*sin(B*q)","Y=(R1+eps*r)*cos(A*q)-(R2+eps*r)*cos(B*q)+z-t"],
    q_domain="[-1,1], simultaneous opposite traversals with equal fractional progress",
    midpoint_distance="D(0)=2*g<r/2",
    squared_distance_derivative="7*a^2*q < d(D^2)/dq < 9*a^2*q for 0<q<=1",
    distance_bounds="D(0)^2+(7/2)*a^2*q^2 < D(q)^2 < D(0)^2+(9/2)*a^2*q^2",
    first_contact="0.9*r/a < |q| at D=2r < 1.1*r/a",
    collinear_three_wheel_contact="1.8*r/a < |q| at D=4r < 2.2*r/a",
    zero_necessary_contact_scale="r/a between n/(156*65^(n/2)) and n/(112*65^(n/2))",
    fixed_collinear_three_wheel_contact_interval_possible=False,
    actual_identity_checks=actual,synthetic_derivative_checks=synthetic,synthetic_contact_checks=contacts,
    upper_bound_found=False,lower_bound_increased=False,lean_verified=False,
    proof=[
    "For an original gate index n at a hypothetical zero let R=65^(n/2), a=n/2, and sort the reflected cap heights t,z so 28R<t<z<39R, z-t<10R. The guide radii R1=sqrt(t^2+a^2),R2=sqrt(z^2+a^2) lie below39R. The auxiliary incircle radius r satisfies a^2/(78R)<r<a^2/(56R). Set A=atan(a/t), B=atan(a/z). For equal wheels rolling both externally (eps=+1) or both internally (eps=-1) on fixed circular guides, prescribe synchronized opposite angular progress Aq,-Bq, q in [-1,1]. Their centers are ((R1+eps*r)sin(Aq),(R1+eps*r)cos(Aq)-t) and (-(R2+eps*r)sin(Bq),(R2+eps*r)cos(Bq)-z). These are independent constrained rolling paths, not a physical overlapping-disk motion.",
    "At q=0 the center distance is D0=(R1-t)-(R2-z)=2g, the earlier gap-disk diameter. The gap-radius bound g<10R*a^2/(4*(28R)^2) implies g/r<10*78/(4*28^2)<1/4. Thus 0<D0<r/2. For q>0 the horizontal separation X increases: each term in X' is between 0.99a and 1.01a, by a/T<1/56, r/a<1/112, atan(x)>=x/(1+x^2), cos(x)>=1-x^2/2, sqrt(1+x^2)<=1+x^2/2. Consequently 1.98a<X'<2.02a and 1.98aq<X<2.02aq. Since |sin v|<=|v|, |Y'|<a^2*q/(13R). Integrating gives |Y-Y(0)|<a^2*q^2/(26R); together with the gap estimate this gives |Y|<a^2/(20R). Using a<R/2 in 2(XX'+YY') yields the exact bounds 7a^2 q<(D^2)'<9a^2 q. D is even, strictly increasing in |q|, with unique minimum at zero. Integration proves the displayed distance bounds.",
    "D(1)>4r because r/a<1/112. The equations D=2r and D=4r therefore have unique positive solutions, and the distance bounds plus D0<r/2 give the certified intervals for them. The 2r event is first contact when approaching from q=1; continuing the independent trajectories beyond it would make physical disks overlap. A third equal wheel between the centers on their joining segment can be tangent to both only at D=4r. Since D' is strictly nonzero there, this contact cannot persist for any interval under this prescribed motion. A noncollinear third wheel or moving guides would be a different construction, not excluded.",
    "For physical time tau with q=1-tau/T, T>0, the distance derivative is - (D^2)'/(2DT) on approach until contact; at q=0 it vanishes in the unconstrained mathematical continuation. The contact windows are proportional to r/a, which shrinks exponentially at a hypothetical original zero. No requirement of contact exactly at an integer index or a fixed physical time follows from the original recurrence. The geometry is therefore a new quantitative observable, not an independent arithmetic obstruction. No new indices were excluded."
    ],
    limitations="Equal radii, fixed guides, equal fractional progress chosen as explicit auxiliary model. No forced third-wheel closure from the original sequence. No effective upper bound and no new lower bound. No Lean formalization.",
    elapsed_seconds=perf_counter()-start)
Path(__file__).with_name('report.json').write_text(json.dumps(out,indent=2))
print(json.dumps({k:v for k,v in out.items() if k!='proof'},indent=2),flush=True)

