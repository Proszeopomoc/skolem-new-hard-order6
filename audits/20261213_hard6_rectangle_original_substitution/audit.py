"""Substitute the original order-six sequence into the reflected rectangle.
Exact integer lattice and rational-denominator obstruction; no new lower bound."""
from pathlib import Path
from fractions import Fraction as F
from math import gcd
from hashlib import sha256
from time import perf_counter
from flint import arb,ctx
import json
P=Path(__file__).resolve().parents[1]
src=P/'20261213_hard6_mirrored_area_coordinate_rectangle'/'report.json'
assert src.exists()
def mul(a,b):
    x,y=a;z,w=b;return x*z-y*w,x*w+y*z
def pw(a,n):
    r=(1,0)
    while n:
        if n&1:r=mul(a,r)
        a=mul(a,a);n//=2
    return r
def state(n):
    a,b=pw((8,1),n);c,d=pw((-4,7),n)
    x,y=34*a,34*b
    v,w=4*c-d,c+4*d
    s=x+v
    return x,y,v,w,s
def cap(a,T):
    return a*a/((T*T+a*a).sqrt()+T)
def area(a,T):
    return (T*T+a*a)*(a/T).atan()-a*T
def normalized(a0,t0,z0,R0,prec):
    ctx.prec=prec
    a,t,z,R=map(arb,(a0,t0,z0,R0))
    h=cap(a,t);l=cap(a,z);D=h-l
    assert D>0
    rho=(area(a,t)-area(a,z))/(2*a*D)
    C=(1+(h/a)**2)/(1-(h/a)**2)**2
    assert arb(2)/3<rho<2*C/3
    return dict(width_over_R=float((2*a/R).mid()),t_over_R=float((t/R).mid()),z_over_R=float((z/R).mid()),gap_over_R=float((D/R).mid()),area_ratio=float(rho.mid()))
start=perf_counter();actual=0;rows=[];conditional=[];checks=0
for n in range(4,4097,48):
    R=65**(n//2)
    x,y,v,w,s=state(n)
    assert x*x+y*y==1156*R*R and v*v+w*w==17*R*R
    assert 2*s%48==44
    a=abs(s);t,z=sorted((abs(y-w),abs(y+w)))
    assert a%2==0 and 0<t<z
    assert a*a+t*t==(x+v)**2+min((y-w)**2,(y+w)**2)
    assert a*a+z*z==(x+v)**2+max((y-w)**2,(y+w)**2)
    # Exact center rectangle: horizontal side 2a, vertical side z-t.
    assert (z-t)*(z+t)==4*abs(y*w)
    r=normalized(a,t,z,R,512);actual+=1
    if n<=244:rows.append(dict(n=n,u_over_R=float((arb(2*s+n)/arb(R)).mid()),**r))
    # Keep real centers only in the thin-regime interval, replace chord by
    # n/2 explicitly as a conditional geometry, not an actual sequence zero.
    if n<=1024 and 28*R<t<z<39*R:
        a=n//2
        assert a*a<2*t+1
        ctx.prec=16*n+512
        A,T,Z=map(arb,(a,t,z))
        h,l=cap(A,T),cap(A,Z);D=h-l
        assert 0<D<h<1
        rho=(area(A,T)-area(A,Z))/(2*A*D)
        assert 0<rho-arb(2)/3<arb(n*n)/(4704*R*R)
        # Exact rational point on each original arc via secant from (-a,0).
        # k=floor(T/a)+1, made even, so 0<1/k<a/T.
        qs=[]
        for H in (t,z):
            k=H//a+1;k+=k%2
            X=F(-a)+F(2*k*(a*k-H),k*k+1)
            Y=F(2*(a*k-H),k*k+1)
            assert -a<X<a and 0<Y<1
            assert X*X+Y*Y+2*H*Y==a*a
            q=X.denominator*Y.denominator//gcd(X.denominator,Y.denominator)
            assert q*a*a>2*H
            assert (k*k+1)%2==1 and (k*k+1)%q==0
            assert gcd(gcd(abs(int(X*q)),int(Y*q)),q)==1
            qs.append(q.bit_length());checks+=1
        conditional.append(dict(n=n,gap_decimal_exponent=float(D.log().mid()/arb(10).log().mid()),rho_error_decimal_exponent=float((rho-arb(2)/3).log().mid()/arb(10).log().mid()),rational_denominator_bits=qs))
assert conditional and checks==2*len(conditional)
out=dict(original="u_n=68Re((8+i)^n)+8Re((-4+7i)^n)-2Im((-4+7i)^n)+n",
    prior_sha256=sha256(src.read_bytes()).hexdigest(),
    substitution="x+iy=34(8+i)^n, v+iw=(4+i)(-4+7i)^n, a=|x+v|=|u_n-n|/2, t=min(|y-w|,|y+w|), z=max(|y-w|,|y+w|)",
    exact_integer_rectangle="width=2a=|u_n-n|, height=z-t, area=2a(z-t); (z-t)(z+t)=4|yw|",
    zero_condition="On the necessary gate n=4 mod48, u_n=0 iff 2a=n (sign follows from 2s=44 mod48).",
    conditional_arc_lattice="For u_n=0, both caps have no interior integral points: y(2T+y)=a²-x² and 0<y<1.",
    conditional_gap_irrational="At every integer x with |x|<a the positive gap g(x) is an algebraic integer strictly below 1, hence irrational. In particular g(0) and g(a/2).",
    denominator_bound="For any rational interior point (X/q,Y/q) on either cap in primitive common denominator q, q>2T/a²>224*65^(n/2)/n² at a zero. Every prime divisor of q is 1 mod4.",
    actual_samples=rows,actual_controls=actual,conditional_geometry_samples=conditional,rational_point_controls=checks,
    lower_bound_increased=False,upper_bound_found=False,lean_verified=False,
    proof=[
    "Substitution is exact for every nonnegative n: 2(x+v)=u_n-n, and the two reflected chord circles have squared radii a²+t² and a²+z². On the gate n=4 mod48 the earlier congruence gives 2s=44 mod48, while n=4 mod48. Therefore 2a=n implies 2s=-n, not +n; the rectangle width condition is equivalent to zero. The integer rectangle using centers has sides 2a and z-t and preserves this chord; its height is not the small gap D.",
    "At a zero a=n/2 and 28R<t<z<39R, where R=65^(n/2), by the earlier exact amplitude estimates. For each T=t,z, an upper arc point has y=sqrt(T²+a²-x²)-T. For |x|<a, 0<y<a²/(2T)<n²/(224R)<1 for all positive gate indices. Consequently no such point has integral y. At integer x, each height is an algebraic integer because the radicand is integral. Their difference g(x) is also an algebraic integer and satisfies 0<g(x)<1. A rational algebraic integer is integral, so g(x) is irrational. In particular x=0 and x=a/2 are integral, since a=n/2 is even. This rules out a rational-height rectangle at those coordinates; it does not force the actual height to be rational.",
    "For an interior rational point x=X/q,y=Y/q with gcd(X,Y,q)=1 and q positive, Y>=1 and y<a²/(2T), so q>2T/a²>224R/n². The circle equation becomes X²+Y²+2TYq=a²q². Reducing modulo any odd prime p|q gives X²+Y²=0 modp. If p=3 mod4 then both X,Y vanish modp, contradicting primitivity. If q is even, X,Y have the same parity and primitivity forces both odd; reducing modulo4 gives 2=0 mod4, impossible. Thus all prime divisors of q are 1 mod4.",
    "The rational-point obstruction is not an absence of rational points: choose any even integer k>T/a and take the secant of slope 1/k from (-a,0). Its second intersection is x=-a+2k(ak-T)/(k²+1), y=2(ak-T)/(k²+1), strictly interior, rational and with positive y<1 in the thin regime. The common reduced denominator divides k²+1. These exact examples illustrate why the rational lattice does not force integrality, and why a small rational-height bound cannot simply be assumed.",
    "Finite controls use actual sequence coordinates for all old gate samples, without scanning new indices. Conditional geometry samples explicitly replace the actual chord by n/2 while retaining real sequence centers when they satisfy the thin-regime bounds; they are not actual zeros. No upper bound on the index follows without an independent polynomial bound on a required rational denominator or a proof of rationality of the gap. No Lean formalization."
    ],elapsed_seconds=perf_counter()-start)
Path(__file__).with_name('report.json').write_text(json.dumps(out,indent=2))
print(json.dumps({k:v for k,v in out.items() if k not in ('proof','prior_sha256')},indent=2),flush=True)


