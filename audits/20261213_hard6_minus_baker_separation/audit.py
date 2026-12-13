"""Minus operator and effective fixed-target logarithmic separation.
Classical Baker-Wustholz theorem is used externally. Original hard6 unchanged.
"""
from pathlib import Path
from math import factorial
from fractions import Fraction as Q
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
def norm(a):return a[0]*a[0]+a[1]*a[1]
U,V,A,B=(2,-1),(3,2),(8,1),(-4,7)
factors=[(Z,(0,-1)) for Z in (U,V,A,B)]
factors += [(V,(1,-30*s)) for s in (-1,1)]
factors += [(U,(-1,-30*s)) for s in (-1,1)]
assert all(1<=norm(z)<=901 and 1<=norm(c)<=901 for z,c in factors)
assert Q(5,2)**8>901 and Q(5,2)**3>12
for z,p,i in [(U,5,2),(V,13,5),(A,5,2),(B,5,2)]:
    assert (i*i+1)%p==0
    assert (((z[0]+i*z[1])%p)==0)!=(((z[0]-i*z[1])%p)==0)
assert 901==17*53 and 5%17!=0 and 13%17!=0
# Standard modified height <=4, number field degree 2, <=3 logarithms.
# Explicit BW constant upper bound, using log(12)<3.
C=10**16
bw=max(18*factorial(t+1)*t**(t+1)*64**(t+2)*3*4**t for t in (2,3))
assert bw<C
N=10**19
# log65>2, log(N+2)<58, log8<3; use derivative monotonicity thereafter.
assert N+2<2*10**19 and N>(2*C+1)*58+3 and N>2*C+1
checks=pair_checks=minus_checks=0;t0=perf_counter()
for n in range(4,4097,48):
    x,y=pw(U,n);z,w=pw(V,n);a,b=pw(A,n);c,d=pw(B,n)
    R=65**(n//2)
    assert a*a+b*b==c*c+d*d==R*R
    S=68*a+8*c-2*d;Sref=68*a+8*c+2*d
    Fn=S+n;R2Fn_reverse=Sref-n*R*R
    assert Fn-R2Fn_reverse==n*(1+R*R)-4*d
    assert Sref-S==4*d
    minus_checks+=2
    for Z,C0 in factors:
        Zp=pw(Z,n);v=mul(C0,Zp)
        assert v[0]!=0 and norm(v)==norm(C0)*norm(Z)**n
        # Chord numerator for Z/conj(Z) versus -conj(c)/c.
        # c*Z^n+conj(c*Z^n)=2Re(c*Z^n).
        checks+=1
    F={(u,v):2*(38*x*z+v*x*w-u*y*z-30*u*v*y*w) for u in (-1,1) for v in (-1,1)}
    assert F[1,1]==S and F[-1,-1]==Sref
    for u,v in F:
        assert F[-u,v]-F[u,v]==4*u*y*(z+30*v*w)
        assert F[u,-v]-F[u,v]==4*v*w*(30*u*y-x)
        assert F[-u,-v]-F[u,v]==4*(u*y*z-v*x*w)
        pair_checks+=3
# Reverse branch nonzero directly: for n>=4, |u_(-n)+n|<=77/R<n.
# This is compatible with a forward zero, not a contradiction.
assert 77<4*65**2
out=dict(original="u_n=68Re(A^n)+8Re(B^n)-2Im(B^n)+n",
    minus_identity="u_n-65^n*u_(-n)=n*(1+65^n)-4Im(B^n)",
    uniform_fixed_target_exponent=C,bw_constant_integer_upper=bw,
    reflected_gap_lower="(n+2)^(-2*C)/4 after normalization by R",
    double_reflection_gap_lower="(n+2)^(-C)",
    polynomial_gap_exceeds_twice_zero_tolerance_for_n_ge=N,
    exact_projection_checks=checks,exact_reflection_checks=pair_checks,exact_minus_checks=minus_checks,
    elapsed_seconds=perf_counter()-t0,upper_bound_found=False,lean_verified=False,
    proof=[
    "For every listed base Z and coefficient c, let zeta=Z/conj(Z), eta=-conj(c)/c. Then |zeta^n-eta|=2|Re(c Z^n)|/(|c| |Z|^n). The ratio zeta is not a root of unity by unequal Gaussian prime valuations. The relevant projections are nonzero for positive integers n by split-prime or norm arguments: weighted projections zero would force 901 to divide the norm power of 5 or 13. Thus zeta^n!=eta.",
    "All ratios lie in Q(i), have unit modulus, and satisfy a quadratic polynomial with leading coefficient norm(Z) or norm(c). After primitive reduction the height is <=(1/2)log(901)<4 (rational unit ratios have height zero). Principal logarithms have magnitude <=pi<4. The reduced nonzero logarithmic form Lambda=n log(zeta)-log(eta)-2m log(-1) has imaginary part of magnitude <=pi, coefficients <=n+2. Omit eta=1 and zero-coefficient terms; if only one term remains, the bound is immediate from the nonzero fixed argument of zeta (indeed each listed zeta has imaginary part of magnitude >=1/65). Classical explicit Baker-Wustholz for two or three terms gives |Lambda|>(n+2)^(-C). Since |exp(Lambda)-1|>=2|Lambda|/pi, the chord exceeds (n+2)^(-C)/2. Each normalized projection exceeds |c|*(n+2)^(-C)/4.",
    "Single-reflection branch differences factor as 4 times two listed projections with combined radius R. Double-reflection differences are 4 times Im(A^n) or Im(B^n). Therefore all six normalized gaps exceed (n+2)^(-2*C)/4. For n>=N the latter exceeds 2n/R, since (2C+1)log(n+2)+log8<n<(n/2)log65. The inequality holds at N by the explicit estimates and the difference grows thereafter.",
    "If the original forward value vanishes, then u_(-n)=-n+4Im(B^n)/65^n. This is compatible with reverse nonvanishing. The minus identity does not require the isolated imaginary coordinate to approach zero, and no bound on the original forward residual follows from the pair-gap lower bound."
    ],
    source="Baker-Wustholz, Logarithmic forms and group varieties, J. reine angew. Math. 442 (1993), 19-62; explicit statement https://jcobosmeta.github.io/lean-matveev-theorem/Matveev/BakerWustholz.html",
    limitations="Known external logarithmic forms theorem, not Lean-verified here. Exact integer tests validate identities, not the external theorem. The threshold is for separation of reflected branches, NOT a global upper bound for the index of a zero. The earlier elementary chord bound already excludes two simultaneous branches on the same integer index; new result strengthens the asymptotic size of their separation. Original sequence unchanged; no novelty claim.")
Path(__file__).with_name('report.json').write_text(json.dumps(out,indent=2))
print(json.dumps({k:v for k,v in out.items() if k not in ('proof','source')},ensure_ascii=False),flush=True)

