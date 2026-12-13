"""Arc, sagitta, lattice cap and Gaussian same-circle alternatives.
Upper-bound investigation only; no new candidate exclusions.
"""
from pathlib import Path
from math import isqrt
from hashlib import sha256
from time import perf_counter
import json
P=Path(__file__).resolve().parents[1]
src=P/'20261213_hard6_upper_only_subspace_triangle'/'report.json'
assert src.exists()
def mul(a,b):
    x,y=a;z,w=b;return (x*z-y*w,x*w+y*z)
def conj(a):return a[0],-a[1]
def add(a,b):return a[0]+b[0],a[1]+b[1]
def neg(a):return -a[0],-a[1]
def norm(a):return a[0]*a[0]+a[1]*a[1]
def pw(a,n):
    r=(1,0)
    while n:
        if n&1:r=mul(r,a)
        a=mul(a,a);n//=2
    return r
U,V=(2,-1),(3,2)
units=[(1,0),(0,1),(-1,0),(0,-1)]
# n>=4 even, 29*R>n^3/2 by induction in steps of 2.
assert 58*65**2>4**3 and 65*4**3>6**3
# 29*13^(n/2)>n and 29*R>n.
assert 29*13**2>4 and 13*4>6
t0=perf_counter();checks=0;rotations=0;examples=0
for n in range(4,4097,48):
    u,v=pw(U,n),pw(V,n)
    R=65**(n//2)
    a,b=pw((8,1),n);c,d=pw((-4,7),n)
    S=68*a+8*c-2*d
    D=add(mul((34,0),v),mul((4,1),conj(v)))
    Z=mul(u,D);s,t=Z;Q=norm(Z)
    assert 2*s==S
    assert 29**2*R*R<Q<39**2*R*R
    assert norm(D)*5**n==Q
    # Chord endpoints Z and -conj(Z).
    W=neg(conj(Z))
    assert norm(W)==Q and norm(add(Z,neg(W)))==S*S
    assert (2*t)**2==4*Q-S*S
    # Hypothetical zero would make a cap of height < 1 and area <1/2.
    assert 2*29*R>n**3
    assert 4*29*R>n*n
    checks+=6
    # Alternate factor choices are too far from the relevant cap endpoint.
    # Check selected k exactly; the proof covers all k=0,...,n.
    for k in sorted({0,1,n//2,n-1,n}):
        f=mul(pw(U,n-k),pw(conj(U),k))
        for eps in units:
            C=mul(eps,mul(f,D))
            assert norm(C)==Q
            if C!=Z:
                assert norm(add(C,neg(Z)))>=norm(D)*5**(n-k)>n*n
            # conjugation maps same-circle alternatives to the other endpoint
            C2=neg(conj(C))
            assert norm(C2)==Q
            if C2!=W:
                assert norm(add(C2,neg(W)))>n*n
            rotations+=1
    # Synthetic integer circle demonstrates that tiny caps are consistent
    # with a pair of integer endpoints. It is not the original orbital circle.
    s0=n//2;t0i=34*R;Q0=s0*s0+t0i*t0i
    assert t0i*t0i<Q0<(t0i+1)**2 and isqrt(Q0)==t0i
    # exact cap area <= chord*sagitta <= n^3/(4*t0i) < 1/2
    assert n**3<2*t0i
    examples+=1
out=dict(original="u_n=68Re(A^n)+8Re(B^n)-2Im(B^n)+n",
    prior_report_sha256=sha256(src.read_bytes()).hexdigest(),
    circle="Z=U^n*(34*V^n+(4+i)*conj(V)^n), Re Z=S/2",
    radius="29*65^(n/2)<|Z|<39*65^(n/2)",
    chord="ell=|S|, endpoints Z and -conj(Z)",
    sagitta="h=(ell/2)^2/(|Z|+|Im Z|)",
    cap_area_upper="P<=ell*h<=ell^3/(4*|Z|)",
    hypothetical_zero="ell=n, h<1, P<1/2 for all even n>=4",
    lattice_cap="Only the two chord endpoints can lie on the circle inside the minor cap, if u_n=0. Other lattice points on the chord are collinear.",
    conditional_third_point_bound="If a third distinct Gaussian integer on the same minor arc exists, |S|^3>=2*|Z|>58*65^(n/2), ruling out a zero.",
    known_gaussian_alternatives="All points eps*U^(n-k)*conj(U)^k*D and their negative conjugates, 0<=k<=n, are outside the hypothetical minor cap except its endpoints.",
    exact_identity_checks=checks,gaussian_alternative_controls=rotations,synthetic_integer_caps=examples,
    elapsed_seconds=perf_counter()-t0,lower_bound_increased=False,upper_bound_found=False,lean_verified=False,
    proof=[
    "For even n put u=U^n,v=V^n,D=34v+(4+i)conj(v), Z=uD=s+it. Since A=UV and B=-U conj(V), S=2s. Triangle inequality gives (34-sqrt17)*R<=|Z|<=(34+sqrt17)*R, with R=65^(n/2), hence 29R<|Z|<39R. The Gaussian points Z and W=-conj(Z) lie on the same circle, at the same imaginary coordinate, and chord length ell=2|s|=|S|.",
    "Reflect vertically if needed to consider the minor circular cap above the horizontal chord. Set r=|Z|, h=r-|t|=s^2/(r+|t|). The cap is contained in the rectangle of width ell and height h, so P<=ell*h<=ell^3/(4r). At a zero ell=n. For even n>=4, 58*65^(n/2)>n^3 and 4*29*65^(n/2)>n^2 by induction in steps of two. Therefore P<1/2 and h<1. Any three distinct lattice points on a circle are noncollinear, so their triangle area, half the absolute nonzero integer determinant, is at least 1/2. If three points lie in the cap their triangle lies in the cap by convexity. This is impossible at a zero. Equivalently, if one independently forces a third lattice point on the minor arc then ell^3>=2r>58R, sufficient exponential separation. The two existing endpoints alone do not contradict the cap inequality.",
    "For the natural Gaussian same-norm alternatives C=eps*U^(n-k)*conj(U)^k*D, C-Z=U^(n-k)*D*(eps*conj(U)^k-U^k). If C!=Z the final Gaussian integer has modulus at least one, so |C-Z|>=|D|*5^((n-k)/2)>=|D|>29*13^(n/2)>n for even n>=4. Negative conjugation maps this family to an analogous family with endpoint W. Any two points in the minor cap have distance at most its chord length (for a minor arc of angle <=pi, chord lengths increase with angle; convex hull has the same diameter). Thus at a zero none of these alternatives supplies the required third point. This rules out the obvious prime-swap construction as a route to the third point; it is not an exclusion of other possible arithmetic obstructions.",
    "Synthetic integer endpoints (+/-n/2,34R) have radius between 29R and39R and an arbitrarily thin cap; their circle is not claimed to be an actual orbital circle. They show that a large radius, integer endpoints and tiny area alone are consistent, so an upper bound cannot be inferred merely from P<1/2. The actual Gaussian factorization remains essential. No candidate index has been newly excluded."
    ],limitations="The conditional third-point argument is elementary but no mechanism forces a third point in the original minor arc. The tested Gaussian prime swaps cannot do it. No effective global upper bound, no new lower bound, no Lean formalization.")
Path(__file__).with_name('report.json').write_text(json.dumps(out,indent=2))
print(json.dumps({k:v for k,v in out.items() if k!='proof'},indent=2),flush=True)

