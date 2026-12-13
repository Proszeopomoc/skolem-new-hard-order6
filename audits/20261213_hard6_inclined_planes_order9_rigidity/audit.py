"""Inclined circular planes and rigidity of the nine-root positivity route.
No new lower bound; no new candidate search."""
from pathlib import Path
from fractions import Fraction as F
from hashlib import sha256
from time import perf_counter
import json
P=Path(__file__).resolve().parents[1]
src=P/'20261213_hard6_three_upper_routes'/'report.json'
assert src.exists()
def mul(a,b):
    x,y=a;z,w=b;return x*z-y*w,x*w+y*z
def pw(a,n):
    r=(1,0)
    while n:
        if n&1:r=mul(r,a)
        a=mul(a,a);n//=2
    return r
start=perf_counter();controls=0;conditional=0
# Inclination represented by a rational unit pair (cos I,sin I).
for n in range(4,4097,48):
    R=65**(n//2)
    a,b=pw((8,1),n);c,d=pw((-4,7),n)
    x,y=34*a,34*b;v,w=mul((4,1),(c,d))
    assert x*x+y*y==1156*R*R and v*v+w*w==17*R*R
    assert 2*(x+v)==68*a+8*c-2*d
    for C,T,D in [(1,0,1),(3,4,5),(0,1,1),(-3,4,5),(-1,0,1),(5,12,13)]:
        assert C*C+T*T==D*D
        # Both orbital planes share their x axis.
        A=(D*x,D*y,0);B=(D*v,C*w,T*w)
        assert sum(k*k for k in A)==D*D*1156*R*R
        assert sum(k*k for k in B)==D*D*17*R*R
        V=tuple(a+b for a,b in zip(A,B))
        assert V[0]==D*(x+v)
        assert V[1]**2+V[2]**2==D*D*(y*y+w*w)+2*D*C*y*w
        assert V[1]**2+V[2]**2>=D*D*(abs(y)-abs(w))**2
        # Gram determinant, exact spatial oriented normal.
        cross=(D*T*y*w,-D*T*x*w,D*C*x*w-D*D*y*v)
        dot=sum(a*b for a,b in zip(A,B))
        assert sum(k*k for k in cross)==D**4*1156*17*R**4-dot*dot
        if abs(x+v)<=n//2:
            assert V[1]**2+V[2]**2>28**2*D*D*R*R;conditional+=1
        controls+=1
assert 34**2-5**2>33**2 and 17<25
# Algebraic rigidity on the torus. Variables x=cos theta, y=cos psi,
# p=sin theta, q=sin psi. F0=x+k*y, k=sqrt(17)/34 in (0,1).
# The nine-dimensional space uses basis x²,y²,xy,xp,yq,yp,xq,pq,1.
# Use sympy exact polynomial coefficient elimination in Q(k).
# Sparse formal polynomials with integer coefficients.
def add(*vs):
    r={}
    for v in vs:
        for m,c in v.items():r[m]=r.get(m,0)+c
    return {m:c for m,c in r.items() if c}
def neg(v):return {m:-c for m,c in v.items()}
def mulp(*vs):
    r={():1}
    for v in vs:
        w={}
        for m,c in r.items():
            for n,d in v.items():
                k=tuple(sorted(m+n));w[k]=w.get(k,0)+c*d
        r={m:c for m,c in w.items() if c}
    return r
def var(s):return {(s,):1}
k,x,y,p,q,A,C,D,H=map(var,'k x y p q A C D H'.split())
B=add(mulp(k,C),neg(mulp(A,k,k)))
E=mulp(k,H);G=mulp(k,D)
T=add(mulp(A,x,x),mulp(B,y,y),mulp(C,x,y),mulp(D,x,p),mulp(E,y,q),mulp(G,y,p),mulp(H,x,q))
L=add(mulp(A,x),mulp(add(C,neg(mulp(A,k))),y),mulp(D,p),mulp(H,q))
F0=add(x,mulp(k,y))
assert T==mulp(F0,L)
def sub(v,name,value):
    r={}
    for m,c in v.items():
        w={():c}
        for a in m:w=mulp(w,value if a==name else var(a))
        r=add(r,w)
    return r
assert sub(T,'x',neg(mulp(k,y)))=={}
L2=sub(sub(sub(L,'C',mulp({():2},A,k)),'D',{}),'H',{})
assert L2==mulp(A,F0)

# Algebraic phase independence: normalized A^2/65, B^2/65
# valuations at U,V are (1,1),(1,-1); determinant -2.
assert 1*(-1)-1*1==-2
out=dict(original="u_n=68Re(A^n)+8Re(B^n)-2Im(B^n)+n",
    prior_sha256=sha256(src.read_bytes()).hexdigest(),
    original_order=6,orbital_order=4,squared_order=9,thresholded_order=10,
    inclination_embedding=["P=(x,y,0)","Q=(v,w*cos(I),w*sin(I))"],
    exact_projection="2*(P+Q)_x=S(n)",
    at_zero_transverse_distance="norm((P+Q)_perp)>28*65^(n/2), for every inclination I",
    rigidity="Any real nonnegative torus trigonometric polynomial supported on the nine frequencies of S^2 and vanishing on the entire projected zero curve is a nonnegative scalar multiple of S^2.",
    consequence="Within this class of uniform geometric certificates all nine dominant frequencies are indispensable; adding a nonzero lower exponential threshold needs a tenth root. This does not rule out other order-nine constructions.",
    actual_spatial_controls=controls,actual_near_zero_controls=conditional,symbolic_factorization_checks=3,
    lower_bound_increased=False,upper_bound_found=False,lean_verified=False,
    proof=[
    "The image motivates two circular planes with common node axis x and inclination I. Set x+iy=34 A^n,v+iw=(4+i)B^n, R=65^(n/2). Embed P=(x,y,0), Q=(v,w cos I,w sin I). Both norms are preserved, and twice their sum projected on the node axis is exactly S(n). The transverse squared norm is y^2+w^2+2yw cos I >= (|y|-|w|)^2. At a hypothetical zero |x+v|=n/2, |v|<=sqrt17 R, n<R, so |x|<5R and |y|>33R, |w|<5R. Thus the transverse norm exceeds28R at every inclination. The projected conjunction is not a three-dimensional collision, even after shifting by n/2 along x. Tilting alone cannot force an independent small transverse observation. Exact rational inclinations and cross-product identities are checked on actual orbits; the conditional bound follows by the displayed inequalities.",
    "For the positivity reduction rotate the phase of B by the fixed argument of (4+i). The normalized S is then 68 cos(theta)+sqrt68 cos(psi)=68*(x+k*y), where x=cos(theta),y=cos(psi),p=sin(theta),q=sin(psi),k=sqrt17/34. The nine frequencies of the square are (0,0),(+/-2,0),(0,+/-2),(+/-1,+/-1). Every real trigonometric polynomial supported there has unique representation A*x^2+B*y^2+C*x*y+D*x*p+E*y*q+G*y*p+H*x*q+J*p*q+K, using sine-square identities. If it vanishes on the curve x=-k*y, take any -1<y<1 and all four independent signs of p,q, both nonzero. Summing and subtracting the four values gives J=0,G=kD,E=kH,K=0,B=kC-k^2 A. Thus T=(x+k*y)*(A*x+(C-kA)*y+D*p+H*q).",
    "If T is nonnegative on the whole torus then its second factor must vanish at every point of the zero curve with |y|<1: the first factor changes sign transversely there because p!=0. At x=-ky the second factor is (C-2kA)y+D*p+H*q; independent sine signs imply D=H=0 and C=2kA. Therefore T=A*(x+k*y)^2, A>=0. Every nonzero such T has all nine frequencies because k>0. This rules out deleting a dominant frequency while keeping nonnegativity and vanishing on the complete zero curve within the stated support. It does not rule out all other recurrence transformations. In particular it does not assert that a certificate valid only on the integer orbit must vanish on the entire curve, absent an independent argument.",
    "The actual normalized phases have dense joint orbit: for the even subsequence the valuations of A^2/65 and B^2/65 at U=2-i and V=3+2i are (1,1) and (1,-1). A multiplicative relation with a root of unity forces both exponents zero. Kronecker density persists on the fixed gate. Consequently a strictly negative value of a continuous dominant trigonometric polynomial on an open torus region precludes eventual positivity. Subtracting a positive constant from the normalized square (absorbing the threshold in the dominant real root) produces just such a negative open region. The actual lower-scale threshold requires a separate tenth root.",
    "No new root lifting or candidate index scan. The rigidity is a proof about a specific class of positivity constructions, not an effective lower bound on |S|. No upper index bound follows. No Lean formalization."
    ],elapsed_seconds=perf_counter()-start)
Path(__file__).with_name('report.json').write_text(json.dumps(out,indent=2))
print(json.dumps({k:v for k,v in out.items() if k!='proof'},indent=2),flush=True)


