"""Segre orbit and two-hyperplane resultant height bounds.
Exact Gaussian integer identities. No new assumption on original recurrence.
"""
from pathlib import Path
from itertools import combinations
from hashlib import sha256
from time import perf_counter
import json
Z=(0,0);ONE=(1,0);I=(0,1)
def add(a,b):return a[0]+b[0],a[1]+b[1]
def neg(a):return -a[0],-a[1]
def sub(a,b):return add(a,neg(b))
def mul(a,b):
    x,y=a;z,w=b;return x*z-y*w,x*w+y*z
def conj(a):return a[0],-a[1]
def norm(a):return a[0]**2+a[1]**2
def pw(a,n):
    r=ONE
    while n:
        if n&1:r=mul(a,r)
        a=mul(a,a);n//=2
    return r
def div_exact(a,b):
    q=mul(a,conj(b));d=norm(b)
    assert d and q[0]%d==q[1]%d==0
    return q[0]//d,q[1]//d
def sm(xs):
    r=Z
    for x in xs:r=add(r,x)
    return r
def det(a,b,c,d):return sub(mul(a,d),mul(b,c))
def minors(f,g):return [det(f[i],f[j],g[i],g[j]) for i,j in combinations(range(4),2)]
def resultant(f,g):
    # f=aXY+b+cX+dY. Eliminate X.
    a,b,c,d=f;A,B,C,D=g
    return (det(c,b,C,B),add(det(a,b,A,B),det(c,d,C,D)),det(a,d,A,D))
def swap(f):return f[0],f[1],f[3],f[2]
def inv(f):return conj(f[1]),conj(f[0]),conj(f[3]),conj(f[2])
def check_poly(poly,num,den,H2):
    if all(v==Z for v in poly):return False
    k=max(i for i,v in enumerate(poly) if v!=Z)
    assert k>=1
    assert sm(mul(poly[i],mul(pw(num,i),pw(den,k-i))) for i in range(k+1))==Z
    # Primitive Gaussian ratio (numerator and denominator coprime).
    # Rational-root theorem in Z[i]: denominator divides leading coeff.
    div_exact(poly[k],den)
    assert norm(den)<=norm(poly[k])<=16*H2**2
    return True
def eval_rel(f,coords):return sm(mul(a,b) for a,b in zip(f,coords))
def syz(i,j,x):
    f=[Z]*4;f[i]=x[j];f[j]=neg(x[i]);return tuple(f)
def combine(a,b):return tuple(add(x,y) for x,y in zip(a,b))
U=(2,-1);V=(3,2);A=(8,1);B=(-4,7)
assert mul(U,V)==A and mul(U,conj(V))==neg(B)
# Split-prime coprimality of U and conjugate U, V and conjugate V.
for p,w,i in [(5,U,2),(13,V,5)]:
    assert norm(w)==p and (w[0]+i*w[1])%p==0
    assert (w[0]-i*w[1])%p!=0
N=2**15561;L=2**15480
assert N>2+2*L
# If at most 3 coefficients nonzero, a valuation row isolates a unit.
# Rank-one matrix f=aXY+b+cX+dY: ab=cd.
# If a nonzero, a*f=(aY+c)(aX+d); otherwise cd=0 and f only one variable
# or nonzero constant. Thus a rank-one relation fixes X or Y as a ratio
# of two nonzero Gaussian coefficients, so 5^n<=H^2.
assert N>L
t0=perf_counter();pairs=polys=rank_one=real_checks=0;counts={}
for n in range(4,485,48):
    u,v=pw(U,n),pw(V,n);ub,vb=conj(u),conj(v)
    x=[pw(A,n),pw(conj(A),n),pw(B,n),pw(conj(B),n)]
    assert x==[mul(u,v),mul(ub,vb),mul(u,vb),mul(ub,v)]
    assert mul(x[0],x[1])==mul(x[2],x[3])==(65**n,0)
    # Simple low-support relations via X and Y (and their product).
    fx=(Z,neg(u),ub,Z);fy=(Z,neg(v),Z,vb)
    fxy=(ub, Z, Z,neg(u))  # Y*(ub X-u)
    gyx=(vb,Z,neg(v),Z)  # X*(vb Y-v)
    fs=[syz(i,j,x) for i,j in combinations(range(4),2)]
    fs += [fx,fy,fxy,gyx,combine(fx,fxy),combine(fy,gyx)]
    fs += [combine(fs[0],fs[5]),combine(fs[1],fs[4])]
    for f in fs:
        assert eval_rel(f,x)==Z and eval_rel(inv(f),x)==Z
        if all(m==Z for m in minors(f,inv(f))):
            h=combine(f,inv(f))
            if all(a==Z for a in h):
                h=tuple(mul(I,sub(a,b)) for a,b in zip(f,inv(f)))
            assert any(a!=Z for a in h) and inv(h)==h
            assert eval_rel(h,x)==Z
            assert max(map(norm,h))<=4*max(map(norm,f))
            real_checks+=1
        a,b,c,d=f
        if mul(a,b)==mul(c,d):
            H2=max(map(norm,f))
            assert 5**n<=H2
            rank_one+=1
    for f,g in combinations(fs,2):
        if all(m==Z for m in minors(f,g)):continue
        H2=max(map(norm,f+g))
        ry=resultant(f,g);rx=resultant(swap(f),swap(g))
        # Two identically-zero resultants would force all six minors zero.
        assert any(z!=Z for z in ry+rx)
        y_ok=check_poly(ry,v,vb,H2)
        x_ok=check_poly(rx,u,ub,H2)
        assert y_ok or x_ok
        assert 5**n<=16*H2**2
        k=str(int(x_ok))+str(int(y_ok));counts[k]=counts.get(k,0)+1
        pairs+=1;polys+=int(x_ok)+int(y_ok)
out=dict(original="u_n=68Re(A^n)+8Re(B^n)-2Im(B^n)+n",
    prior_source_sha256=sha256((Path(__file__).resolve().parents[1]/'20261213_hard6_schmidt_yu_height'/'report.json').read_bytes()).hexdigest(),
    tensor_identity="A^n*conj(A)^n=B^n*conj(B)^n=65^n",
    two_relation_height_bound="5^(n/2) <= 4 H^2; hence n < 2+2 log2 H for H>=1",
    rank_one_height_bound="5^(n/2) <= H",
    consequence="At n>=2^15561 at most one independent relation of height H<=2^(2^15480). Any such hyperplane is conjugation-swap invariant and admits coefficients (a,conj(a),b,conj(b)) of height <=2H, with |a|^2 != |b|^2.",
    tested_gate_indices=11,independent_pairs=pairs,nonzero_resultant_checks=polys,
    resultant_cases=counts,rank_one_controls=rank_one,real_invariance_controls=real_checks,
    elapsed_seconds=perf_counter()-t0,upper_bound_found=False,lean_verified=False,
    proof=[
    "For every even n put X=U^n/conj(U)^n and Y=V^n/conj(V)^n, where U=2-i and V=3+2i. Dividing the four roots in order A,conj(A),B,conj(B) by conj(A)^n gives (XY,1,X,Y). The fractions are primitive in Z[i] since each conjugate pair consists of distinct Gaussian primes. Their reduced denominator moduli are 5^(n/2) and 13^(n/2).",
    "Let f=aXY+b+cX+dY and g=AXY+B+CX+DY be independent linear relations in the four projective coordinates, with Gaussian integral coefficients of modulus <=H. Eliminate X by taking R_Y=(aY+c)(DY+B)-(AY+C)(dY+b), and analogously eliminate Y to get R_X. Both vanish at the point. If both polynomials are identically zero, their constants and leading coefficients force four of the six coefficient minors to vanish; the sum and difference of their middle coefficients force the other two to vanish (characteristic zero). Then the coefficient rows would be proportional, contradiction. Thus at least one polynomial of degree <=2 is nonzero. Its coefficients have moduli <=4H^2. The Gaussian rational-root theorem forces the primitive denominator of its root to divide its leading nonzero coefficient. Consequently 5^(n/2)<=4H^2. Taking log2 gives n<2+2 log2 H (log2 5>2). This proves the bound for all even positive n, not just finite controls.",
    "If the matrix of a single bilinear relation has determinant zero, ab=cd. When a!=0, af=(aY+c)(aX+d). A vanishing factor fixes X or Y as a Gaussian ratio with denominator modulus <=H. If a=0, cd=0 and the same result follows from a one-variable linear equation, or a nonzero constant cannot vanish. Thus 5^(n/2)<=H. This eliminates low-height rank-one coefficient matrices.",
    "Conjugation on coordinates swaps A with conjugate(A) and B with conjugate(B). If a relation f has a conjugate-swapped relation independent of it, the two-relation height bound applies with the same H. Otherwise their span is invariant, and one of f+Jf or i(f-Jf) is a nonzero invariant integral vector of height <=2H. Its coefficients have the form (a,conj(a),b,conj(b)). For such a row the determinant is |a|^2-|b|^2. At the specified n and H, the rank-one bound excludes zero determinant even with height doubled. Exact comparisons use log2 H<=2^15480 and n>=2^15561; H itself is never expanded.",
    "The results rule out intersections of two bounded-height hyperplanes and rank-one hyperplanes in the specified tail, without Yu. They do not prove that the exceptional subspaces from Schmidt are contained in two bounded-height hyperplanes, nor that their actual heights are bounded. Even a single rank-two real hyperplane can intersect the continuous phase torus; the remaining exact orbit-membership problem is not resolved."
    ],
    external_context="Evertse-Ferretti, Annals of Mathematics 177 (2013), quantitative Subspace Theorem and interval result, https://annals.math.princeton.edu/2013/177-2/p04. Bounds on number and height intervals do not give an absolute height cap for every exceptional solution.",
    limitations="This is a structural and conditional elimination result, not an upper bound on the index of a zero. The low-height condition remains unproved for the exceptional hyperplanes. The previous Yu argument, if invoked, already excludes all relations under the same cap; the new elementary result independently treats two relations or rank-one matrices and isolates the obstruction in the general geometry. No Lean verification or novelty claim.")
Path(__file__).with_name('report.json').write_text(json.dumps(out,indent=2))
print(json.dumps({k:v for k,v in out.items() if k not in ('proof','external_context')},ensure_ascii=False),flush=True)

