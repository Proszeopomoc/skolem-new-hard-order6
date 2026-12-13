"""Triangle and inverse-matrix bounds; exact affine lattice readout.
No external logarithmic theorem required. Original hard6 unchanged.
"""
from pathlib import Path
from math import gcd,isqrt,log2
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
    d=norm(b);x,y=mul(a,conj(b))
    assert d and x%d==y%d==0
    return x//d,y//d
def sm(xs):
    r=Z
    for z in xs:r=add(r,z)
    return r
def syz(i,j,x):
    f=[Z]*4;f[i]=x[j];f[j]=neg(x[i]);return tuple(f)
def combine(a,b):return tuple(add(x,y) for x,y in zip(a,b))
def inv(f):return conj(f[1]),conj(f[0]),conj(f[3]),conj(f[2])
U=(2,-1);V=(3,2);A=(8,1);B=(-4,7)
assert mul(U,V)==A and mul(U,conj(V))==neg(B)
for p,z,i in [(5,U,2),(13,V,5)]:
    assert norm(z)==p and (z[0]+i*z[1])%p==0
    assert (z[0]-i*z[1])%p!=0
N=2**15561;L=2**15480
assert N>2+2*L
assert 13>2*5
# n>=10 even: 2*39*5^(n/2)<13^(n/2).
assert 78**2*5**10<13**10
# Weighted C=34u+(4-i)ubar has length strictly between 29|u| and 39|u|.
assert norm((4,-1))<25
t0=perf_counter();rels=nonzero=degenerate=invtests=affine=0;survivors=[];filters=0
for n in range(4,4097,48):
    u,v=pw(U,n),pw(V,n);ub,vb=conj(u),conj(v)
    x=[mul(u,v),mul(ub,vb),mul(u,vb),mul(ub,v)]
    assert gcd(*v)==gcd(*u)==1
    assert norm(u)==5**n and norm(v)==13**n
    fs=[syz(i,j,x) for i,j in combinations(range(4),2)]
    fs += [combine(fs[0],fs[5]),combine(fs[1],fs[4])]
    # Conjugation-invariant relations; order (A, Abar, B, Bbar).
    for f in list(fs):
        j=inv(f);g=combine(f,j)
        if all(z==Z for z in g):g=tuple(mul(I,sub(a,b)) for a,b in zip(f,j))
        assert inv(g)==g and any(z!=Z for z in g)
        fs.append(g)
    for f in fs:
        a,d,b,c=f
        H2=max(map(norm,f));assert H2
        C=add(mul(a,u),mul(c,ub));E=add(mul(b,u),mul(d,ub))
        assert add(mul(C,v),mul(E,vb))==Z
        det=sub(mul(a,d),mul(b,c))
        if C!=Z:
            k=div_exact(C,vb)
            assert k!=Z and E==neg(mul(k,v))
            assert 13**n<=norm(C)<=4*H2*5**n
            nonzero+=1
        else:
            assert E==Z and det==Z
            assert H2>=5**n
            degenerate+=1
        # Both equations for inverse even if det is zero.
        assert sub(mul(d,C),mul(c,E))==mul(det,u)
        assert sub(mul(a,E),mul(b,C))==mul(det,ub)
        if det!=Z:
            assert div_exact(sub(mul(d,C),mul(c,E)),det)==u
            assert div_exact(sub(mul(a,E),mul(b,C)),det)==ub
            invtests+=1
        if inv(f)==f and C!=Z:assert k[0]==0
        assert 13**n<=4*H2*5**n
        rels+=1
    # Inhomogeneous original relation, grouped by the larger orbit.
    C=add(mul((34,0),u),mul((4,-1),ub))
    W=mul(C,v);s=2*W[0]
    assert s==68*x[0][0]+8*x[2][0]-2*x[2][1]
    assert 29**2*5**n<norm(C)<39**2*5**n
    assert norm(W)==norm(C)*13**n
    # Given target S=-n, solve v*C=-n/2+i*T by exact modular inverse.
    k=n//2;a,b=v;M=13**n
    assert gcd(a,M)==1
    J=b*pow(a,-1,M)%M;assert (J*J+1)%M==0
    T=(-k*J)%M
    if 2*T>M:T-=M
    Cstar=div_exact((-k,T),v)
    assert mul(Cstar,v)==(-k,T)
    # Every other solution is Cstar+i*conj(v)*j.
    # This representative minimizes length exactly.
    for j in (-2,-1,1,2):
        alt=add(Cstar,mul((0,j),vb))
        assert mul(alt,v)==(-k,T+j*M)
        assert norm(alt)>norm(Cstar)
    affine+=5
    if n>=10:
        assert 4*39**2*5**n<13**n
        # Annulus test on the unique possible point for original zero.
        if 29**2*5**n<norm(Cstar)<39**2*5**n:
            survivors.append(n)
            assert Cstar!=C
        else:filters+=1
        # Independent check of equivalence, synthetic target = actual S.
        # Tactual is centered and exactly recovers the known point.
        Tactual=(W[0]*J)%M
        if 2*Tactual>M:Tactual-=M
        assert 2*abs(W[1])<M
        assert Tactual==W[1] and div_exact((W[0],Tactual),v)==C
        affine+=2
out=dict(original="u_n=68Re(A^n)+8Re(B^n)-2Im(B^n)+n",
    prior_report_sha256=sha256((Path(__file__).resolve().parents[1]/'20261213_hard6_segre_resultant_height'/'report.json').read_bytes()).hexdigest(),
    uniform_homogeneous_height_bound="4 H^2 5^n >= 13^n",
    height_log2_lower_rate=log2(13/5)/2,
    fixed_height_index_bound="n <= 2*log(2H)/log(13/5)",
    all_small_hyperplanes_excluded_conditionally=True,
    homogeneous_relation_controls=rels,nonzero_quotient_controls=nonzero,zero_quotient_controls=degenerate,
    exact_inverse_controls=invtests,
    affine_lattice_identity="Cstar=(-n/2+i*T)/V^n, T=centered(-n/2*Im(V^n)*Re(V^n)^(-1) mod 13^n)",
    affine_uniqueness_start_even_n=10,
    triangle_annulus="29^2*5^n < norm(Cstar) < 39^2*5^n",
    affine_controls=affine,annulus_tested=filters+len(survivors),annulus_excluded=filters,annulus_survivors=survivors,
    elapsed_seconds=perf_counter()-t0,upper_bound_found=False,lean_verified=False,
    proof=[
    "For every even positive n write u=U^n, v=V^n. The roots have order (uv,ubar*vbar,u*vbar,ubar*v). A nonzero Gaussian integral row (a,d,b,c) of height H gives C*v+E*vbar=0, C=a*u+c*ubar, E=b*u+d*ubar. Because v and vbar are coprime, C=k*vbar and E=-k*v for Gaussian integral k. If k!=0, 13^(n/2)<=|C|<=2H*5^(n/2) by the triangle inequality. If k=0, both C and E vanish. At least one of the two coefficient pairs is nonzero, and coprimality of u and ubar forces its coefficient modulus >=5^(n/2). Since 5^n>=13^(n/2), the same uniform lower bound follows. Thus every homogeneous hyperplane containing the orbit point has H>=0.5*(13/5)^(n/2). No p-adic logarithm theorem or subspace theorem is needed for this lemma.",
    "Matrix [[a,c],[b,d]] maps (u,ubar) to (C,E). The adjugate gives det*u=d*C-c*E and det*ubar=a*E-b*C. If invertible, this is exact recovery. For a conjugation-invariant row d=conj(a), c=conj(b), E=conj(C) and k is purely imaginary Gaussian integral; determinant is |a|^2-|b|^2. The real-linear map z->a*z+c*conj(z) has singular values |a|+|c| and abs(|a|-|c|) by aligning input and output phases. These bounds are just triangle and reverse triangle inequalities. They do not upper-bound H independently of n.",
    "At a hypothetical original zero use C=34u+(4-i)*ubar, so S=2Re(C*v)=-n. Norm bounds (34-sqrt17)|u|<=|C|<=(34+sqrt17)|u| imply the looser strict annulus 29|u|<|C|<39|u|. Write v=a+ib, primitive coordinates, M=13^n, J=b/a mod M. Then J^2=-1 mod M. Gaussian division by v of -n/2+i*T is possible iff T=-n/2*J mod M. Centering T yields unique minimum-norm Gaussian integer solution Cstar to Re(v*C)=-n/2. All solutions differ by integer multiples of i*vbar, length step sqrt(M). Since 78*5^(n/2)<13^(n/2) for even n>=10, at most one solution is in the disk radius 39*5^(n/2). Thus a zero implies C=Cstar; the exact equality is also sufficient. Annulus filtering tests a necessary condition, not the equality. No assumption about rational optical distances is introduced.",
    "The lower-index certificate excludes n<N=2^15561. The elementary relation bound excludes any homogeneous relation of height H<=2^(2^15480) at such indices, because n<2+2log2(H)<=2+2^15481<N. But Schmidt only gives finitely many exceptional subspaces, not this height cap. The affine equation includes n and is not a homogeneous relation of bounded coefficients. The new triangle/lattice readout does not bound its unique centered residue as a function of n for all n."
    ],limitations="No effective upper index bound. The height theorem is a lower bound, not a proof of an absolute upper bound on exceptional subspace coefficients. The affine annulus checks are finite; the exact lattice uniqueness is global for even n>=10. Original recurrence unchanged. No Lean verification or novelty claim.")
Path(__file__).with_name('report.json').write_text(json.dumps(out,indent=2))
print(json.dumps({k:v for k,v in out.items() if k!='proof'},ensure_ascii=False),flush=True)

