"""Specialized Schmidt-Schlickewei reduction with explicit Yu hyperplane bound.
All arithmetic controls exact. External theorem of Yu (1999) used with its hypotheses.
Original hard6 unchanged; no effective height cap for exceptional subspaces assumed.
"""
from pathlib import Path
from itertools import combinations
from hashlib import sha256
from time import perf_counter
import json,sys
sys.set_int_max_str_digits(100000)
P=Path(__file__).resolve().parents[1]
src=P/'20261213_hard6_reflection_contact'/'report.json'
old=json.loads(src.read_text())
r=int(old['least_candidate']);M=int(old['combined_period'])
N=2**15561
assert N<=r<M and r%48==4 and r%5==4 and r%13==6
def mul(a,b,m=None):
    x,y=a;z,w=b;t=(x*z-y*w,x*w+y*z)
    return t if m is None else (t[0]%m,t[1]%m)
def conj(a):return a[0],-a[1]
def pw(a,n,m=None):
    v=(1,0)
    while n:
        if n&1:v=mul(v,a,m)
        a=mul(a,a,m);n//=2
    return v
def norm(a):return a[0]**2+a[1]**2
U=(2,-1);V=(3,2);A=(8,1);B=(-4,7)
assert mul(U,V)==A and mul(U,conj(V))==(-B[0],-B[1])
roots=[A,conj(A),B,conj(B)]
locs=[(5,2),(5,3),(13,5),(13,8)]
mat=[[int((a+b*i)%p==0) for a,b in roots] for p,i in locs]
assert mat==[[1,0,1,0],[0,1,0,1],[1,0,0,1],[0,1,1,0]]
assert [norm(z) for z in roots]==[65]*4
assert all(0 in row for row in mat)
sparse=[]
for k in (1,2,3):
    for ids in combinations(range(4),k):
        loc=next(i for i,row in enumerate(mat) if sum(row[j]==0 for j in ids)==1)
        sparse.append(dict(support=list(ids),prime_row=loc))
assert len(sparse)==14
# Yu 1999, p.337: K=Q(i) contains zeta4, p=5 or 13 split e=f=1.
# Two p-adic units, B=n>=4; log p>1, log(e^5*4)<7.
K=19*4800**3*13*7
C=10**16
assert 9*K+2<C
# H=max ordinary modulus of nonzero Gaussian integral coefficients.
# Upper bound on log2 H sufficient for closing the proof.
Hlog=2**15480
assert C*(1+Hlog)*15561<N
# For n>=4, n/log2(n) increasing. All hypothetical zero indices >=N.
# Exact height product: choose relative norms, complex |.|^2,
# finite Norm(prime)^-v. Hrel=65^n; product=|S|^2/65^n.
# At S=-n, n^4<65^n for all n>=4 (induction).
assert 4**4<65**4 and 5**4<65*4**4
t0=perf_counter();checks=0
coeffs=[(34,0),(34,0),(4,1),(4,-1)]
for n in range(4,4097,48):
    xs=[pw(z,n) for z in roots]
    assert all(norm(z)==65**n for z in xs)
    terms=[mul(c,x) for c,x in zip(coeffs,xs)]
    s=(sum(a for a,b in terms),sum(b for a,b in terms))
    assert s[1]==0 and s[0]==68*xs[0][0]+8*xs[2][0]-2*xs[2][1]
    for row,(p,i) in zip(mat,locs):
        assert [int((a+b*i)%p==0) for a,b in xs]==row
        checks+=1
    assert n**4<65**n
    checks+=3
# Exact exclusions of proper subsums on the previously certified progression.
vals=[]
for q in [2**8,3**5,7**4]:
    assert M%q==0
    assert all(pw(z,M,q)==(1,0) for z in roots)
    vals.append((str(q),[mul(c,pw(z,r,q),q) for c,z in zip(coeffs,roots)]+[(r%q,0)],q))
for p,i0 in [(5,2),(13,5)]:
    k=5;q=p**k
    assert M%(p**(k-1)*(p-1))==0 and M%q==0 and r>=k
    i=i0;m=p
    for _ in range(1,k):
        i=next(i+t*m for t in range(p) if ((i+t*m)**2+1)%(m*p)==0)
        m*=p
    assert i*i%q==q-1
    for j in [i,(-i)%q]:
        row=[(((a+b*j)%q)*pow((x+y*j)%q,r,q)%q,0) for (a,b),(x,y) in zip(coeffs,roots)]+[(r%q,0)]
        vals.append((f'{p}^{k},i={j}',row,q))
sub=[]
for mask in range(1,31):
    evidence=None
    for name,row,q in vals:
        total=(sum(row[j][0] for j in range(5) if mask>>j&1)%q,sum(row[j][1] for j in range(5) if mask>>j&1)%q)
        if total!=(0,0):evidence=dict(modulus=name,residue=total);break
    sub.append(dict(mask=mask,excluded=evidence is not None,evidence=evidence))
for name,row,q in vals:
    assert sum(a for a,b in row)%q==sum(b for a,b in row)%q==0
out=dict(original="u_n=68Re(A^n)+8Re(B^n)-2Im(B^n)+n",
    prior_report_sha256=sha256(src.read_bytes()).hexdigest(),
    valuation_matrix=mat,sparse_support_controls=len(sparse),
    sparse_relation_height_lower="H >= 5^(n/2) for support <=3",
    yu_constant_majorant=K,uniform_hyperplane_constant=C,
    hyperplane_necessary_inequality="n <= 10^16*(1+log_2 H)*log_2 n (n>=4)",
    sufficient_exceptional_hyperplane_height_cap="H <= 2^(2^15480)",
    conditional_tail_exclusion=True,
    subspace_inequality="product |L_v,j(x)|_v = |S_n|^2/65^n < H_relative(x)^(-1/2) at any zero n>=4",
    proper_subsums_excluded=sum(x['excluded'] for x in sub),proper_subsum_total=len(sub),proper_subsum_controls=sub,
    exact_power_controls=checks,elapsed_seconds=perf_counter()-t0,
    upper_bound_found=False,lean_verified=False,
    proof=[
    "For any relation sum c_j root_j^n=0 with nonzero Gaussian integral coefficient vector, let H=max |c_j|>=1. Every support of size at most three has a valuation row with exactly one unit root. The coefficient of that root is divisible by the corresponding prime to exponent n, so H>=5^(n/2).",
    "For full support, use the prime U above 5. The two nonunit terms are divisible by U^n; the unit roots are conjugate(A), conjugate(B). If n<=2 log H/log5, the claimed bound is immediate. Otherwise all coefficient valuations are <n. The two unit coefficients must have equal valuation t, since otherwise the unique minimum valuation of the four terms precludes a zero. Their two-term sum is nonzero: if it were zero, the distinct root prime supports at V or conjugate(V) would force a coefficient to have modulus >=5^(n/2), impossible. Divide by one unit term to obtain Xi=alpha^n*gamma-1 nonzero, both alpha and gamma local units, with valuation at least n-t. Here alpha is the ratio of the two unit roots, gamma is minus the coefficient ratio. Absolute logarithmic heights satisfy h(alpha)<=log(13)<3 and h(gamma)<=2 log H. These follow from the standard height inequality for quotients of Gaussian integers. In Q(i), zeta4 belongs to the field and e=f=1. The Yu 1999 explicit bound on p.337 applies with l=2, d=2, p=5, h1<=3, h2<=3(1+log H), B=n. Its constant is below K=19*4800^3*13*7. Therefore n<=2 log H/log5 +9K*(1+log H)*log n <= 10^16*(1+log2 H)*log2 n. This includes sparse support and the earlier trivial case.",
    "For a vector x of the four root powers, the relative projective height Hrel=65^n: at the complex place the maximum squared modulus is 65^n; at every finite place the maximum is 1, by the distinct prime supports. Choose the linear forms at the complex place as S=sum original coefficients*x_j and the other three coordinates; these are linearly independent. At all four split places take coordinate forms. Their product under relative absolute values is |S|^2/65^n, since the four coordinate norms cancel the original product via the product formula. At a hypothetical zero S=-n, the product is < Hrel^(-1/2) by n^4<65^n. The S-arithmetic Subspace Theorem puts these x in finitely many proper K-linear subspaces, each contained in a hyperplane with Gaussian integer coefficients. The theorem does not bound their heights. IF each such subspace has a containing hyperplane of height H<=2^(2^15480), the explicit inequality contradicts n>=2^15561; the integer comparison is certified. This conditional height cap is not proved.",
    "For each proper nonempty subset of the five original terms, modular evidence in the report excludes cancellation if a nonzero residue is found. At 2,3,7 the roots have periods dividing M at the tested moduli. At split primes 5,13, a root is either a unit with exponent period dividing M, or is zero at the required precision since n>=r>=5. Thus the residues hold for every possible original zero. Exclusions do not prove the full five-term equation impossible. Yu requires two terms after factoring a unit; the remaining n term prevents direct application to the original recurrence."
    ],
    sources=["https://matwbn.icm.edu.pl/ksiazki/aa/aa89/aa8944.pdf (Yu 1999, p.337 and Theorem 1)","https://theoretics.episciences.org/17020/pdf (Bacik 2025, Theorem 3.2)","https://doi.org/10.1017/CBO9780511542879.009","https://doi.org/10.1007/s40993-025-00692-0"],
    limitations="The explicit hyperplane inequality is conditional on the published Yu theorem, whose hypotheses are verified, not Lean formalized. The required height cap for the Schmidt exceptional subspaces is not established by the quantitative bound on their number. No global upper index bound, no novelty claim.")
Path(__file__).with_name('report.json').write_text(json.dumps(out,indent=2))
print(json.dumps({k:v for k,v in out.items() if k not in ('proof','proper_subsum_controls','sources')},ensure_ascii=False),flush=True)

