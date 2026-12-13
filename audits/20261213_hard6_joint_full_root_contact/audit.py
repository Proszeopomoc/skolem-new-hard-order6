"""Full 2/3/7 root rationality and joint 2730-adic contact criterion.
Original hard6 unchanged. Exact modular arithmetic and symbolic proof.
"""
from pathlib import Path
from math import gcd
from hashlib import sha256
from time import perf_counter
import json,sys
sys.set_int_max_str_digits(100000)
P=Path(__file__).resolve().parents[1]
src=P/'20261213_hard6_geometry_padic_equivalence'/'report.json'
prior=json.loads(src.read_text())
r=int(prior['least_candidate']);M=int(prior['combined_period'])
N=2**34062
assert N<=r<M and r%48==4
def mul(a,b,m=None):
    x,y=a;z,w=b;t=(x*z-y*w,x*w+y*z)
    return t if m is None else tuple(v%m for v in t)
def pw(a,n,m=None):
    q=(1,0)
    while n:
        if n&1:q=mul(q,a,m)
        a=mul(a,a,m);n//=2
    return q
def conj(a):return a[0],-a[1]
def F(n,m=None):
    a,b=pw((8,1),n,m);z,w=pw((-4,7),n,m)
    x=68*a+8*z-2*w+n
    return x if m is None else x%m
def vp(x,p,cap):
    if not x:return cap
    j=0
    while j<cap and x%p==0:x//=p;j+=1
    return j
A=(8,1);B=(-4,7);roots=[A,conj(A),B,conj(B)]
locs=[(5,2),(5,3),(13,5),(13,8)]
assert [[int((a+b*i)%p==0) for a,b in roots] for p,i in locs]==[[1,0,1,0],[0,1,0,1],[1,0,0,1],[0,1,1,0]]
# p=2: on 4+16Z2 all integral n have untwisted powers.
assert all(pw(z,16,4)==(1,0) for z in roots)
# p=3: Teichmuller root zeta mod3, order eight, zeta^2=i.
z=(2,1)
assert pw(z,2,3)==(0,1)
assert pw(z,4,3)==(2,0) and pw(z,8,3)==(1,0)
assert [pw(z,j,3) for j in (1,3,1,3)]==[tuple(x%3 for x in a) for a in roots]
units=[(1,0),(0,1),(-1,0),(0,-1)]
twists=[]
for m in range(4,48,6):
    k=(4-m)//2
    a,b=mul(pw(A,m,48),units[k%4],48)
    c,d=mul(pw(B,m,48),units[k%4],48)
    twists.append(dict(m_mod48=m,twist_exponent=k%4,residue=(68*a+8*c-2*d+m)%48))
assert [x['m_mod48'] for x in twists if x['residue']==0]==[4]
# p=2,3 modular gate exactly.
assert all(pw(z,48,48)==(1,0) for z in roots)
assert [j for j in range(48) if F(j,48)==0]==[4]
# Full and split roots share the previously computed CRT representative.
ps=(2,3,5,7,13);base=2730;K=732
assert base==2*3*5*7*13
assert base**K and M%base**K==0
R=r%base**K
assert 0<R<base**K
for p in ps:assert F(r,p**K)==0
# q(n)=ceil(4n/15)+1 suffices:
assert base**8>65**15 and base>77
t0=perf_counter();checks=0;rows=[]
for n in range(4,4097,48):
    u=F(n);radius=65**(n//2)
    assert abs(u)<77*radius
    k=(4*n+14)//15+1
    assert k<=n and base**k>77*radius
    j=min(k,K)
    contacts=[vp((n-R)%(p**j),p,j) for p in ps]
    # At split primes nonunit part vanishes modulo p^j since j<=n.
    # At full primes the linear dominance isometry yields same valuations.
    for p,v in zip(ps,contacts):
        assert vp(u,p,j)==v
        checks+=1
    product=1
    for p,v in zip(ps,contacts):product*=p**v
    assert u%product==0
    assert (u==0 or product<=abs(u))
    if k<=K:assert (all(v>=k for v in contacts))==(u==0)
    rows.append(dict(n=n,threshold=k,capped_contacts=contacts))
    checks+=3
# Exact mixed-radix root prefix.
digits=[];v=R
for _ in range(K):
    v,d=divmod(v,base);digits.append(d)
assert v==0
nz=[j for j,d in enumerate(digits) if d]
assert nz
runs=[b-a-1 for a,b in zip(nz,nz[1:])]
prefix=0;q=1;gate_prefixes=qualifying=0
for j,d in enumerate(digits):
    if d and prefix>=4 and prefix%48==4:
        gate_prefixes+=1
        if j>=(4*prefix+14)//15+1:
            assert j==prefix
            qualifying+=1
    prefix+=q*d;q*=base
assert prefix==R and qualifying==0
out=dict(original="u_n=68Re(A^n)+8Re(B^n)-2Im(B^n)+n",
    prior_report_sha256=sha256(src.read_bytes()).hexdigest(),
    gamma7_report_sha256=sha256((P/'20261213_hard6_gamma7_rational_twists'/'report.json').read_bytes()).hexdigest(),
    full_root_rationality_equivalence=[2,3,7],p3_twist_certificates=twists,
    mixed_base=base,precision=K,root_residue=str(R),
    sufficient_contact_threshold="ceil(4*n/15)+1",
    exact_zero_equivalence="On n=4 mod48, n>=4, F(n)=0 iff n congruent rho modulo 2730^(ceil(4*n/15)+1)",
    contact_dichotomy="common contact order < ceil(4*n/15)+1 or exactly n",
    nonzero_weighted_contact_bound="product of p^min(v_p(n-root_p),n) over p=2,3,5,7,13 divides F(n); if F(n)!=0, product <= abs(F(n)) <77*65^(n/2)",
    digit_statistics=dict(nonzero_digits=len(nz),longest_internal_zero_block=max(runs,default=0),trailing_zeros=K-1-nz[-1],gate_prefixes=gate_prefixes,threshold_crossings=qualifying),
    exact_checks=checks,gate_indices=len(rows),controls=rows,
    upper_bound_found=False,lean_verified=False,elapsed_seconds=perf_counter()-t0,
    proof=[
    "For p=2,3,7 let gamma_p denote the unique full interpolation root in n coordinates, with n=4+48t, t in Z_p. The rational-denominator exclusion in the previous gamma7 audit extends verbatim: for rational x=h/d, each interpolated power X_j has X_j^(48d)=z_j^(48h). The equation forces d supported on 5,13 by valuations outside those primes. If d>1 use cyclotomic K=Q(zeta_(48d)) and a prime over 5 (when 13 divides d) or over 13 (otherwise); its ramification index is not divisible by d, so X_j cannot belong to K. In the Galois splitting field each X_j has zero trace to K because it transforms by a nontrivial character. Tracing the equation gives x=0, contradiction. Thus every rational full root is integral.",
    "At p=2, an integral x in the interpolation domain satisfies x=4 mod16. The four z_j^16 are 1 mod4. For gate integers n_j tending to x in Z2, n_j-x is divisible by16 and tends to zero p-adically. The powers z_j^(n_j-x) tend to one by the binomial theorem in 1+4 Z2[i], including negative exponents via inversion. Hence the analytic extension at x is the untwisted original exponential sum, with negative integer powers allowed. Nonpositive x cannot be a zero: x=0,-1 are outside 4 mod16, and for x=-j with j>=2, the absolute value of the exponential sum is <77*65^(-j/2)<j. A positive root of F is on the gate by the previous mod48 certificate.",
    "At p=3, the four Teichmuller units in Q3(i) are zeta,zeta^3,zeta,zeta^3 where zeta mod3=2+i, zeta^2=i. For integral x=m in the domain m=4 mod3, interpolation twists each power by its Teichmuller unit to the power 4-m. If k=4-m is odd, the automorphism zeta->zeta^5 fixing i negates all four terms, forcing m=0, outside the domain. If k even, the twists are i^(k/2) for A,B and the conjugate for their conjugates. Negative m=-j, j>=2 are excluded by the same complex norm bound; m=0,-1 outside the domain. For positive m=4 mod6 the exact eight-class table modulo48 leaves only m=4 mod48, where twists are one. Thus gamma3 is rational iff the original sequence has a positive integer zero. Together with the previous gamma7 argument this gives the three-way equivalence. There is no claim of irrationality.",
    "Let rho be the compatible CRT root in the inverse limit Z/2730^k Z, whose components are gamma2,gamma3,alpha5,gamma7,alpha13. At every n on the gate the full interpolation isometries imply v_p(F(n))=v_p(n-gamma_p) for p=2,3,7 (infinity for zero). At p=5,13 the nonunit terms are divisible by p^n, so min(v_p(F(n)),n)=min(v_p(n-alpha_p),n). Consequently the product of p^min(v_p(n-root_p),n) divides F(n) and for nonzero F it is bounded by the geometric norm bound. This joint inequality is exact, with no assumption that components are statistically independent.",
    "For n>=4 set k=ceil(4n/15)+1<=n. Since 2730^8>65^15 and 2730>77, 2730^k>77*65^(n/2)>abs(F(n)). If n matches rho through k digits in base2730, F(n) is divisible by 2730^k, hence F(n)=0. Conversely an actual zero agrees with the full roots at all precisions, and with alpha5 and alpha13 to exact orders n+1 and n respectively. The common contact order is therefore n exactly. This proves the claimed dichotomy and reduces the threshold from the earlier single-prime sufficient bound ceil(5n/6)+2 to ceil(4n/15)+1 in the joint base. Neither root equality across different p-adic fields nor a real distance between them is assumed.",
    "The mixed-base prefix to 732 digits is obtained from the prior CRT certificate; it is independently checked modulo all five prime powers. The digit data are finite observations. No theorem excluding sufficiently long future digit gaps is supplied by the common contact criterion."
    ],limitations="The simultaneous root condition is an exact equivalence, not proof of a global upper bound. Rationality equivalence is not a proof of irrationality. The split components differ from an actual zero by finite contact even at a genuine zero; their irrationality does not rule it out. Finite tests certify residue identities; new proofs not Lean verified. No novelty claim.")
Path(__file__).with_name('report.json').write_text(json.dumps(out,indent=2))
print(json.dumps({k:v for k,v in out.items() if k not in ('proof','controls','root_residue')},ensure_ascii=False),flush=True)

