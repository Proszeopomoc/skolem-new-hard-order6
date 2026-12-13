"""Cross-audit: Ptolemy/Heron redundancy, single-prime exact zero criterion.
Original hard6 unchanged; no claim of an effective global upper bound.
"""
from pathlib import Path
from math import gcd
from hashlib import sha256
from time import perf_counter
from flint import fmpz
import sys,json
sys.set_int_max_str_digits(100000)
P=Path(__file__).resolve().parents[1]
src=P/'20261213_hard6_reflection_contact'/'report.json'
old=json.loads(src.read_text())
N=2**15561
assert N<=int(old['least_candidate'])
# All even n>=4: |F(n)|<77*65^(n/2).
assert 68+9==77 and 4*1000<65**2
assert 68+8.25+.001<77
# For n>=12, k=ceil(5n/6)+2 <=n, and 13^k>77R.
assert 13**5>65**3 and 13**2>77
# For n>=10 even, 13^n>77R (squaring).
assert 13**10>77**2*5**10
def mul(a,b,m=None):
    x,y=a;z,w=b;t=(x*z-y*w,x*w+y*z)
    return t if m is None else (t[0]%m,t[1]%m)
def pw(a,n,m=None):
    r=(1,0)
    while n:
        if n&1:r=mul(a,r,m)
        a=mul(a,a,m);n//=2
    return r
def conj(a):return a[0],-a[1]
def norm(a):return a[0]**2+a[1]**2
def vp(x,p,cap):
    if not x:return cap
    j=0
    while x%p==0:x//=p;j+=1
    return j
def iroot(p,k):
    r=fmpz({5:2,13:5}[p]);j=1
    while j<k:
        e=min(2*j,k);q=fmpz(p)**e
        r=(r-(r*r+1)*pow(2*r,-1,q))%q;j=e
    assert (r*r+1)%fmpz(p)**k==0
    return r
def unitfun(n,p,k,i=None):
    q=fmpz(p)**k
    if i is None:i=iroot(p,k)
    b=-4-7*i if p==5 else -4+7*i
    w=4-i if p==5 else 4+i
    return (n+34*pow(8-i,n,q)+w*pow(b,n,q))%q
def lift(p,k,c,K):
    c=fmpz(c);rows=[]
    while k<K:
        e=min(K,2*k+2);q=fmpz(p)**e;h=48*fmpz(p)**k;i=iroot(p,e)
        F=unitfun(c,p,e,i);D=(unitfun(c+h,p,e,i)-F)%q
        pk=fmpz(p)**k
        assert F%pk==D%pk==0 and gcd(int(D//pk),p)==1
        t=(-F//pk*pow(D//pk,-1,fmpz(p)**(e-k)))%fmpz(p)**(e-k)
        c+=t*h
        assert c%48==4 and 0<=c<48*q and unitfun(c,p,e,i)==0
        rows.append(dict(from_precision=k,to_precision=e,residue=str(c%q)))
        k=e
    return int(c),rows
# Reuse archived p-adic root lifts and continue at higher precision.
t0=perf_counter();K=4096;roots=[]
for row in old['root_lifts']:
    p=row['p'];k=row['K'];m=p**k;r=int(row['residue'])
    c=r+m*((4-r)*pow(m,-1,48)%48)
    assert c%48==4 and unitfun(fmpz(c),p,k)==0
    c,trace=lift(p,k,c,K)
    rr=c%p**K
    assert rr%m==r
    roots.append(dict(p=p,precision=K,residue=str(rr),trace=trace))
    print("LIFT",p,K,"PASS",flush=True)
# Combine old independent 2,3,7 certificate with new root residues.
base=json.loads((P/'20261213_hard6_corotating_crt'/'report.json').read_text())
c=int(base['least_candidate']);M=int(base['combined_period'])
for row in roots:
    q=row['p']**K;r=int(row['residue'])
    c+=M*((r-c)*pow(M,-1,q)%q);M*=q
assert 0<c<M and c%48==4 and c>=N
for p,k in [(2,4096),(3,2048),(7,732),(5,K),(13,K)]:
    q=fmpz(p)**k
    a,b=pw((fmpz(8),fmpz(1)),c,q);z,w=pw((fmpz(-4),fmpz(7)),c,q)
    assert (68*a+8*z-2*w+c)%q==0
new_exp=c.bit_length()-1
assert new_exp>15561
# Geometry and single-prime equivalence controls.
# For original n>=52, nonunit part at 13 has exactly v=n.
# Check threshold valuation directly against the Gaussian recurrence.
geometry=valchecks=excluded=0;max_val=0
r13=int(next(r['residue'] for r in roots if r['p']==13))
for n in range(52,4097,48):
    a,b=pw((8,1),n);z,w=pw((-4,7),n);R=65**(n//2)
    F=68*a+8*z-2*w+n
    assert abs(F)<77*R
    k=(5*n+5)//6+2
    assert k<=n and 13**k>77*R
    residue13=13**n
    # n<=K, so stored root supplies all digits for the criterion.
    assert n<=K
    val=vp((n-r13)%residue13,13,n)
    assert (val>=k)==(F==0)
    assert val<k and vp(F,13,n)==val
    max_val=max(max_val,val);valchecks+=3;excluded+=1
    # Rectangle endpoints (x+-d,y+-e). Ptolemy exactly equals Pythagoras.
    x,y=34*a,34*b;d,e=mul((4,1),(z,w))
    diag2=4*(d*d+e*e)
    assert diag2==4*17*R*R==4*d*d+4*e*e
    # Heron in squared-side form: 16 area^2=2ab+2bc+2ca-a^2-b^2-c^2.
    s=x+d;T=y-e
    l1=x*x+y*y;l2=d*d+e*e;l3=s*s+T*T
    area16=4*(x*T-y*s)**2
    assert area16==2*(l1*l2+l2*l3+l3*l1)-l1*l1-l2*l2-l3*l3
    assert area16==4*(x*e+y*d)**2
    # Nonunit bracket mod13 has constant value 2 throughout gate.
    u=pw((2-5,0),n,13)[0];ub=pw((2+5,0),n,13)[0]
    assert (34*u+(4-5)*ub)%13==2
    geometry+=4
# Check exact isometry at multiple precisions and both roots, using
# chosen integer gate representatives and shifts (not just modular F).
for row in roots:
    p=row['p'];r=int(row['residue'])
    c0=r+p**K*((4-r)*pow(p**K,-1,48)%48)
    for j in (0,1,2,7,17,50):
        e=j+1;h=48*p**j
        assert (unitfun(fmpz(c0+h),p,e)-unitfun(fmpz(c0),p,e))%p**e==h%p**e
        valchecks+=1
# Overlooked link: any sufficiently long matching prefix at 13 forces zero;
# then the original exact 5-adic contact must follow. No independence assumed.
out=dict(original="u_n=68Re(A^n)+8Re(B^n)-2Im(B^n)+n",
    prior_report_sha256=sha256(src.read_bytes()).hexdigest(),
    geometry_report_sha256=sha256((P/'20261213_hard6_inscribed_area_rectangle'/'report.json').read_bytes()).hexdigest(),
    ptolemy_heron_independent_constraint=False,
    single_prime_exact_criterion="For n=4 mod48, n>=52: u_n=0 iff n congruent alpha13 modulo 13^(ceil(5*n/6)+2)",
    exact_threshold="k(n)=min{k: 13^k>77*65^(n/2)}; k(n)<=ceil(5*n/6)+2<=n",
    valuation_dichotomy="For n=4 mod48, n>=52: v13(n-alpha13)<k(n) or v13(n-alpha13)=n. The latter is equivalent to u_n=0.",
    joint_implication="If v13(n-alpha13)>=k(n), then v13(n-alpha13)=n, n=4 mod5 and v5(n-alpha5)=n+1.",
    new_root_precision=K,root_lifts=roots,least_candidate=str(c),combined_period=str(M),
    lower_exponent=new_exp,lower_bound_decimal_digits=len(str(2**new_exp)),
    independent_crt_checks=5,geometry_checks=geometry,valuation_checks=valchecks,
    finite_gate_indices_excluded=excluded,max_observed_v13=max_val,
    elapsed_seconds=perf_counter()-t0,upper_bound_found=False,lean_verified=False,
    proof=[
    "For the rectangle with vertices (x+-d,y+-e), Ptolemy says the product of the diagonals equals the sum of the products of opposite sides. Its two diagonals are equal and have squared length 4(d^2+e^2), exactly the sum of the two squared side lengths. Thus Ptolemy adds no new condition. Heron's squared-area formula for the triangle with sides |P|,|Q|,|P+conj(Q)| is 16 area^2=4 det(P,P+conj(Q))^2, the same invariant already used. No assumption of integer side lengths is added.",
    "For even n on gate n=4 mod48, write F=G13+E13 as in the archived split-prime audit. In Z_13 choose i=5 mod13, V=3+2i of valuation 1. The factor 34(2-i)^n+(4-i)(2+i)^n equals 2 mod13 throughout the gate, so v13(E13)=n. The isometry of G13 on the gate, extended to Z_13, gives v13(G13(n))=v13(n-alpha13). Independently |F|<77 R with R=65^(n/2) for n>=4 by triangle inequality. If k<=n and 13^k>77 R and v13(n-alpha13)>=k, then E13 and G13 are divisible by 13^k. The rational integer F is divisible by 13^k and strictly smaller in absolute value, hence F=0. Conversely F=0 forces v13(G13)=n exactly. For n>=52 the least k with 13^k>77R satisfies k<=ceil(5n/6)+2<=n, since 13^5>65^3 and 13^2>77. In fact 13^n>77R already for even n>=10. Therefore the single-prime criterion and valuation dichotomy are exact. At a zero the other archived 5-adic branch has v5(n-alpha5)=n+1. This follows from the original recurrence, not a presumed statistical independence of the roots.",
    "In base 13, if n has L digits, a candidate zero must agree with the first L digits of alpha13, followed by zero digits at positions L through n-1 (zero-indexed) and a nonzero digit at position n. Even agreement through k(n)-1 suffices to force the entire zero condition. This is a reduction to a precise digit-gap question, not a global bound on digit gaps.",
    "The earlier root residues at 1024 digits were lifted to K=4096 with block affine Hensel steps. For a unit base b, b^48 is 1 mod p, and for h=48*p^k the higher binomial terms vanish mod p^(2k+2). Thus G(c+t*h)=G(c)+t*(G(c+h)-G(c)) mod p^e for e<=2k+2, and the derivative divided by p^k is a unit. The unique compatible residue follows. Any actual zero exceeds the earlier lower bound N, hence n>=K, and must match both new p-adic residues at precision K and the old 2,3,7 residues. CRT least representative c excludes all n<c; five modular evaluations independently check c, while uniqueness relies on the prior isometry certificates. No finite computation proves a global upper bound."
    ],limitations="The single-prime equivalence and forbidden valuation interval are new logical connections, not an effective upper bound. Ptolemy and Heron reproduce existing identities. The strengthened lower bound is finite. No proof of a global restriction on zero digit blocks of alpha13; no Lean verification or novelty claim.")
Path(__file__).with_name('report.json').write_text(json.dumps(out,indent=2))
print(json.dumps({k:v for k,v in out.items() if k not in ('proof','root_lifts','least_candidate','combined_period')},ensure_ascii=False),flush=True)

