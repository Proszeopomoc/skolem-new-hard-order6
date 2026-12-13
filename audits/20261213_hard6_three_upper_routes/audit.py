"""Three upper-bound routes: p-adic moving target, positivity order, radius elimination.
No new lower bound. No claim of an unconditional effective cutoff."""
from pathlib import Path
from math import gcd,log
from hashlib import sha256
from time import perf_counter
import json
P=Path(__file__).resolve().parents[1]
names=['20261213_hard6_exact_circle_phase_selector','20261213_hard6_reflection_contact','20261213_hard6_upper_only_subspace_triangle','20261213_hard6_mixed_newton_tail_word']
paths=[P/x/'report.json' for x in names]
for f in paths:assert f.exists(),f
def mul(a,b):
    x,y=a;z,w=b;return x*z-y*w,x*w+y*z
def add(a,b):return a[0]+b[0],a[1]+b[1]
def sc(a,k):return a[0]*k,a[1]*k
def conj(a):return a[0],-a[1]
def norm(a):return a[0]**2+a[1]**2
def pw(a,n):
    r=(1,0)
    while n:
        if n&1:r=mul(r,a)
        a=mul(a,a);n//=2
    return r
def S(n):
    a,b=pw((8,1),n);c,d=pw((-4,7),n);return 68*a+8*c-2*d
def vp(x,p):
    if not x:return 1000000
    k=0
    while x%p==0:x//=p;k+=1
    return k
start=perf_counter()
# 1. Exact p-adic logarithmic moving target: no new root lift.
p=13;prec=32;mod=p**prec
i=5
for k in range(1,prec):
    i+=((-(i*i+1)//p**k)*pow(2*i,-1,p)%p)*p**k
    assert (i*i+1)%p**(k+1)==0
U=(2,-1);V=(3,2);a=(8,-1);b=(-4,7)
def ev(z):return (z[0]+i*z[1])%mod
assert ev(a)%p and ev(b)%p
assert vp(ev(V),p)==1
padic=0;height=0;vals=[]
for n in range(4,4097,48):
    u=pw(U,n);uc=conj(u)
    N=add(sc(uc,34),mul((4,1),u))
    # No common prime with the denominator conj(U)^n: at i=-2 mod5,
    # denominator vanishes and numerator is a unit.
    assert (uc[0]-2*uc[1])%5==0
    assert (N[0]-2*N[1])%5!=0
    assert 29**2*5**n<norm(N)<39**2*5**n
    height+=1
    if n%13!=6:continue
    q=ev(N)*pow(ev(uc),-1,mod)%mod
    G=(n+pow(ev(a),n,mod)*q)%mod
    x=-pow(ev(a),n,mod)*q*pow(n,-1,mod)%mod
    assert (n*(1-x)-G)%mod==0
    y=(x-1)%mod
    assert y%p==0 and y!=0
    L=0
    for j in range(1,2*prec+1):
        v=vp(j,p);d=p**v
        term=pow(y,j,mod*d);assert term%d==0
        L=(L+(-1)**(j+1)*(term//d)*pow(j//d,-1,mod))%mod
    assert vp(L,p)==vp(y,p)==vp(G,p)
    padic+=1;vals.append(vp(L,p))
# Conditional cutoff: C=2^37744 would be enough with log base 13.
# 13^16384 > 2^37759, and x/log_13(x) increasing for x>e.
assert 13**16384>2**37759
# 2. Build exact characteristic polynomial of squared even-subsequence
# minus 65^k, by combining equal Gaussian characteristic roots.
bases=[(8,1),(8,-1),(-4,7),(-4,-7)]
cs=[(34,0),(34,0),(4,1),(4,-1)]
roots={}
for j in range(4):
    for k in range(j,4):
        r=pw(mul(bases[j],bases[k]),2)
        c=sc(mul(cs[j],cs[k]),1 if j==k else 2)
        roots[r]=add(roots.get(r,(0,0)),c)
assert len(roots)==9 and roots[(4225,0)]==(2346,0)
assert all(c!=(0,0) for c in roots.values())
assert (65,0) not in roots
roots[(65,0)]=(-1,0)
poly=[(1,0)]
for r in roots:
    nxt=[(0,0)]*(len(poly)+1)
    for j,c in enumerate(poly):
        nxt[j]=add(nxt[j],sc(mul(c,r),-1))
        nxt[j+1]=add(nxt[j+1],c)
    poly=nxt
assert all(c[1]==0 for c in poly)
poly=[c[0] for c in poly]
assert len(poly)==11 and poly[-1]==1 and poly[0]!=0
valsP=[S(2*k)**2-65**k for k in range(80)]
for k in range(70):
    assert sum(poly[j]*valsP[k+j] for j in range(11))==0
# Also confirm exponential-polynomial expansion, incl. all 10 roots.
for k,v in enumerate(valsP):
    total=(0,0)
    for r,c in roots.items():total=add(total,mul(c,pw(r,k)))
    assert total==(v,0)
# 3. Remove radius and retain the equal-circle equation, linear equation,
# and all phase selectors. Construct infinite spurious families for any
# n=4 mod48,4 mod5,6 mod13. Fixed u=U^4=-7-24i.
u=pw(U,4);assert u==(-7,-24)
# S/2=-242*z+713*w. Thus 242*z-713*w=n/2.
assert gcd(242,713)==1
def phase(z,sign):
    x,y=z
    return (x+2*y)%5==0 and (x-2*y)%5!=0 and (x+sign*5*y)%13==0 and (x-sign*5*y)%13!=0 and (x%3,y%3)==(2,0)
# n=4,52,... existing range used only to choose illustrative admissible
# n for the relaxed system; no original zero scan.
samples=[];family=0
for n in range(4,4097,48):
    if n%5!=4 or n%13!=6:continue
    k=n//2
    z0=k*pow(242,-1,713)%713;w0=(242*z0-k)//713
    good=[]
    for j in range(195):
        z=z0+713*j;w=w0+242*j
        if z%3==1 and w%3==0 and z%5==1 and w%5==0 and z%13==11 and w%13==3:good.append(j)
    assert len(good)==1
    j=good[0]
    for h in (-100,-1,0,1,100):
        z=z0+713*(j+195*h);w=w0+242*(j+195*h)
        A=mul(u,(z,w));B=mul(u,(z,-w))
        assert norm(A)==norm(B) and norm(A)>0
        assert 68*A[0]+8*B[0]-2*B[1]+n==0
        assert phase(A,1) and phase(B,-1)
        assert vp(norm(A),5)==4 and n>4
        assert norm(A)!=65**n
        family+=1
        if h==0:samples.append(dict(n=n,z=z,w=w,radius_squared=norm(A)))
assert family>0
out=dict(original="u_n=68Re(A^n)+8Re(B^n)-2Im(B^n)+n",
    input_hashes={p.parent.name:sha256(p.read_bytes()).hexdigest() for p in paths},
    padic=dict(logarithmic_form="log_13(-a^n*q_n/n), a=8-i, q_n=34+(4+i)*(U/conj(U))^n",at_zero_valuation="n",moving_target_height_bounds="(n/2)*ln(5)+ln(29)<h(q_n)<(n/2)*ln(5)+ln(39)",height_controls=height,logarithm_controls=padic,observed_valuation_range=[min(vals),max(vals)],conditional_C="2^37744",conditional_statement="If v13(n-alpha13)<=C*log_13(n) for all admissible n>=2^37759, C<=2^37744, then no zero exists (using prior lower bound). No such estimate established.",log13_of_existing_lower_exponent=37759*log(2)/log(13)),
    positivity=dict(sequence="P_k=S(2k)^2-65^k",distinct_roots=10,degree=10,characteristic_coefficients_ascending=poly,roots=[dict(root=list(r),coefficient=list(c)) for r,c in roots.items()],recurrence_controls=70,expansion_controls=80,eventual_positivity="Unconditional by ordinary subspace theorem; no effective threshold from this result.",effective_order9_theorem_applies=False),
    elimination=dict(radius_free_equation="b^2-d^2=c^2-a^2=(c-a)*(c+a)",relaxed_family="u=(2-i)^4, v=z+iw, A'=uv, B'=u*conj(v); 242z-713w=n/2",parameter_step=[713*195,242*195],radius_valuation_at5=4,controls=family,examples=samples,conclusion="Removing R^2=65^n admits infinitely many spurious solutions for every n satisfying the three listed gate residues, even with exact phase selectors."),
    lower_bound_increased=False,upper_bound_found=False,lean_verified=False,
    proof=[
    "At a zero on the gate, the earlier split-prime identity gives v13(G13(n))=n, G13=n+34*(8-i)^n+(4+i)*(-4+7i)^n. In the 13-adic embedding i=5 mod13, a=8-i and B are units, and n=6 mod13 is a unit. Since B/a=-U/conj(U), n even yields G13=n+a^n*q_n with q_n=34+(4+i)*(U/conj(U))^n. Therefore x=-a^n*q_n/n is 1 mod13^n and v13(x-1)=n; the p-adic logarithm is isometric on 1+13Z13, hence v13(log13(x))=n. This transforms the contact into a logarithmic form but with moving algebraic input. Its reduced Gaussian denominator is conj(U)^n, because the numerator N=34*conj(U)^n+(4+i)*U^n is a unit modulo conj(U). With the usual absolute logarithmic Weil height on Q(i), h(q_n)=log(max(|N|,|conj(U)^n|))=log|N|. The triangle inequality gives the displayed strict height bounds. The standard fixed-input logarithm strategy does not give the needed sublinear estimate here. The reported p-adic Schanuel result is qualitative transcendence, not the required uniform irrationality measure for alpha13. No new root digits were computed.",
    "For an explicit conditional target use the existing lower bound L=2^37759. Because log_13(L)<16384 and C<=2^37744, C log_13(L)<L/2. Since x/log_13(x) strictly increases for x>e, the same strict inequality C log_13(n)<n holds for every n>=L. A uniform estimate of that strength would therefore close the problem immediately. This is a sufficient hypothetical estimate, not an established one.",
    "The four simple exponential terms of S(2k) have bases z_j^2. Squaring gives ten pair-products counted with multiplicity, but z_A*z_Abar=z_B*z_Bbar=65, yielding nine distinct squared products; their combined coefficients are all nonzero. Subtracting 65^k adds the tenth distinct root. The exact characteristic polynomial is monic integral and has degree ten; Vandermonde independence proves minimality. The non-effective eventual lower bound |S(n)|>65^(n/4) from the earlier subspace proof gives P_k>0 eventually. The published effective positivity theorem for simple integer LRS of order <=9 does not apply; the general simple ultimate-positivity decision theorem does not provide an effective threshold in this case. Thus the positivity conversion alone does not solve the cutoff.",
    "Eliminating the common radius gives a^2+b^2=c^2+d^2 and the same linear equation. Set u=U^4=-7-24i, v=z+iw. The two complex points uv,u*conj(v) have equal squared norm 625*(z^2+w^2), and direct multiplication gives half the linear exponential sum -242z+713w. For any n=4 mod48,4 mod5,6 mod13 the integer equation 242z-713w=n/2 has solutions because gcd=1. Its free step is (713,242). Choose z=1,w=0 mod3 and mod5, and z=11,w=3 mod13. Each target pair satisfies the linear equation modulo the respective prime; the free step is nonzero modulo each and spans the one-dimensional kernel. CRT therefore selects exactly one free parameter mod195. Adding arbitrary multiples of195 preserves all constraints. These congruences ensure v has norm coprime to5, v in the V branch mod13 but not its conjugate, and v=1 mod3. Thus uv,u*conj(v) obey both exact phase selectors. However v5 of the squared norm equals4 identically, not n, for n>4. There are infinitely many such relaxed solutions at every such index. The omitted radial equation is indispensable and cannot be dropped merely because the phase congruences are retained.",
    "The controls are exact Gaussian arithmetic, a finite logarithm truncation with precision 13^32, exact recurrence checks and explicit synthetic counterexamples. They are not candidate exclusions. No new lower bound, no effective upper bound, no Lean formalization."
    ],
    sources=["https://aiproofwatch.com/updates/the-p-adic-schanuel-conjecture-861a4985","https://arxiv.org/abs/1309.1914","https://arxiv.org/abs/1309.1550","https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/"],
    elapsed_seconds=perf_counter()-start)
Path(__file__).with_name('report.json').write_text(json.dumps(out,indent=2))
print(json.dumps({k:v for k,v in out.items() if k not in ('proof','input_hashes')},indent=2),flush=True)

