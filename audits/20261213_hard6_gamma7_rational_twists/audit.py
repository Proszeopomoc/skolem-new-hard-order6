"""Full 7-adic root: rational-denominator exclusion and twist elimination.
Exact finite-field and congruence certificates; symbolic cyclotomic argument.
"""
from pathlib import Path
from hashlib import sha256
from time import perf_counter
import json
P=Path(__file__).resolve().parents[1]
src=P/'20261213_hard6_strassmann_full_interpolation'/'report.json'
prior=json.loads(src.read_text())
assert prior['strassmann_max_original_zeros']==1
def mul(a,b,m=None):
    x,y=a;z,w=b;t=(x*z-y*w,x*w+y*z)
    return t if m is None else tuple(v%m for v in t)
def pw(a,n,m=None):
    r=(1,0)
    while n:
        if n&1:r=mul(r,a,m)
        a=mul(a,a,m);n//=2
    return r
def conj(a):return a[0],-a[1]
def norm(a):return a[0]**2+a[1]**2
t0=perf_counter()
A=(8,1);B=(-4,7)
roots=[A,conj(A),B,conj(B)]
locs=[(5,2),(5,3),(13,5),(13,8)]
V=[[int((a+b*i)%p==0) for a,b in roots] for p,i in locs]
assert V==[[1,0,1,0],[0,1,0,1],[1,0,0,1],[0,1,1,0]]
assert all(norm(z)==65 for z in roots)
assert all(sum(row[j] for row in V[:2])==sum(row[j] for row in V[2:])==1 for j in range(4))
# rank 3 of valuation vectors; fourth log is sum of first two minus third.
assert V[0][0]*(V[1][1]*V[2][2]-V[1][2]*V[2][1])+V[0][2]*(V[1][0]*V[2][1]-V[1][1]*V[2][0])==-1
assert all(row[0]+row[1]==row[2]+row[3] for row in V)
assert mul(A,conj(A))==mul(B,conj(B))==(65,0)
# 7 is inert in Q(i). Teichmuller lift of A mod7 has order 24.
z=(1,1);order=next(j for j in range(1,49) if pw(z,j,7)==(1,0))
assert order==24
exps=[1,7,4,4]
assert [pw(z,j,7) for j in exps]==[tuple(x%7 for x in a) for a in roots]
# Galois exponents 13 and 5 fix i=zeta^6.
assert 13%4==5%4==1
assert all(24%a!=0 for a in [5,13]) # automorphisms units mod24
odd=even=0
for k in range(24):
    if k%2:
        assert [((13-1)*j*k)%24 for j in exps]==[12,12,0,0]
        odd+=1
    elif k%6:
        shifts=[((5-1)*j*k)%24 for j in exps]
        assert len(set(shifts))==1 and shifts[0]!=0
        even+=1
    else:
        assert (4*k)%24==0 and (7*k+k)%24==0 and k%6==0
# At x=0, k=4; 68 zeta^4 + 8 zeta^16 = 60 zeta^4.
assert (16-4)%24==12 and 68-8==60
# Negative integer x=-j: j*65^(j/2)<=68+2sqrt17<77,
# impossible j>=2, and j=1 excluded by congruence modulo 6.
assert 2*65>77 and (-1-4)%6!=0
# Rational noninteger x=h/d: denominators only 5 and 13.
# Cyclotomic K=Q(zeta_(48d)): if 13|d then e_5=1 or 4*5^(a-1)
# is prime to 13; if d is a positive power of 5 then e_13=1.
# Check the ramification arithmetic on a representative grid.
ramchecks=0
for a in range(9):
    for b in range(9):
        d=5**a*13**b
        if d==1:continue
        e=(1 if a==0 else 4*5**(a-1)) if b else 1
        assert e%d!=0
        ramchecks+=1
assert all(pw(z,48,48)==(1,0) for z in roots)
units=[(1,0),(0,1),(-1,0),(0,-1)]
rows=[]
for m in range(4,48,6):
    k=(m-4)//6
    a,b=mul(pw(A,m,48),units[k%4],48);c,d=pw(B,m,48)
    res=(68*a+8*c-2*d+m)%48
    rows.append(dict(index_mod48=m,A_twist_exponent_i=k%4,twisted_residue_mod48=res))
assert [x['index_mod48'] for x in rows if x['twisted_residue_mod48']==0]==[4]
# Independently verify periodic congruence on 16 blocks.
controls=0
for j in range(16):
    for row in rows:
        m=row['index_mod48']+48*j;k=(m-4)//6
        a,b=mul(pw(A,m,48),units[k%4],48);c,d=pw(B,m,48)
        assert (68*a+8*c-2*d+m)%48==row['twisted_residue_mod48']
        controls+=1
out=dict(original="u_n=68Re(A^n)+8Re(B^n)-2Im(B^n)+n",
    prior_report_sha256=sha256(src.read_bytes()).hexdigest(),
    valuation_matrix=V,teichmuller_order=order,teichmuller_exponents=exps,
    rational_noninteger_roots_excluded=True,nonpositive_integer_roots_excluded=True,
    rational_root_exact_equivalence="gamma7 in Q iff gamma7 is a positive integer n=4 mod48 and u_n=0",
    odd_twist_cases_excluded=odd,even_nonmultiple6_twist_cases_excluded=even,
    twist_mod48_certificates=rows,ramification_arithmetic_controls=ramchecks,periodicity_controls=controls,
    conditional_schanuel_dichotomy="gamma7 is either an actual positive integer zero of u or transcendental, assuming p-adic Schanuel",
    full_irrationality_proved=False,upper_bound_found=False,lean_verified=False,
    elapsed_seconds=perf_counter()-t0,
    proof=[
    "Define gamma7=4+48*t7 where t7 is the unique root of the full 7-adic interpolation. Work in Q7(i), the unramified quadratic extension. For any x in Z7 define X_j=z_j^4 exp((x-4)/48 log(z_j^48)), z=(A,Abar,B,Bbar), with coefficients (34,34,4+i,4-i). Then G(x)=x+sum c_j X_j and G(gamma7)=0. The valuation matrix above follows from the four split Gaussian primes over 5,13.",
    "Suppose x=h/d is rational in lowest terms, d>0, 7 not dividing d. Each X_j^(48d)=z_j^(48h), hence X_j is algebraic. For any rational prime ell outside 5,13 all z_j and X_j are units at primes above ell, so the sum of integral coefficients times X_j is integral there. The equation forces x integral there. Consequently d=5^a*13^b. For h>0 algebraic integrality alone also gives d=1. For a uniform argument if d>1 choose K=Q(zeta_(48d)), containing i and all (48d)-th roots of unity. If b>0 choose ell=5; the ramification index in K is 1 if a=0, otherwise 4*5^(a-1), not divisible by 13. If b=0 choose ell=13, unramified in K. At some prime of K over ell for each z_j, its normalized valuation is e (because each z_j contains exactly one Gaussian prime over ell). If X_j were in K its valuation would be h*e/d, nonintegral since gcd(h,d)=1 and d does not divide e. Thus none of X_j belongs to K. In the Galois splitting field L=K(X_1,...,X_4), every X_j transforms by a nontrivial multiplicative character into roots of unity in K. Its trace to K is zero, by summing that character. Taking trace of G(x)=0 gives [L:K]*x=0, contradicting x nonzero. This rules out every nonintegral rational root, not merely finite samples.",
    "For an integer m, write each z_j as its Teichmuller unit times a principal unit. The four Teichmuller units in Q7(i) are zeta^1,zeta^7,zeta^4,zeta^4 where zeta has order 24, as certified modulo 7. Hence X_j=z_j^m*zeta^(jth exponent*(4-m)). Put k=4-m. The relation now lies in Q(zeta), with i in that field. If k is odd, the automorphism zeta->zeta^13 negates exactly the two A terms and fixes the others. Subtracting the equations forces A^m/Abar^m to be a root of unity, impossible for m!=0 by the Gaussian valuations. If k even but not divisible by 6, zeta->zeta^5 multiplies all four exponential terms by the same nontrivial root of unity. Subtraction forces m=0. At m=0 the sum is 68*zeta^4+8*zeta^16=60*zeta^4 nonzero. Thus k divisible by 6 for a root. For negative m=-j, the complex absolute value bound gives j*65^(j/2)<=68+2sqrt17<77, impossible j>=2, and m=-1 violates m=4 mod6. Consequently a rational root must be a positive integer.",
    "For k divisible by 6, put eta=zeta^6, a primitive fourth root of unity. In the chosen embedding eta=-i: modulo 7, (1+i)^6=-i (as certified below). The B twists are one and A twists are i^(-k/6) and its conjugate. Hence the twisted sum is the rational integer 68 Re(i^(-k/6) A^m)+8 Re(B^m)-2 Im(B^m)+m. Its residue modulo 48 depends only on m mod48, since A^48=B^48=1 mod48. The eight possible classes m=4 mod6 have exactly one zero residue, m=4 mod48. For this class k is divisible by 48, all twists are one, and G(m)=u_m. Conversely every original zero lies on this class and equals gamma7 by uniqueness. This proves the equivalence in the report.",
    "Conditional on p-adic Schanuel, use logs L1,L2,L3 of A^48,Abar^48,B^48, whose rational independence follows from the rank-three Gaussian valuation matrix. Their fourth companion equals L1+L2-L3. Schanuel implies these three logs algebraically independent, since their exponentials are algebraic. If t7 were algebraic irrational, the six numbers L1,L2,L3,t7*L1,t7*L2,t7*L3 would be rationally independent. Their exponentials include three algebraic bases and three variable quantities E1,E2,E3. The fourth variable equals E1*E2/E3; the equation G(gamma7)=0, multiplied by E3, gives a nonzero polynomial relation in E1,E2,E3 over algebraic numbers. The transcendence degree is at most 3+2=5, contradicting Schanuel's lower bound 6. Thus, conditional on Schanuel, gamma7 is either an actual positive integer zero or transcendental."
    ],
    sources=["https://doi.org/10.4230/LIPIcs.STACS.2026.8","https://arxiv.org/abs/2609.16392","https://github.com/openai/math/blob/main/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/README.md"],
    limitations="No proof that gamma7 is irrational: the possible positive integer zero in the original progression remains exactly the open case. The Schanuel implication is conditional on validity of the announced theorem and does not eliminate rational zeros. No new index bound. Finite tests verify residue data, not the general trace proof. No Lean verification.")
assert pw(z,6,7)==(0,6)
Path(__file__).with_name('report.json').write_text(json.dumps(out,indent=2))
print(json.dumps({k:v for k,v in out.items() if k not in ('proof','sources')},ensure_ascii=False),flush=True)

