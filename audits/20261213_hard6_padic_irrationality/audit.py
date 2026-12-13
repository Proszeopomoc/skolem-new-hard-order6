"""Irrationality of the split-prime analytic roots and digit-gap audit.
Elementary valuation proof; conditional transcendence separately identified.
"""
from pathlib import Path
from math import gcd,isqrt
from fractions import Fraction
from hashlib import sha256
from time import perf_counter
import json,sys
sys.set_int_max_str_digits(100000)
P=Path(__file__).resolve().parents[1]
src=P/'20261213_hard6_geometry_padic_equivalence'/'report.json'
old=json.loads(src.read_text())
def mul(a,b):
    x,y=a;z,w=b;return x*z-y*w,x*w+y*z
def conj(a):return a[0],-a[1]
def norm(a):return a[0]**2+a[1]**2
def pw(a,n,m):
    r=(1,0)
    while n:
        if n&1:r=tuple(x%m for x in mul(a,r))
        a=tuple(x%m for x in mul(a,a));n//=2
    return r
A=(8,1);B=(-4,7)
# Gaussian valuation rows for U, Ubar, V, Vbar.
locations=[(5,2),(5,3),(13,5),(13,8)]
def support(z):return tuple(int((z[0]+z[1]*i)%p==0) for p,i in locations)
assert support(conj(A))==(0,1,0,1)
branches={5:(conj(A),conj(B),(4,-1)),13:(conj(A),B,(4,1))}
t0=perf_counter();certs=[];stats=[];reconstructions=[]
for p,(a,b,c) in branches.items():
    va,vb=support(a),support(b)
    assert norm(a)==norm(b)==65 and norm(c)==17
    assert all(v in (0,1) for v in va+vb)
    common=[j for j in range(4) if va[j]==vb[j]==1]
    isolated=[j for j in range(4) if va[j]!=vb[j]]
    assert len(common)==1 and len(isolated)==2
    assert locations[common[0]][0]==p
    assert all((34%locations[j][0]) and (17%locations[j][0]) for j in isolated)
    # Independence of logs: a^r b^s=1 -> r=s=0 via isolated primes.
    i=next(i for q,i in locations if q==p and (a[0]+a[1]*i)%p!=0 and (b[0]+b[1]*i)%p!=0)
    assert pow(a[0]+a[1]*i,48,p)==pow(b[0]+b[1]*i,48,p)==1
    certs.append(dict(p=p,bases=[a,b],coefficient=c,supports=[va,vb],common_prime=locations[common[0]],isolating_primes=[locations[j] for j in isolated]))
    row=next(z for z in old['root_lifts'] if z['p']==p)
    K=row['precision'];r=int(row['residue']);m=p**K
    assert 0<r<m
    # Rational reconstruction from each finite prefix: unique if |a|,b<=sqrt(m/2)
    # and coprime. A reconstruction is a finite congruence, not an exact root.
    for k in [16,32,64,128,256,512,1024,2048,K]:
        M=p**k;R=r%M;bound=isqrt(M//2)
        r0,r1=M,R;t0e,t1=0,1
        while r1 and abs(r1)>bound:
            q=r0//r1;r0,r1=r1,r0-q*r1;t0e,t1=t1,t0e-q*t1
        if t1<0:r1,t1=-r1,-t1
        ok=0<t1<=bound and abs(r1)<=bound and gcd(r1,t1)==1 and gcd(t1,p)==1
        if ok:
            assert (r1-t1*R)%M==0
            d=0;z=(r1-t1*r)%m
            if z:
                while z%p==0:z//=p;d+=1
                assert d>=k
            else:d=K
            reconstructions.append(dict(p=p,precision=k,numerator_bits=abs(r1).bit_length(),denominator_bits=t1.bit_length(),verified_agreement=min(d,K),certified_not_root=True))
        else:
            reconstructions.append(dict(p=p,precision=k,reconstruction_found=False))
    digits=[];x=r
    for _ in range(K):
        x,d=divmod(x,p);digits.append(d)
    assert x==0
    nonzeros=[j for j,d in enumerate(digits) if d]
    # Complete internal blocks only; trailing block is right-censored.
    gaps=[(b-a-1,a+1,b) for a,b in zip(nonzeros,nonzeros[1:])]
    best=max(gaps)
    prefix=0;power=1;gate_prefixes=0;qualified=0;first=[]
    for j,d in enumerate(digits):
        if d:
            # prefix before nonzero at j has exact v_p(alpha-prefix)=j.
            if prefix>=52 and prefix%48==4:
                gate_prefixes+=1
                if p==13:
                    k=(5*prefix+5)//6+2
                    if j>=k:
                        assert j==prefix
                        qualified+=1
            if len(first)<10:first.append(j)
        prefix+=d*power;power*=p
    assert prefix==r and power==m
    stats.append(dict(p=p,precision=K,nonzero_digits=len(nonzeros),complete_zero_blocks=sum(g[0]>0 for g in gaps),longest_complete_zero_block=best[0],longest_block_positions=[best[1],best[2]-1],trailing_zeros=K-1-nonzeros[-1],gate_prefixes=gate_prefixes,threshold_crossings=qualified,first_nonzero_positions=first))
    assert qualified==0
# For rational x=a/b in Z_p, b coprime to p. 48b power identity
# makes both exponentials algebraic. These symbolic arguments are
# mathematical deductions, finite tests only certify Gaussian supports.
out=dict(original="u_n=68Re(A^n)+8Re(B^n)-2Im(B^n)+n",
    prior_report_sha256=sha256(src.read_bytes()).hexdigest(),
    unconditional_irrationality=[5,13],branch_certificates=certs,digit_statistics=stats,
    rational_reconstructions=reconstructions,
    conditional_transcendence_assuming_p_adic_Schanuel=[5,13],
    previous_lower_exponent=old['lower_exponent'],
    upper_bound_found=False,lean_verified=False,
    proof=[
    "For p=5 or 13 let G_p(x)=x+34 a^4 exp((x-4)/48 log(a^48))+c b^4 exp((x-4)/48 log(b^48)), where a=conj(A), b=conj(B) or B, and c=4-i or 4+i respectively. All bases are p-adic units under the selected embedding and their 48th powers are 1 mod p, so G_p is analytic on Z_p. The unique root alpha_p is the root from the prior isometry certificate.",
    "Suppose alpha_p=h/d in lowest terms, d>0, p not dividing d. Let X=a^4 exp((alpha_p-4)/48 log(a^48)), Y=b^4 exp((alpha_p-4)/48 log(b^48)). Then X^(48d)=a^(48h), Y^(48d)=b^(48h), so X,Y are algebraic; alpha_p+34X+cY=0 holds in a number field. At any valuation extending a Gaussian prime, normalized to v(pi)=1 for that prime, v(X)=(h/d)v(a) and v(Y)=(h/d)v(b). These hold regardless of the choice of algebraic roots of unity.",
    "If h>0 then X,Y are algebraic integers by their monic power equations, hence alpha_p is a rational algebraic integer and d=1. At the common Gaussian prime above p, X and Y have valuation h. Consequently v_p(h)>=h. But p^h>h for every positive integer h, contradiction.",
    "If h<0 choose an isolating Gaussian prime above the other prime (5 or 13) where exactly one of a,b has valuation 1. Both coefficients 34,c are units there. The two exponential terms have valuations h/d<0 and 0, so v(alpha_p)=h/d must be an integer because alpha_p is rational and the prime is split. Thus d=1, but a negative integer has nonnegative valuation, contradiction. If h=0, X,Y are roots of unity and the complex moduli of 34X and cY are 34 and sqrt17, so their sum cannot vanish. Therefore neither alpha_p is rational.",
    "Conditional extension: assume the p-adic Schanuel conjecture. The two logarithms L1=log(a^48), L2=log(b^48) are Q-linearly independent because an integer relation exponentiates to a multiplicative relation, and the isolated prime valuations rule it out. Schanuel implies L1,L2 algebraically independent, since exp(L1),exp(L2) are algebraic. If t=(alpha_p-4)/48 were algebraic irrational, then L1,L2,tL1,tL2 would be Q-linearly independent (any relation would yield a linear relation over algebraic numbers between L1 and L2). Applying Schanuel to these four numbers forces transcendence degree >=4. But G_p(alpha_p)=0 is a nontrivial algebraic-coefficient linear relation between exp(tL1),exp(tL2), and t is algebraic; the field has transcendence degree <=3. Contradiction. Together with unconditional irrationality this gives transcendence conditional on Schanuel only.",
    "Digit statistics are exact on the archived 4096 digits. If the prefix r_j before a nonzero digit at position j is an integer n on the gate, its valuation of contact with the root equals j exactly. For p=13 and n>=52, the previous exact criterion says j>=ceil(5n/6)+2 implies j=n and the original recurrence vanishes. Irrationality guarantees infinitely many nonzero digits but gives no quantitative global bound on gaps between them. The finite rational reconstructions are necessarily not exact roots by the proof above; this does not provide an effective approximation exponent.",
    ],
    external_source="Bacik et al., On the p-adic Skolem Problem, STACS 2026, Conjecture 6 and Lemma 7, https://doi.org/10.4230/LIPIcs.STACS.2026.8",
    limitations="The rational-root exclusion concerns G_p, not the original recurrence u_n. A genuine zero requires finite p-adic contact n (or n+1), not equality alpha_p=n. Irrationality alone does not bound this contact below the needed threshold. Transcendence is conditional and is not asserted unconditionally; it does not yield an effective digit-gap bound either. No new lower index bound, no global upper bound, no Lean verification, no novelty claim.",
    elapsed_seconds=perf_counter()-t0)
Path(__file__).with_name('report.json').write_text(json.dumps(out,indent=2))
print(json.dumps({k:v for k,v in out.items() if k not in ('proof','rational_reconstructions','branch_certificates','prior_report_sha256')},ensure_ascii=False),flush=True)
print("RATIONAL_RECONSTRUCTIONS",sum('numerator_bits' in x for x in reconstructions),flush=True)

