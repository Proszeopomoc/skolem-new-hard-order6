"""Forward/reverse split branches: index-dependent exact p-adic contact.
Original hard6 unchanged; no global bound claim.
"""
from pathlib import Path
from math import gcd
from time import perf_counter
import json, sys
sys.set_int_max_str_digits(10000)
P=Path(__file__).resolve().parents[1]
def iroot(p,K):
    r={5:2,13:5}[p];k=1
    while k<K:
        e=min(2*k,K);q=p**e
        r=(r-(r*r+1)*pow(2*r,-1,q))%q;k=e
    assert (r*r+1)%p**K==0
    return r
def parts(n,p,K):
    q=p**K;i=iroot(p,K)
    U=2-i;Ub=2+i;V=3+2*i;Vb=3-2*i
    if p==5:
        unit=34*pow(Ub*Vb,n,q)+(4-i)*pow(Ub*V,n,q)
        factor=34*pow(V,n,q)+(4+i)*pow(Vb,n,q)
        van=pow(U,n,q)*factor
    else:
        unit=34*pow(Ub*Vb,n,q)+(4+i)*pow(U*Vb,n,q)
        factor=34*pow(U,n,q)+(4-i)*pow(Ub,n,q)
        van=pow(V,n,q)*factor
    # n even, B=-U*Vb and conjugate B=-Ub*V
    assert n%2==0
    full=(34*(pow(8+i,n,q)+pow(8-i,n,q))+
          (4+i)*pow(-4+7*i,n,q)+(4-i)*pow(-4-7*i,n,q)+n)%q
    assert (unit+van+n)%q==full
    return (unit+n)%q,van%q,factor%q
# Exact small residue certificates for all possible forward zeros.
# 5-adic i=7 mod25; U has valuation 1 since U*Ub=5 and Ub unit.
# n=4 mod20 (earlier n=4 mod5 and gate). V,Vb are units mod25.
i=iroot(5,2);assert i==7
assert (2+i)%5!=0
assert pow(3+2*i,20,25)==pow(3-2*i,20,25)==1
assert (34*pow(3+2*i,4,25)+(4+i)*pow(3-2*i,4,25))%25==15
# 13-adic i=5 mod13; V has valuation 1 since V*Vb=13 and Vb unit.
i=iroot(13,1);assert (3-2*i)%13!=0
assert pow(2-i,12,13)==pow(2+i,12,13)==1
assert (34*pow(2-i,4,13)+(4-i)*pow(2+i,4,13))%13==2
def vp_mod(x,p,K):
    if not x:return K
    v=0
    while x%p==0:x//=p;v+=1
    return v
controls=0
for n in range(4,1000,240):
    assert n%48==4 and n%5==4
    for p in (5,13):
        K=n+3;f,v,_=parts(n,p,K)
        assert vp_mod(v,p,K)==n+(p==5)
        controls+=1
def unitfun(n,p,K,i=None):
    q=p**K
    if i is None:i=iroot(p,K)
    if p==5:
        return (n+34*pow(8-i,n,q)+(4-i)*pow(-4-7*i,n,q))%q
    return (n+34*pow(8-i,n,q)+(4+i)*pow(-4+7*i,n,q))%q
def lift(p,K):
    c=4;k=0;rows=[];t0=perf_counter()
    # 48th powers of both unit bases equal 1 modulo p.
    i=iroot(p,1);v=[8-i,-4-7*i if p==5 else -4+7*i]
    assert all(pow(a,48,p)==1 for a in v)
    while k<K:
        e=min(K,2*k+2);q=p**e;h=48*p**k;i=iroot(p,e)
        F=unitfun(c,p,e,i);D=(unitfun(c+h,p,e,i)-F)%q
        assert F%p**k==D%p**k==0 and gcd(D//p**k,p)==1
        t=(-F//p**k*pow(D//p**k,-1,p**(e-k)))%p**(e-k)
        c+=t*h
        assert 0<=c<48*p**e and c%48==4 and unitfun(c,p,e,i)==0
        rows.append(dict(k=k,e=e,residue=str(c%q),correction=str(t)))
        k=e
    return c,rows,perf_counter()-t0
K=1024
lifts=[]
for p in (5,13):
    c,rows,elapsed=lift(p,K)
    assert c>=K
    F,V,_=parts(c,p,K)
    assert F==V==0
    # Tail isometry independently checked at different precisions.
    for j in (0,1,2,7,17,50):
        e=j+1;h=48*p**j
        assert (unitfun(c+h,p,e)-unitfun(c,p,e))%p**e==h%p**e
        controls+=1
    # Check every digit of computed root; largest run of zero digits
    # is descriptive, not an upper bound on future runs.
    x=c%p**K;digits=[]
    for j in range(K):x,r=divmod(x,p);digits.append(r)
    assert x==0
    run=longest=0
    for d in digits:
        run=run+1 if d==0 else 0;longest=max(longest,run)
    lifts.append(dict(p=p,K=K,residue=str(c%p**K),rounds=len(rows),seconds=elapsed,
                      longest_observed_zero_digit_run=longest,trace=rows))
old=json.loads((P/'20261213_hard6_corotating_crt'/'report.json').read_text())
c=int(old['least_candidate']);M=int(old['combined_period'])
assert 0<c<M and c>=2**9396
for row in lifts:
    q=row['p']**K;r=int(row['residue'])
    c+=M*((r-c)*pow(M,-1,q)%q);M*=q
assert 0<c<M and c%48==4 and c>=K
for row in lifts:
    p=row['p'];assert unitfun(c,p,K)==0
    assert parts(c,p,K)[:2]==(0,0)
def mul(a,b,m):
    x,y=a;z,w=b;return (x*z-y*w)%m,(x*w+y*z)%m
def pw(a,n,m):
    r=(1,0)
    while n:
        if n&1:r=mul(a,r,m)
        a=mul(a,a,m);n//=2
    return r
# Independent check of original recurrence at all 5 prime powers.
for p,e in [(2,4096),(3,2048),(7,732),(5,K),(13,K)]:
    q=p**e;x,y=pw((8,1),c,q);z,w=pw((-4,7),c,q)
    assert (68*x+8*z-2*w+c)%q==0
out=dict(exact_contact_at_forward_zero={"5":"v_5(n-alpha_5)=n+1","13":"v_13(n-alpha_13)=n"},
    branch_controls=controls,root_precision=K,root_lifts=lifts,
    combined_period_bits=M.bit_length(),least_candidate_bits=c.bit_length(),
    zero_free_below_exponent=c.bit_length()-1,least_candidate=str(c),combined_period=str(M),
    proof=[
    "For even n use U=2-i,V=3+2i, A=UV, B=-U*conj(V). In Z_p choose i^2=-1, i=2 mod5 or i=5 mod13. At p=5 the nonunit part is U^n(34 V^n+(4+i)conj(V)^n), and at p=13 it is V^n(34 U^n+(4-i)conj(U)^n). The products U*conj(U)=5 and V*conj(V)=13 imply respective valuation 1 for U and V. At a forward zero n=4 mod48 and n=4 mod5, hence n=4 mod20. The 5-adic bracket is 15 mod25, while the 13-adic bracket is 2 mod13 since n=4 mod12. The two vanished parts therefore have exact valuations n+1 and n.",
    "Let G_p(n) be n plus the two unit terms. For n,m in the gate, h=n-m is divisible by 48. The unit bases to power48 equal 1 modulo p, hence their h-th powers are 1 modulo p^(v_p(h)+1), also for negative h. Thus v_p(G_p(n)-G_p(m))=v_p(n-m). The map extends continuously to Z_p using n=4+48k, and unique compatible Hensel roots at all powers exist since the correction slope is a unit. Denote the root in n coordinates alpha_p. Continuity and isometry give v_p(G_p(n))=v_p(n-alpha_p). If original F(n)=0, G_p(n) is minus the nonunit part, giving the exact contact equations above.",
    "At a zero n>=K, the two nonunit parts vanish mod p^K, so n has the computed root residues for p=5,13. Combine these with the earlier exact 2,3,7 CRT certificate. Since earlier lower bound exceeds K, no small index is missed. The least nonnegative representative c of the combined constraints excludes all n<c. This is an exact finite lower bound."
    ],upper_bound_found=False,lean_verified=False,
    limitations="Neither alpha_p is proved to lack arbitrarily long blocks of zero digits. Exact contact is stronger than fixed-modulus filters, but gives no effective global upper bound without further Diophantine separation. Negative-index nonvanishing does not transfer directly to positive indices. No novelty claim.")
Path(__file__).with_name('report.json').write_text(json.dumps(out,indent=2))
print(json.dumps({k:v for k,v in out.items() if k not in ('root_lifts','least_candidate','combined_period','proof')},ensure_ascii=False),flush=True)
print("LIFTS",[(z['p'],z['rounds'],z['seconds'],z['longest_observed_zero_digit_run']) for z in lifts],flush=True)

