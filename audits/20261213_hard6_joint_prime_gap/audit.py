"""Joint prime-orbit resonance and gap obstruction for n=4*p*q.
Exact arithmetic, original recurrence unchanged.
"""
from pathlib import Path
from math import gcd,isqrt
from time import perf_counter
import json
P=Path(__file__).resolve().parents[1]
old=json.loads((P/'20261213_hard6_corotating_crt'/'report.json').read_text())
c=int(old['least_candidate']);M=int(old['combined_period'])
assert c>=2**9396 and c%48==4 and M%48==0
for mod,r in ((5,4),(13,6)):
    c+=M*((r-c)*pow(M,-1,mod)%mod);M*=mod
assert c%4==M%4==0
a,H=c//4,M//4
assert gcd(a,H)==1 and a%12==1 and a%13==8
def mul(a,b,m=None):
    x,y=a;z,w=b;t=x*z-y*w,x*w+y*z
    return t if m is None else tuple(u%m for u in t)
def pw(a,n,m=None):
    r=(1,0)
    while n:
        if n&1:r=mul(a,r,m)
        a=mul(a,a,m);n//=2
    return r
def S(n,m=None):
    # For negative n use the integral reflected numerator.
    x,y=pw((8,1),abs(n),m);z,w=pw((-4,7),abs(n),m)
    t=68*x+8*z+(-2 if n>=0 else 2)*w
    return t if m is None else t%m
def prime(p):
    return p>=2 and all(p%d for d in range(2,isqrt(p)+1))
# S(negative h) represents the negative-index dominant sum multiplied by 65^|h|.
# Nonzero for all nonzero multiples of four, by exact cycle mod 13.
for v in ((8,1),(-4,7)):
    for r in (4,8,12):assert pw(v,r+12,13)==pw(v,r,13)
assert [[S(sign*r,13) for r in (4,8,12)] for sign in (1,-1)]==[[7,3,4],[10,6,7]]
# Direct independent test of the two modular zero equivalences.
ps=[p for p in range(7,300) if p!=13 and prime(p)]
controls=0
for i,p in enumerate(ps):
    for q in ps[i+1:]:
        d=q-p;n=4*p*q
        ep=1 if p%4==1 else -1;eq=1 if q%4==1 else -1
        assert (n-4*(1+ep*d))%(p-ep)==0
        assert (n-4*(1-eq*d))%(q-eq)==0
        assert (S(n,p)==0)==(S(4*(1+ep*d),p)==0)
        assert (S(n,q)==0)==(S(4*(1-eq*d),q)==0)
        controls+=2
# n/4=pq=1 mod12 implies p=q mod12 and d=0 mod12.
# Both eps are identical. In either case one prime divides the same
# nonzero constant C=|S(-4*(d-1))| and the other differs by d.
# Thus n <= 4*C*(C+d). This is an exact joint constraint.
records=[];d=12;first_not_excluded=None
while d<=1200:
    C=abs(S(-4*(d-1)))
    assert C>0 and C<77*65**(2*(d-1))
    bound=4*C*(C+d)
    eliminated=bound<2**9396
    records.append(dict(gap=d,constant_bits=C.bit_length(),index_upper_bits=bound.bit_length(),excluded=eliminated))
    if not eliminated:
        first_not_excluded=d
        break
    d+=12
assert first_not_excluded is not None
# The product identity (p+q)^2/4 = m+(d/2)^2 gives extra constraints.
def possible_square(x,p,K):
    mod=p**K;x%=mod
    if not x:return True
    v=0
    while x%p==0:x//=p;v+=1
    if v%2:return False
    if p==2:
        return x%2**min(3,K-v)==1
    return pow(x%p,(p-1)//2,p)==1
sqtests=[(2,4094),(3,2048),(7,732),(5,1),(13,1)]
assert all(H%(p**k)==0 for p,k in sqtests)
gap_res=[]
for d in range(12,12001,12):
    x=a+(d//2)**2
    bad=[p for p,k in sqtests if not possible_square(x,p,k)]
    gap_res.append(dict(gap=d,excluded_moduli=bad))
first_possible=next(z['gap'] for z in gap_res if z['gap']>=first_not_excluded and not z['excluded_moduli'])
# All d below first_possible excluded by either of two proven necessary tests.
assert all(z['gap']<first_not_excluded or z['excluded_moduli'] for z in gap_res if z['gap']<first_possible)
out=dict(pair_modular_controls=controls,first_gap_not_excluded_by_magnitude=first_not_excluded,
    necessary_gap_at_least=first_possible,examined_gap_classes=len(gap_res),
    gaps_passing_square_filters=sum(not z['excluded_moduli'] for z in gap_res),
    magnitude_records=records,gap_records=gap_res,
    exact_pair_conditions="If n=4*p*q is a zero, p<q and d=q-p, then d=0 mod12, eps=1 for p=1 mod4 and -1 otherwise; p divides S(4*(1+eps*d)), q divides S(4*(1-eps*d)), where negative S denotes integral reflected numerator.",
    general_gap_bound="n <= 4*C*(C+d), C=|S(-4*(d-1))| < 77*65^(2*(d-1)); hence p<77*65^(2*(d-1)). This holds for every hypothetical semiprime cofactor, not just tested prime pairs.",
    proof="The norm-one orbit ratios have period dividing p-eps in the Gaussian ring modulo p. For even exponents the joint orbital polynomial is the dominant sum times an invertible factor. For negative exponents replace the sum by its integral reflected numerator (multiply by 65^abs(h)). Since p=eps mod(p-eps) and q=eps+d mod(p-eps), n=4*(1+eps*d) mod(p-eps); similarly for q. p,q share their residue modulo12 because pq=1 mod12 and all units mod12 are self-inverse. The reflected constant is nonzero by the mod13 cycle. One of the primes divides it; the other is at most C+d. Thus any zero of the stated form is bounded for each fixed gap. The exact CRT lower bound excludes the finite initial gaps whose upper bounds are smaller; the square condition excludes additional gaps. Square tests are necessary conditions only.",
    limitations="No restriction that d stays bounded, no exclusion of all semiprime cofactors, no result for arbitrary factorization of m beyond earlier lemmas, no global upper bound. New proof not checked in Lean. No novelty claim.",
    upper_bound_found=False,lean_verified=False)
Path(__file__).with_name('report.json').write_text(json.dumps(out,indent=2))
print(json.dumps({k:v for k,v in out.items() if k not in ('magnitude_records','gap_records','proof')},ensure_ascii=False),flush=True)

