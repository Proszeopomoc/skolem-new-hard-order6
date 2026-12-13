"""Descending prime-phase compatibility for hard6, exact integer arithmetic."""
from pathlib import Path
from math import gcd,isqrt
from collections import Counter
import json,time
P=Path(__file__).resolve().parents[1]
old=json.loads((P/'20261213_hard6_orbital_smooth'/'report.json').read_text())
crt=json.loads((P/'20261213_hard6_corotating_crt'/'report.json').read_text())
c=int(crt['least_candidate']);M=int(crt['combined_period'])
# Known necessary congruences, from previous proofs.
for q,r in [(5,4),(13,6)]:
    c+=M*((r-c)*pow(M,-1,q)%q);M*=q
assert c%48==4 and c%5==4 and c%13==6
assert c%7!=0
N=old['prime_limit']
rows={z['p']:z for z in old['records']}
def factors(n):
    d={};q=2
    while q*q<=n:
        while n%q==0:d[q]=d.get(q,0)+1;n//=q
        q+=1 if q==2 else 2
    if n>1:d[n]=1
    return d
def compatible(r,L,s,T):
    return (r-s)%gcd(L,T)==0
def initial(z):
    p=z['p'];L=z['L'];g=gcd(M,L)
    assert p not in (2,3,5,13) and all(2<=q<p for q in factors(L))
    # If p divides n and r is a possible phase, combine n=r mod L, n=0 mod p.
    # Since p is coprime to L and M (except 7, already impossible), the
    # phase compatibility is exactly the gcd test.
    return [r for r in z['first_hits'] if (r-c)%g==0 and (c%p==0 or M%p!=0)]
t0=time.perf_counter()
survive={};stats=Counter();evidence=[];least=[]
for p,z in sorted(rows.items()):
    L=z['L'];rr=initial(z);good=[]
    stats['initial_phases']+=len(z['first_hits'])
    stats['base_compatible_phases']+=len(rr)
    if z['first_hits'] and not rr:stats['base_excluded_primes']+=1
    for r in rr:
        bad=[]
        # If q|L and q|r then q|n. q<p always, so its status has been
        # determined already. If q^2|gcd(r,L) then exponent exceeds 1.
        for q,e in factors(gcd(r,L)).items():
            if q==2:
                if e>2:bad.append([q,'2-adic exponent'])
                continue
            if e>1:
                bad.append([q,'odd square divides index']);continue
            if q not in survive or not survive[q]:
                bad.append([q,'required divisor impossible']);continue
            T=rows[q]['L']
            # n must have q phase AND p phase. Also p|n and q|n.
            if not any(compatible(r,L,s,T) for s in survive[q]):
                bad.append([q,'incompatible required divisor phase'])
        if bad:
            stats['dependency_removed_phases']+=1
            evidence.append(dict(p=p,L=L,r=r,reasons=bad))
        else:
            good.append(r)
            # If p is the smallest odd prime factor, no odd q<p divides n.
            if gcd(r,L)%2==0 and not any(q!=2 for q in factors(gcd(r,L))):
                least.append(p)
    survive[p]=good
    if rr and not good:stats['dependency_excluded_primes']+=1
allowed=[p for p,v in survive.items() if v]
prod=4
for p in allowed:prod*=p
# Independent checks of actual compatible phase arithmetic for every
# survivor. (Not testing possible zeros; finite phase constraints.)
for p in allowed:
    L=rows[p]['L']
    for r in survive[p]:
        assert compatible(r,L,c,M)
        for q,e in factors(gcd(r,L)).items():
            if q!=2:
                assert e==1 and q in allowed and any(compatible(r,L,s,rows[q]['L']) for s in survive[q])
# Additional restriction on an index with only one large prime:
# if n=4 p^a b with all prime factors of b <=N, b divides prod/4.
# Frobenius implies p divides S(4b) or its conjugate-sign version.
# The preceding exact bound p<77*65^(2b) is effective once b bounded,
# but its value for the entire divisor set is astronomically large.
out=dict(prime_limit=N,old_allowed=len(old['permitted_primes']),new_allowed=len(allowed),
         allowed=allowed,least_odd_prime_candidates=sorted(set(least)),
         least_odd_prime_candidate_count=len(set(least)),maximum_smooth_index_bits=prod.bit_length(),
         phases_before=stats['initial_phases'],phases_after_base=stats['base_compatible_phases'],
         phases_after_dependencies=sum(map(len,survive.values())),stats=dict(stats),
         eliminated=[p for p in old['permitted_primes'] if p not in allowed],
         survivor_phases={str(p):survive[p] for p in allowed},dependency_evidence=evidence,
         elapsed_seconds=time.perf_counter()-t0,upper_bound_found=False,lean_verified=False,
         proof="For an integer zero n, each odd divisor p<=N must be in an admissible phase r=n mod L_p. It must agree with the prior CRT and mod5/mod13 restrictions modulo gcd(M,L_p). Each prime q dividing gcd(r,L_p) also divides n. For odd p>=7 every prime divisor of L_p=p±1 is strictly smaller than p; ascending induction therefore permits elimination if q is impossible, if q^2 divides n, or if q has no phase compatible modulo gcd(L_p,L_q). The square exclusions are from the preceding exact phase certificate. If p is smallest odd divisor, its phase must have gcd(r,L_p) a power of 2. Thus results apply globally, including indices larger than all previous finite certificates.",
         limitations="Only primes up to the previous cutoff. No bound on greatest prime or on number of distinct larger primes. Pairwise compatibility is necessary, not sufficient. No claim of novelty or full solution.")
Path(__file__).with_name('report.json').write_text(json.dumps(out,indent=2))
print(json.dumps({k:v for k,v in out.items() if k not in ('allowed','least_odd_prime_candidates','eliminated','survivor_phases','dependency_evidence','proof')},ensure_ascii=False),flush=True)
print("LEAST_FIRST",sorted(set(least))[:20],flush=True)

