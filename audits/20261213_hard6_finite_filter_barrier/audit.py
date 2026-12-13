"""Show why the finite prime-support and CRT filters cannot yield a global upper bound."""
from pathlib import Path
from math import gcd
import json
P=Path(__file__).resolve().parents[1]
crt=json.loads((P/'20261213_hard6_corotating_crt'/'report.json').read_text())
c=int(crt['least_candidate']);M=int(crt['combined_period'])
for p,r in [(5,4),(13,6)]:
    c+=M*((r-c)*pow(M,-1,p)%p);M*=p
assert c%4==0 and M%4==0
a,H=c//4,M//4
assert 0<a<H and gcd(a,H)==1 and a%13==8 and a%12==1
assert all(a%p!=0 for p in (2,3,5,7,13))
out=dict(modulus_bits=H.bit_length(),unit_residue_verified=True,
    proof="For fixed H and a coprime to H, the prime number theorem for arithmetic progressions implies that for every sufficiently large real X, the interval [X,2X] contains primes p=1 mod H and q=a mod H. They are distinct since a=8 mod13. Then n=4*p*q is c mod M, exceeds every fixed bound as X increases, has no odd prime factors <=50000, has no repeated odd prime factor, and n/4 is neither a square nor a prime power. Both previously derived cofactor inequalities hold for sufficiently large X since p,q are within a factor two. Hence the finite prime-support and fixed CRT filters, even combined with the general cofactor inequality, do not impose an upper bound on the largest prime divisor.",
    limitation="These are not zeros and have not been shown to pass the orbital phase condition modulo their own large prime factors. This proves an insufficiency of the specified filters, not impossibility of a different proof. The prime number theorem in arithmetic progressions is invoked as a standard theorem; no huge primes were actually generated. No Lean verification.",
    upper_bound_found=False)
Path(__file__).with_name('report.json').write_text(json.dumps(out,indent=2))
print(json.dumps(out),flush=True)

