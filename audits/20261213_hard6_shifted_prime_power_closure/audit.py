"""Close the last shifted-prime-power family using proven primality."""
from pathlib import Path
from hashlib import sha256
from math import gcd
from flint import fmpz,__version__
import json
P=Path(__file__).resolve().parents[1]
src=P/'20261213_hard6_adaptive_shifted_prime_power'/'report.json'
old=json.loads(src.read_text())
assert old['unresolved_offsets']==[-6]
p=38824136522367275753236370123977635146913071
K=776482730447345515064727402479552702938261420
assert K==20*p==old['offset_minus6_integer']
assert fmpz(p).is_prime()==1
assert p%780==71
allowed=old['residue_classes']['-6']['-1']
assert allowed==[367,523,547,607,703,763] and p%780 not in allowed
# Independent complete power residue check.
q=p%780;par=1;seen=set()
while (q,par) not in seen:
    seen.add((q,par))
    assert not ((q-6)%12==1 and (q-6)%5==1 and (q-6)%13==8)
    q=q*p%780;par^=1
# p=2,5 are incompatible with prior gate for c=-6.
for r in (2,5):
    q=r%780;seen2=set()
    while q not in seen2:
        seen2.add(q)
        assert not ((q-6)%12==1 and (q-6)%5==1 and (q-6)%13==8)
        q=q*r%780
out=dict(original=old['original'],prior_sha256=sha256(src.read_bytes()).hexdigest(),
    factorization=[2,2,5,str(p)],prime_bits=p.bit_length(),flint_version=__version__,primality_proved=True,prime_residue=p%780,
    full_power_cycle_states=len(seen),offsets_excluded=list(range(-9,10)),all_19_families_excluded=True,
    theorem="If u_n=0, m=n/4 is at distance at least 10 from every positive prime power p^a (a>=1).",
    proof="The previous audit excludes every offset c=-9..9 other than -6. For c=-6, Frobenius forces p to divide K=20 times the displayed prime. FLINT fmpz.is_prime is a proven primality test, not is_probabprime. The only possible odd primes are 5 and the displayed prime; neither has a power satisfying all three index residues after subtracting 6. The explicit complete cycle proves incompatibility. Thus every offset in the range is excluded globally. This gives no upper index bound, since integers far from prime powers need not be bounded.",
    source="https://flintlib.org/doc/fmpz/fmpz_is_prime.html",
    lower_bound_increased=False,upper_bound_found=False,lean_verified=False)
Path(__file__).with_name('report.json').write_text(json.dumps(out,indent=2))
print(json.dumps(out,indent=2),flush=True)

