"""Audit dependence of lower bounds, without lifting or excluding new indices."""
import json,sys
from pathlib import Path
from math import gcd,log2
from hashlib import sha256
from time import perf_counter
sys.set_int_max_str_digits(100000)
P=Path(__file__).resolve().parents[1]
names=['reflection_contact','geometry_padic_equivalence','2293_renormalized_crt','mixed_newton_tail_word']
paths=[P/('20261213_hard6_'+x)/'report.json' for x in names]
a,b,g,c=[json.loads(p.read_text()) for p in paths]
r0,M0=int(a['least_candidate']),int(a['combined_period'])
r1,M1=int(b['least_candidate']),int(b['combined_period'])
L=int(g['new_exact_lower_bound'])
r2,M2=int(c['extended_crt_residue']),int(c['extended_crt_modulus'])
def factors(m):
    out={}
    for p in (2,3,5,7,13):
        v=0
        while m%p==0:m//=p;v+=1
        out[str(p)]=v
    assert m==1
    return out
def metrics(r,m):
    return dict(bound_exp=r.bit_length()-1,modulus_exp=m.bit_length()-1,modulus_factors=factors(m),relative_position=r/m)
assert 0<r0<M0 and 0<r1<M1 and 0<r2<M2
assert M1%M0==0 and r1%M0==r0
assert M2%M1==0 and r2%M1==r1
q1=M1//M0;q2=M2//M1
j1=(r1-r0)//M0;j2=(r2-r1)//M1
assert 0<=j1<q1 and 0<=j2<q2
assert q1==65**3072 and q2==7**1316
assert L==r1+65536*M1
assert j2>=65536
# old CRT and geometry constraints are subsumed by the stronger CRT.
assert r2>=L
# exact equivalence between a refinement and a residue on old candidate index.
# For any j>=0, r1+j*M1 is in the new progression iff j=j2 mod q2.
for t in range(-4,5):
    j=j2+t
    assert ((r1+j*M1-r2)%M2==0)==((j-j2)%q2==0)
for k in (0,1,2,100):
    assert r1+(j2+k*q2)*M1==r2+k*M2
# Information content: log2(M) for CRT; phase scan changes no modulus.
# No evaluation at a new candidate and no new exclusion.
out=dict(original="u_n=68Re(A^n)+8Re(B^n)-2Im(B^n)+n",
    input_hashes={p.parent.name:sha256(p.read_bytes()).hexdigest() for p in paths},
    bounds=[dict(stage='old split CRT',**metrics(r0,M0)),dict(stage='extended split CRT',**metrics(r1,M1)),
      dict(stage='phase block',bound_exp=L.bit_length()-1,modulus_exp=M1.bit_length()-1,scanned=65536,relative_position=L/M1),
      dict(stage='mixed Newton CRT',**metrics(r2,M2))],
    first_modulus_multiplier="65^3072",first_added_information_bits=log2(q1),
    first_index_offset_bits=j1.bit_length(),first_offset_fraction=j1/q1,
    last_modulus_multiplier="7^1316",last_added_information_bits=log2(q2),
    last_index_offset_bits=j2.bit_length(),last_offset_fraction=j2/q2,
    geometry_scan_redundant_after_latest_CRT=True,independent_lower_bound_methods=False,
    exact_relation="old n=r1+j*M1; refined n iff j congruent j2 mod 7^1316; phase scan only j>=65536",
    proof=[
    "If one CRT modulus divides the next, uniqueness of the congruence implies r_new=r_old+j*M_old with 0<=j<M_new/M_old. The progression is nested, not three independent estimates of the same extremum. Here the first refinement adds 3072 digits at both 5 and 13, multiplying the modulus by 65^3072. The latest mixed-base refinement only adds 1316 digits at 7 because the other four primes already had the requisite precision. Its modulus is the previous modulus times 7^1316. The actual increase in the least representative depends on the new residue j, not just the number of bits of the modulus.",
    "The geometric scan removes the first 65536 members of the earlier CRT progression without changing its modulus. The latest CRT refinement has its least representative beyond this entire block, so the geometric scan does not improve the latest lower bound. It remains a valid independent verification of those particular indices.",
    "For the latest CRT, every possible solution is r2+k*M2 with k>=0. For any finite refinement this set is infinite. The congruence nesting plus the finite phase scan cannot establish an upper bound or the existence of a zero. The relevant remaining problem is to exclude every k>=0 using a uniform argument. No new candidate is tested or eliminated by this audit."
    ],upper_bound_found=False,lower_bound_increased=False,lean_verified=False)
Path(__file__).with_name('report.json').write_text(json.dumps(out,indent=2))
print(json.dumps({k:v for k,v in out.items() if k not in ('proof','input_hashes')},indent=2),flush=True)

