"""Independent scalar cross-check using the original six-term recurrence.

Use the recurrence directly, not the Gaussian vector or Jacobi routines.
For primes in the fixed set, enumerate a complete state cycle and check
each claimed excluded candidate. This is separate evidence for the bound.
"""
import json,sys
from pathlib import Path
sys.set_int_max_str_digits(100000)
root=Path(__file__).resolve().parents[1]
src=json.loads((root/"audits/20261213_hard6_mixed_newton_tail_word/report.json").read_text())
cert=json.loads((root/"vector-crt/report.json").read_text())
r=int(src["extended_crt_residue"]); M=int(src["extended_crt_modulus"])
J=cert["first_not_excluded"]
assert J==256 and int(cert["new_lower_bound"])==r+J*M
initial=[76,499,4134,37393,228720,1799543]
coeff=[10,-19,532,-5267,8970,-4225]
cycles={}
for p in (11,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97):
    state=[v%p for v in initial];first=state[:]; vals=[]
    bound=p*(p*p-1)
    for t in range(bound):
        vals.append(state[0])
        state=state[1:]+[sum(a*b for a,b in zip(coeff,reversed(state)))%p]
        if state==first:break
    assert state==first
    cycles[p]=vals
    if all(any(v[(r+j*M)%len(v)] for v in cycles.values()) for j in range(J)):
        break
rows=[]
for j in range(J):
    n=r+j*M
    for p,v in cycles.items():
        a=v[n%len(v)]
        if a:
            rows.append(dict(j=j,prime=p,period=len(v),residue=a));break
    else:raise AssertionError(f"unverified j={j}")
out={"status":"PASS","verified":len(rows),"periods":{str(p):len(v) for p,v in cycles.items()},
     "scope":"independent ordinary recurrence modular witnesses for each of the 256 candidates", "rows":rows}
(root/"vector-crt/independent_scalar_verification.json").write_text(json.dumps(out,indent=2)+"\n")
print("INDEPENDENT SCALAR PASS",len(rows),out["periods"])