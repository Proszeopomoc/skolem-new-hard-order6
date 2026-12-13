"""Exact lattice obstruction to low-height algebraic relations for split-prime roots.
No change to the original recurrence. LLL only proposes a basis; the certificate
is verified by exact determinant, membership and rational inverse arithmetic.
"""
from pathlib import Path
from fractions import Fraction
from math import gcd
from time import perf_counter
import json
from flint import fmpz_mat
P=Path(__file__).resolve().parents[1]
old=json.loads((P/'20261213_hard6_reflection_contact'/'report.json').read_text())
rr={v['p']:(v['p']**v['K'],int(v['residue'])) for v in old['root_lifts']}
m,a=rr[5];q,b=rr[13];assert gcd(m,q)==1
r=a+m*((b-a)*pow(m,-1,q)%q);M=m*q
assert r%m==a and r%q==b
# Verify both roots directly, independently of previous lifting.
def iroot(p,K):
    r={5:2,13:5}[p];k=1
    while k<K:
        e=min(2*k,K);q=p**e;r=(r-(r*r+1)*pow(2*r,-1,q))%q;k=e
    assert (r*r+1)%p**K==0
    return r
for p,(q,b) in rr.items():
    i=iroot(p,1024)
    t=-4-7*i if p==5 else -4+7*i
    assert (b+34*pow(8-i,b,q)+(4-i if p==5 else 4+i)*pow(t,b,q))%q==0 or (b%48!=4)
    # The canonical root residue b is not necessarily 4 mod48. Lift to gate.
    n=b+q*((4-b)*pow(q,-1,48)%48)
    assert n%48==4 and (n+34*pow(8-i,n,q)+(4-i if p==5 else 4+i)*pow(t,n,q))%q==0
def check(mod,res,d):
    t0=perf_counter();N=d+1
    powers=[pow(res,j,mod) for j in range(N)]
    B=[[0]*N for _ in range(N)]
    B[0][0]=mod
    for j in range(1,N):
        B[j][0]=-powers[j];B[j][j]=1
    A=fmpz_mat(B)
    L,T=A.lll(transform=True)
    assert T*A==L and abs(int(T.det()))==1
    assert abs(int(L.det()))==mod
    rows=[[int(L[i,j]) for j in range(N)] for i in range(N)]
    assert all(sum(x*y for x,y in zip(row,powers))%mod==0 for row in rows)
    inv=L.inv()
    assert L*inv==fmpz_mat([[int(i==j) for j in range(N)] for i in range(N)])
    # If integer polynomial coefficient row v has ||v||_infty <= H,
    # each integer coordinate of v*L^-1 has abs <= H*column_sum.
    # H*max_column_sum < 1 forces all coordinates to vanish.
    sums=[sum((abs(Fraction(str(inv[i,j]))) for i in range(N)),Fraction()) for j in range(N)]
    S=max(sums)
    H=(S.denominator-1)//S.numerator
    assert H*S<1 and (H+1)*S>=1
    return dict(degree=d,coefficient_height_excluded=str(H),
                height_power_of_two=H.bit_length()-1,
                exact_inverse_norm_numerator=str(S.numerator),exact_inverse_norm_denominator=str(S.denominator),
                reduced_basis=[[str(x) for x in row] for row in rows],seconds=perf_counter()-t0)
results={}
for name,mod,res in [('5',m,a),('13',q,b),('joint',M,r)]:
    results[name]=[]
    for d in (1,2,4,8,16):
        z=check(mod,res,d);results[name].append(z)
        print('CERT',name,d,z['height_power_of_two'],round(z['seconds'],3),flush=True)
# Conditional lemma: for P integral nonzero of degree d, height H,
# at any hypothetical forward zero n with P(alpha5)=P(alpha13)=0,
# 5^(n+1)*13^n divides P(n), by polynomial factor identity in Z_p.
# If P vanishes at only alpha_p use p^n. For n>=1, |P(n)|<=(d+1)H n^d.
# For n>1+H, Cauchy's bound rules out P(n)=0 (leading coefficient >=1).
# Therefore explicit bound follows if an actual annihilating polynomial
# is given, but no such polynomial has been established.
out=dict(precision_digits=1024,combined_modulus_bits=M.bit_length(),results=results,
    proof="The row lattice consists exactly of integer coefficient vectors v satisfying sum(v_j*r^j)=0 mod M (or a single prime power). The original basis has determinant M and generates it by subtracting each nonconstant coefficient row. The LLL basis is verified unimodular and the inverse verified exactly. For a coefficient vector with height <= H, each coordinate in that basis is bounded by H times the maximal absolute inverse column sum, strictly less than 1. Its coordinates are integers, so it must be zero. Thus every stated height exclusion is rigorous for polynomials of degree at most d, not just for the tested vectors.",
    conditional_upper_bound="If either p-adic root alpha_p has a nonzero annihilating polynomial P in Z[X] of degree d and height H, any hypothetical zero n>1+H obeys p^n <= |P(n)| <= (d+1)*H*n^d. If the same polynomial annihilates both roots, 5*65^n <= |P(n)|. Either inequality yields a computable upper bound once d,H are known. Proof: P(n)-P(alpha_p) divisible by n-alpha_p in Z_p; the previous exact contact yields the divisibility. Cauchy root bound excludes P(n)=0 for n>1+H.",
    upper_bound_found=False,lean_verified=False,
    limitations="No claim of transcendence, algebraicity or absence of all polynomial relations. Lattice certificates exclude only specified bounded heights and degrees. The conditional implication is not an unconditional bound. No claim of novelty.")
Path(__file__).with_name('report.json').write_text(json.dumps(out,indent=2))
print('RESULT',json.dumps({k:[(z['degree'],z['height_power_of_two']) for z in v] for k,v in results.items()}),flush=True)

