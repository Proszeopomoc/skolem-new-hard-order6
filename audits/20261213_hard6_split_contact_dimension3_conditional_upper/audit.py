"""Conditional upper bound in dimension three via split-prime contact.
No unconditional claim, no new lower-bound search."""
from pathlib import Path
from math import gcd
from hashlib import sha256
from time import perf_counter
import json
P=Path(__file__).resolve().parents[1]
names=['20261213_hard6_reflection_contact','20261213_hard6_upper_only_subspace_triangle','20261213_hard6_rectangle_original_substitution']
paths=[P/x/'report.json' for x in names]
for f in paths:assert f.exists(),f
def mul(a,b):
    x,y=a;z,w=b;return x*z-y*w,x*w+y*z
def add(a,b):return a[0]+b[0],a[1]+b[1]
def conj(a):return a[0],-a[1]
def sc(a,k):return a[0]*k,a[1]*k
def norm(a):return a[0]**2+a[1]**2
def pw(a,n):
    r=(1,0)
    while n:
        if n&1:r=mul(a,r)
        a=mul(a,a);n//=2
    return r
def divexact(a,b):
    z=mul(a,conj(b));d=norm(b)
    assert z[0]%d==z[1]%d==0
    return z[0]//d,z[1]//d
U=(2,-1);V=(3,2);A=(8,1);B=(-4,7)
assert A==mul(U,V) and B==sc(mul(U,conj(V)),-1)
assert norm(U)==5 and norm(V)==13
# For n>=64, n^4<(13/5)^n, by induction with the ratios decreasing.
assert 64**4*5**64<13**64 and 65**4*5<64**4*13
# For all n>=64 n^2<65^n, also by induction.
assert 64**2<65**64 and 65**2<65*64**2
# Announced effective subspace theorem parameter epsilon=1/2.
r=3;forms=4;d=2;j=1
E=(16*(r+forms+1))**(3*r+70)*(d+1)**7*(j+1)**6*(((d+1)*(j+1)).bit_length())**7
assert E==128**79*3**14*64
Eold=160**82*3**14*64
# h(L)=ln34<4; log4<2; 2log65<9; total <16.
# h(x)=(n/2)ln65>2n. Therefore n>=8*2^E meets the announced threshold.
# h(y)<=4^3*4^2*(1+4)=5120. In Q(i), primitive Gaussian coeff height ln H.
# H>=5^(n/2) gives h(y)>=n/2 ln5>n/2; n>=8*2^E contradicts.
assert E>20 and 8*2**20>10240
start=perf_counter();count=0;primitive=0
for n in range(4,4097,48):
    u,v=pw(U,n),pw(V,n)
    aa,bb=pw(A,n),pw(B,n)
    a,b=conj(aa),bb
    assert a==mul(conj(u),conj(v)) and b==mul(u,conj(v))
    assert norm(a)==norm(b)==65**n
    G=add(add((n,0),sc(a,34)),mul((4,1),b))
    remainder=add(sc(aa,34),mul((4,-1),conj(bb)))
    assert add(G,remainder)[1]==0
    assert divexact(remainder,v)==add(sc(u,34),mul((4,-1),conj(u)))
    assert mul(u,a)==mul(conj(u),b)
    # Opposite Gaussian primes above 5; neither opposite factor divides.
    assert (u[0]+2*u[1])%5==0 and (u[0]-2*u[1])%5!=0
    assert (v[0]+5*v[1])%13==0 and (v[0]-5*v[1])%13!=0
    if n%13:
        # The common Gaussian factor of a,b is conjugate(V)^n, coprime to n.
        assert gcd(n,13)==1
        primitive+=1
    count+=1
out=dict(original="u_n=68Re(A^n)+8Re(B^n)-2Im(B^n)+n",
    input_hashes={p.parent.name:sha256(p.read_bytes()).hexdigest() for p in paths},
    vector=["n","conj(A)^n","B^n"],field="Q(i)",dimension=3,linear_forms=4,
    hypothetical_zero_product="n^2*65^(-3*n)*13^(-n) <= H_K(x)^(-7/2) for n>=64; H_K(x)=65^n",
    homogeneous_relation_height_lower="H >= 5^(n/2)",
    unconditional_consequence="Ordinary S-adic subspace theorem yields finitely many possible zero indices, but no computable upper cutoff via this proof.",
    conditional_cutoff="n < 2^(E+3)",E=str(E),E_digits=len(str(E)),
    previous_E=str(Eold),previous_E_digits=len(str(Eold)),ratio_exponents_rounded=f"{Eold/E:.6e}",
    external_unproved_assumption="EffectiveSubspace announced 7 December 2026; the archive has statements only, no proof. The bound is conditional on the precise announced statement and standard place normalization.",
    source="https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/#VI",
    actual_identity_controls=count,primitive_vector_controls=primitive,
    lower_bound_increased=False,upper_bound_found_unconditional=False,lean_verified=False,
    proof=[
    "Set a=conj(A)^n=conj(U)^n conj(V)^n, b=B^n=U^n conj(V)^n on the even gate. At an original zero G=n+34a+(4+i)b equals the negative of V^n*(34U^n+(4-i)conj(U)^n), an integer in Z[i]. Thus at the prime ideal (V) its normalized absolute value is <=13^(-n). This requires no new root lift. Both a,b are units at (V). By earlier gate n is coprime to 5 and13 at a hypothetical zero.",
    "Use x=(n,a,b) in K=Q(i) and the four finite places over5,13. Its coordinates are primitive Gaussian integers since gcd(a,b)=conj(V)^n up to a unit, coprime to n. Hence the projective relative height H_K(x)=65^n for n>=64, since all finite max norms are1 and the squared complex modulus max is65^n. At infinity use the three coordinate forms; the normalized product is n^2/65^n. At all four finite places also use coordinate forms except at (V), replace first coordinate by L=n+34a+(4+i)b. The selected forms remain independent. The finite product is <=65^(-2n)*13^(-n), since n is a unit at these four places, a,b each supported at these places, and the extra form has the stated contact. Hence total product <=n^2*65^(-3n)*13^(-n)<=H_K(x)^(-7/2), using n^4<(13/5)^n for n>=64.",
    "For any nonzero relation c*n+d*a+e*b=0 with primitive Gaussian coefficients and height H=max(|c|,|d|,|e|), if c!=0 then conj(V)^n divides c*n and hence c, so H>=13^(n/2). If c=0, coprimality of U and conj(U) gives H>=5^(n/2) by cancelling conj(V)^n. Thus all relations have absolute logarithmic projective height >= (n/2)ln5. Ordinary subspace theorem gives finitely many fixed proper subspaces, hence finitely many fixed relations; the lower bound shows indices on each bounded, but ordinary theorem does not specify the relation heights.",
    "Conditionally assume the announced EffectiveSubspace theorem in the linked translation. Use r=3, R_forms=4, degree d=2, parameter j=1, epsilon=1/2. Its B=2^E with E=128^79*3^14*64. Form height is ln34<4 (primitive coefficient tuple including1). Discriminant magnitude4; sum log prime-ideal norms=2ln65<9. Their total with1 is <16. Since h(x)=(n/2)ln65>2n, n>=8B meets the theorem's strict height threshold. The asserted conclusion supplies a nonzero relation of projective height <=4^3*4^2*(1+h(L))<5120. This contradicts the preceding lower bound for n>=8B. Thus n<2^(E+3) for every possible zero, conditional on that announced theorem. No computation of this gigantic integer is needed; E is given exactly.",
    "The finite checks verify exact Gaussian factor identities and explicit inequalities, not the unproved external theorem. No unconditional upper bound is claimed. No new lower bound, no new candidate search and no Lean formalization."
    ],elapsed_seconds=perf_counter()-start)
Path(__file__).with_name('report.json').write_text(json.dumps(out,indent=2))
print(json.dumps({k:v for k,v in out.items() if k not in ('proof','input_hashes')},indent=2),flush=True)

