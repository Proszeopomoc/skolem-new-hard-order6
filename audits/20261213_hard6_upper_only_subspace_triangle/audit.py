"""Upper-only separation audit: subspace theorem plus Gaussian triangle height.
No new lower bound. Conditional effective theorem is an announced statement, not an accepted proof.
"""
from pathlib import Path
from hashlib import sha256
from math import log
import json
P=Path(__file__).resolve().parents[1]
src=P/'20261213_hard6_triangle_inverse'/'report.json'
latest=P/'20261213_hard6_lower_bound_dependence'/'report.json'
assert src.exists() and latest.exists()
def mul(a,b):
    x,y=a;z,w=b;return (x*z-y*w,x*w+y*z)
def conj(a):return (a[0],-a[1])
def norm(a):return a[0]**2+a[1]**2
def pw(a,n):
    r=(1,0)
    while n:
        if n&1:r=mul(r,a)
        a=mul(a,a);n//=2
    return r
U,V=(2,-1),(3,2)
A,B=(8,1),(-4,7)
assert mul(U,V)==A and mul(U,conj(V))==(-B[0],-B[1])
assert norm(U)==5 and norm(V)==13
roots=[A,conj(A),B,conj(B)]
locs=[(5,2),(5,3),(13,5),(13,8)]
W=[[int((a+b*i)%p==0) for a,b in roots] for p,i in locs]
assert W==[[1,0,1,0],[0,1,0,1],[1,0,0,1],[0,1,1,0]]
assert all(sum(row)==2 and min(row)==0 for row in W)
# Announced effective subspace statement, using four coordinates and five forms:
# coordinate forms e1..e4 and weighted sum S.
dim,forms,degree,parameter=4,5,2,1
E=(16*(dim+forms+1))**(3*dim+70)*(degree+1)**7*(parameter+1)**6*((((degree+1)*(parameter+1)).bit_length()-1)+1)**7
assert E==160**82*3**14*64
assert E>37759
# Crude, exact numerical margins (log 34<4, log4<2, log5<2, log13<3).
# h(y) <= 4^4*25*(1+log34) <32000;
# log 2>1/2 implies H<2^64000.
# H>=0.5*(13/5)^(n/2)>2^(n/2-1), so n<128002<2^17.
assert 4**4*25*5==32000 and 128002<2**17
assert 13>2*5
# n<65^(n/4) for all integers n>=4 (induction).
assert 4**4<65**4
assert 5**4<65*4**4
# At even n>=4, S nonzero is not required in the subspace argument.
checks=0
for n in range(4,4097,48):
    u,v=pw(U,n),pw(V,n)
    a,b=pw(A,n);c,d=pw(B,n)
    assert mul(u,v)==(a,b) and mul(u,conj(v))==(c,d)
    assert norm((a,b))==norm((c,d))==65**n
    s=68*a+8*c-2*d
    assert (s*s<=65**(n//2))==(abs(s)**4<=65**n)
    assert n**4<65**n
    checks+=5
out=dict(original="u_n=68Re(A^n)+8Re(B^n)-2Im(B^n)+n",
    prior_hashes={p.parent.name:sha256(p.read_bytes()).hexdigest() for p in (src,latest)},
    unconditional_eventual_separation="For all sufficiently large n=4 mod48, |S(n)|>65^(n/4); the threshold is not effective from this proof.",
    projective_height="H_K(x)=65^n; h(x)=n*log(65)/2",
    subspace_product="65^(-4*n)*|S(n)|^2/65^n",
    gaussian_relation_height_lower_bound="H >= (13/5)^(n/2)/2",
    announced_subspace_exponent=str(E),announced_exponent_bit_length=E.bit_length(),announced_exponent_decimal_digits=len(str(E)),
    conditional_upper_index="n < 2^(E+5)",
    conditional_exceptional_relation_index_cap=128002,
    previous_lower_bound="2^37759",lower_bound_increased=False,
    conditional_upper_bound_found=True,unconditional_effective_upper_bound_found=False,
    exact_geometry_checks=checks,lean_verified=False,
    source="https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/#VI",
    proof=[
    "Take K=Q(i), x=(A^n,conj(A)^n,B^n,conj(B)^n), n even. Use the usual product-formula absolute values with complex absolute value squared, and finite Gaussian prime values normalized by inverse norm. At infinity the max is 65^n; at each finite place at least one coordinate is a unit. Thus H_K(x)=65^n and h(x)=n log(65)/2. At infinity use the weighted sum S and coordinate forms e2,e3,e4; they are independent. At the four Gaussian primes over 5,13 use all coordinate forms. Each coordinate has a total finite product 65^(-n); hence the normalized product of forms is 65^(-4n)*|S|^2/65^n. When |S|<=65^(n/4), this is at most H_K(x)^(-4-1/2).",
    "The ordinary S-adic subspace theorem therefore places every such x in finitely many proper K-linear subspaces. For each subspace choose one nonzero homogeneous Gaussian-integer relation, clearing denominators. For any relation with coefficient maximum modulus H, group the terms as C*v+E0*conj(v)=0, C=a*u+d*conj(u), E0=c*u+b*conj(u) for u=U^n, v=V^n. The Gaussian numbers v,conj(v) are coprime. If C is nonzero then conj(v) divides C, giving 13^(n/2)<=2H*5^(n/2). If C=0, E0=0 too, and coprimality of u,conj(u) implies a nonzero coefficient has modulus at least 5^(n/2). In either case H>=0.5*(13/5)^(n/2). Every fixed relation permits only bounded n. A finite union yields the unconditional eventual bound |S|>65^(n/4), but the theorem does not give the needed effective height cap on the selected relations. This is a specialization of the known subspace-theorem growth argument, not a novelty claim.",
    "Conditional calculation: the December 7 announced EffectiveSubspace statement, as transcribed by Michael Rubinstein, gives a small-height hyperplane once h(x)>2^E*(1+h(L)+log|D_K|+sum log Nv). Here d=2,r=4,R=5, auxiliary n=1, E=160^82*3^14*64. h(L)=log34<4, log|D_K|=log4<2, sum log Nv=2log5+2log13<10. Therefore n>=2^(E+5) satisfies the height condition. It would produce a relation y of projective height h(y)<=4^4*25*(1+h(L))<32000. Since Z[i] is a PID, take primitive Gaussian integer coefficients. Their finite-place max norms equal one, so h(y)=log H. With log2>1/2, H<2^64000. The elementary Gaussian lower bound then forces n<128002, a contradiction at n>=2^(E+5). At a zero S=-n, and n<65^(n/4) for all n>=4, so the conditional upper bound follows.",
    "The conditional upper bound is astronomically larger than the current lower bound. It does not settle the original sequence. The cited announced statement was released with a proof placeholder; this calculation does not assume its validity as an established result. To finish by this route requires a verified effective theorem with a much smaller threshold, or a new problem-specific height cap."
    ],limitations="No unconditional effective upper bound and no new exclusion. The conditional calculation uses a publicly announced but unproved-in-the-release statement. No Lean formalization; finite controls check arithmetic identities, not the subspace theorem.")
Path(__file__).with_name('report.json').write_text(json.dumps(out,indent=2))
print(json.dumps({k:v for k,v in out.items() if k not in ('proof','prior_hashes')},indent=2),flush=True)

