"""Inscribed area circles and joint rectangle: exact factorization.
No external theorem beyond unique factorization in Gaussian integers.
"""
from pathlib import Path
from math import gcd,isqrt
from hashlib import sha256
from time import perf_counter
import json
def mul(a,b):
    x,y=a;z,w=b;return x*z-y*w,x*w+y*z
def conj(a):return a[0],-a[1]
def add(a,b):return a[0]+b[0],a[1]+b[1]
def scale(k,a):return k*a[0],k*a[1]
def norm(a):return a[0]**2+a[1]**2
def pw(a,n):
    r=(1,0)
    while n:
        if n&1:r=mul(a,r)
        a=mul(a,a);n//=2
    return r
def ctr(a,m):
    a%=m
    return a-m if 2*a>m else a
def area_candidates(w,n):
    # Primitive at the split prime p. z has norm 17*p^(2n).
    r=pw(w,2*n)
    return {mul(e,mul(a,b)) for e in [(1,0),(-1,0),(0,1),(0,-1)]
        for a in [r,conj(r)] for b in [(4,1),(4,-1)]}
U=(2,-1);V=(3,2);A=(8,1);B=(-4,7)
assert mul(U,V)==A and mul(U,conj(V))==scale(-1,B)
assert 1173**2-1139**2==68**2*17
assert 4624==68**2 and 4624-2*1139==2*1173
assert 2346**2-2278**2==68**3
for p,w,i in [(5,U,2),(13,V,5),(17,(4,1),4)]:
    assert norm(w)==p and i*i%p==p-1
    assert ((w[0]+i*w[1])%p==0)!=((w[0]-i*w[1])%p==0)
t0=perf_counter();area_controls=enumeration_controls=rectangle_controls=polynomial_controls=0
counts={'q13':{},'q5':{}}
filters={'first_negative':0,'first_nonsquare':0,'second_negative':0,'second_nonsquare':0,'both_square':0}
joint_non_square=0;target_poly_nonzero=0;synthetic=0;sign_controls=0
for n in range(4,4097,48):
    u,v=pw(U,n),pw(V,n);m=5**n;l=13**n;R=m*l
    aa=mul(u,v);bb=mul(u,conj(v))
    p=scale(34,aa);b=mul((4,1),bb)
    x,y=p;d,e=b
    s0=x+d
    assert norm(p)==1156*R and norm(b)==17*R
    assert 2*s0%48==44
    sign_controls+=1
    W=(s0,y-e);Wp=(s0,y+e)
    K=norm(W);J=norm(Wp)
    assert K%l==J%m==0
    q13=K//l;q5=J//m
    for name,p0,w,M,q,z in [('q13',5,U,m,q13,mul((4,1),pw(u,2))),('q5',13,V,l,q5,mul((4,-1),pw(v,2)))]:
        assert norm(z)==17*M*M and gcd(q,p0)==1
        D=4624*M*q-(1139*M+q)**2
        assert D==68**2*17*M*M-(q-1173*M)**2
        assert q-1173*M==68*z[0] and D==(68*z[1])**2
        area_controls+=1
        zs=area_candidates(w,n)
        assert len(zs)==16 and z in zs
        qs={1173*M+68*a for a,b in zs}
        assert len(qs)==8 and q in qs
        assert all(norm(t)==17*M*M and gcd(t[0],p0)==1 for t in zs)
        for t in qs:
            dd=4624*M*t-(1139*M+t)**2
            assert dd>=0 and isqrt(dd)**2==dd
        counts[name][str(len(qs))]=counts[name].get(str(len(qs)),0)+1
        enumeration_controls+=len(zs)+len(qs)
    # Opposite triangles are inscribed in circles about P, and the endpoints
    # (x+d,y+-e) and (x-d,y+-e) form a rectangle. Their known squared lengths
    # K,J determine the remaining horizontal coordinate using a signed area.
    assert K+J==2346*R+4*x*d
    assert J-K==4*y*e
    assert (x-d)**2==s0*s0+2346*R-K-J
    assert (1139*R-s0*(x-d))**2==(K-s0*s0)*(J-s0*s0)
    D0=1139**2*R-q13*q5
    assert 2278*s0*(x-d)==D0+2346*s0*s0
    rectangle_controls+=5
    def F(t):
        return (D0+2346*t)**2-2278**2*t*(t+2346*R-K-J)
    def fact(t):
        return (t-s0*s0)*(68**3*t-68**2*(x+68*d)**2)
    for t in (0,1,s0*s0,(n//2)**2,s0*s0+1):
        assert F(t)==fact(t)
        polynomial_controls+=1
    # Nonzero integer target; the alternative factor cannot vanish since
    # 68 is not a square (v_17(68)=1).
    s=-n//2;T=s*s
    assert 68*T!=(x+68*d)**2
    if F(T)!=0:target_poly_nonzero+=1
    else:assert s0==s  # sign modulo 48 excludes s0=-s.
    a=K-T;b2=J-T
    if a<0:filters['first_negative']+=1
    elif isqrt(a)**2!=a:filters['first_nonsquare']+=1
    elif b2<0:filters['second_negative']+=1
    elif isqrt(b2)**2!=b2:filters['second_nonsquare']+=1
    else:filters['both_square']+=1
    d2=T+2346*R-K-J
    if d2<0 or isqrt(d2)**2!=d2:joint_non_square+=1
    # Positive geometry control: exact known horizontal projection.
    assert F(s0*s0)==0
    # A synthetic integer target with the same individual area circles
    # (which do not depend on target s), but incompatible joint rectangle.
    ss=abs(s0)+1
    assert F(ss*ss)!=0
    synthetic+=1
out=dict(original="u_n=68Re(A^n)+8Re(B^n)-2Im(B^n)+n",
    prior_report_sha256=sha256((Path(__file__).resolve().parents[1]/'20261213_hard6_joint_triangle_area'/'report.json').read_bytes()).hexdigest(),
    area_circle="(q-1173*M)^2+k^2=68^2*17*M^2; M=p^n, p=5 or 13",
    gaussian_orientation_count=16,distinct_q_count=8,
    enumeration_counts=counts,
    joint_rectangle="K+J=2346*R+4*x*d; J-K=4*y*e; R=65^n",
    D0="1139^2*R-q13*q5",
    compatibility_polynomial="F(t)=(D0+2346*t)^2-2278^2*t*(t+2346*R-K-J)",
    factorization="F(t)=(t-(x+d)^2)*(68^3*t-68^2*(x+68*d)^2)",
    alternative_integer_branch_excluded=True,
    exact_zero_equivalence_on_gate="u_n=0 iff F(n^2/4)=0",
    gate_indices=86,area_circle_controls=area_controls,enumeration_controls=enumeration_controls,
    rectangle_controls=rectangle_controls,polynomial_identity_controls=polynomial_controls,
    sign_controls=sign_controls,individual_square_filters=filters,
    joint_horizontal_square_exclusions=joint_non_square,joint_polynomial_exclusions=target_poly_nonzero,
    synthetic_individual_area_pass_joint_fail=synthetic,
    elapsed_seconds=perf_counter()-t0,upper_bound_found=False,lean_verified=False,
    proof=[
    "For even n set u=U^n, v=V^n, R=65^n. Define P=34uv=(x,y), Q=(4+i)u*conj(v)=(d,e). Both squared lengths are 1156R and 17R. Let s0=x+d; W=P+conj(Q), Wprime=P+Q. Their squared norms are K=13^n*q13 and J=5^n*q5, respectively. Specifically q13=|34u+(4-i)conj(u)|^2 and q5=|34v+(4+i)conj(v)|^2.",
    "The area identity rewrites as (q-1173M)^2+k^2=68^2*17*M^2. For the actual triangle q-1173M and k are both divisible by 68, by direct expansion: the pair divided by 68 is the real and imaginary parts (up to area orientation) of (4+i)u^2 or (4-i)v^2. The corresponding q is coprime to p, because in either Gaussian prime over p exactly one summand in 34u+(4-i)conj(u) (or its V analogue) vanishes and the other is a unit. Thus any admissible area pair with these divisibility and primitivity conditions has Gaussian norm 17*p^(2n) after division by 68, and cannot contain both conjugate primes above p. Unique factorization forces it to be a unit times exactly one of the conjugate primes over 17 times the entire 2n-th power of one of the primes over p. There are exactly 16 complex possibilities, giving at most eight real q values for each triangle. These are necessary for the actual triangle, not a claim that every area-circle point passes all constraints.",
    "Inscribing the reflected endpoints in the two circles yields K=s0^2+(y-e)^2 and J=s0^2+(y+e)^2. Thus K+J=2346R+4xd, J-K=4ye, and (x-d)^2=s0^2+2346R-K-J. Also (1139R-s0*(x-d))^2=(K-s0^2)*(J-s0^2). Expanding and cancelling gives 2278*s0*(x-d)=1139^2 R-q13*q5+2346*s0^2. Squaring yields F(s0^2)=0. These are necessary for any candidate horizontal projection s with the same K,J and side lengths. They are exact consequences of the rectangle and area identities.",
    "Expanding F(t) and substituting K+J and D0 gives the displayed factorization; in particular D0=-68*s0*(x+68d). If t=s^2 for nonzero integer s, the second factor cannot vanish since that would imply (x+68d)^2=68s^2, which contradicts parity of the 17-adic valuation. Hence F(s^2)=0 iff s=+/-s0. On the gate n=4 mod48 the earlier Lean-certified residue S_n=2s0=44 mod48 excludes S_n=+n. With s=-n/2, this proves exact equivalence between the polynomial condition and original zero on the gate. The criterion uses both known squared lengths, which already encode the orbital phases; it is not an independent upper bound.",
    "Finite tests compare exact integer factorization and square criteria on 86 gate indices. Synthetic target |s0|+1 preserves the original two individual area circles but fails the joint compatibility polynomial, showing that the joint condition is not simply the individual area conditions."
    ],limitations="The circles and rectangle reduce candidate geometry and eliminate an alternative algebraic branch for all nonzero integer projections, but the surviving branch is precisely the original recurrence up to sign. No effective upper bound for n. Finite exclusions do not extend the earlier lower index certificate. No Lean verification of new identities or novelty claim.")
Path(__file__).with_name('report.json').write_text(json.dumps(out,indent=2))
print(json.dumps({k:v for k,v in out.items() if k!='proof'},ensure_ascii=False),flush=True)

