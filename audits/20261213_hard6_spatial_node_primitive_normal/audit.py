"""Orthogonal orbital planes: angular momenta, primitive lattice normal,
and arithmetic constraints at a hypothetical zero. No new index search."""
from pathlib import Path
from math import gcd,isqrt
from hashlib import sha256
from time import perf_counter
import json
P=Path(__file__).resolve().parents[1]
src=P/'20261213_hard6_inclined_planes_order9_rigidity'/'report.json'
assert src.exists()
def mul(a,b):
    x,y=a;z,w=b;return x*z-y*w,x*w+y*z
def pw(a,n):
    r=(1,0)
    while n:
        if n&1:r=mul(r,a)
        a=mul(a,a);n//=2
    return r
def cross(a,b):
    x,y,z=a;u,v,w=b
    return (y*w-z*v,z*u-x*w,x*v-y*u)
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def gcd3(v):return gcd(gcd(abs(v[0]),abs(v[1])),abs(v[2]))
def small_prime_factors(x,limit=500):
    for p in range(2,limit+1):
        if all(p%d for d in range(2,isqrt(p)+1)) and x%p==0:yield p
start=perf_counter();mom=norms=congs=0;gmax=0;primes=set()
for n in range(4,4097,48):
    R=65**(n//2)
    a,b=pw((8,1),n);v,w=mul((4,1),pw((-4,7),n))
    ap,bp=mul((8,1),(a,b));vp,wp=mul((-4,7),(v,w))
    X=(a,b,0);Y=(v,0,w)
    H1=cross(X,(ap,bp,0));H2=cross(Y,(vp,0,wp))
    assert H1==(0,0,R*R) and H2==(0,-119*R*R,0)
    assert cross(H1,H2)==(119*R**4,0,0)
    assert 2*(34*a+v)==68*a+8*pw((-4,7),n)[0]-2*pw((-4,7),n)[1]
    mom+=1
    assert gcd(a,b)==gcd(v,w)==1 and b and w and w%2
    g=gcd(abs(b),abs(w));N=cross(X,Y)
    assert N==(b*w,-a*w,-b*v) and gcd3(N)==g
    N0=tuple(k//g for k in N)
    assert gcd3(N0)==1 and dot(N0,X)==dot(N0,Y)==0
    assert dot(N0,N0)>=17*R*R and 2*max(abs(k) for k in N0)**2>=17*R*R
    assert gcd(g,2*5*13*17)==1
    s=34*a+v
    # Eliminating a and v modulo g, without assuming s=-n/2.
    assert ((s*s-1173*R*R)**2-4*1156*17*R**4)%g==0
    assert gcd(g,s)==1  # follows for actual gate since s coprime 1139
    assert gcd(s,1139)==1
    for p in small_prime_factors(g):
        assert pow(17,(p-1)//2,p)==1
        primes.add(p);congs+=1
    gmax=max(gmax,g.bit_length())
    norms+=1
out=dict(original="u_n=68Re(A^n)+8Re(B^n)-2Im(B^n)+n",
    prior_sha256=sha256(src.read_bytes()).hexdigest(),
    embedding="P=(a,b,0), Q=(v,0,w), v+iw=(4+i)B^n; projection S=2*(34a+v)",
    discrete_angular_momenta=["P_n cross P_(n+1)=(0,0,65^n)","Q_n cross Q_(n+1)=(0,-119*65^n,0)"],
    node_vector="H1 cross H2=(119*65^(2n),0,0)",
    primitive_normal="(b*w,-a*w,-b*v)/g, g=gcd(b,w)",
    normal_height_lower="||N_primitive||_2 >= sqrt(17)*65^(n/2)",
    normal_height_infinity_lower="||N_primitive||_infty >= sqrt(17/2)*65^(n/2)",
    gcd_constraints="gcd(g,2*5*13*17)=1; gcd(g,n)=1 at a zero; every prime p|g has Legendre(17,p)=1",
    eliminated_congruence_at_zero="g divides (n^2-4692*65^n)^2-1257728*65^(2n)",
    actual_momentum_controls=mom,actual_normal_controls=norms,small_prime_controls=congs,observed_small_primes=sorted(primes),max_observed_g_bits=gmax,
    lower_bound_increased=False,upper_bound_found=False,lean_verified=False,
    proof=[
    "For n=4 mod48 set A^n=a+ib and (4+i)B^n=v+iw, R=65^(n/2). At 90 degrees embed P=(a,b,0), Q=(v,0,w). Use unweighted P so its coordinate pair is primitive; S=2(34a+v). Direct Gaussian multiplication gives the discrete areal momenta H1=P_n cross P_(n+1)=(0,0,R^2), H2=Q_n cross Q_(n+1)=(0,-119R^2,0). Their cross product lies exactly on the node axis, with length 119R^4. These are signed discrete cross products, not physical continuous angular momenta; after rescaling by R^2 they are constant, so they encode scale and orientation rather than a new condition on zero.",
    "Gaussian unique factorization gives gcd(a,b)=gcd(v,w)=1: A has one prime above each of 5 and13 and no conjugate prime; (4+i)B^n additionally has one prime above17 and no conjugate. None of the rational primes can divide both coordinates. On the gate b and w are nonzero and w is odd (B^n has odd real, even imaginary part). Also gcd(b,65)=1, and 17 cannot divide both w and v; if 17 divides w then it divides v by the norm identity. Thus g=gcd(b,w) is coprime to 2*5*13*17.",
    "P cross Q=(bw,-aw,-bv), and its content is gcd(bw,aw,bv)=gcd(w,bv)=gcd(w,b)=g, using the two primitive pairs. Every integral normal to the plane spanned by P,Q is an integer multiple of N0=(bw,-aw,-bv)/g. Its norm squared is [a^2 w^2+b^2(v^2+w^2)]/g^2 >=17R^2 because |b|>=g and v^2+w^2=17R^2. The infinity norm follows from its first and third entries. This exponential lower bound holds for every gate index, not just zeros. Unlike the preceding homogeneous relation bound it concerns the 3D plane normal, not a four-coordinate linear form.",
    "For every odd p dividing g, p is coprime to 65*17 and v^2=17R^2 mod p. Hence 17 is a nonzero quadratic residue mod p. Modulo g, a^2=R^2 and v^2=17R^2. If s=34a+v, then (s^2-1173R^2)^2=4*1156*17 R^4 mod g. If a prime divides both g and s, v=-34a mod p implies p divides 1139=17*67. The earlier complete modular period certificate gives gcd(s,1139)=1. Hence gcd(g,s)=1, and at a zero gcd(g,n)=1. Substituting s=-n/2 and multiplying by 16 yields the displayed eliminated congruence. This gives arithmetic restrictions on the content of the spatial normal, not an upper bound on the normal height.",
    "The plane normal is a bilinear function of the original coordinates and is not an independent extra observation. In particular no condition in u_n=0 forces it to have small height. A polynomial upper bound for its primitive height at zero would contradict the exponential lower bound, but such an upper bound has not been derived. No new candidate indices were tested for zeros, no lower bound increase, no effective upper bound and no Lean verification."
    ],elapsed_seconds=perf_counter()-start)
Path(__file__).with_name('report.json').write_text(json.dumps(out,indent=2))
print(json.dumps({k:v for k,v in out.items() if k!='proof'},indent=2),flush=True)

