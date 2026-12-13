"""Circular propagation and two-observation arithmetic height obstruction.
No new lower bound, no search for new zero indices."""
from pathlib import Path
from math import gcd
from hashlib import sha256
from time import perf_counter
import json
P=Path(__file__).resolve().parents[1]
names=['20261213_hard6_dependency_quartic_scale','20261213_hard6_triangle_inverse','20261213_hard6_upper_only_subspace_triangle']
paths=[P/x/'report.json' for x in names]
for f in paths:assert f.exists()
def mul(a,b):
    x,y=a;z,w=b;return x*z-y*w,x*w+y*z
def add(a,b):return a[0]+b[0],a[1]+b[1]
def sc(a,k):return a[0]*k,a[1]*k
def conj(a):return a[0],-a[1]
def norm(a):return a[0]*a[0]+a[1]*a[1]
def pw(a,n):
    r=(1,0)
    while n:
        if n&1:r=mul(r,a)
        a=mul(a,a);n//=2
    return r
def lin(a,v):
    s=(0,0)
    for x,y in zip(a,v):s=add(s,mul(x,y))
    return s
bases=[(8,1),(8,-1),(-4,7),(-4,-7)]
c=[(34,0),(34,0),(4,1),(4,-1)]
start=perf_counter();count=0;prop=0
# Uniform exact constants: (13/5)^8 > 32*65.
assert 13**8>32*65*5**8
assert 136*64<2**20
assert 3**8<32*2**8 # 2^(5/8)>3/2
assert 64+2<64*3//2
assert 2**32>272*64**2
assert 2*64**2>(64+2)**2
# At even n>=64, 136*n < 2^(5n/16) by induction n -> n+2.
# Also (13/5)^(n/2)>2^(n/2)>272*n^2 by induction.
# Therefore at zero all positive h<=n/8 satisfy |S(n+h)|>2*n^2.
for n in range(4,4097,48):
    v=[pw(z,n) for z in bases]
    S,im=lin(c,v);assert im==0 and S%48==44
    for h in sorted(set([1,2,48,96,max(1,n//8),max(1,n//16)])):
        k=[pw(z,h) for z in bases]
        assert all(norm(z)==65**h for z in k)
        # Exact Gaussian rotation+scale; normalized matrix divided by 65^(h/2).
        for i in range(4):
            assert mul(k[i],v[i])==pw(bases[i],n+h)
            prop+=1
        b=[mul(cj,kj) for cj,kj in zip(c,k)]
        W,im=lin(b,v);assert im==0
        # First two coefficient ratios differ since A^h != conj(A)^h.
        assert k[0]!=k[1]
        d=[add(sc(bj,S),sc(cj,-W)) for bj,cj in zip(b,c)]
        assert any(z!=(0,0) for z in d) and lin(d,v)==(0,0)
        H2=max(map(norm,d))
        # Previous exact homogeneous Gaussian height inequality.
        assert 4*5**n*H2>=13**n
        # Direct independent verification of the lower bound for two samples
        # via squaring the sum bound, no floating-point needed.
        H_b2=1156*65**h
        U=S*S*H_b2;V=1156*W*W
        D=13**n-4*5**n*(U+V)
        assert D<=0 or D*D<=64*5**(2*n)*U*V
        if n>=64 and 8*h<=n:
            # At a hypothetical zero this exact margin proves isolation.
            assert 16*n*n*H_b2*5**n<13**n
            assert 272**2*n**4*5**n<13**n
        count+=1
out=dict(original="u_n=68Re(A^n)+8Re(B^n)-2Im(B^n)+n",
    input_hashes={p.parent.name:sha256(p.read_bytes()).hexdigest() for p in paths},
    circular_propagator="P_z(h)= [[Re(z^h),-Im(z^h)],[Im(z^h),Re(z^h)]] / 65^(h/2)",
    normalized_circular_fg="p(t+h)=cos(omega*h)*p(t)+sin(omega*h)/omega*p'(t)",
    two_observation_inequality="|S(n)|*H_b+34*|W(n)| >= (13/5)^(n/2)/2, b independent of c",
    hypothetical_zero_inequality="n*H_b+34*|W(n)| >= (13/5)^(n/2)/2",
    shift_consequence="for any hypothetical zero n>=64 and 1<=h<=n/8, |S(n+h)|>(13/5)^(n/2)/136>2*n^2, hence |u_(n+h)|>n^2",
    independent_second_measurement_required=True,
    actual_propagation_checks=prop,actual_two_observation_checks=count,
    lower_bound_increased=False,upper_bound_found=False,lean_verified=False,
    proof=[
    "For an integer shift h the raw complex state of each orbit is multiplied exactly by A^h or B^h, and the normalized state by A^h/65^(h/2) or B^h/65^(h/2). Each normalized factor has modulus one. In real coordinates this gives the displayed rotation matrix. Continuous constant-angular-speed interpolation has the circular specialization of Lagrange f,g: f=cos(omega*h), g=sin(omega*h)/omega. On the gate one can use the principal frequencies from earlier audits; no Kepler equation or eccentricity solving is required. The raw sequence is expanding, not a literal physical circular trajectory.",
    "Set v=(A^n,conj(A)^n,B^n,conj(B)^n), c=(34,34,4+i,4-i), S=c dot v. Let b be any Gaussian-integer coefficient vector linearly independent of c over Q(i), H_b=max |b_j|, W=b dot v. For gate indices S!=0 since S=44 mod48. The vector d=S*b-W*c is a nonzero homogeneous Gaussian-integer relation, since d dot v=0 and independence precludes d=0. Prior triangle-inverse lemma gives max |d_j| >= (13/5)^(n/2)/2. Triangle inequality gives the displayed two-observation inequality. At an original zero S=-n, hence the second inequality.",
    "In particular take b_j=c_j*z_j^h where z_j are the four Gaussian bases. Then W=S(n+h) and H_b=34*65^(h/2). For h>0 independence follows from A^h != conj(A)^h, since A and conjugate A have different Gaussian prime support and are coprime. If n>=64 even and 8h<=n, the exact inequality (13/5)^8>32*65 implies (13/5)^(n/2)/65^(h/2)>2^(5n/16)>136*n. The last inequality follows by induction from n=64 in increments two, using 2^(5/8)>3/2. Hence n*H_b < (13/5)^(n/2)/4. At a hypothetical zero |S(n+h)|>(13/5)^(n/2)/136. Also (13/5)^(n/2)>2^(n/2)>272*n^2 for even n>=64, by induction. Therefore |u_(n+h)| >= |S(n+h)|-(n+h)>n^2. This holds for all shifts in that range, not just fixed finite tested shifts.",
    "The general inequality yields a concrete criterion for a future global upper bound: if the zero condition forced a second independent Gaussian-linear observation with both coefficient height and absolute residual at most a polynomial in n, the displayed exponential lower bound would conflict with the polynomial upper bound, giving an effective cutoff. The normalized circular propagator supplies independent observation coefficients, but does not force the second absolute observation to be small. Standard angular closeness or geometric minima alone do not provide this absolute bound: normalization removes an exponential scale. Thus no new upper bound on the location of an isolated zero is established.",
    "All finite controls check exact Gaussian arithmetic on existing gate samples and several shifts, not a new scan for zero indices. The lower bound on possible zero indices is unchanged. No Lean formalization."
    ],
    source="Circular specialization of Lagrange coefficients: https://orbital-mechanics.space/time-since-periapsis-and-keplers-equation/the-lagrange-coefficients.html",
    elapsed_seconds=perf_counter()-start)
Path(__file__).with_name('report.json').write_text(json.dumps(out,indent=2))
print(json.dumps({k:v for k,v in out.items() if k not in ('proof','input_hashes')},indent=2),flush=True)

