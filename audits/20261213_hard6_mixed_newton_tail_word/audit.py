"""Mixed-base Newton operator and compulsory post-zero digit word.
Exact modular certificates. Original hard6 unchanged; no upper bound asserted.
"""
from pathlib import Path
from math import gcd
from hashlib import sha256
from time import perf_counter
from flint import fmpz
import json,sys
sys.set_int_max_str_digits(100000)
P=Path(__file__).resolve().parents[1]
src=P/'20261213_hard6_joint_full_root_contact'/'report.json'
old=json.loads(src.read_text())
geo=json.loads((P/'20261213_hard6_geometry_padic_equivalence'/'report.json').read_text())
r=int(geo['least_candidate']);M=int(geo['combined_period'])
B=2730;ps=(2,3,5,7,13);k=old['precision'];n=int(old['root_residue'])
assert n==r%B**k and n%48==4 and k==732
def mul(a,b,q):
    x,y=a;z,w=b
    return (x*z-y*w)%q,(x*w+y*z)%q
def pw(a,n,q):
    x=(fmpz(1),fmpz(0));a=tuple(fmpz(v)%q for v in a)
    while n:
        if n&1:x=mul(x,a,q)
        a=mul(a,a,q);n//=2
    return x
def iroot(p,k):
    x=fmpz({5:2,13:5}[p]);j=1
    while j<k:
        e=min(2*j,k);q=fmpz(p)**e
        x=(x-(x*x+1)*pow(2*x,-1,q))%q;j=e
    assert (x*x+1)%fmpz(p)**k==0
    return x
def G(n,p,k,i=None):
    q=fmpz(p)**k;nn=int(n%(48*q))
    if p in (5,13):
        if i is None:i=iroot(p,k)
        a=8-i;b=-4-7*i if p==5 else -4+7*i
        c=4-i if p==5 else 4+i
        return (n+34*pow(a,nn,q)+c*pow(b,nn,q))%q
    a,b=pw((8,1),nn,q);z,w=pw((-4,7),nn,q)
    return (n+68*a+8*z-2*w)%q
def crt(rows):
    c=0;m=1
    for a,q in rows:
        a=int(a);q=int(q)
        c+=m*((a-c)*pow(m,-1,q)%q);m*=q
    return c,m
t0=perf_counter();steps=[]
for p in ps:assert G(n,p,k)==0
while k<2048:
    e=min(2048,2*k);h=B**k
    rows=[]
    for p in ps:
        pk=fmpz(p)**k;mod=fmpz(p)**(e-k)
        i=iroot(p,e) if p in (5,13) else None
        a=G(n,p,e,i);d=(G(n+h,p,e,i)-a)%fmpz(p)**e
        assert a%pk==d%pk==0 and gcd(int(d//pk),p)==1
        t=(-a//pk*pow(d//pk,-1,mod))%mod
        rows.append((t,mod))
    t,mm=crt(rows);assert mm==B**(e-k)
    new=n+h*t
    assert 0<=new<B**e and new%48==4 and new%h==n
    for p in ps:assert G(new,p,e)==0
    steps.append(dict(from_precision=k,to_precision=e,seconds=perf_counter()-t0))
    n=new;k=e
    print("MIXED LIFT",k,"PASS",flush=True)
# Merge with the higher-precision older CRT. Their overlap must agree.
g=gcd(M,B**k);assert (n-r)%g==0
mm=B**k//g
c=r+M*(((n-r)//g)*pow(M//g,-1,mm)%mm)
modulus=M*mm
assert c%B**k==n and c%M==r and c%48==4 and 0<c<modulus
assert c>=2**34080
for p,prec in [(2,4096),(3,2048),(5,4096),(7,2048),(13,4096)]:
    assert G(c,p,prec)==0
# Global post-contact digit signature. At a genuine zero x, G_p(x)=-E_p(x)
# at the split primes. The local inverse gives (alpha_p-x)/B^x
# modulo p^J from the normalized nonunit term and the derivative.
J=32
def vp(x,p):
    if not x:return 1000000
    v=0
    while x%p==0:x//=p;v+=1
    return v
def log1p(z,p,k):
    q=fmpz(p)**k;v=fmpz(0)
    for j in range(1,2*k+1):
        a=vp(j,p);d=p**a
        if j-a>=k:continue
        w=pow(z,j,q*d);assert w%d==0
        v+=(-1)**(j+1)*(w//d)*pow(j//d,-1,q)
    return v%q
def tail(x,p,j):
    q=fmpz(p)**j;i=iroot(p,j)
    a=8-i;b=-4-7*i if p==5 else -4+7*i
    w=4-i if p==5 else 4+i
    nn=int(x%(48*q))
    a48=pow(a,48,q);b48=pow(b,48,q)
    L=log1p(a48-1,p,j);T=log1p(b48-1,p,j)
    deriv=(1+(34*pow(a,nn,q)*L+w*pow(b,nn,q)*T)*pow(48,-1,q))%q
    assert deriv%p==1
    U=2-i;Ub=2+i;V=3+2*i;Vb=3-2*i
    if p==5: E=pow(Ub,-nn,q)*(34*pow(V,nn,q)+(4+i)*pow(Vb,nn,q))
    else:E=pow(Vb,-nn,q)*(34*pow(U,nn,q)+(4-i)*pow(Ub,nn,q))
    # E=E_p(x)/p^x (mod q), because U*Ub=5 and V*Vb=13.
    return (E*pow(B//p,-nn,q)*pow(deriv,-1,q))%q
def word(x,j):
    rr,_=crt([(0,p**j) if p in (2,3,7) else (tail(x,p,j),p**j) for p in ps])
    ds=[];v=rr
    for _ in range(j):v,d=divmod(v,B);ds.append(d)
    assert v==0
    return rr,ds
assert r%5==4 and r%13==6 and M%(48*5**J*13**J)==0
sig,ds=word(r,J)
assert ds[0]==210
assert ds[1]%42==29 and ds[1]%5==1
# Verify by direct modular inversion for synthetic level sets.
# Replace G_p(t)=0 by G_p(t)=F(x); full components have root x.
# No artificial zero of original sequence is claimed.
controls=0
for x in (244,484,724,2164):
    assert x%48==4 and x%5==4 and x>=J
    wordx,digits=word(x,J);assert digits[0]==210
    for p in (5,13):
        e=x+J;q=fmpz(p)**e;i=iroot(p,e)
        aa,bb=pw((8,1),x,q);zz,ww=pw((-4,7),x,q)
        F=(x+68*aa+8*zz-2*ww)%q
        delta=pow(fmpz(B),x,q)*wordx%q
        # Adding multiples of p^e could change the gate residue; keep
        # the actual integer step B^x*wordx, then reduce mod48*q.
        y=x+(B**x*wordx)%(48*int(q))
        assert y%48==4
        assert (y-x)%q==delta
        assert G(y,p,e,i)==F
        controls+=1
    for p in (2,3,7):
        assert wordx%p**J==0;controls+=1
# Digits at the common root; no extrapolation from finite observations.
digits=[];v=n
for j in range(k):
    v,d=divmod(v,B);digits.append(d)
assert v==0
nz=[j for j,d in enumerate(digits) if d]
gaps=[b-a-1 for a,b in zip(nz,nz[1:])]
out=dict(original="u_n=68Re(A^n)+8Re(B^n)-2Im(B^n)+n",
    prior_report_sha256=sha256(src.read_bytes()).hexdigest(),
    mixed_base=B,precision=k,root_residue=str(n),lift_steps=steps,
    extended_crt_residue=str(c),extended_crt_modulus=str(modulus),
    new_lower_exponent=c.bit_length()-1,new_lower_decimal_digits=len(str(c)),
    digit_statistics=dict(nonzero_digits=len(nz),zero_digits=k-len(nz),longest_internal_zero_block=max(gaps,default=0),trailing_zero_block=k-1-nz[-1]),
    necessary_post_zero_word_length=J,necessary_post_zero_word=ds,
    first_digit_global=210,second_digit_for_prior_CRT=ds[1],
    synthetic_inverse_controls=controls,elapsed_seconds=perf_counter()-t0,
    upper_bound_found=False,lean_verified=False,
    proof=[
    "On the gate n=4 mod48 define the mixed residual by its five local components: full F at 2,3,7 and the analytic unit parts G at 5,13. They are isometries in the index coordinate (on its allowed domain). For h=B^k, k>=4, all index shifts preserve the gate. The unit bases raised to h are 1 mod p^(k+1), by the archived valuations of the 48th powers and lifting (at p=2,3 subtract v_p(48), with the original valuations strictly greater). Thus the binomial theorem gives G(n+t*h)=G(n)+t*(G(n+h)-G(n)) modulo p^e for e<=2k, including the linear index term. The difference divided by p^k is a unit. Solve one linear congruence for t modulo each p^(e-k) and combine by CRT. This is a joint block Newton operator, not an iteration on real numbers. Uniqueness follows from the isometries. It extends the prior 732-digit common prefix to 2048, then intersects it with the older higher precisions. Since every zero is above the earlier bound and therefore above all used precisions, the least positive representative of the combined constraints is a certified lower bound.",
    "At a zero x, full root components equal x and split parts satisfy G_p(x)=-E_p(x). The earlier exact contact implies v_p(alpha_p-x)>=x. Taylor expansion in index coordinates has integral coefficients of degrees >=2 and unit derivative, so modulo p^(x+J), for J<=x, alpha_p-x = E_p(x)/G_p'(x). Division by B^x in the local field gives the normalized tail modulo p^J. E_p(x)/p^x is Ub^(-x)*(34 V^x+(4+i)Vb^x) at 5, and Vb^(-x)*(34 U^x+(4-i)Ub^x) at 13. G'_p(x) is evaluated using logs of 48th powers divided by 48. All powers here have unit bases. The other three tail components are zero. Hence the residue of (rho-x)/B^x modulo B^J follows by CRT, without constructing powers of size B^x. The residue depends only on x modulo 48*5^J*13^J since each unit power is periodic modulo p^J with a period dividing 48*p^J. The prior CRT fixes this residue for every hypothetical zero. As x<B^x, the first x base-B digits of rho encode x and the next J digits are exactly the computed word.",
    "In particular, at positions x and x+1 zero-based, the first digit after the long zero block is 210. Indeed the full components and the 5 component make that digit divisible by 2*3*5*7=210. At 13 choose i=5, Vb=6 mod13, bracket=2 mod13. Since x=4 mod12, Vb^(-x)=3 mod13 and (B/13)^(-x)=9 mod13, giving tail residue 2 mod13. Among multiples of 210 in [0,2730) only 210 is congruent to 2 mod13. This is a global necessary signature, not a statistical test. The next 31 digits are fixed by the prior CRT constraints. Synthetic controls set the local target to F(x) instead of zero, so the exact congruence can be verified at precision x+J for modest x without assuming the existence of an original zero.",
    "This word further characterizes the end of a hypothetical long zero block; it does not prove that the fixed mixed root never contains such a block followed by that word. No global upper bound follows from a finite prefix."
    ],limitations="No proof of absence of the compulsory digit pattern in the infinite expansion. The finite prefix raises the lower bound only; it does not resolve irrationality of the full roots. All symbolic arguments are not yet formalized in Lean. Original recurrence unchanged.")
Path(__file__).with_name('report.json').write_text(json.dumps(out,indent=2))
print(json.dumps({a:b for a,b in out.items() if a not in ('proof','root_residue','extended_crt_residue','extended_crt_modulus')},ensure_ascii=False),flush=True)

