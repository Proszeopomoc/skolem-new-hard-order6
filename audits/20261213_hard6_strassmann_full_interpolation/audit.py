"""Strassmann counts for the full hard6 interpolation, and split-prime obstruction.
All coefficient bounds are global; finite tests certify integer residue data.
"""
from pathlib import Path
from math import factorial
from hashlib import sha256
from time import perf_counter
import json,sys
sys.set_int_max_str_digits(100000)
P=Path(__file__).resolve().parents[1]
src=P/'20261213_hard6_geometry_padic_equivalence'/'report.json'
prior=json.loads(src.read_text())
r=int(prior['least_candidate']);M=int(prior['combined_period'])
def mul(a,b,m=None):
    x,y=a;z,w=b;t=(x*z-y*w,x*w+y*z)
    return t if m is None else tuple(v%m for v in t)
def pw(a,n,m=None):
    q=(1,0)
    while n:
        if n&1:q=mul(q,a,m)
        a=mul(a,a,m);n//=2
    return q
def val(x,p):
    if not x:return 1000000
    j=0
    while x%p==0:x//=p;j+=1
    return j
def gv(a,p):return min(val(x,p) for x in a)
def factval(n,p):
    v=0
    while n:n//=p;v+=n
    return v
def F(n,m=None):
    a,b=pw((8,1),n,m);z,w=pw((-4,7),n,m)
    x=68*a+8*z-2*w+n
    return x if m is None else x%m
def logg(z,p,K):
    q=p**K;out=[0,0]
    for j in range(1,2*K+1):
        v=val(j,p);d=p**v
        if j-v>=K:continue
        w=pw(z,j,q*d)
        assert all(x%d==0 for x in w)
        for k in range(2):out[k]=(out[k]+(-1)**(j+1)*(w[k]//d)*pow(j//d,-1,q))%q
    return tuple(out)
def coeff(n,j,LA,LB,p,K):
    q=p**K;fa=pw((8,1),n,q);fb=pw((-4,7),n,q)
    a,b=mul(fa,pw(LA,j,q),q);z,w=mul(fb,pw(LB,j,q),q)
    return (68*a+8*z-2*w+(48 if j==1 else 0))%q
t0=perf_counter();records=[];classes={};checks=0
for p in (2,3,7):
    K=64;q=p**K
    A=pw((8,1),48);B=pw((-4,7),48)
    Az=(A[0]-1,A[1]);Bz=(B[0]-1,B[1])
    s=min(gv(Az,p),gv(Bz,p));e=val(48,p)
    assert s>e and s>=2 if p==2 else s>e
    assert (gv(Az,p),gv(Bz,p))=={2:(7,6),3:(2,2),7:(1,1)}[p]
    LA=logg(Az,p,K);LB=logg(Bz,p,K)
    assert gv(LA,p)==gv(Az,p) and gv(LB,p)==gv(Bz,p)
    accepted=[];excluded=[];vals=[]
    for a0 in range(48):
        c0=F(a0);c1=coeff(a0,1,LA,LB,p,K)
        assert val(c1,p)==e
        # Tail: coefficient j is numerator / j!, j>=2.
        # Global proof uses v_p(j!) <= (j-1)/(p-1).
        for j in range(2,33):
            v=val(coeff(a0,j,LA,LB,p,K),p)
            lower=min(K,j*s)
            assert v>=lower
            assert j*s-factval(j,p)>e
            checks+=1
        if c0%p**e:excluded.append(a0)
        else:
            accepted.append(a0)
            # Unique root by Strassmann + Hensel. Independently lift its first 8 digits.
            t=0
            for k in range(8):
                mod=p**(k+1+e)
                opts=[t+j*p**k for j in range(p) if F(a0+48*(t+j*p**k),mod)==0]
                assert len(opts)==1;t=opts[0];checks+=1
            vals.append(dict(residue_class=a0,root_t_mod_p8=t))
        checks+=1
    classes[p]=accepted
    assert 4 in accepted
    assert M%p**(8+e)==0
    rt=next(x['root_t_mod_p8'] for x in vals if x['residue_class']==4)
    assert ((r-4)//48-rt)%p**8==0
    records.append(dict(p=p,base_difference_valuations=[gv(Az,p),gv(Bz,p)],linear_valuation=e,
      tail_lower_bound=f"{s}*j-v_{p}(j!)",zero_root_classes=excluded,one_root_classes=accepted,root_residues=vals))
assert set(classes[2])&set(classes[3])=={4}
assert len(classes[7])==48
# At p=13 the full sequence is not continuous in the gate parameter.
# Compare u_(4+48*13^j) with u_4 modulo 13^5. For j>=5, G terms
# agree mod13^5, but nonunit part at 4 has exact valuation 4.
def iroot(p,k):
    r={5:2,13:5}[p];j=1
    while j<k:
        e=min(2*j,k);q=p**e;r=(r-(r*r+1)*pow(2*r,-1,q))%q;j=e
    return r
split=[]
for p,extra in [(5,1),(13,0)]:
    K=4+extra+1;q=p**K;i=iroot(p,K)
    U=2-i;Ub=2+i;V=3+2*i;Vb=3-2*i
    def E(n):
        if p==5:return pow(U,n,q)*(34*pow(V,n,q)+(4+i)*pow(Vb,n,q))%q
        return pow(V,n,q)*(34*pow(U,n,q)+(4-i)*pow(Ub,n,q))%q
    e0=E(4);assert val(e0,p)==4+extra
    for j in (K,K+1,K+2,2*K):
        n=4+48*p**j
        assert E(n)==0 and (F(n,q)-F(4,q))%q==(-e0)%q!=0
        checks+=1
    split.append(dict(p=p,modulus_exponent=K,difference_residue=(-e0)%q,nonzero_part_valuation=4+extra))
out=dict(original="u_n=68Re(A^n)+8Re(B^n)-2Im(B^n)+n",
    prior_report_sha256=sha256(src.read_bytes()).hexdigest(),
    records=records,common_admissible_classes_mod48=[4],
    strassmann_max_original_zeros=1,
    full_sequence_continuous_at_split_primes=False,split_prime_discontinuity_controls=split,
    exact_checks=checks,elapsed_seconds=perf_counter()-t0,
    upper_bound_found=False,lean_verified=False,
    proof=[
    "For p=2,3,7 all four Gaussian roots are p-adic units. On a residue class a0 mod48 define H(t)=F(a0+48t) by Gaussian exponentials with logarithms of A^48 and B^48 and their conjugates. The logs converge (for p=2 the bases are 1 mod4). The real and imaginary projections are coefficientwise operations in Z_p[i], so the result is in Q_p[[t]]. Exact Gaussian integer valuations of the base differences are (7,6),(2,2),(1,1), respectively. Logarithms have the same componentwise valuations since their first term dominates. Write s for the minimum of these two valuations, e=v_p(48). The linear coefficient has valuation e since all exponential contributions are divisible by p^s, s>e. For j>=2 the coefficient has valuation >=sj-v_p(j!), strictly greater than e by Legendre's inequality v_p(j!) <=(j-1)/(p-1); the bound grows to infinity. These are analytic bounds for all j, not inferred from the finite checks.",
    "If the constant F(a0) has valuation <e, it is the unique coefficient of minimum valuation and Strassmann gives zero roots in Z_p. Otherwise divide H by p^e; its linear coefficient is a unit and all higher coefficients vanish mod p. Strassmann bounds the root count by one, and Hensel supplies exactly one simple root in Z_p. The exact enumeration at p=2 and p=3 leaves only a0=4 in their intersection; p=7 has a single local root on every class. Thus the original nonnegative sequence has at most one zero globally. This recovers the earlier isometry result independently via Strassmann, not a new exclusion of that last root.",
    "At p=5 or 13 the full sequence is not continuously interpolable on the gate. Write F(n)=G_p(n)+E_p(n) as in the split-prime audit, with G analytic and E the two nonunit terms. Along n_j=4+48*p^j, the n_j approach 4 p-adically while their ordinary size tends to infinity. E_p(n_j) tends to zero, but E_p(4) is nonzero (valuation 5 or 4 respectively), so F(n_j) tends to G_p(4), different from F(4). The same argument applies to the restriction on the gate parameter t. Therefore applying Strassmann to G_p only counts roots of the unit part, not the full original sequence. In fact G_p has one simple root by the previous coefficient estimates. That root's irrationality cannot exclude a finite contact with it.",
    "The remaining p=7 full interpolation root in n coordinates gamma_7=4+48*t_7 is an exact root of the full analytic extension. The original problem is equivalent to whether gamma_7 is a nonnegative rational integer congruent to 4 modulo 48. Proving gamma_7 is irrational (or proving it is not such an integer) would finish the problem without a numerical index upper bound. Strassmann and the Newton polygon alone do not decide this: even the power series t-m has identical linear-dominance coefficient bounds for arbitrarily large integer roots m. The current lower-bound certificate excludes all small integer possibilities but not the remaining infinite tail."
    ],
    source="Strassmann theorem: Keith Conrad, Infinite series in p-adic fields, https://kconrad.math.uconn.edu/blurbs/gradnumthy/infseriespadic.pdf",
    limitations="Root count <=1 was already available from the p=7 isometry. New audit provides independent Strassmann and Hensel proof and explicit split-prime discontinuity. No global exclusion of the single root; no index upper bound or Lean verification.")
Path(__file__).with_name('report.json').write_text(json.dumps(out,indent=2))
print(json.dumps({k:v for k,v in out.items() if k not in ('proof','records')},ensure_ascii=False),flush=True)
for rec in records:print("CLASSES",rec['p'],rec['one_root_classes'],flush=True)

