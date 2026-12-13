"""Exact Taylor/Mahler valuations, quadratic Newton improvement, Schanuel specialization.
Original hard6 unchanged; published Schanuel claim is not assumed as verified.
"""
from pathlib import Path
from math import gcd,comb
from hashlib import sha256
from time import perf_counter
import json,sys
sys.set_int_max_str_digits(100000)
P=Path(__file__).resolve().parents[1]
src=P/'20261213_hard6_geometry_padic_equivalence'/'report.json'
old=json.loads(src.read_text())
K=128
def vp(x,p,cap=100000):
    if not x:return cap
    j=0
    while x%p==0:x//=p;j+=1
    return j
def iroot(p,k):
    r={5:2,13:5}[p];j=1
    while j<k:
        e=min(2*j,k);q=p**e
        r=(r-(r*r+1)*pow(2*r,-1,q))%q;j=e
    assert (r*r+1)%p**k==0
    return r
def log1p_mod(z,p,k):
    # z represents a multiple of p modulo p^k. For term z^j/j,
    # compute numerator modulo p^(k+v_p(j)) then divide exactly.
    # An arbitrary lift of z gives the same log modulo p^k.
    q=p**k;s=0
    for j in range(1,2*k+1):
        v=vp(j,p);d=p**v
        if j-v>=k:continue
        n=pow(z,j,q*d)
        assert n%d==0
        s+=(1 if j%2 else -1)*(n//d)*pow(j//d,-1,q)
    return s%q
def factval(j,p):
    s=0
    while j:
        j//=p;s+=j
    return s
t0=perf_counter();records=[];total=0
for p in (5,13):
    q=p**K;i=iroot(p,K)
    a=(8-i)%q;b=((-4-7*i) if p==5 else (-4+7*i))%q
    A=pow(a,48,q);B=pow(b,48,q)
    C=34*pow(a,4,q)%q
    D=((4-i) if p==5 else (4+i))*pow(b,4,q)%q
    L=log1p_mod(A-1,p,K);J=log1p_mod(B-1,p,K)
    va=vp(A-1,p);vb=vp(B-1,p)
    assert (va,vb)==((2,1) if p==5 else (1,1))
    assert vp(L,p)==va and vp(J,p)==vb
    assert L//p**va%p==(A-1)//p**va%p
    assert J//p**vb%p==(B-1)//p**vb%p
    assert C%p and D%p
    if p==13:
        ratio=(L//p)*pow(J//p,-1,p)%p
        target=-D*pow(C,-1,p)%p
        orbit={pow(ratio,j,p) for j in range(p-1)}
        assert ratio==10 and target==11 and len(orbit)==6 and target not in orbit
    else:ratio=None;target=None;orbit=None
    def H(t):
        return (4+48*t+C*pow(A,t,q)+D*pow(B,t,q))%q
    def Hp(t):
        return (48+C*pow(A,t,q)*L+D*pow(B,t,q)*J)%q
    der=diff=newton=remainders=0
    for t in (0,1,7,48,-1,125):
        c=C*pow(A,t,q)%q;d=D*pow(B,t,q)%q
        assert Hp(t)%p==48%p
        for j in range(2,81):
            v=(c*pow(L,j,q)+d*pow(J,j,q))%q
            assert vp(v,p)==j
            assert j-factval(j,p)>=2
            der+=1
        for h in (1,2,p,p**2,p**4):
            va1=(pow(A,h,q)-1)%q;vb1=(pow(B,h,q)-1)%q
            s=vp(h,p)
            assert vp(va1,p)==va+s and vp(vb1,p)==vb+s
            for j in range(2,13):
                val=(c*pow(va1,j,q)+d*pow(vb1,j,q))%q
                assert vp(val,p)==j*(1+s)
                explicit=sum((-1)**(j-r)*comb(j,r)*H(t+r*h) for r in range(j+1))%q
                assert explicit==val
                diff+=1
            r=(H(t+h)-H(t)-h*Hp(t))%q
            assert vp(r,p)==2+2*s
            remainders+=1
    row=next(z for z in old['root_lifts'] if z['p']==p)
    alpha=int(row['residue'])%q
    beta=(alpha-4)*pow(48,-1,q)%q
    assert H(beta)==0
    for v in range(0,51):
        for unit in (1,2,p-1):
            t=(beta+unit*p**v)%q
            assert vp(H(t),p)==v
            nxt=(t-H(t)*pow(Hp(t),-1,q))%q
            assert vp((nxt-beta)%q,p)==2*v+2
            newton+=1
    # Eliminator: (D-L)(D-J) H(t)=LJ(4+48t)-48(L+J)
    for t in (0,1,7,-1,125):
        h2=(C*pow(A,t,q)*L*L+D*pow(B,t,q)*J*J)%q
        assert (h2-(L+J)*Hp(t)+L*J*H(t)-L*J*(4+48*t)+48*(L+J))%q==0
    rec=dict(p=p,base_difference_valuations=[va,vb],coefficient_residues=[C%p,D%p],
             log_ratio_mod_p=ratio,cancellation_target=target,ratio_orbit=sorted(orbit) if orbit else None,
             derivative_checks=der,finite_difference_checks=diff,taylor_remainder_checks=remainders,
             exact_newton_checks=newton,operator_checks=5)
    total+=der+diff+remainders+newton+5
    records.append(rec)
out=dict(original="u_n=68Re(A^n)+8Re(B^n)-2Im(B^n)+n",prior_report_sha256=sha256(src.read_bytes()).hexdigest(),
    records=records,exact_checks=total,derivative_valuation="v_p(H^(j)(t))=j for all j>=2 and t in Z_p",
    taylor_coefficient_valuation="v_p(H^(j)(t)/j!)=j-v_p(j!)",
    finite_difference_valuation="v_p(Delta_h^j H(t))=j*(1+v_p(h)), j>=2",
    exact_newton_improvement="v_p(N(t)-beta)=2+2*v_p(t-beta), t!=beta",
    conditional_schanuel_consequence="alpha_5 and alpha_13 transcendental if p-adic Schanuel is true; not a proof of Schanuel or an effective approximation bound",
    external_claim_status="OpenAI release December 12 2026 claims p-adic Schanuel and Lean formalization; not independently verified in this audit",
    sources=["https://github.com/openai/math/blob/main/lean/docs/382.md",
             "https://doi.org/10.4230/LIPIcs.STACS.2026.8"],
    proof=[
    "For p=5 or 13 put H(t)=G_p(4+48t)=4+48t+C*A^t+D*B^t with A=a^48,B=b^48, C=34a^4,D=c*b^4. All A,B in 1+p Z_p; the unit coefficients C,D are nonzero mod p. Let L=log A,J=log B. The valuations and leading residues of L,J are the same as those of A-1,B-1, since p is odd. For p=5 they are 2,1, so for every j>=2 the B term of H^(j) has strictly smaller valuation j. For p=13 both valuations equal 1 and C,D mod13 are 11,9. The ratio (L/13)/(J/13) is 10 mod13, with powers in {1,3,4,9,10,12}, while cancellation would require -D/C=11. Thus no cancellation for any j>=2 or any t, and v_p(H^(j)(t))=j. Taylor coefficients have exact valuation j-v_p(j!). H' is a unit since H'=48+terms divisible by p.",
    "For h nonzero in Z_p, v_p(A^h-1)=v_p(L)+v_p(h), with leading unit given by hL after division by the prime power; analogously for B. Repeated difference of the linear term vanishes for j>=2. The same coefficient and ratio argument gives v_p(Delta_h^j H(t))=j*(1+v_p(h)). This holds for arbitrary t,h in Z_p (not merely test integers).",
    "Taylor remainder after the linear term has unique least valuation in degree 2: for j>=3, j-v_p(j!)>=3 for p>=5, as follows from Legendre's formula (check j=3 separately or use j-j/(p-1)>=3 for j>=4). Hence the exact remainder valuation is 2+2v_p(h). With beta=(alpha_p-4)/48 and t!=beta, apply Taylor from t to beta; H(beta)=0 and H'(t) unit. Newton(t)-beta is the remainder divided by H'(t) up to sign, giving the exact improvement. This is a global Newton convergence statement, not an upper bound on the initial contact of an integer.",
    "The minus differential operator (D_t-L)(D_t-J) eliminates both exponential terms and gives LJ*(4+48t)-48*(L+J). This confirms the recurrence of derivatives but does not constrain the constant of integration. Indeed for any xi in Z_p, H(t)-H(xi) has the same derivatives of positive order and finite differences of positive order, while its root is xi by the isometry. Arbitrary long zero blocks can occur for such translated functions. Thus the derivative valuation pattern and Newton law alone cannot bound the digits of the specific original root; its constant term and arithmetic structure remain essential.",
    "The previous proof rules out rational alpha_p. Assuming p-adic Schanuel, the logarithms L,J of the two algebraic unit bases are algebraically independent by their rational independence (distinct Gaussian prime valuations). If beta were algebraic irrational, L,J,beta L,beta J would be rationally independent, but H(beta)=0 gives an algebraic relation between exp(beta L),exp(beta J). The field generated by the four arguments and exponentials then has transcendence degree <=3, contradicting Schanuel's >=4. Thus the implication is conditional on the theorem being established. Neither irrationality nor transcendence implies a finite effective irrationality measure."
    ],upper_bound_found=False,lean_verified=False,
    limitations="No independent verification of newly announced Schanuel proof. Exact local Taylor/finite difference/Newton laws do not control the first contact of an arbitrary integer with the fixed analytic root. No new lower or upper index bound. No claim to prove Schanuel. Original recurrence unchanged.",
    elapsed_seconds=perf_counter()-t0)
Path(__file__).with_name('report.json').write_text(json.dumps(out,indent=2))
print(json.dumps({k:v for k,v in out.items() if k not in ('proof','sources')},ensure_ascii=False),flush=True)

