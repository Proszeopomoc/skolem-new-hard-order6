"""Two triangles, common diagonal, signed area and simultaneous Gaussian readout.
Exact integers, no new assumptions on hard6.
"""
from pathlib import Path
from math import gcd,isqrt
from time import perf_counter
from hashlib import sha256
import json
def mul(a,b):
    x,y=a;z,w=b;return x*z-y*w,x*w+y*z
def conj(a):return a[0],-a[1]
def add(a,b):return a[0]+b[0],a[1]+b[1]
def sub(a,b):return a[0]-b[0],a[1]-b[1]
def scale(k,a):return k*a[0],k*a[1]
def norm(a):return a[0]**2+a[1]**2
def pw(a,n):
    r=(1,0)
    while n:
        if n&1:r=mul(r,a)
        a=mul(a,a);n//=2
    return r
def div_exact(a,b):
    x,y=mul(a,conj(b));d=norm(b)
    assert x%d==y%d==0
    return x//d,y//d
def center(x,m):
    x%=m
    return x-m if 2*x>m else x
def residue(v,s):
    m=norm(v);a,b=v
    assert gcd(a,m)==1
    j=b*pow(a,-1,m)%m
    assert (j*j+1)%m==0
    return center(s*j,m),j
def candidates(s,T,R2,u,v,j5):
    # W=s+iT; other triangle is Wprime=s+iZ.
    # A=(a,b), weighted B=(d,e), W=34A+conj(weighted B).
    K=s*s+T*T
    if K==0:return [],'zero diagonal'
    assert K%norm(v)==0
    q=K//norm(v);m=norm(u)
    # D=norm(v)^2*Dsmall; exact Heron discriminant.
    E=1139*m+q
    D=4624*m*q-E*E
    if D<0:return [],'triangle inequality'
    h=isqrt(D)
    if h*h!=D:return [],'area nonsquare'
    E*=norm(v);h*=norm(v)
    den=68*K
    out=[]
    for Q in set((h,-h)):
        a0=s*E-T*Q;b0=T*E+s*Q
        if a0%den or b0%den:continue
        a,b=a0//den,b0//den
        assert a*a+b*b==R2
        d,e=s-34*a,34*b-T
        assert d*d+e*e==17*R2
        Z=68*b-T
        if (Z-s*j5)%m:continue
        # Both triangles are now compatible with their Gaussian directions.
        # Weighted B must be divisible by 4+i and match original power.
        x,y=mul((d,e),(4,-1))
        if x%17 or y%17:continue
        out.append((a,b,x//17,y//17,Z))
    return out,'survivor' if out else 'integer or mod5'
U=(2,-1);V=(3,2);A=(8,1);B=(-4,7)
assert mul(U,V)==A and mul(U,conj(V))==scale(-1,B)
assert 4624*1156-(1139+1156)**2==78319
assert 279**2<78319<280**2
# At even n>=10 the 13 triangle fixes T uniquely in the centered range.
assert 4*39**2*5**10<13**10
t0=perf_counter();orig={};pos=synthetic=area=matrix=0;actual_survivors=[]
for n in range(52,4097,48):
    u,v=pw(U,n),pw(V,n)
    aa=mul(u,v);bb=mul(u,conj(v));R2=65**n
    assert norm(aa)==norm(bb)==R2
    Wb=mul((4,1),bb)
    W=add(scale(34,aa),conj(Wb));Wp=add(scale(34,aa),Wb)
    C=add(scale(34,u),mul((4,-1),conj(u)))
    C5=add(scale(34,v),mul((4,1),conj(v)))
    assert W==mul(v,C) and Wp==mul(u,C5)
    assert W[0]==Wp[0] and W[1]+Wp[1]==68*aa[1]
    assert W[1]-Wp[1]==-2*Wb[1]
    s,T=W
    t,j13=residue(v,s);_,j5=residue(u,s)
    assert t==T and (Wp[1]-s*j5)%norm(u)==0
    q=norm(C);m=norm(u)
    assert 29**2*m<q<39**2*m
    D=4624*m*q-(1139*m+q)**2
    Q=68*(s*aa[1]-T*aa[0])
    assert D*norm(v)**2==Q*Q
    area+=1
    ans,reason=candidates(s,T,R2,u,v,j5)
    assert (*aa,*bb,Wp[1]) in ans
    pos+=1
    # Inverse of real-linear weighted map C=34u+(4-i)ubar.
    assert sub(scale(34,C),mul((4,-1),conj(C)))==scale(1139,u)
    matrix+=1
    # Synthetic point inside the old annulus, but impossible area.
    # C'=34u, W'=v*C', norm(C')=1156*5^n.
    # The discriminant equals 78319*(5^n)^2, never a square.
    cs=scale(34,u);ws=mul(v,cs)
    assert 29**2*m<norm(cs)<39**2*m
    ts,_=residue(v,ws[0]);assert ts==ws[1]
    a2,r2=candidates(*ws,R2,u,v,j5)
    assert a2==[] and r2=='area nonsquare'
    synthetic+=1
    # Original target s=-n/2; exact centered residue; no scan of T.
    s=-n//2
    T,j13=residue(v,s)
    Cstar=div_exact((s,T),v)
    q=norm(Cstar)
    assert q*norm(v)==s*s+T*T
    _,j5=residue(u,s)
    ans,reason=candidates(s,T,R2,u,v,j5)
    orig[reason]=orig.get(reason,0)+1
    for a,b,x,y,Z in ans:
        if (a,b)==aa and (x,y)==bb:actual_survivors.append(n)
        assert 68*a+8*x-2*y==-n
    assert not actual_survivors
out=dict(original="u_n=68Re(A^n)+8Re(B^n)-2Im(B^n)+n",
    prior_report_sha256=sha256((Path(__file__).resolve().parents[1]/'20261213_hard6_triangle_inverse'/'report.json').read_bytes()).hexdigest(),
    common_diagonal="W=34 A^n+conj((4+i)B^n)=V^n*C; Wprime=34 A^n+(4+i)B^n=U^n*C5",
    exact_minus="Im(W)-Im(Wprime)=-2 Im((4+i)B^n)",
    simultaneous_congruences="T13=s*Im(V^n)/Re(V^n) mod 13^n; T5=s*Im(U^n)/Re(U^n) mod 5^n",
    reduced_area_discriminant="D=4624*5^n*q-(1139*5^n+q)^2, q=norm(Cstar)",
    necessary_conditions="D nonnegative square; reconstructed Gaussian coordinates integral; T5 congruence; weighted B divisible by 4+i",
    maximum_triangle_candidates_per_n=2,original_tested=sum(orig.values()),original_outcomes=orig,original_exact_survivors=actual_survivors,
    positive_controls=pos,exact_area_controls=area,exact_inverse_controls=matrix,
    synthetic_annulus_pass_area_fail=synthetic,synthetic_discriminant_constant=78319,
    elapsed_seconds=perf_counter()-t0,upper_bound_found=False,lean_verified=False,
    proof=[
    "For even n put u=U^n,v=V^n, A_n=u*v, B_n=u*conj(v). Let W=34 A_n+conj((4+i)B_n)=v*C and Wprime=34 A_n+(4+i)B_n=u*C5. They share real coordinate s=S_n/2 and their imaginary coordinates T,Z satisfy T+Z=68 Im(A_n), T-Z=-2 Im((4+i)B_n). At an original zero s=-n/2. Gaussian division by v or u gives the two stated congruences, since their real coordinates are invertible modulo their respective norms.",
    "At n>=10 even, |W|<=39 sqrt(65^n), and 2*39 sqrt(65^n)<13^n by the previous triangle audit. Hence T is the unique centered residue modulo 13^n. Let Cstar=(s+iT)/v, q=norm(Cstar), M=5^n, R2=65^n. The two sides of the triangle have lengths 34 sqrt(R2) and sqrt(17 R2). Write A_n=a+ib and (4+i)B_n=d+ie. Then d=s-34a, e=34b-T. The equations a^2+b^2=R2 and d^2+e^2=17 R2 give 68(s*a+T*b)=1139 R2+s^2+T^2=E. The determinant Q=68(s*b-T*a) satisfies Q^2=4624 R2*(s^2+T^2)-E^2 = (13^n)^2 D. Since Q is integer and 13^n divides Q whenever its square is divisible by 13^(2n), D must be a nonnegative integer square. This is the squared area constraint for the triangle (Q=4 times its signed area).",
    "With Q=+/-13^n sqrt(D), solve a=(sE-TQ)/(68*(s^2+T^2)), b=(TE+sQ)/(68*(s^2+T^2)). There are at most two points. The second triangle imposes Z=68b-T and Z congruent to s*Im(u)/Re(u) modulo 5^n. All coordinates must be integral and division of d+ie by 4+i must be integral. These conditions are necessary for the original zero; comparing the two recovered roots with the original powers gives exact equivalence. There is also a unique direct inverse 1139*u=34*Cstar-(4-i)*conj(Cstar), which supplies an alternative exact readout.",
    "Synthetic negative controls Cstar=34u lie inside the prior annulus and satisfy the centered congruence for s=Re(v*Cstar). Their discriminant is 78319*(5^n)^2, not a square since 279^2<78319<280^2. Therefore the area test is strictly stronger than merely checking the annulus on general inputs, without asserting any new exclusion for the original indices beyond the earlier finite filters."
    ],limitations="For the original target all tested indices already fail a triangle inequality, so no additional original index was excluded by the later tests in this finite range. No proof that the reduced discriminant is nonsquare at every hypothetical zero above the prior lower bound. Original recurrence unchanged. No Lean verification; no novelty claim.")
Path(__file__).with_name('report.json').write_text(json.dumps(out,indent=2))
print(json.dumps({k:v for k,v in out.items() if k!='proof'},ensure_ascii=False),flush=True)

