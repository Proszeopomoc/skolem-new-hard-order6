"""Public NEW HARD order-six input, retrieved from live SKOLEM HTML 2026-12-12.
Test unchanged phase representation and closed-form collective echo.
This is not a solution of the new instance.
"""
from pathlib import Path
from flint import arb,acb,ctx,fmpq
from time import perf_counter_ns
import json
ctx.prec=192
rho=arb(65).sqrt()
A=acb(8,1)/rho;B=acb(-4,7)/rho;x=acb(1/rho)
N=4096
initial=[76,499,4134,37393,228720,1799543]
coeff=[10,-19,532,-5267,8970,-4225]
def mul(a,b):return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
p=q=(1,0);prev=[];zeros=[];ambiguous=[];signs=[0,0]
sums=[arb(0),arb(0)]
phi=list(range(N+2))
for m in range(2,N+2):
    if phi[m]==m:
        for j in range(m,N+2,m):phi[j]-=phi[j]//m
a=arb(1)/8;a=a.atan();b=arb.pi()-(arb(7)/4).atan()
for n in range(N+1):
    f=68*p[0]+8*q[0]-2*q[1]+n
    if n<6:assert f==initial[n]
    else:assert f==sum(c*v for c,v in zip(coeff,reversed(prev)))
    prev=(prev+[f])[-6:]
    if f==0:zeros.append(n)
    else:signs[f<0]+=1
    D=68*(n*a).cos()+8*(n*b).cos()-2*(n*b).sin()
    small=arb(n)/rho**n
    if not abs(D)>small:ambiguous.append(n)
    amp=D+small
    assert (amp* rho**n).contains(f)
    m=n+1
    sums[0]+=amp*arb(fmpq(1,m*m))
    sums[1]+=amp*arb(fmpq(phi[m],m**3))
    p=mul(p,(8,1));q=mul(q,(-4,7))
assert set(zeros).issubset(ambiguous)
# Global echo via Li2, no coefficient enumeration during direct evaluation.
# Sum z^n/(n+1)^2 = Li2(z)/z; linear term n*x^n via Li1-Li2.
def J(z):return z.polylog(2)/z
t=perf_counter_ns()
S=34*(J(A)+J(A.conjugate()))+acb(4,1)*J(B)+acb(4,-1)*J(B.conjugate())+((- (1-x).log())-x.polylog(2))/x
elapsed=(perf_counter_ns()-t)/1000
assert S.imag.contains(0)
# |normalized term| <=68+2sqrt17+1<78. Tail <=78/(N+1).
tail=arb(78)/ (N+1)
assert (sums[0]+arb(0,tail)).overlaps(S.real)
# Check simple modular invariants as independent baseline, no use in phase test.
def cycle(m):
    st=(1,0,1,0,0);seen={};z=[];n=0
    while st not in seen:
        if n>=100000:return dict(m=m,cap=True)
        seen[st]=n;aa,bb,cc,dd,e=st
        if (68*aa+8*cc-2*dd+e)%m==0:z.append(n)
        st=((8*aa-bb)%m,(aa+8*bb)%m,(-4*cc-7*dd)%m,(7*cc-4*dd)%m,(e+1)%m);n+=1
    pre=seen[st];return dict(m=m,preperiod=pre,period=n-pre,tail_zero_classes=sum(i>=pre for i in z),prefix_zeros=[i for i in z if i<pre])
mods=[cycle(m) for m in list(range(2,33))+[48]]
out=dict(source="https://skolem.mpi-sws.org/ (live HTML New Hard order-6, 2026-12-12)",initial=initial,coefficients=coeff,
    prefix_inclusive=N,exact_zeros=zeros,sign_counts=signs,phase_candidates=ambiguous,
    collective_geometry_signal=str(S.real),collective_eval_us=elapsed,prime_weight_signal_enclosure=str(sums[1]+arb(0,tail)),
    moduli=mods,global_zero_status="UNRESOLVED",
    limitations="Collective scalar calculated directly from the recurrence using known dilogarithm identities. Nonzero scalar does not imply absence of zero coefficients. Prime damping only bounded by prefix and tail. Exact prefix and phase gate enumerate 4097 indices; no global zero certificate. Modular checks only individual small moduli, not strongest existing solver. Public site labels this New Hard; no independent exhaustive verification of open status. No unknown zero location supplied, no changes to input.")
Path(__file__).with_name("report.json").write_text(json.dumps(out,indent=2))
print(json.dumps({k:v for k,v in out.items() if k!="moduli"}),flush=True)
print("MODS",len(mods),"empty tails", [m["m"] for m in mods if m.get("tail_zero_classes")==0],"capped",[m["m"] for m in mods if m.get("cap")],flush=True)

