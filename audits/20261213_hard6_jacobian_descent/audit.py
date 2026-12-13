"""Exact Jacobian 2-torsion and uniform local 2-descent restrictions.
Original recurrence unchanged. No global zero index upper bound.
"""
from pathlib import Path
from math import gcd,isqrt
from fractions import Fraction as Q
from itertools import product
from time import perf_counter
import json, sys
sys.set_int_max_str_digits(10000)
P=Path(__file__).resolve().parents[1]
old=json.loads((P/'20261213_hard6_reflection_contact'/'report.json').read_text())
c=int(old['least_candidate']);M=int(old['combined_period'])
assert 0<c<M and c%48==4 and c>=2**15561
assert c%5==4 and c%13==6
# Integer quartic coefficients a,b,c for W^2=a*t^4+b*t^2+c.
# R=65^(n/2), n=4 mod48, D=a*c.
# D=(4556 R^2)^2-9384*n^2*R^2+n^4.
# L=4556 R^2-(69/67)n^2; L^2-D=(272/4489)n^4.
assert Q(9384,2*4556)==Q(69,67)
assert Q(69,67)**2-1==Q(272,4489)
# For all even n>=4, n^4<R^2 (initial n=4 and step+2 multiplies
# n^4 by <=(3/2)^4 whereas R^2 is multiplied by 65^2).
assert 4**4<65**4 and Q(3,2)**4<65**2
# Thus L>4554 R^2>0, D>0 and
# 0<L-sqrt(D)=(L^2-D)/(L+sqrt(D))<1/67.
assert Q(272,4489*4554)<Q(1,67)
# L is rational with denominator dividing 67, so no integer lies
# strictly between L-1/67 and L. Therefore D cannot be a square.
# E: y^2=x*(x^2-2*b*x+Delta*R^4); E has (0,0) and no other rational
# nontrivial 2-torsion because b^2-B=4D nonsquare.
# B=2^10*17^3*5^(2n)*13^(2n). It is not a square, so (0,0)
# cannot be twice a rational point (duplication x(2P)=(x^2-B)^2/(4y^2)).
DELTA=5030912
assert DELTA==2**10*17**3
# independent integer controls on gate
count=0
for n in range(4,4097,48):
    R=65**(n//2)
    a=68*R*R-(n-68*R)**2;b=9384*R*R-2*n*n;cc=68*R*R-(n+68*R)**2
    D=a*cc
    assert b*b-4*D==DELTA*R**4
    Lnum=67*4556*R*R-69*n*n
    assert Lnum*Lnum-67**2*D==272*n**4
    j=isqrt(D);assert j*j<D<(j+1)**2
    assert 67*j<Lnum and Lnum-67*j<=67
    count+=1
# 2-isogeny descent on E: x-squareclass d, positive squarefree divisor of B.
# d can involve only 2,5,13,17. For a finite rational point not x=0,
# x>0 because A=-2b<0, B>0. Local necessary equation
# N^2=d U^4+A U^2 V^2+(B/d)V^4, gcd(U,V)=1.
# For p=5 or 13, R^4 divisible by p^(2n), and B/d divisible by p^(2n-1).
# At p=2,3,7, R mod q and R^4/d are periodic, compute with q*d
# to allow division exactly even when d not invertible.
ds=[2**i*5**j*13**k*17**l for i,j,k,l in product((0,1),repeat=4)]
ds.sort();surv=ds[:];records=[];t0=perf_counter()
for p,K in [(2,9),(3,4),(5,3),(7,3),(13,3)]:
    q=p**K;assert M%q==0
    sq={x*x%q for x in range(q)}
    # n mod M determines n^2 mod q; to get B/d mod q compute
    # (Delta/d) if d only 2,17; otherwise use R^4 factors separately.
    # B/d = (Delta / gcd(d,Delta)) * 5^(2n-e5)*13^(2n-e13).
    def power(base,exp,step):
        if gcd(base,q)==1:assert pow(base,step,q)==1
        else:assert exp>=K
        return pow(base,exp,q)
    R2=power(65,c,M)
    A=(-18768*R2+4*c*c)%q
    good=[]
    for d in surv:
        e5=int(d%5==0);e13=int(d%13==0)
        d0=d//(5**e5*13**e13)
        Bdiv=(DELTA//d0)*power(5,2*c-e5,2*M)*power(13,2*c-e13,2*M)%q
        assert (d*Bdiv-DELTA*R2*R2)%q==0
        # primitive pair, at least one unit; scale to 1 (fourth power).
        witness=None
        for u,v in [(u,1) for u in range(q)]+[(1,v) for v in range(0,q,p)]:
            if (d*u**4+A*u*u*v*v+Bdiv*v**4)%q in sq:
                witness=[u,v];break
        if witness is not None:good.append(d)
        records.append(dict(p=p,K=K,d=d,local_possible=witness is not None,witness=witness))
    surv=good
assert 1 in surv and 17 in surv
out=dict(integer_controls=count,all_gate_D_nonsquare=True,jacobian_rational_2_primary_torsion="Z/2Z",
    descent_initial_classes=ds,descent_surviving_classes=surv,local_records=records,
    elapsed_seconds=perf_counter()-t0,upper_bound_found=False,lean_verified=False,
    proof=[
    "For every even n>=4, n^4<R^2 by induction. D=(4556 R^2)^2-9384 n^2 R^2+n^4, and L=4556 R^2-69n^2/67 satisfies L^2-D=272n^4/4489. D>0 from n^2<R^2 and the formula. Thus 0<L-sqrt(D)<1/67 because L>4554R^2. No integer is strictly in that interval since 67L is integral. Hence D is nonsquare globally.",
    "The Jacobian model E:y^2=x(x^2-2b*x+B), B=b^2-4ac=5030912 R^4, has exactly one nonidentity rational 2-torsion point because the other roots involve sqrt(D). B is nonsquare because its squareclass is 17. The duplication identity shows (0,0) is not divisible by 2 in E(Q), hence the rational 2-primary torsion subgroup is exactly Z/2Z.",
    "The standard 2-isogeny descent map sends a point to the squareclass of x (and (0,0) to B). For a nonzero x its squareclass is a squarefree divisor of B by valuations in the integral Weierstrass equation, and positive because x<0 makes RHS negative. Thus only 16 classes arise. Writing x=d*(U/V)^2 leads to the displayed quartic for coprime U,V. At each tested modulus one of U,V is a unit, so scaling to 1 yields an exhaustive necessary local test. Coefficients modulo those moduli are constant for every hypothetical zero by the prior exact CRT certificate and verified modular periods. The surviving classes are necessary, not sufficient.",
    ],limitations="This does not prove that the original genus-one torsor has no rational point, nor bound Mordell-Weil rank or synchronized powers. The 2-descent is on its Jacobian and not equivalent to solving the original recurrence. No global upper bound or Lean verification. No novelty claim.")
Path(__file__).with_name('report.json').write_text(json.dumps(out,indent=2))
print(json.dumps({k:v for k,v in out.items() if k not in ('proof','local_records')}),flush=True)

