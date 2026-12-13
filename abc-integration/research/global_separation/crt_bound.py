"""Exact CRT lower bound for hard order-six recurrence. No external dependencies.
A finite chain certifies an infinite congruence restriction, not zero-freeness.
"""
import argparse,json,math
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]))
from doam import HARD,mul,powg,value,factors,prime

def bound(P):
    if type(P) is not int or not 3<=P<=1000:raise ValueError("P must be 3..1000")
    primes=[q for q in range(2,P+1) if prime(q)]
    M=math.lcm(*primes,*(q-1 if q%4==1 else q*q-1 for q in primes if q>2))
    fs=factors(M) if M<10**9 else factor_smooth(M,primes)
    T=max(fs.values())+4
    roots=tuple(z for c,z in HARD)
    prefix=[value(HARD,n) for n in range(T)]
    assert all(prefix)
    r,L=0,1;checks=[]
    for q,e in sorted(fs.items()):
        for j in range(1,e+1):
            m=q**j;mod=m//2 if q==2 else m
            # At every n>=T, the correction is periodic modulo m along L.
            # At q=2 the correction is even, so m/2 suffices.
            assert all(powg(z,T+L,mod)==powg(z,T,mod) for z in roots),(q,j)
            n0=r+max(0,(T-r+L-1)//L)*L
            v=value(HARD,n0,m);prev=q**(j-1)
            assert v%prev==0 and math.gcd(L//prev,q)==1
            t=(-(v//prev)*pow(L//prev,-1,q))%q
            newL=L*q;newr=(n0+t*L)%newL
            n1=newr+max(0,(T-newr+newL-1)//newL)*newL
            assert value(HARD,n1,m)==0
            checks.append({"prime":q,"power":j,"shift":str(L),"gate_modulus":m,"state_modulus":mod,"old_residue":str(r),"new_residue":str(newr),"digit":t})
            r,L=newr,newL
    assert L==M
    first=r+max(0,(T-r+L-1)//L)*L
    # All zero terms would have n>=first and n=first (mod L).
    assert value(HARD,first,L)==0
    return {"prime_limit_inclusive":P,"threshold":T,"prefix_exact_values":[str(x) for x in prefix],"modulus":str(L),"residue":str(r),"first_possible_zero":str(first),"digits":len(str(first)),"steps":len(checks),"chain":checks,"status":"LOWER_BOUND_ONLY"}

def factor_smooth(M,primes):
    out={}
    for q in primes:
        while M%q==0:out[q]=out.get(q,0)+1;M//=q
    assert M==1
    return out

if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("--prime-limit",type=int,default=997);p.add_argument("--output",default="crt_bound_997.json");a=p.parse_args()
    out=bound(a.prime_limit)
    with open(a.output,"x",encoding="utf-8") as f:json.dump(out,f,indent=2)
    print(json.dumps({k:v for k,v in out.items() if k not in ("chain","prefix_exact_values")},indent=2))
