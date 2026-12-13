"""Combine the independent CRT certificate with self-index Gaussian norm tests."""
import json,sys,math,hashlib,time
from pathlib import Path
from flint import fmpz,__version__
sys.set_int_max_str_digits(100000)
ROOT=Path(__file__).resolve().parents[1]
src=ROOT/"audits/20261213_hard6_mixed_newton_tail_word/report.json"
raw=json.loads(src.read_text())
r=int(raw["extended_crt_residue"]); M=int(raw["extended_crt_modulus"])
assert M==2**4096*3**2048*5**4096*7**2048*13**4096
assert 0<r<M and r%48==4 and M%48==0
def gp(z,n,m):
    x,y=1,0;a,b=z
    a%=m;b%=m
    while n:
        if n&1:x,y=(x*a-y*b)%m,(x*b+y*a)%m
        n>>=1
        if n:a,b=((a+b)*(a-b))%m,(2*a*b)%m
    return x,y
def vectors(n,m,exponent=None):
    k=n//2
    t=n if exponent is None else exponent
    a,b=gp((2,-1),t,m);c,d=gp((3,2),t,m)
    x,y=(38*a-b)%m,(30*b-a)%m
    z,w=(38*c+d)%m,(c+30*d)%m
    N1=(x*x+y*y)%m;N2=(z*z+w*w)%m
    val=(n+2*(x*c-y*d))%m
    return N1,N2,val
def direct(n,p):
    t=n%(p*p-1)
    a,b=gp((8,1),t,p);c,d=gp((-4,7),t,p)
    return (n+68*a+8*c-2*d)%p
def cofactor(k):
    for p in (2,5,13):
        while k%p==0:k//=p
    return k
def primes(limit):
    s=bytearray(b'\1')*(limit+1);s[:2]=b'\0\0'
    for p in range(2,math.isqrt(limit)+1):
        if s[p]:s[p*p::p]=b'\0'*((limit-p*p)//p+1)
    return [p for p in range(3,limit+1) if s[p] and p not in (5,13)]
def digest(x):return hashlib.sha256(str(x).encode()).hexdigest()
def symbol(a,m):return int(fmpz(a).jacobi(fmpz(m)))
def first_full():
    n=r;k=n//2;m=cofactor(k);q=fmpz(m)
    assert m>1 and k%m==0 and math.gcd(m,130)==1
    t=time.perf_counter()
    a,b=gp((fmpz(2),fmpz(-1)),n,q)
    x,y=(38*a-b)%q,(30*b-a)%q
    N1=(x*x+y*y)%q;s1=symbol(N1,q)
    print("full cofactor J1",s1,"seconds",time.perf_counter()-t,flush=True)
    # First negative symbol alone is sufficient. Compute second only if needed.
    out=dict(j=0,modulus=str(m),modulus_bits=m.bit_length(),norm1=str(N1),jacobi1=s1)
    if s1==-1:
        out["excluded"]=True;out["method"]="vector-jacobi-full"
    else:
        c,d=gp((fmpz(3),fmpz(2)),n,q)
        z,w=(38*c+d)%q,(c+30*d)%q
        N2=(z*z+w*w)%q;s2=symbol(N2,q)
        res=(2*(x*c-y*d))%q
        assert (n%q)==0
        out.update(norm2=str(N2),jacobi2=s2,direct_residue=str(res),excluded=s2==-1 or res!=0,
                   method="vector-jacobi-full" if s2==-1 else "direct-self-modulus")
    out["seconds"]=time.perf_counter()-t
    return out
def main():
    count=256
    ps=primes(100000)
    factors=[[] for _ in range(count)]
    for p in ps:
        a=(r//2)%p;b=(M//2)%p
        if not b:
            js=range(count) if a==0 else ()
        else:
            j0=(-a*pow(b,-1,p))%p
            js=range(j0,count,p)
        for j in js:factors[j].append(p)
    full=first_full()
    rows=[]
    for j in range(count):
        n=r+j*M
        assert n%48==4
        row=None
        if j==0 and full["excluded"]:
            row={k:v for k,v in full.items() if k not in ("modulus","norm1","norm2","direct_residue")}
        else:
            for p in factors[j]:
                assert (n//2)%p==0
                t=n%(p*p-1)
                N1,N2,res=vectors(n,p,t)
                s1,s2=symbol(N1,p),symbol(N2,p)
                assert res==direct(n,p)
                if s1==-1 or s2==-1:
                    # Repeating this congruence on j preserves both self-index divisibility and phases.
                    P=p*(p*p-1)
                    period=P//math.gcd(M,P)
                    row=dict(j=j,method="vector-jacobi-prime",p=p,n_mod_phase=t,
                             norm1=int(N1),norm2=int(N2),jacobi1=s1,jacobi2=s2,
                             direct_residue=int(res),j_period=period,excluded=True)
                    break
            if row is None:
                for p in (11,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97):
                    res=direct(n,p)
                    if res:
                        row=dict(j=j,method="direct-prime",p=p,direct_residue=int(res),
                                 j_period=p*(p*p-1)//math.gcd(M,p*(p*p-1)),excluded=True)
                        break
        if row is None:row=dict(j=j,excluded=False,method="unknown")
        rows.append(row)
    J=next((x["j"] for x in rows if not x["excluded"]),count)
    L=r+J*M
    report=dict(scope="finite contiguous prefix of the verified CRT progression; no global nonvanishing claim",
      source_report_sha256=hashlib.sha256(src.read_bytes()).hexdigest(),flint=__version__,
      old_lower_bound=str(r),crt_modulus=str(M),tested=count,first_not_excluded=J,
      new_lower_bound=str(L),new_lower_digits=len(str(L)),new_lower_log2_floor=L.bit_length()-1,
      vector_exclusions=sum(x["method"].startswith("vector-jacobi") for x in rows),
      direct_exclusions=sum(x["method"].startswith("direct") and x["excluded"] for x in rows),
      unknown=sum(not x["excluded"] for x in rows),full_cofactor=full,rows=rows)
    dest=Path(__file__).with_name("report.json")
    dest.write_text(json.dumps(report,indent=2)+"\n")
    print("SUMMARY",json.dumps({k:v for k,v in report.items() if k not in ("old_lower_bound","crt_modulus","new_lower_bound","full_cofactor","rows")}),flush=True)
    print("new bound starts",str(L)[:17],"ratio",L/r,flush=True)
    print("first rows",json.dumps(rows[:10]),flush=True)
if __name__=="__main__":main()