from pathlib import Path
import json
def mul(a,b,m):
    x,y=a;z,w=b
    return ((x*z-y*w)%m,(x*w+y*z)%m)
def pw(a,n,m):
    r=(1,0)
    while n:
        if n&1:r=mul(r,a,m)
        a=mul(a,a,m);n//=2
    return r
def bracket(n,p,which):
    if which==5:a,b,c=(3,2),(3,-2),(4,1)
    else:a,b,c=(2,-1),(2,1),(4,-1)
    x,y=pw(a,n,p);z,w=mul(c,pw(b,n,p),p)
    return (34*x+z)%p,(34*y+w)%p
for p,period,base,conj in [(25,20,(3,2),(3,-2)),(13,12,(2,-1),(2,1))]:
    assert all(pw(v,period,p)==(1,0) for v in (base,conj))
b5=bracket(4,25,5);b13=bracket(4,13,13)
assert sum(x*x for x in b5)%25==15
assert sum(x*x for x in b13)%13==3
def rev(n,p):
    x,y=pw((8,1),n,p);z,w=pw((-4,7),n,p)
    return (68*x+8*z+2*w)%p
for p,L in [(5,4),(13,12)]:
    for a in [(8,1),(-4,7)]:assert pw(a,1+L,p)==pw(a,1,p)
r5=[r for r in range(1,5) if rev(r,5)==0]
r13=[r for r in range(1,13) if rev(r,13)==0]
assert r5==[4] and r13==[3]
assert all(not (j%4==0 and j%12==3) for j in range(12))
out=dict(bracket5_mod25=b5,bracket5_norm_mod25=15,bracket13_mod13=b13,bracket13_norm_mod13=3,reverse_residue_mod4=0,reverse_residue_mod12=3,negative_index_zero_excluded=True,lean_verified=False,upper_bound_found=False,lower_bound_increased=False,proof="At an original zero, n=4 mod48 and n=4 mod5. Thus n=4 mod20 and mod12. The two reflected partial sums equal -U^n times bracket5 and -V^n times bracket13. Norm multiplicativity and the exact residue checks give v5(norm G5)=n+1 and v13(norm G13)=n. The rational negative-index extension has numerator rev(j)-j*65^j; at a zero both primes 5 and 13 divide rev(j), forcing incompatible residues. This does not exclude positive zeros.")
Path(__file__).with_name('report.json').write_text(json.dumps(out,indent=2))
print(json.dumps(out,indent=2))
