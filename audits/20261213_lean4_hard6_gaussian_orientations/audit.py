from math import gcd
import json
from pathlib import Path
def mul(a,b):
    return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def power(a,n):
    r=(1,0)
    while n:
        if n&1:r=mul(r,a)
        a=mul(a,a);n//=2
    return r
def primitive(a,c,n):
    u=power(a,n);v=mul(c,u)
    return (2*v[0]+u[0],2*v[1]-u[1])
def norm(a):return sum(x*x for x in a)
rows=[]
for j in range(10):
    n=2164+3120*j
    z5=primitive((3,2),(4,-1),n)
    z13=primitive((2,-1),(4,1),n)
    rows.append({"n":n,"gcd":gcd(norm(z5),norm(z13))})
assert all(r["gcd"]==1 for r in rows)
report={"purpose":"common norm divisor diagnostic only, not a zero scan","rows":rows,"lower_bound_increased":False,"global_proof":False}
Path(__file__).with_name("report.json").write_text(json.dumps(report,indent=2))
print(json.dumps(report))
