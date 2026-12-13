import json,sys
from pathlib import Path
sys.set_int_max_str_digits(100000)
report=Path(sys.argv[1])
j=json.loads(report.read_text(encoding='utf-8'))
r=int(j['old_lower_bound']); M=int(j['crt_modulus'])
def root_i(p,e):
    i={5:2,13:5}[p]; k=1
    while k<e:
        k=min(2*k,e); q=p**k
        i=(i-(i*i+1)*pow(2*i,-1,q))%q
    return i
I=root_i(5,4096); J=root_i(13,4096)
assert (I*I+1)%5**4096==0 and (J*J+1)%13**4096==0
assert r+256*M==int(j['new_lower_bound'])
s=Path('ConcreteArchive.template.txt').read_text(encoding='utf-8')
for k,v in dict(R=r,M=M,I=I,J=J,LOWER=r+256*M).items(): s=s.replace('@'+k+'@',str(v))
Path('ConcreteArchiveNative.lean').write_text(s,encoding='utf-8')
