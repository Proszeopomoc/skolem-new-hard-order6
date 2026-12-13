"""Extract pinned EffectiveVojta import closure from already downloaded git objects."""
import subprocess, re, json, hashlib, sys
from pathlib import Path
src=Path(sys.argv[1]); dest=Path(sys.argv[2])
commit="0a7d702ba75db81ba09de7600adeefcd637588c1"
def git(*args):
    return subprocess.check_output(["git","-C",str(src),*args])
assert git("rev-parse","HEAD").decode().strip()==commit
if dest.exists():raise FileExistsError(dest)
dest.mkdir()
p=subprocess.Popen(["git","-C",str(src),"cat-file","--batch"],stdin=subprocess.PIPE,stdout=subprocess.PIPE)
def get(path):
    p.stdin.write((commit+":"+path+"\n").encode());p.stdin.flush()
    h=p.stdout.readline().split()
    if len(h)!=3 or h[1]!=b"blob":raise ValueError((path,h))
    b=p.stdout.read(int(h[2]));assert p.stdout.read(1)==b"\n"
    return b
seen=set();external=set();files={}
todo=["OAI.NumberTheory.EffectiveVojta.Main"]
while todo:
    m=todo.pop()
    if m in seen:continue
    seen.add(m)
    path=m.replace(".","/")+".lean"
    b=get("lean/"+path)
    f=dest/path;f.parent.mkdir(parents=True,exist_ok=True);f.write_bytes(b)
    files[path]=hashlib.sha256(b).hexdigest()
    # Imports are single-line declarations in this source.
    for line in b.decode("utf-8").splitlines():
        h=re.match(r"^\s*(?:(?:public|private|meta|all)\s+)*import\s+(.+)$",line)
        if not h:continue
        for mod in h[1].split("--",1)[0].split():
            if mod.startswith("OAI."):todo.append(mod)
            else:external.add(mod)
p.stdin.close();p.wait()
(dest/"lean-toolchain").write_text("leanprover/lean4:v4.34.1\n",encoding="utf-8")
(dest/"lakefile.toml").write_text("""name = "DOAMVojta"
version = "0.1.0"
defaultTargets = ["OAI"]
[[require]]
name = "mathlib"
git = "https://github.com/leanprover-community/mathlib4.git"
rev = "d13f23b723b8a846827a245b89c10fc7d3f11612"
[[lean_lib]]
name = "OAI"
""",encoding="utf-8")
(dest/"OAI.lean").write_text("import OAI.NumberTheory.EffectiveVojta.Main\n",encoding="utf-8")
report={"commit":commit,"module_count":len(files),"external_imports":sorted(external),"sha256":files}
(dest/"source_manifest.json").write_text(json.dumps(report,indent=2),encoding="utf-8")
print("MODULES",len(files),"EXTERNAL_ROOTS",sorted({m.split(".")[0] for m in external}))
print("NON_MATHLIB_IMPORTS",[m for m in sorted(external) if not m.startswith(("Mathlib","Lean","Init","Std"))])
