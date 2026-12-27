"""Rebuild all local modules and replay each in the Lean kernel, with locked dependencies."""
import hashlib, json, os, re, subprocess, sys
from pathlib import Path

def run(*args):
    p = subprocess.run(args, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if p.returncode:
        print(p.stdout)
        raise SystemExit(p.returncode)
    return p.stdout

def validate(raw, targets):
    entries = re.findall(r"^'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])\s*$", raw, re.M)
    if not targets or len(set(targets)) != len(targets) or [n for n, _ in entries] != targets:
        raise ValueError("missing, repeated, unexpected or out-of-order declaration")
    for n, ax in entries:
        actual = {a.strip() for a in ax.split(',') if a.strip()}
        if actual - {'propext','Classical.choice','Quot.sound'}:
            raise ValueError((n,actual))
    # The reference includes every displayed type, including multiline outputs.
    expected = Path(__file__).with_name("audit.expected").read_text(encoding="utf-8")
    if raw != expected:
        raise ValueError("type or axiom transcript differs from the reviewed reference")
    return len(entries)

def main():
    os.chdir(Path(__file__).resolve().parent / 'lean')
    os.environ.update(LEAN_NUM_THREADS='1', OMP_NUM_THREADS='1')
    for key in ['LEAN_PATH','LEAN_SRC_PATH','LEAN_SYSROOT']:
        os.environ.pop(key,None)
    root = Path('.lake/build/lib/lean')
    root.mkdir(parents=True,exist_ok=False)
    manifest = Path('lake-manifest.json').read_bytes()
    version=run('lean','--version').strip()
    print(version,flush=True)
    if 'version 4.33.1,' not in version:
        raise ValueError('toolchain')
    for p in json.loads(manifest)['packages']:
        repo = Path('.lake/packages')/p['name']
        rev = run('git','-C',str(repo),'rev-parse','HEAD').strip()
        if rev != p['rev'] or run('git','-C',str(repo),'status','--porcelain','--untracked-files=no'):
            raise ValueError(p['name'])
        print('dependency',p['name'],rev)
    os.environ['LEAN_PATH']=str(root.resolve())+os.pathsep+run('lake','env','printenv','LEAN_PATH').strip()
    if Path('lake-manifest.json').read_bytes()!=manifest:
        raise ValueError('changed manifest')
    files={f.stem:f for f in Path('.').glob('*.lean')}
    order=[]
    def visit(name):
        if name in order: return
        for dep in re.findall(r'^import (\w+)',files[name].read_text(),re.M):
            if dep in files: visit(dep)
        order.append(name)
    visit('Audit')
    if set(order)!=set(files):
        raise ValueError('unreachable module(s): '+str(set(files)-set(order)))
    for mod in order:
        file=files[mod]
        print('compile',mod,hashlib.sha256(file.read_bytes()).hexdigest(),flush=True)
        out=run('lean','-j1','-DwarningAsError=true','-o',str(root/(mod+'.olean')),str(file))
        if mod=='Audit':
            targets=re.findall(r'^#print axioms (\S+)$',file.read_text(),re.M)
            if targets != re.findall(r'^#check (\S+)$',file.read_text(),re.M):
                raise ValueError('unpaired type and axiom commands')
            print(out, end='')
            print('checked declarations',validate(out,targets))
        elif out.strip():
            print(out)
        print('compile exit 0',mod,flush=True)
    contract = Path('../contract.lean').read_text(encoding='utf-8')
    for line in ['example : P30.Explicit := P30.explicit_bound',
                 'example : P30.Question := P30.logarithmic_correction']:
        if contract.splitlines().count(line) != 1:
            raise ValueError('canonical assignment missing')
    p = subprocess.run(['lean','-j1','-DwarningAsError=true','--stdin'], input=contract,
                       text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print("canonical assignments")
    print(p.stdout, end='')
    print("contract exit",p.returncode,flush=True)
    if p.returncode:
        raise SystemExit(p.returncode)
    for mod in order:
        result=run('leanchecker','-v',mod)
        if ('replaying '+mod) not in result.splitlines():
            raise ValueError((mod,result))
        print(result.strip())
        print('kernel exit 0',mod,flush=True)
    print('verified modules',len(order))

if __name__=='__main__':
    main()
