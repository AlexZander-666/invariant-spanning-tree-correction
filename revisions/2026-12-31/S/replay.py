"""From the unpacked root run python3 -IB replay.py LEAN_BIN PACKAGES NEW_OUTPUT."""
import os,sys,hashlib,subprocess as sp,json,shutil,re,tomllib
from pathlib import Path as P
if not (__debug__ and sys.flags.isolated and sys.dont_write_bytecode):raise SystemExit('use python3 -IB')
def h(p):
 with p.open('rb')as f:return hashlib.file_digest(f,'sha256').hexdigest()
def manifest(d):
 items=[]
 for p in sorted(d.rglob('*')):
  assert not p.is_symlink(),p
  if p.is_file():items.append(h(p)+'  '+str(p.relative_to(d))+'\n')
 return ''.join(items)
def check(d):
 pin=(d/'INPUTS.sha256').read_text()
 assert pin==manifest(d/'src')
 assert (d/'runner.sha256').read_text()==h(d/'replay.py')+'  replay.py\n'
 assert not (d/'src/external').exists() and not (d/'src/.lake').exists()
 return h(d/'INPUTS.sha256'),h(d/'replay.py')
def stage(root,bin,pkgs,new):
 if new.is_symlink()or new.exists():raise ValueError('output must be new')
 out=new.resolve()
 assert not any(out.is_relative_to(p) for p in (root,pkgs,bin))
 pins=check(root)
 src=root/'src'
 assert all(h(bin/name)==value for name,value in json.loads((src/'tools.json').read_text()).items())
 configs={}
 for x in json.loads((src/'baseline/lake-manifest.json').read_text())['packages']:
  name=x['name'];p=pkgs/name
  assert re.fullmatch('[A-Za-z0-9_]+',name) and p.resolve()==p and p.is_dir()
  assert sp.check_output(['git','--no-optional-locks','-C',p,'rev-parse','HEAD'],text=True).strip()==x['rev']
  if name=='Cli':continue
  lib=p/'.lake/build/lib/lean'
  assert lib.is_dir() and lib==lib.resolve() and ':'not in str(lib) and '\n'not in str(lib)
  configs['prebuilt'+name]=str(lib)
 assert len(configs)==8
 assert {x['name']for x in tomllib.loads((src/'lakefile.toml').read_text())['require']}==set(configs)
 out.mkdir(mode=0o700)
 d=out/'S'
 shutil.copytree(src,d)
 assert manifest(d)==(root/'INPUTS.sha256').read_text()
 for n,lib in configs.items():
  p=d/'external'/n/'lakefile.toml';p.parent.mkdir(parents=True)
  t='name = '+json.dumps(n)+'\nleanLibDir = '+json.dumps(lib,ensure_ascii=False)+'\n'
  p.write_text(t)
  assert tomllib.loads(t)==dict(name=n,leanLibDir=lib)
 (out/'S.sha256').write_text(manifest(d))
 (out/'input.json').write_text(json.dumps({'input_manifest':pins[0],'runner':pins[1],'staged':h(out/'S.sha256')},indent=2)+'\n')
 return out,pins
def main():
 if len(sys.argv)!=4:raise SystemExit(__doc__)
 root=P(__file__).resolve().parent
 bin,pkgs=(P(x).resolve(strict=True)for x in sys.argv[1:3])
 out,pins=stage(root,bin,pkgs,P(sys.argv[3]))
 sp.run([sys.executable,'-IB',out/'S/build.py',bin,pkgs,pins[0]],cwd=out,check=True)
 assert pins==check(root)
 run=json.loads((out/'run.json').read_text())
 assert run['status']=='PASS' and run['kernel']==70 and run['S']==h(out/'S.sha256') and run['archive']==pins[0]
 assert run['printed']==615 and len(run['modules'])==67
 print('PASS: frozen input, 49 default roots, 18 further modules, 3 tests, 70 replays, 615 printed declarations')
if __name__=='__main__':main()
