"""Offline ADAM check. Invoke via run.sh from a fresh extraction. Lake builds proofs only."""
import csv,datetime,hashlib,json,os,platform,re,resource,subprocess,sys,time,tomllib
from pathlib import Path as P
def ok(b,msg):
 if not b: raise ValueError(msg)
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
def load(p):return json.loads(p.read_bytes())
def save(p,data):p.write_text(json.dumps(data,ensure_ascii=False,indent=2)+'\n')
def utc():return datetime.datetime.now(datetime.timezone.utc).isoformat()
def manifest(d,ignoreLake=False):
 a=[]
 for p in sorted(d.rglob('*')):
  ok(not p.is_symlink(),p)
  if p.is_file() and not(ignoreLake and '.lake' in p.relative_to(d).parts):a.append(sha(p)+'  '+str(p.relative_to(d))+'\n')
 return ''.join(a)
start=time.monotonic()
s=P(__file__).resolve().parent
v=s.parent
lock=v/'S.sha256'
ok(manifest(s)==lock.read_text() and not (s/'.lake').exists(),'source, preexisting artifacts')
for name in ['logs','cache','home','tmp','support','testobj']:(v/name).mkdir()
tool=P(sys.argv[1]).resolve(strict=True)
deps=P(sys.argv[2]).resolve(strict=True)
env=dict(PATH=str(tool)+':/usr/bin:/bin',LANG='C.UTF-8',HOME=str(v/'home'),TMPDIR=str(v/'tmp'),
 LEAN_NUM_THREADS='1',OMP_NUM_THREADS='1',GIT_OPTIONAL_LOCKS='0',LAKE_CACHE_DIR=str(v/'cache'),XDG_CACHE_HOME=str(v/'cache'))
def capture(*cmd):
 return subprocess.check_output(cmd,cwd=s,env=env).decode().strip()
mods=load(s/'order.json')
rows=list(csv.DictReader(open(s/'modules.tsv'),delimiter='\t'))
files={r['module']:s/r['role']/(r['module']+'.lean') for r in rows}
proof=set(mods[:49]); tests=['Join','AdamDomain','Index']
cfg=tomllib.loads((s/'lakefile.toml').read_text())
ok(cfg['defaultTargets']==['G29Proof'] and cfg['lean_lib']==[dict(name='G29Proof',srcDir='proof',roots=sorted(proof))],cfg)
ok(len(files)==len(mods)==67 and set(mods)==set(files) and len(proof)==49,'inventory')
for r in rows:
 m=r['module']
 ok(sha(files[m])==r['sha256'] and ((m in proof)==(r['role']=='proof')),r)
 for x in r['imports'].split():ok(x.startswith('Mathlib.') or mods.index(x)<mods.index(m),x)
ok(set(re.findall(r'^import (\w+)',(s/'AllProof.lean').read_text(),re.M))==proof,'stdin imports')
def checkdeps():
 roots=[]; commits={}
 for pkg in load(s/'baseline/lake-manifest.json')['packages']:
  n=pkg['name']; repo=deps/n
  rev=capture('git','-C',str(repo),'rev-parse','HEAD')
  ok(rev==pkg['rev'] and not capture('git','-C',str(repo),'status','--porcelain','--untracked-files=no'),n)
  commits[n]=rev
  lib=repo/'.lake/build/lib/lean'
  if n=='Cli':continue
  ok(lib.is_dir() and lib.resolve()==lib,n)
  spec=tomllib.loads((s/'external'/('prebuilt'+n)/'lakefile.toml').read_text())
  ok(spec=={'name':'prebuilt'+n,'leanLibDir':str(lib)},spec)
  ok(not any((lib/(m+'.olean')).exists() for m in mods+tests),'shadowing')
  roots.append(str(lib))
 ok(len(commits)==9 and len(roots)==8,'package count')
 ok({t:sha(tool/t) for t in ['lean','leanchecker','lake']}==load(s/'tools.json'),'tool hashes')
 return roots,commits
roots,revs=checkdeps()
obj=s/'.lake/build/lib/lean'
run=dict(startUTC=utc(),S=sha(lock),archive=sys.argv[3],hardware=platform.uname()._asdict(),python=sys.version,
 git=capture('git','--version'),toolchain=capture('lean','--version'),lake=capture('lake','--version'),
 binaries=load(s/'tools.json'),dependencies=revs,roots=roots,modules=mods,tests=tests,env=dict(env),calls=[],
 emptyLakeRoot=not (s/'.lake').exists(),emptyCache=not list((v/'cache').iterdir()))
save(v/'start.json',run)
print(utc(),'COLD',run['S'],flush=True)
def do(name,cmd,cwd=s,stdin=None,rc=0):
 t=time.monotonic()
 p=subprocess.run(cmd,cwd=cwd,env=env,input=stdin,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
 f=v/'logs'/(name+'.log');f.write_bytes(p.stdout)
 r=dict(name=name,command=cmd,cwd=str(cwd),leanPath=env.get('LEAN_PATH'),exit=p.returncode,expected=rc,utc=utc(),sha256=sha(f),seconds=round(time.monotonic()-t,3))
 if stdin:r['input']=hashlib.sha256(stdin).hexdigest()
 run['calls'].append(r)
 with (v/'calls.jsonl').open('a') as stream:stream.write(json.dumps(r)+'\n')
 print(utc(),name,p.returncode,r['seconds'],flush=True)
 ok(p.returncode==rc,p.stdout[-2400:])
 return p.stdout
out=do('default',['lake','--no-cache','--no-ansi','-v','build']).decode()
paths=roots+[str(obj)]
traces=[l for l in out.splitlines() if l.startswith('trace: .> LEAN_PATH=')]
ok(len(traces)==49 and {p.stem for p in obj.rglob('*.olean')}==proof,'default objects')
for m in proof:
 prefix='trace: .> LEAN_PATH='+':'.join(paths)+' '+str(tool/'lean')+' -j1 -DwarningAsError=true '+str(files[m])+' -o '+str(obj/(m+'.olean'))+' '
 ok(sum(t.startswith(prefix) for t in traces)==1 and 'Built '+m+' (' in out,m)
ok((s/'expected/CostCheck').read_text().strip() in out,'CostCheck transcript')
save(v/'default.json',{m:sha(obj/(m+'.olean')) for m in sorted(proof)})
env['LEAN_PATH']=':'.join(paths)
lean=['lean','-j1','-DwarningAsError=true']
for n in ['contract','AllProof']:
 a=do(n,lean+['--stdin'],stdin=(s/(n+'.lean')).read_bytes())
 ok(a==(s/'expected'/n).read_bytes(),n)
def build(m,d,f):
 return do(m+'.compile',lean+['-o',str(d/(m+'.olean')),f.name],f.parent)
env['LEAN_PATH']=':'.join(paths+[str(v/'support')])
for m in mods[49:]:
 a=build(m,v/'support',files[m])
 ok(a==((s/'expected'/m).read_bytes() if files[m].parent.name=='audit' else b''),m)
def replay(m):
 ok(do(m+'.kernel',['leanchecker','-v',m])==('replaying '+m+'\n').encode(),m)
for m in mods:replay(m)
env['LEAN_PATH']+=':'+str(v/'testobj')
for m in tests:
 a=build(m,v/'testobj',s/'tests'/(m+'.lean'))
 if m=='Join':ok(a==(s/'expected/Join').read_bytes(),m)
 replay(m)
for f in sorted((s/'negative').glob('*.lean')):
 a=do('reject.'+f.stem,lean+[f.name],f.parent,rc=1).decode().lower()
 ok('type mismatch' in a and 'unknown' not in a and a.count('error:')==1,f)
idx=[json.loads(l) for l in (v/'logs/Index.compile.log').read_text().splitlines()]
byname={r['name']:r for r in idx}
allowed={'propext','Quot.sound','Classical.choice'}
ok(len(byname)==len(idx) and sum(d['module']!='AdamDomain' for d in idx)==1330,'index')
for d in idx:
 ok(set(d['axioms'])<=allowed and not d['unsafe'] and d['module'] in mods+tests,d)
 ok(set(d['uses'])<=byname.keys(),d)
ax={}
for m in [*mods,'Join','AdamDomain']:
 f=files.get(m,s/'tests'/(m+'.lean'))
 text=(s/'expected/CostCheck' if m=='CostCheck' else v/'logs'/(m+'.compile.log')).read_text() if m not in proof or m=='CostCheck' else ''
 records=re.findall(r"^'(.+?)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])\s*$",text,re.M)
 ok(len(records)==f.read_text().count('#print axioms '),m)
 for n,ds in records:
  dep=sorted(set(x.strip() for x in ds.split(',') if x.strip()))
  ok(dep==sorted(byname[n]['axioms']) and set(dep)<=allowed and ax.setdefault(n,dep)==dep,n)
ok(len(ax)==615,len(ax))
save(v/'axioms.json',ax)
ok(checkdeps()==(roots,revs) and manifest(s,True)==lock.read_text(),'inputs changed')
usage=resource.getrusage(resource.RUSAGE_CHILDREN)
run.update(endUTC=utc(),wallSeconds=round(time.monotonic()-start,3),userSeconds=usage.ru_utime,systemSeconds=usage.ru_stime,peakChildKiB=usage.ru_maxrss,constants=len(idx),printed=len(ax),kernel=len(mods)+len(tests),status='PASS')
save(v/'run.json',run)
(v/'V.sha256').write_text(manifest(v))
print('PASS',run['S'],sha(v/'V.sha256'),flush=True)
