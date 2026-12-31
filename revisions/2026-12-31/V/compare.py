"""Offline comparison for the invariant spanning tree verification kit. Use python3 -IB compare.py KIT NEW_OUTPUT."""
from pathlib import Path
import hashlib,json,sys,re,tomllib
if not (__debug__ and sys.flags.isolated and sys.dont_write_bytecode):
    raise SystemExit("Run python3 -IB without optimization.")
SOURCE = "0311db560c125442713aab3026002daebf6cdb11"
KIT = "a060e2edae3ee9a5c79c3012aafed62e9dd3115f5bcc577cc11aa08ba954aa38"
PDF = "aba0accba5309a08a80d0870b2748a49abc841864aa2dcc6ebd98204e6e9966f"
TEX = "9c3b748ccf07a9970407841e45016522ad58d734377f84b45901b5819730430c"
def digest(p):
    with p.open('rb') as f:
        return hashlib.file_digest(f,'sha256').hexdigest()
def read(p):
    return json.loads(p.read_bytes())
def manifest(p):
    a={}
    for l in p.read_text().splitlines():
        assert re.fullmatch('[0-9a-f]{64}  .+',l),p.name
        n=l[66:]
        assert n not in a and not Path(n).is_absolute() and '..' not in Path(n).parts,n
        a[n]=l[:64]
    return a
def scan(root,skip=()):
    a={}
    for p in root.rglob('*'):
        assert not p.is_symlink(),p
        n=p.relative_to(root).as_posix()
        if p.is_dir() or n in skip: continue
        assert p.is_file()
        a[n]=digest(p)
    return a
def verify(k,v):
    assert digest(k/'SHA256SUMS')==KIT,'frozen kit manifest'
    kp=manifest(k/'SHA256SUMS')
    assert len(kp)==108 and scan(k,{'SHA256SUMS'})==kp,'kit bytes'
    baseline=read(k/'verified.json')
    assert baseline['paper_sha256']==PDF and baseline['paper_tex_sha256']==TEX,'paper binding'
    expected=manifest(v/'V.sha256')
    assert scan(v,{'V.sha256'})==expected,'output manifest'
    r=read(v/'run.json')
    a=read(v/'input.json')
    assert r['status']==baseline['status']=='PASS' and r['emptyLakeRoot'] and r['emptyCache'],'incomplete run'
    assert r['archive']==a['input_manifest']==baseline['input_manifest']==kp['INPUTS.sha256'],'input binding'
    assert a['runner']==baseline['runner']==kp['replay.py'],'runner'
    assert r['S']==a['staged']==digest(v/'S.sha256'),'staged input'
    staged=manifest(v/'S.sha256')
    assert staged=={n[2:]:val for n,val in expected.items() if n.startswith('S/') and not n.startswith('S/.lake/')},'stage'
    inputs=manifest(k/'INPUTS.sha256')
    assert len(inputs)==101 and inputs=={n[4:]:val for n,val in kp.items()if n.startswith('src/')},'source manifest'
    assert inputs.items()<=staged.items(),'staged files'
    deps={z['name']:z['rev']for z in read(k/'src/baseline/lake-manifest.json')['packages']}
    assert len(deps)==9 and r['dependencies']==deps and r['binaries']==read(k/'src/tools.json'),'tools and dependencies'
    assert r['toolchain']==baseline['toolchain'] and r['lake']==baseline['lake']
    conf={'external/prebuilt'+x+'/lakefile.toml' for x in deps if x!='Cli'}
    assert staged.keys()-inputs.keys()==conf and len(conf)==8
    for n in conf:
        t=tomllib.loads((v/'S'/n).read_text())
        assert t['name']==Path(n).parent.name and t['leanLibDir']in r['roots']
        assert t['leanLibDir'].endswith('/'+t['name'][8:]+'/.lake/build/lib/lean')
    mods=r['modules']; tests=r['tests']; roots=mods[:49]
    assert mods==read(k/'src/order.json') and len(mods)==baseline['modules']==67
    assert len(roots)==baseline['default_roots']==49 and tests==baseline['additional_tests']==['Join','AdamDomain','Index']
    assert r['kernel']==len(set(mods+tests))==70
    items=['default','contract','AllProof']+[m+'.compile'for m in mods[49:]]+[m+'.kernel'for m in mods]
    items += [m+'.'+suffix for m in tests for suffix in ('compile','kernel')]
    rejected=['reject.'+f.stem for f in sorted((k/'src/negative').glob('*.lean'))]
    assert len(rejected)==baseline['expected_failures']==5
    items+=rejected
    assert len(items)==len(set(items))==99 and [x['name']for x in r['calls']]==items,'command sequence'
    assert r['calls']==[json.loads(l)for l in (v/'calls.jsonl').read_text().splitlines()],'call table'
    assert set(items[1:])==set(baseline['checks'])
    for x in r['calls']:
        n=x['name']; p='logs/'+n+'.log'
        assert x['exit']==x['expected']==int(n in rejected) and expected[p]==x['sha256'],n
        if n!='default':
            assert x['sha256']==baseline['checks'][n],('frozen log',n)
        if n.endswith('.kernel'):
            assert (v/p).read_bytes()==('replaying '+n[:-7]+'\n').encode(),n
        if n in rejected:
            log=(v/p).read_text().lower()
            assert 'type mismatch' in log and log.count('error:')==1 and 'unknown' not in log,n
    log=(v/'logs/default.log').read_text()
    assert len(re.findall(r'^trace: .> LEAN_PATH=',log,re.M))==49 and all('Built '+m+' ('in log for m in roots),'Lake targets'
    objects={}
    for i,m in enumerate(mods+tests):
        prefix='S/.lake/build/lib/lean/' if i<49 else 'support/' if i<67 else 'testobj/'
        objects[m]=expected[prefix+m+'.olean']
    assert objects==baseline['objects'],'object compared to reviewed baseline'
    assert read(v/'default.json')=={m:objects[m]for m in roots}
    rows=[json.loads(l)for l in (v/'logs/Index.compile.log').read_text().splitlines()]
    idx={x['name']:x for x in rows}; ax=read(v/'axioms.json')
    assert len(rows)==len(idx)==r['constants']==baseline['indexed_constants']==1334
    assert len(ax)==r['printed']==baseline['explicit_axioms_reports']==615
    for x in rows:
        assert not x['unsafe'] and set(x['axioms'])<={'propext','Classical.choice','Quot.sound'}
        assert x['module'] in mods+tests and set(x['uses'])<=idx.keys()
    assert all(sorted(idx[n]['axioms'])==a for n,a in ax.items()),'axiom reports'
    assert {'AdamDomain.main','AdamDomain.log_domain','AdamDomain.zero_control','Join.integrated'}<=ax.keys()
    return dict(source=SOURCE,kit=KIT,manuscript_pdf=PDF,manuscript_tex=TEX,input_manifest=r['archive'],
        objects=len(objects),matched_logs=len(items)-1,default_targets=len(roots),kernel=r['kernel'],
        tested_rejections=len(rejected),indexed=len(idx),printed=len(ax),output_files=len(expected),axioms_sha256=expected['axioms.json'])
if __name__=='__main__':
    if len(sys.argv)!=3:raise SystemExit(__doc__)
    print(json.dumps(verify(*map(Path,sys.argv[1:])),sort_keys=True))
