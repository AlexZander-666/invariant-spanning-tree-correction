from pathlib import Path as P
import sys,hashlib,json
sys.path.insert(0,str(P(__file__).resolve().parent))
from compare import read,verify,digest,SOURCE
def trace(k,v):
 report=verify(k,v)
 rows={x['name']:x for x in map(json.loads,(v/'logs/Index.compile.log').read_text().splitlines())}
 roots=['AdamDomain.main','AdamDomain.log_domain','AdamDomain.zero_control','Join.integrated','Join.upper','Join.product','Join.coefficient','Join.from_count','Join.trace_count']
 ax=read(v/'axioms.json')
 assert set(roots)<=ax.keys()
 data={}
 for n in roots:
  names=set();todo=[n]
  while todo:
   x=todo.pop()
   if x in names:continue
   names.add(x);todo.extend(rows[x]['uses'])
  modules=sorted({rows[t]['module'] for t in names})
  item=rows[n]
  data[n]=dict(module=item['module'],lines=[item['line'],item['end']],type=item['type'],axioms=ax[n],modules=modules,constants=sorted(names))
 main=set(data[roots[0]]['constants']);joined=set(data['Join.integrated']['constants'])
 assert {'P30.M','P30.Eligible','P30.explicit_bound','G29Limits.gap_pos'}<=main
 assert {'Join.upper','P30.G29Types.manuscript','P30.G29.prescribed_lower','P30.G29Trim.appendix','Join.trace_count','Join.from_count','P30.matrixTree_proved'}<=joined
 assert not {'P30.explicit_bound','Join.coefficient','Join.product'}&joined
 assert 'P30.G29.gain'in data['AdamDomain.log_domain']['constants']
 assert 'G29Coefficient.order_mul_eq_product'in data['Join.coefficient']['constants']
 assert 'P30.matrixTree_proved'in data['Join.product']['constants']
 assert data['Join.integrated']['type']=='P30.Explicit'
 return dict(source=SOURCE,index_sha256=digest(v/'logs/Index.compile.log'),scope='Indexed project constants reachable via uses, including the root. Library declarations excluded.',entries=data)
if __name__=='__main__':
 print(json.dumps(trace(*map(P,sys.argv[1:])),sort_keys=True,indent=2,ensure_ascii=False))
