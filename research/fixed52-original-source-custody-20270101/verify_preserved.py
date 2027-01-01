#!/usr/bin/env python3
"""Check the preserved original source bytes and published recovery tables.
No Lean run or object verification is implied."""
import csv,hashlib,json,tarfile,sys
from collections import Counter
from pathlib import Path
HERE=Path(__file__).resolve().parent
recovery=Path(sys.argv[1]) if len(sys.argv)>1 else HERE.parent/'fixed52-source-first-20261231'
def read_tsv(p):
 with p.open() as f: return list(csv.DictReader(f,delimiter='\t'))
def unique(rows,key):
 d={r[key]:r for r in rows};assert len(d)==len(rows),key;return d
def sha(b):return hashlib.sha256(b).hexdigest()
def list_hash(tab,col):
 return sha(''.join(f'{tab[m][col]}  {m}\n' for m in sorted(tab)).encode())
m=unique(read_tsv(recovery/'closure.tsv'),'module')
b=unique(read_tsv(recovery/'measured.tsv'),'module')
receipt=json.loads((recovery/'RECEIPT.json').read_text())
assert set(m)==set(b) and len(m)==7328
assert Counter(r['origin'] for r in m.values())=={'committed':1221,'generated':6107}
assert list_hash(m,'source_sha256')==receipt['source_list_sha256']
assert list_hash(b,'object_sha256')==receipt['object_list_sha256']
arch={n for n,r in m.items() if r['archived_object_sha256']!='-'}
assert len(arch)==6180
assert all(m[n]['archived_object_sha256']==b[n]['object_sha256'] for n in arch)
checked={n for n,r in b.items() if r['check_s']}
family={n for n in m if '.Fixed52Generated.' in n}
assert len(checked)==2688 and len(checked&family)==224 and len(family)==4864
assert set(m)-family<=checked
for col,expect in [('build_s',32.79),('check_s',11.21)]:
 assert round(sum(float(r[col]) for r in b.values() if r[col])/3600,2)==expect
members=read_tsv(HERE/'members.tsv')
by_member={(x['artifact'],x['zip_member']):x for x in members}
assert len(by_member)==len(members)==5505
wanted={x['sha256']:int(x['size']) for x in members}
got={}
with tarfile.open(HERE/'original_lean_sources.tar.xz','r:xz') as t:
 for i in t:
  assert i.isfile() and i.name.startswith('sha256/') and i.name.endswith('.lean')
  digest=i.name.removeprefix('sha256/').removesuffix('.lean')
  assert digest not in got
  payload=t.extractfile(i).read()
  assert sha(payload)==digest and len(payload)==i.size
  got[digest]=len(payload)
assert wanted==got and len(got)==1858
comparisons=read_tsv(HERE/'source_comparisons.tsv')
assert len(comparisons)==2891
seen=set()
for r in comparisons:
 assert r['identical']=='True'
 mn=r['module'];h=r['original_sha256']
 assert m[mn]['source_sha256']==r['recovered_sha256']==h
 assert by_member[r['artifact'],r['zip_member']]['sha256']==h
 assert h in got
 seen.add(mn)
assert len(seen)==1207
target={n for n,r in m.items() if r['origin']=='generated' and ('Fixed52ColorPartitionFull.' in n or 'Fixed52ExchangeChunks.' in n or 'Fixed52ColorTemplates.' in n)}
assert len(target)==1201 and target<=seen
print(json.dumps({'project_modules':len(m),'archived_object_digest_matches':len(arch),'checker_count_reported':len(checked),'original_members':len(members),'unique_source_bytes':len(got),'exact_source_comparisons':len(comparisons),'unique_modules_matched':len(seen),'generated_color_exchange_modules_matched':len(target)},indent=2))
