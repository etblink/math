#!/usr/bin/env python3
from collections import Counter
from pathlib import Path
from zipfile import ZipFile
from hashlib import sha256
import csv,json

rows={r['module']:r for r in csv.DictReader(open('closure.tsv'),delimiter='\t')}
def hash_bytes(b):return sha256(b).hexdigest()
def module_path(p):
 return p.removesuffix('.lean').replace('/','.')
def mappings(label,n):
 if label=='AX':
  if n.startswith('joined-group-sources/'):
   return 'diagnostics.Fixed52ColorPartitionFull.'+module_path(n.removeprefix('joined-group-sources/'))
  if n in ['GlobalAssembly.lean','GlobalConsumer.lean']:
   return 'diagnostics.Fixed52ColorPartitionFull.'+module_path(n)
 elif label=='BB':
  if n.startswith('sources/lean/'):
   return module_path(n.removeprefix('sources/lean/'))
  if '/generated/lean/' in n and n.startswith('ba-'):
   return module_path(n.split('/generated/lean/',1)[1])
 elif label.startswith('BA'):
  if '/generated/lean/' in n:
   return module_path(n.split('/generated/lean/',1)[1])
  if n.startswith('generated/lean/'):
   return module_path(n.removeprefix('generated/lean/'))
 return None
result=[];coverage=set()
for p in sorted(Path().glob('*.zip')):
 label=p.stem
 with ZipFile(p) as z:
  for n in z.namelist():
   if not n.endswith('.lean'):continue
   m=mappings(label,n)
   if m is None:continue
   r=rows.get(m)
   if r is None:continue
   digest=hash_bytes(z.read(n))
   equal=digest==r['source_sha256']
   result.append((label,n,m,digest,r['source_sha256'],equal,r['origin']))
   if equal:coverage.add(m)
with open('source_comparisons.tsv','w') as f:
 w=csv.writer(f,delimiter='\t',lineterminator='\n')
 w.writerow(['artifact','zip_member','module','original_sha256','recovered_sha256','identical','origin']);w.writerows(result)
print('Per artifact match counts',Counter((r[0],r[5]) for r in result))
print('Unique modules identical',len(coverage),Counter(rows[m]['path'] if rows[m]['origin']=='generated' else 'committed' for m in coverage))
print('Nonmatches',[(r[0],r[1],r[2],r[3],r[4]) for r in result if not r[5]][:20])
target={m for m,r in rows.items() if r['origin']=='generated' and ('Fixed52ColorPartitionFull.' in m or 'Fixed52ExchangeChunks.' in m)}
print('Target color and exchange',len(target),'matched',len(target&coverage),'missing',sorted(target-coverage)[:20])
