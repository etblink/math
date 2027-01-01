#!/usr/bin/env python3
"""Preserve every Lean-source member of a set of verified original ZIPs.
The content-addressed tar.xz is deterministic; members.tsv preserves archive
member names, occurrences, sizes and exact digests."""
from pathlib import Path
from zipfile import ZipFile
from hashlib import sha256
import csv,io,tarfile
bodies={}; rows=[]
for p in sorted(Path().glob('*.zip')):
 with ZipFile(p) as z:
  for i in z.infolist():
   if not i.filename.endswith('.lean'):continue
   data=z.read(i)
   h=sha256(data).hexdigest()
   assert h not in bodies or bodies[h]==data
   bodies[h]=data
   rows.append((p.stem,i.filename,i.file_size,h))
with open('members.tsv','w') as f:
 w=csv.writer(f,delimiter='\t',lineterminator='\n');w.writerow(['artifact','zip_member','size','sha256']);w.writerows(rows)
with tarfile.open('original_lean_sources.tar.xz','w:xz',preset=6) as t:
 for h,b in sorted(bodies.items()):
  info=tarfile.TarInfo(f'sha256/{h}.lean');info.size=len(b);info.mode=0o644;t.addfile(info,io.BytesIO(b))
with tarfile.open('original_lean_sources.tar.xz','r:xz') as t:
 seen={i.name.removeprefix('sha256/').removesuffix('.lean'):sha256(t.extractfile(i).read()).hexdigest() for i in t}
assert set(seen)==set(bodies) and all(k==v for k,v in seen.items())
print(f'{len(rows)} occurrences, {len(bodies)} unique source byte strings, {Path("original_lean_sources.tar.xz").stat().st_size} compressed bytes')
