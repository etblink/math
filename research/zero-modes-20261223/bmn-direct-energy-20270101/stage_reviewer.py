#!/usr/bin/env python3
"""Stage the existing independently checked direct cone, NEVER author/BU
objects; verify the exact base object inventory against the old receipt.
The caller must supply a reviewer's source-built checkpoint as custody fact.
Hash checks alone do not demonstrate custody. Does not modify that checkpoint.
"""
import argparse,csv,hashlib,pathlib,shutil
P=pathlib.Path
p=argparse.ArgumentParser()
p.add_argument('reviewer_objects',type=P)
p.add_argument('stage',type=P)
p.add_argument('base_objects_table',type=P)
p.add_argument('base_roots',nargs='+',type=P)
a=p.parse_args()
coverage=P(__file__).with_name('evidence')/'coverage.tsv'
def sha(p):
    h=hashlib.sha256()
    with p.open('rb') as f:
        for b in iter(lambda:f.read(1<<20),b''):h.update(b)
    return h.hexdigest()
def module_path(m):
    return P(m.replace('.','/')+'.olean')
assert sha(a.base_objects_table)=='31aee927c008c17af77de3e140c55cb393cb6596754aebf3a432cec5f4457814'
base=dict(line.split('\t') for line in a.base_objects_table.read_text().splitlines())
assert len(base)==10744
assert hashlib.sha256(''.join(f'{base[m]}  {m}\n' for m in sorted(base)).encode()).hexdigest()=='d42b0db974ed4b6cc007898f10e84851e9348dc6a57efe9101f9d03610a9738c'
for m,h in base.items():
    found=[root/module_path(m) for root in a.base_roots if (root/module_path(m)).is_file()]
    assert found and sha(found[0])==h,m
print('Verified all 10744 base objects from the prior reviewer receipt')
rows=[r for r in csv.DictReader(coverage.open(),delimiter='\t') if r['direct']=='true']
assert len(rows)==223
a.stage.mkdir(exist_ok=False)
for r in rows:
    m=r['module'];p=module_path(m)
    assert r['checker']=='true' and r['author_object_sha256']==r['reviewer_object_sha256']
    assert not any((root/p).exists() for root in a.base_roots),m
    src=a.reviewer_objects/p;dest=a.stage/p
    assert sha(src)==r['reviewer_object_sha256'],m
    dest.parent.mkdir(parents=True,exist_ok=True)
    shutil.copyfile(src,dest)
    assert sha(dest)==r['reviewer_object_sha256'],m
print('Staged 223 exact previously reviewer-checked project objects')
