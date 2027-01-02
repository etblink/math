#!/usr/bin/env python3
"""Fresh source-only replay. Reconstructed after an interrupted initial trial."""
import argparse, concurrent.futures as cf, json, hashlib, os, pathlib, re, subprocess, time
p=argparse.ArgumentParser()
p.add_argument('repo');p.add_argument('mathlib');p.add_argument('lean_bin');p.add_argument('new_work')
p.add_argument('--jobs',type=int,default=2)
a=p.parse_args()
here=pathlib.Path(__file__).resolve().parent
repo=pathlib.Path(a.repo).resolve();B=pathlib.Path(a.mathlib).resolve();L=pathlib.Path(a.lean_bin).resolve();work=pathlib.Path(a.new_work).resolve()
assert subprocess.check_output(['git','-C',str(B),'rev-parse','HEAD'],text=True).strip()=='d13f23b723b8a846827a245b89c10fc7d3f11612'
assert '5045d0056413266e57c625dcd7c365b10e377c52' in subprocess.check_output([str(L/'lean'),'--version'],text=True)
work.mkdir();os.chdir(work)
meta=json.loads((here/'closure.json').read_text())
rev='37a740297b4384a8d01ec8803aec9baa5f005786'
entries=[(v['sha'],rev,'lean/'+v['path'],v['path']) for v in meta.values()]
for row in (here/'bridge-pins.tsv').read_text().splitlines():
 sha,commit,path,dest=row.split();entries.append((sha,commit,path,dest))
for sha,commit,path,dest in entries:
 data=subprocess.check_output(['git','-C',str(repo),'show',f'{commit}:{path}'])
 out=pathlib.Path(dest);out.parent.mkdir(parents=True,exist_ok=True);out.write_bytes(data)
 assert subprocess.check_output(['git','hash-object',str(out)],text=True).strip()==sha,dest
 if '/' not in dest:
  meta[out.stem]={'path':dest,'sha':sha,'imports':re.findall(r'^import\s+([^\s]+)',data.decode(),re.M)}
env=dict(os.environ);env['PATH']=str(L)+':'+env['PATH']
env['LEAN_PATH']=':'.join([str(work),str(B/'.lake/build/lib/lean')]+[str(x) for x in (B/'.lake/packages').glob('*/.lake/build/lib/lean')])
# Verify every project import is represented; trusted base imports must belong to existing cache.
for m,v in meta.items():
 for d in v['imports']:
  if d not in meta:
   assert any((pathlib.Path(base)/pathlib.Path(*d.split('.'))).with_suffix('.olean').is_file() for base in env['LEAN_PATH'].split(':')) or d.split('.')[0] in ('Lean','Init','Std'),(m,d)
order=[];seen=set()
def visit(m):
 if m in seen or m not in meta:return
 seen.add(m)
 for d in meta[m]['imports']:visit(d)
 order.append(m)
visit('NativeConsumer')
pathlib.Path('logs').mkdir()
def task(m):
 v=meta[m];src=pathlib.Path(v['path']);out=src.with_suffix('.olean');assert not out.exists()
 stem=pathlib.Path('logs')/m;start=time.monotonic()
 with open(str(stem)+'.build','w') as f:
  code=subprocess.run([str(L/'lean'),'-j','1','-DwarningAsError=true','-o',str(out),str(src)],env=env,stdout=f,stderr=subprocess.STDOUT).returncode
 checked=None
 if code==0:
  with open(str(stem)+'.check','w') as f:checked=subprocess.run([str(L/'leanchecker'),'-v',m],env=env,stdout=f,stderr=subprocess.STDOUT).returncode
 return {'module':m,'source_sha':v['sha'],'seconds':round(time.monotonic()-start,2),'build_exit':code,'checker_exit':checked,'olean_sha256':hashlib.sha256(out.read_bytes()).hexdigest() if code==0 else None}
complete=set();pending=set(order);active={};failed=False
with open('receipt.jsonl','a',buffering=1) as receipt,cf.ThreadPoolExecutor(max_workers=a.jobs) as pool:
 while pending or active:
  if not failed:
   eligible=[m for m in order if m in pending and all(d not in meta or d in complete for d in meta[m]['imports'])]
   for m in eligible[:a.jobs-len(active)]:
    pending.remove(m);active[pool.submit(task,m)]=m
  if not active:break
  done,_=cf.wait(active,return_when=cf.FIRST_COMPLETED)
  for fut in done:
   m=active.pop(fut);r=fut.result();receipt.write(json.dumps(r)+'\n');print(json.dumps(r),flush=True)
   if r['build_exit']==0 and r['checker_exit']==0:complete.add(m)
   else:failed=True
print(f'{len(complete)}/{len(order)} passed; {len(pending)} unstarted; failed={failed}')
raise SystemExit(0 if len(complete)==len(order) else 1)
