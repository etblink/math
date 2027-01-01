#!/usr/bin/env python3
"""Build the exact pinned source closure. State is checkpointed per object.
Single process/ledger owner. No project objects outside obj on LEAN_PATH."""
import argparse,collections,concurrent.futures,contextlib,csv,hashlib,json,os,pathlib,subprocess,time,sys,fcntl
P=pathlib.Path
here=P(__file__).resolve().parent
pa=argparse.ArgumentParser()
pa.add_argument('--sources',type=P,default=here/'sources')
pa.add_argument('--obj',type=P,default=here/'obj')
pa.add_argument('--logs',type=P,default=here/'logs')
pa.add_argument('--closure',type=P,default=here/'closure.json')
pa.add_argument('--base',type=P,required=True)
pa.add_argument('--bin',type=P,required=True)
pa.add_argument('--measured',type=P,required=True)
pa.add_argument('--workers',type=int,default=3)
pa.add_argument('--budget-mb',type=int,default=6500)
pa.add_argument('--check',action='store_true')
pa.add_argument('--minutes',type=float,default=110)
pa.add_argument('--local-flags',action='store_true',help='Only for the initial local build configuration; separate object directory recommended.')
a=pa.parse_args()
flags=['-DwarningAsError=true'] if a.local_flags else ['-DElab.async=false','-DautoImplicit=false','-DwarningAsError=true']
deadline=time.monotonic()+60*a.minutes
src=a.sources.resolve(); obj=a.obj.resolve(); logs=a.logs.resolve(); obj.mkdir(parents=True,exist_ok=True);logs.mkdir(parents=True,exist_ok=True)
lock=(logs/'lock').open('a');fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
state=json.loads(a.closure.read_text()); mods=state['seen']; base=a.base.resolve()
assert not state['errors'] and not state['pending']
def digest(path):return hashlib.sha256(path.read_bytes()).hexdigest()
def path(m,root,ext):return root/(m.replace('.','/')+ext)
def sh(*args):return subprocess.check_output(args,text=True).strip()
assert '5045d0056413266e57c625dcd7c365b10e377c52' in sh(str(a.bin/'lean'),'--version')
assert sh('git','-C',str(base),'rev-parse','HEAD')=='d13f23b723b8a846827a245b89c10fc7d3f11612'
pinc={'Cli': 'e92c9f15fdfacc8536f31cfb3b7ad26c3c8cd204', 'LeanSearchClient': 'ddf04cf3949fa556442341e87d47f9f6e6074707', 'Qq': '6a489d9af5d0c47e5b259e2e8bcdfc1811b5a259', 'aesop': '355695d523e41d0554926416cba2a2b3544fbbc9', 'batteries': 'f2effa3d803fda822b1f97b806c47cf2adfbcbc2', 'importGraph': 'e928b72544873815af278d38681b31c0293588e3', 'plausible': '118aa17ee84656b8bd727fef7c458ee8c833385c', 'proofwidgets': '106ff4fafc74ef4ac99d81dbf3ab399118f497a5'}
libs=[base/'.lake/build/lib/lean']
for p,h in sorted(pinc.items()):
 root=base/'.lake/packages'/p
 assert sh('git','-C',str(root),'rev-parse','HEAD')==h
 libs.append(root/'.lake/build/lib/lean')
env=os.environ.copy()
env['LEAN_PATH']=':'.join(map(str,[obj]+libs))
env['PATH']=str(a.bin.resolve())+':'+env['PATH']
# The source table is hashed against the recovered-source receipt as well
# as the exact Git blob from the selected research commit.
for m,r in mods.items():
 p=path(m,src,'.lean');b=p.read_bytes()
 assert hashlib.sha1(('blob '+str(len(b))+'\0').encode()+b).hexdigest()==r['sha'],m
 assert hashlib.sha256(b).hexdigest()==r['authorsha'],m
 assert r['policy']=='S'
 for d in r['im']:
  assert d in mods or any(path(d,lib,'.olean').is_file() for lib in libs), (m,d)
 assert not any(path(m,lib,'.olean').exists() for lib in libs)
meas={r['module']:r for r in csv.DictReader(a.measured.open(),delimiter='\t')}
# Keys include the dependency order and fixed source hashes. Base pin is
# fixed; the caller does not modify the base during the run.
keys={}
def key(m):
 if m not in keys:
  keys[m]=hashlib.sha256(json.dumps([mods[m]['authorsha'],[(d,key(d)) for d in mods[m]['im'] if d in mods],'lean-4.34.1', 'mathlib-d13f23b7',flags]).encode()).hexdigest()
 return keys[m]
for m in mods:key(m)
ledger=logs/'ledger.jsonl'
records={}
if ledger.exists():
 for line in ledger.read_text().splitlines():
  try:r=json.loads(line)
  except ValueError:continue
  if r.get('exit')==0:records[r['phase'],r['module']]=r
def valid(phase,m,done):
 r=records.get((phase,m));p=path(m,obj,'.olean')
 return bool(r and p.exists() and r['key']==keys[m] and r['digest']==digest(p) and all(d not in mods or (d in done and r.get('deps',{}).get(d)==digest(path(d,obj,'.olean'))) for d in mods[m]['im']))
done=set()
while True:
 before=len(done)
 for m in mods:
  if m not in done and valid('build',m,done):done.add(m)
 if len(done)==before:break
# Clear unvalidated project objects from search path.
for m in mods:
 p=path(m,obj,'.olean')
 if m not in done and p.exists():p.unlink()
print('validated checkpoint',len(done),'of',len(mods),flush=True)
def job(m,phase):
 p=path(m,obj,'.olean');p.parent.mkdir(parents=True,exist_ok=True)
 log=logs/(phase+'-'+m+'.log')
 if phase=='build':
  tmp=p.with_suffix('.olean.tmp')
  if tmp.exists():tmp.unlink()
  cmd=[str(a.bin/'lean'),'-R',str(src),*flags,'-o',str(tmp),str(path(m,src,'.lean'))]
 else:cmd=[str(a.bin/'leanchecker'),'-v',m]
 start=time.monotonic()
 with log.open('w') as f:
  r=subprocess.run(cmd,cwd=src,env=env,stdout=f,stderr=subprocess.STDOUT)
 if phase=='build' and r.returncode==0:
  os.replace(tmp,p)
 seconds=round(time.monotonic()-start,2)
 if r.returncode==0 and p.exists():
  dg=digest(p)
 else:dg=None
 return dict(phase=phase,module=m,exit=r.returncode,seconds=seconds,digest=dg,key=keys[m],deps={d:digest(path(d,obj,'.olean')) for d in mods[m]['im'] if d in mods},author_digest=meas[m]['object_sha256'],log=log.name)
def record(r):
 with ledger.open('a') as f:
  f.write(json.dumps(r,sort_keys=True)+'\n');f.flush();os.fsync(f.fileno())
 if r['exit']!=0:
  print('FAILED',r['phase'],r['module'],r['exit'],flush=True)
  return False
 return True
# prioritize critical path toward the requested roots
rev=collections.defaultdict(list)
for m in mods:
 for d in mods[m]['im']:
  if d in mods:rev[d].append(m)
from functools import lru_cache
@lru_cache(None)
def crit(m):return float(meas[m]['build_s'])+max([crit(d) for d in rev[m]]or[0])
def mem(m,phase):
 r=meas[m];v=r['build_mb'] if phase=='build' else (r['check_mb'] if r['check_mb']!='-' else r['build_mb'])
 try:return max(400,round(float(v)*1.15))
 except ValueError:return max(400,round(float(r['build_mb'])*1.15))
failed=False
with concurrent.futures.ThreadPoolExecutor(max_workers=a.workers) as pool:
 running={}
 while len(done)<len(mods):
  busy=set(running.values())
  avail=[m for m in mods if m not in done and m not in busy and all(d not in mods or d in done for d in mods[m]['im'])]
  used=sum(mem(m,'build') for m in busy)
  for m in sorted(avail,key=crit,reverse=True):
   if time.monotonic()>=deadline:break
   if len(running)>=a.workers:break
   if running and used+mem(m,'build')>a.budget_mb:continue
   running[pool.submit(job,m,'build')]=m; used+=mem(m,'build')
  if not running:
   if time.monotonic()>=deadline:print('CHECKPOINT',len(done),'/',len(mods),flush=True);sys.exit(0)
   raise RuntimeError('deadlock')
  finished,_=concurrent.futures.wait(running,return_when=concurrent.futures.FIRST_COMPLETED)
  for fut in finished:
   m=running.pop(fut);r=fut.result()
   if record(r):done.add(m);print('build',len(done),'/',len(mods),m.rsplit('.',1)[-1],r['seconds'],'s', 'match' if r['digest']==r['author_digest'] else 'different',flush=True)
   else:failed=True
  if failed:break
 if failed:sys.exit(1)
print('BUILD COMPLETE',len(done),flush=True)
if a.check:
 # checker results bind the exact local object keys; check in a memory budget
 checked={m for m in mods if valid('check',m,done)}
 print('check checkpoint',len(checked),flush=True)
 with concurrent.futures.ThreadPoolExecutor(max_workers=a.workers) as pool:
  running={}
  while len(checked)<len(mods):
   busy=set(running.values());used=sum(mem(m,'check') for m in busy)
   for m in sorted(set(mods)-checked-busy,key=crit,reverse=True):
    if time.monotonic()>=deadline:break
    if len(running)>=a.workers:break
    if running and used+mem(m,'check')>a.budget_mb:continue
    running[pool.submit(job,m,'check')]=m;used+=mem(m,'check')
   if not running:
    print('CHECKER CHECKPOINT',len(checked),'/',len(mods),flush=True);sys.exit(0)
   finished,_=concurrent.futures.wait(running,return_when=concurrent.futures.FIRST_COMPLETED)
   for fut in finished:
    m=running.pop(fut);r=fut.result()
    if record(r):checked.add(m);print('check',len(checked),'/',len(mods),m.rsplit('.',1)[-1],r['seconds'],'s',flush=True)
    else:failed=True
   if failed:break
 if failed:sys.exit(1)
 print('CHECK COMPLETE',len(checked),flush=True)
