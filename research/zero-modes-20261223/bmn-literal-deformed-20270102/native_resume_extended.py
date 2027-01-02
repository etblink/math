#!/usr/bin/env python3
import concurrent.futures as cf
import hashlib,json,pathlib,subprocess,time,sys
m=json.loads(pathlib.Path('../checkpoint/closure.json').read_text())
m.update(json.loads(pathlib.Path('gauge-extra-closure.json').read_text()))
root=next(k for k in m if sys.argv[1] in k)
nodes=set()
def visit(k):
    if k in nodes or k not in m:return
    nodes.add(k)
    for d in m[k]['imports']:visit(d)
visit(root)
logdir=pathlib.Path('native-replay-logs');logdir.mkdir(exist_ok=True)
for k in nodes:
    p=pathlib.Path(m[k]['path']);b=p.read_bytes()
    assert hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==m[k]['sha'],p
print(f'verified {len(nodes)} source blobs',flush=True)
def build(k):
    p=pathlib.Path(m[k]['path']);o=p.with_suffix('.olean')
    n=k.replace('.','_');log=logdir/(n+'.log');check=logdir/(n+'.check')
    start=time.monotonic()
    with log.open('w') as l:
        r=subprocess.run(['lean','-j','1','-DwarningAsError=true','-o',str(o),str(p)],stdout=l,stderr=subprocess.STDOUT)
    if r.returncode:return k,'build-fail',round(time.monotonic()-start,2)
    with check.open('w') as l:
        r=subprocess.run(['leanchecker','-v',k],stdout=l,stderr=subprocess.STDOUT)
    return k,'pass' if not r.returncode else 'check-fail',round(time.monotonic()-start,2)
receipt=logdir/'receipt.tsv'
done=set()
# Resume only from entries whose source hash matches and whose checked object still exists.
if receipt.exists():
    for line in receipt.read_text().splitlines():
        k,status,sec,sha,oh=line.split('\t')
        if status=='pass' and k in nodes and sha==m[k]['sha']:
            p=pathlib.Path(m[k]['path']).with_suffix('.olean')
            if p.exists() and hashlib.sha256(p.read_bytes()).hexdigest()==oh:done.add(k)
print(f'resumed {len(done)} checked modules',flush=True)
running={}
with cf.ThreadPoolExecutor(max_workers=2) as pool:
    while done!=nodes:
        for k in sorted(nodes-done-set(running.values())):
            if len(running)>=2:break
            if all(d in done for d in m[k]['imports'] if d in nodes):
                running[pool.submit(build,k)]=k
        if not running:raise RuntimeError('no runnable modules')
        completed,_=cf.wait(running,return_when=cf.FIRST_COMPLETED)
        for fut in completed:
            k,status,sec=fut.result();running.pop(fut)
            p=pathlib.Path(m[k]['path']).with_suffix('.olean')
            oh=hashlib.sha256(p.read_bytes()).hexdigest() if p.exists() else '-'
            with receipt.open('a') as f:f.write(f'{k}\t{status}\t{sec}\t{m[k]["sha"]}\t{oh}\n')
            print(k,status,sec,flush=True)
            if status!='pass':raise RuntimeError(k+' '+status)
            done.add(k)
print('native cone checked',flush=True)
