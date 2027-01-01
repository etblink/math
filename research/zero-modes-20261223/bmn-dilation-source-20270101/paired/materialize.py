#!/usr/bin/env python3
"""Extract the committed source closure without using any project objects."""
import argparse, hashlib, json, pathlib, subprocess
p=argparse.ArgumentParser()
p.add_argument('repo',type=pathlib.Path)
p.add_argument('destination',type=pathlib.Path)
p.add_argument('--closure',type=pathlib.Path,default=pathlib.Path(__file__).with_name('closure.json'))
a=p.parse_args()
pin='c758e90396143f03d1a607801322b5a0913f9664'
s=json.loads(a.closure.read_text())
assert not s['pending'] and not s['errors']
for m,r in s['seen'].items():
    b=subprocess.check_output(['git','-C',str(a.repo),'show',pin+':'+r['p']])
    assert hashlib.sha256(b).hexdigest()==r['authorsha'],m
    assert hashlib.sha1(('blob '+str(len(b))+'\0').encode()+b).hexdigest()==r['sha'],m
    path=a.destination/(m.replace('.','/')+'.lean')
    path.parent.mkdir(parents=True,exist_ok=True)
    path.write_bytes(b)
print('Verified and extracted',len(s['seen']),'sources')
