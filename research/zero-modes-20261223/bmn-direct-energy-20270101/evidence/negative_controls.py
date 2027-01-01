#!/usr/bin/env python3
"""Usage: negative_controls.py PAIRED_CLOSURE AUTHOR_MEASURED REVIEW_MODULES REVIEW_LEDGER"""
import json,pathlib,subprocess,sys,tempfile
if len(sys.argv)!=5: raise SystemExit(__doc__)
base=[sys.executable,str(pathlib.Path(__file__).with_name('audit_overlap.py')),*sys.argv[1:]]
subprocess.run(base,stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL,check=True)
with tempfile.TemporaryDirectory() as td:
    t=pathlib.Path(td)
    s=json.load(open(base[2])); first=next(iter(s['seen']));s['seen'][first]['authorsha']='0'*64
    p=t/'changed-source.json';p.write_text(json.dumps(s));cmd=base[:];cmd[2]=str(p)
    a=subprocess.run(cmd,stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL)
    assert a.returncode!=0;print('PASS altered source hash rejected')
    lines=pathlib.Path(base[3]).read_text().splitlines();parts=lines[1].split('\t');parts[-1]='0'*64;lines[1]='\t'.join(parts)
    p=t/'changed-objects.tsv';p.write_text('\n'.join(lines)+'\n');cmd=base[:];cmd[3]=str(p)
    a=subprocess.run(cmd,stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL)
    assert a.returncode!=0;print('PASS altered author object hash rejected')
    p=t/'changed-review-ledger.jsonl';p.write_text(pathlib.Path(base[5]).read_text().replace('"phase": "check"','"phase": "build"',1))
    cmd=base[:];cmd[5]=str(p)
    a=subprocess.run(cmd,stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL)
    assert a.returncode!=0;print('PASS altered review ledger rejected')
