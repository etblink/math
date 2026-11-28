"""Regenerate canonical receipts and the fit from pinned raw files in fresh scratch.
No occupation recomputation, no historical kernel input, no change to original files.
Requires the exact already-executed fit/holdout reconstruction on disk.
"""
import json, sys, tempfile, subprocess, shutil
from pathlib import Path
from reconstruct_full_sections import D, FIT, HOLD, blob, canon
SCRIPTS=['audit_full_sections.py','audit_equal111.py','audit_equalpair.py','reconstruct_full_sections.py']

def main():
    target=D/sys.argv[1];old=json.loads(target.read_bytes());fit=old['fit'];hold=old['holdouts'];tags=fit+hold
    assert fit==FIT[:len(fit)] and set(hold)<=set(HOLD) and len(set(tags))==len(tags)
    assert set(old['inputs'])==set(tags)
    report={};raw_count=0;canonical_count=0
    with tempfile.TemporaryDirectory(prefix='receipt_preflight_') as td:
        scratch=Path(td)
        for script in SCRIPTS:shutil.copyfile(D/script,scratch/script)
        for tag in tags:
            name=f'full_audit_{tag}.json';old_bytes=(D/name).read_bytes();assert blob(old_bytes)==old['inputs'][tag]
            a=json.loads(old_bytes);assert not a['errors'] and a['diag']==list(map(int,tag))
            raw={'static':a['raw_static_sha'],**a['raw_sha']}
            for k,h in raw.items():
                p=D/f'full_{tag}_{k}.json';assert blob(p.read_bytes())==h;shutil.copyfile(p,scratch/p.name);raw_count+=1
            if tag=='123':
                for k in a['raw_sha']:
                    p=D/f'beta_{k}.json';shutil.copyfile(p,scratch/p.name)
            diag=a['diag'];script='audit_equal111.py' if tag=='111' else 'audit_equalpair.py' if len(set(diag))==2 and 0 not in diag else 'audit_full_sections.py'
            subprocess.run([sys.executable,str(scratch/script),tag],check=True,stdout=subprocess.DEVNULL)
            assert (scratch/name).read_bytes()==old_bytes,(tag,'audit changed')
            for k,h in {'static':a['static_sha'],'aggregate':a['aggregate_sha'],**a['diagonal_sha']}.items():
                p=f'canonical_{tag}_{k}.json';b=(scratch/p).read_bytes();assert blob(b)==h and b==(D/p).read_bytes();canonical_count+=1
            report[tag]={'audit':old['inputs'][tag],'raw_files':len(raw),'canonical_files':5}
        subprocess.run([sys.executable,str(scratch/'reconstruct_full_sections.py'),','.join(fit),','.join(hold)],check=True,stdout=subprocess.DEVNULL)
        regenerated=(scratch/f'reconstruction_{len(fit)}fit_{len(hold)}hold.json').read_bytes()
        assert regenerated==target.read_bytes(),'reconstruction bytes differ'
    receipt=dict(scope='Recompute canonical audits and exact fit in clean scratch from pinned raw receipts; no new occupation evaluation or analytical qualification',fit=fit,holdouts=hold,source_pins={s:blob((D/s).read_bytes()) for s in SCRIPTS},audits=report,raw_pins_verified=raw_count,canonical_files_regenerated=canonical_count,reconstruction=blob(regenerated),byte_identical=True)
    (D/f'receipt_preflight_{len(fit)}fit_{len(hold)}hold.json').write_bytes(canon(receipt));print(json.dumps(receipt,indent=2))
if __name__=='__main__':main()
