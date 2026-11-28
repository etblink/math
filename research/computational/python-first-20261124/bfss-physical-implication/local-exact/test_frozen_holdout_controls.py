"""Scratch-only detecting controls against a completed excluded holdout."""
import json, shutil, subprocess, sys, tempfile
from fractions import Fraction as F
from pathlib import Path
from reconstruct_full_sections import D,FIT,blob,canon,fmt

def main():
 tag=sys.argv[1]; pred=D/'frozen_holdout_predictions_13fit.json';pin=blob(pred.read_bytes());a=D/f'full_audit_{tag}.json';checks={}
 with tempfile.TemporaryDirectory(prefix='frozen_holdout_controls_') as td:
  s=Path(td)
  names=['verify_frozen_holdouts.py','reconstruct_full_sections.py','reconstruction_13fit_0hold.json',pred.name,a.name,*[f'full_audit_{t}.json' for t in FIT],*[f'canonical_{tag}_{k}.json' for k in ('static','aggregate','00','11','22')]]
  for n in names:shutil.copyfile(D/n,s/n)
  cmd=[sys.executable,str(s/'verify_frozen_holdouts.py'),pred.name,pin,tag]
  def run():return subprocess.run(cmd,capture_output=True,text=True)
  assert run().returncode==0;checks['unmodified_accept']=True
  # Change one actual value and update its canonical file hash in the copied audit.
  st=s/f'canonical_{tag}_static.json';raw=st.read_bytes();data=json.loads(raw);data['mass'][0]=fmt(F(data['mass'][0])+1);st.write_bytes(canon(data));au=s/a.name;adata=json.loads(au.read_bytes());adata['static_sha']=blob(st.read_bytes());au.write_bytes(canon(adata));r=run();assert r.returncode!=0 and "mass" in r.stderr and 'assert not errors' in r.stderr;checks['changed_actual_with_matching_canonical_pin_rejected']=True
  st.write_bytes(raw);shutil.copyfile(a,au)
  p=s/pred.name;p.write_bytes(p.read_bytes()+b' ');r=run();assert r.returncode!=0 and 'assert blob(raw)==expected' in r.stderr;checks['changed_frozen_prediction_bytes_rejected']=True
  shutil.copyfile(pred,p);assert run().returncode==0;checks['restored_accept']=True
 result={'scope':'Scratch-only negative controls; original receipts and frozen fit unchanged','holdout':tag,'prediction_blob':pin,'audit_blob':blob(a.read_bytes()),'checks':checks}
 (D/f'frozen_holdout_controls_{tag}.json').write_bytes(canon(result));print(json.dumps(result,indent=2))
if __name__=='__main__':main()
