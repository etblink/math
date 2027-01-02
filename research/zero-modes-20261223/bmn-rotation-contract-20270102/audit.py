from pathlib import Path
import re,json,hashlib,subprocess
def require(x):
 if not x: raise ValueError('audit failed')
def blob(p):return subprocess.check_output(['git','hash-object',p],text=True).strip()
roots={'RotCore':'pair_sq factor_add factor_conjugate factor_commuting_conjugate action_add action_inverse action_full action_double_full','CARPlane':'normal_CAR normal_sq normal_swap disjoint_pair_commutes pair_anticommute_left pair_anticommute_right pair_commute_other star_factor star_action action_unitary','Consumer':'addition turn twice unitary sign'}
pins=['daefdcd350809b7c7b4a8e6a9b4e85942ec5a5e9','0f24e24eb9cd346727da08073b31c9b86e777daa','450940dfb008947b7f17b9188e031c7ec9062698']
out={}
for (m,names),pin in zip(roots.items(),pins):
 p=Path(m+'.lean')
 require(blob(p)==pin)
 require(not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b',p.read_text()))
 ns='BMNReview.' if m=='Consumer' else 'FCP.BMNFinite.'
 log=Path(m+'.build').read_text().splitlines()
 require(len(log)==len(names.split()))
 for name,line in zip(names.split(),log):
  match=re.fullmatch("'"+re.escape(ns+name)+r"' depends on axioms: \[([^\]]+)\]",line)
  require(match and set(match[1].split(', ')) <= {'propext','Classical.choice','Quot.sound'})
  out[ns+name]=match[1].split(', ')
 require(Path(m+'.check').read_text().strip()=='replaying '+m)
for n,loc,root in [('WrongOrder','29:2','factor_conjugate'),('WrongTurn','15:57','action_full')]:
 log=Path(n+'.log').read_text()
 require(log.startswith(n+'.lean:'+loc+': error: Type mismatch\n  '+root) and log.count('error:')==1)
print(json.dumps(dict(status='LOCAL_REHEARSAL_ONLY',roots=out,controls=['WrongTurn','WrongOrder'],source_blobs=dict(zip(roots,pins)),lean='4.34.1',mathlib='d13f23b723b8a846827a245b89c10fc7d3f11612'),indent=2))
