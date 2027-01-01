from pathlib import Path
import subprocess,re
out=['import MassColumn\n']
for l in Path('pins').read_text().splitlines():
 m,p,h=l.split('|')
 f=Path('src',m+'.lean')
 assert subprocess.check_output(['git','hash-object',f],text=True).strip()==h
 out+=['section\n',re.sub('^import .*$', '', f.read_text(), flags=re.M)]
 if m=='BMNChargeSplit':out+=['\nend\nend FCP.BMNMassCore\n']
 out+=['\nend\n']
Path('NamedSources.lean').write_text('\n'.join(out))
out=['import NamedSources\n']
for l in Path('angular.pins').read_text().splitlines():
 m,p,h=l.split('|')
 f=Path('src',m+'.lean')
 assert subprocess.check_output(['git','hash-object',f],text=True).strip()==h
 v=f.read_text()
 out+=['section\n',re.sub('^import .*$', '', v, flags=re.M)]
 if not m.startswith('BMNR1'):
  if 'noncomputable section' in v:out+=['\nend\n']
  out+=['\nend '+re.search('^namespace (\\S+)',v,re.M)[1]+'\n']
 out+=['\nend\n']
Path('AngularSources.lean').write_text('\n'.join(out))
