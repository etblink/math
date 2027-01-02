from pathlib import Path
import subprocess
p='G1.lean'
assert subprocess.check_output(['git','hash-object',p],text=True).strip()=='152204ef15a6569534e0503824a697cb9ae8e4ce'
s=Path(p).read_text().replace('open FCP.BFSSSU2Full','')
Path('FockSources.lean').write_text('import SourceBinding\nimport OccupationParity\nimport OAI.MathematicalPhysics.BFSS.Contrib.Kotler.SU2FermionF2Probe\n'+s[s.index('namespace FCP.'):s.index('theorem pairedTheta_selfAdjoint')]+'end\nend FCP.BFSSSU2GaugeG1A\n')
