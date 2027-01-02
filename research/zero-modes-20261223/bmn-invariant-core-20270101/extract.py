from pathlib import Path
import subprocess
def read(n,h):
 p=n+'.src'
 assert subprocess.check_output(['git','hash-object',p],text=True).strip()==h
 return Path(p).read_text()
a=read('ColorMatrices','1c1c2a838c48c0aea2a1c1640da5d412f22e3f0c')
b=read('GaugeCore','e4990dadf1d8bde849e351467282ab3f14989c3b')
Path('GaugeDefs.lean').write_text('import PhysicalLift\n'+a[a.index('namespace OAI'):a.index('lemma colorCombination_hermitian')]+a[a.index('lemma colorCombination_coeff'):a.index('lemma colorCombination_reconstruct')]+'end AlgebraData\nend\nend BFSSQuantum\nend OAI\n'+b[b.index('namespace OAI'):b.index('lemma invariantCore_equivariant')]+'end GaugeData\nend\nend BFSSQuantum.AlgebraData\nend OAI\n')
