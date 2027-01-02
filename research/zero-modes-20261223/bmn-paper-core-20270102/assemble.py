from pathlib import Path
def piece(n,a,b):
 s=Path('src/'+n).read_text()
 return s[s.index(a):s.index(b,s.index(a))]
def line(n,a):return next(l for l in Path('src/'+n).read_text().splitlines() if l.startswith(a))
out=['import Core','import Compare',Path('src/GaugeDefs').read_text().split('\n',1)[1],
'namespace FCP.BFSSGamma9',piece('Gamma','private def perm','/-- Integer symmetry'),piece('Gamma','def gamma (','/-- Exact real symmetry'),'end FCP.BFSSGamma9',
'namespace FCP.BFSSSU2PhysicalDomainL6G3','open OAI.BFSSQuantum',line('G3','abbrev SourceEnd'),'end FCP.BFSSSU2PhysicalDomainL6G3',
piece('G4','namespace FCP.','private theorem sourceCoordinate_fderiv'),'end','end FCP.BFSSSU2PhysicalDomainL6G4A',
'''namespace FCP.RotationAlgebra
noncomputable section
open FCP.BMNFinite
variable {A C : Type*} [Ring A] [Algebra ℂ A] [Fintype C]''',
piece('RotationAlgebra','variable (G : Space → Mat) (f : C → C → C → ℝ) (x p : Space → C → A) (t : Spin → C → A)\n\n/-- `x_i','def kin ('),
'''end
end FCP.RotationAlgebra
namespace FCP.CoreRotation
noncomputable section
open OAI.BFSSQuantum FCP.RotationAlgebra FCP.BFSSSU2PhysicalDomainL6G3 FCP.BFSSSU2PhysicalDomainL6G4A''',
piece('CoreRotation','variable {N : ℕ}','theorem core_relations'),line('CoreRotation','def rotation ('),
'''end
end FCP.CoreRotation
namespace FCP.BMNMassCore
open OAI.BFSSQuantum FCP.BFSSSU2PhysicalDomainL6G3
noncomputable section
variable {N : ℕ}
local notation "Axis" => SpaceIndex''',line('BMNAngularSquare','def paperJ '),
'''end
end FCP.BMNMassCore
namespace FCP.BMNFinite
noncomputable section
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData''',
piece('PhysicalSpin','abbrev Index','def disjoint'),
'def signed {A : Type*} [Ring A] (b : Bool) (a : A) : A := if b then -a else a',
'def normal {A ι : Type*} [Ring A] [Algebra ℝ A] (theta : ι → A) (i : ι) : A := Real.sqrt 2 • theta i',
'section','variable {A : Type*} [Ring A] [Algebra ℝ A]',piece('PhysicalSpin','def bivector','def spinAction'),'end',
piece('SourceBinding','theorem gamma_row','theorem source_sq'),
'variable (i j : SpaceIndex)',piece('CoreRate','def coreRate','theorem coreRate_apply'),'end','end FCP.BMNFinite']
Path('Endpoints.lean').write_text('\n'.join(out)+'\n')
