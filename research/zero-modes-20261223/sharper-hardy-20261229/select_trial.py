"""Extract one-profile-per-parity fixed rational candidates in existing verifier format."""
import sys,json
from pathlib import Path
from fractions import Fraction as F
src=json.loads(Path(sys.argv[1]).read_text())
a0,a1,b=src['widths']; assert b=='29/20'
for run in src['runs']:
    v=[step['chosen'] for step in run['steps'] if step['chosen']][-1]
    assert F(v['exact'])<F(10,23)
    out=dict(basis=run['basis'],widths=[a0,a1,a0,a1],scan=[dict(v,even_mix='0',odd_mix='0')])
    Path(sys.argv[2]+str(run['degree'])+'.json').write_text(json.dumps(out,indent=2)+'\n')
