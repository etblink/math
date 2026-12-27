# the SEC1 qualifier must refuse wrong inputs (own worktree in /tmp, repository untouched)
import subprocess,re,shutil
G='/home/claude/repos/math'; W='/tmp/q1/tamsecw'; N='research/rotation-sectors-20261226/'; Q=N+'qualify_sec1.py'
shutil.rmtree(W,ignore_errors=True); subprocess.run(['git','-C',G,'worktree','prune'])
subprocess.run(['git','-C',G,'worktree','add','--detach','-q',W,'HEAD'],check=True); base=open(f'{G}/{Q}').read()
def run(name,q=None,edit=None,expect=1):
    subprocess.run(['git','-C',W,'checkout','-q','--','.'],check=True); open(f'{W}/{Q}','w').write(q or base)
    if edit:
        p,f=edit; b=open(f'{W}/{p}','rb').read(); n=f(b); assert n!=b,name; open(f'{W}/{p}','wb').write(n)
    r=subprocess.run(['python3','-I',Q,'preflight','/tmp/q1/tamsec'],cwd=W,capture_output=True,text=True)
    print('OK ' if (r.returncode!=0)==bool(expect) else 'BAD',name,'rc',r.returncode,(r.stderr.strip().splitlines() or [r.stdout.strip()])[-1][:150])
def q(a,b):
    assert base.count(a)>=1,a; return base.replace(a,b,1)
nl=lambda b:b+b'\n'
run('unchanged',expect=0)
run('changed new file',edit=(N+'lean/Sector.lean',nl))
run('changed ODS1 file',edit=(N+'lean/OddTarget.lean',nl))
run('changed EPW1 file',edit=('research/partial-waves-20261226/lean/EvenWaves.lean',nl))
run('approved commit without the files',q('APPROVED = "d0326a2a3dd5189d0003c7f34f2c1b81abb5e6eb"','APPROVED = "d80c173ef9072392bb57aa3b4293ee07b06b7571"'))
run('earlier version of the statements',q('APPROVED = "d0326a2a3dd5189d0003c7f34f2c1b81abb5e6eb"','APPROVED = "bddf185feee4f25b34832ba68a3cf61f64778b18"'))
run('changed ODS1 receipt',edit=(N+'bfss-ods1-receipt-d80c173ef9072392bb57aa3b4293ee07b06b7571-1.zip',lambda b:b+b'\0'))
run('receipt of another run',q('"rotation-sectors-20261226/bfss-ods1-receipt-d80c173ef9072392bb57aa3b4293ee07b06b7571-1.zip", "cb746dd73559b88418d150a719c1c4dc88d216b429964460de7f1e82d37813ef"','"partial-waves-20261226/bfss-epw1-receipt-62de9125622890fd423fecf6a8faa1f657c38e89-1.zip", "6fb41c8d11239ffe83ccd41adcb81db12414dbc1965713c0bc061a1c77869ded"'))
i=base.index('            ("ods1", 52081288842'); run('missing receipt',base[:i].rstrip().rstrip(',')+']\n'+base[base.index('\n',i)+1:])
run('new module not marked as new',q('NEW = ["TopWeight", ','NEW = ['))
run('missing root',q('"FCP.SectorStatements.S7c"','"FCP.SectorStatements.S7x"'))
run('unlisted donor',re.sub(r'\n          \(K \+ "SU2RealGammaProbe", "\w+"\)\]','\n          ]',base))
run('changed donor',edit=('lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/SU2RealGammaProbe.lean',nl))
run('unlisted archive import',q('"diagnostics.BFSSFixed52HaarBridge"','"diagnostics.Other"'))
a='           ("TopWeight",'; b='           ("TopSpan",'; x=base.index(a); y=base.index(b); z=base.index('\n',y)+1; run('wrong module order',base[:x]+base[y:z]+base[x:y]+base[z:])
subprocess.run(['git','-C',G,'worktree','remove','--force',W],check=True)
