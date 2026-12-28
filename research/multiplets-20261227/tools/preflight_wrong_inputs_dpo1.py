"""The DPO1 qualifier must refuse wrong inputs. Works in its own worktree in /tmp; the repository is not changed."""
import subprocess, re, shutil
G = subprocess.check_output(['git', 'rev-parse', '--show-toplevel'], text=True).strip(); W = '/tmp/dpo1-wrong-inputs'; O = W + '-out'
M = 'research/multiplets-20261227/'; N = 'research/rotation-sectors-20261226/'; Q = M + 'qualify_dpo1.py'
shutil.rmtree(W, ignore_errors=True); subprocess.run(['git', '-C', G, 'worktree', 'prune'])
subprocess.run(['git', '-C', G, 'worktree', 'add', '--detach', '-q', W, 'HEAD'], check=True); base = open(f'{G}/{Q}').read()
bad = 0
def run(name, message, q=None, edit=None, expect=1):
    global bad
    subprocess.run(['git', '-C', W, 'checkout', '-q', '--', '.'], check=True); open(f'{W}/{Q}', 'w').write(q or base)
    if edit:
        p, f = edit; b = open(f'{W}/{p}', 'rb').read(); n = f(b); assert n != b, name; open(f'{W}/{p}', 'wb').write(n)
    r = subprocess.run(['python3', '-I', Q, 'preflight', O], cwd=W, capture_output=True, text=True); out = r.stdout + r.stderr
    ok = (r.returncode != 0) == bool(expect) and message in out; bad += not ok
    print('OK ' if ok else 'BAD', name, '| rc', r.returncode, '|', (r.stderr.strip().splitlines() or [r.stdout.strip()])[-1][:120])
def q(a, b):
    assert base.count(a) >= 1, a; return base.replace(a, b, 1)
nl = lambda b: b + b'\n'; APP = '05a446190df0a58daeedd46b896372ce97c429e5'
SEC = 'bfss-sec1-receipt-6e3d86f95d620e869c58d1ec48b11ed7c3f5a68e-1.zip'
run('unchanged', 'BFSS_DPO1_PREFLIGHT_PASS', expect=0)
run('changed statements', 'PartStatements', edit=(M + 'lean/PartStatements.lean', nl))
run('changed new file', 'AngularGrowth', edit=(M + 'lean/AngularGrowth.lean', nl))
run('changed SEC1 file', 'Sector', edit=(N + 'lean/Sector.lean', nl))
run('changed CLA7 file', 'DiscretePart', edit=('research/claim-a-20261223/lean/DiscretePart.lean', nl))
run('approved commit without the files', 'CalledProcessError', q(f'APPROVED = "{APP}"', 'APPROVED = "6e3d86f95d620e869c58d1ec48b11ed7c3f5a68e"'))
i = base.index('"AngularGrowth", "multiplets-20261227/lean", "') + len('"AngularGrowth", "multiplets-20261227/lean", "')
old = subprocess.check_output(['git', '-C', G, 'show', '491137a1c444699abb4c46a3188efe59e755c512:' + M + 'lean/AngularGrowth.lean'])
pin = subprocess.run(['git', 'hash-object', '--stdin'], input=old, capture_output=True, check=True).stdout.decode().strip(); assert pin != base[i:i + 40]
run('earlier version of a new file, with its own pin', 'AngularGrowth', base[:i] + pin + base[i + 40:], (M + 'lean/AngularGrowth.lean', lambda b: old))
run('changed SEC1 receipt', "'sec1', 'receipt changed'", edit=(N + SEC, lambda b: b + b'\0'))
run('receipt of another run', 'AssertionError', q(f'"rotation-sectors-20261226/{SEC}", "4c68a9c0ea8d580a8102653e38ecb7dfccb73f1e57b91857033b68fa6de35db2"', '"partial-waves-20261226/bfss-epw1-receipt-62de9125622890fd423fecf6a8faa1f657c38e89-1.zip", "6fb41c8d11239ffe83ccd41adcb81db12414dbc1965713c0bc061a1c77869ded"'))
i = base.index('            ("sec1", 52167894368'); run('missing receipt', 'SectorStatements', base[:i].rstrip().rstrip(',') + ']\n' + base[base.index('\n', i) + 1:])
run('new module not marked as new', 'PartSpectrum', q('NEW = ["PartSpectrum", ', 'NEW = ['))
run('missing root', 'S7x', q('"FCP.SectorStatements.S7c"', '"FCP.SectorStatements.S7x"'))
run('missing root of a new file', 'D4x', q('"FCP.PartStatements.D4"', '"FCP.PartStatements.D4x"'))
run('unlisted donor', 'SU2RealGammaProbe', re.sub(r',\n          \(K \+ "SU2RealGammaProbe", "\w+"\)\]', ']', base))
run('changed donor', 'SU2RealGammaProbe', edit=('lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/SU2RealGammaProbe.lean', nl))
run('unlisted archive import', 'diagnostics.BFSSFixed52HaarBridge', q('"diagnostics.BFSSFixed52HaarBridge"', '"diagnostics.Other"'))
a = '           ("ExtendedPart",'; b = '           ("SpinSplit",'; c = '           ("AngularGrowth",'; x, y, z = map(base.index, (a, b, c))
run('wrong module order', 'AssertionError', base[:x] + base[z:base.index('\n', z) + 1] + base[x:z] + base[base.index('\n', z) + 1:])
subprocess.run(['git', '-C', G, 'worktree', 'remove', '--force', W], check=True)
print('PASS' if not bad else f'{bad} BAD')
