"""Strict compile, leanchecker replay and controls for the even-l modules. Paths are those of the working container."""
import os,subprocess,json,hashlib,re,tempfile
B='/home/claude/repos/math/research/rotation-sectors-20261226/lean/'; O='/tmp/q1/out'; L=os.path.expanduser('~/.elan/toolchains/leanprover--lean4---v4.34.1/bin/'); os.environ['PATH']=L+':'+os.environ['PATH']
P=open('/tmp/nuo/lean_path.txt').read().strip().replace('/home/claude/repos/math/lean/.lake/build/lib/lean','/tmp/rwe/oai')+f':{O}:/tmp/nsq/by/bu'; env={**os.environ,'LEAN_PATH':P}
def lean(f,d,o):
    c=subprocess.run([L+'lean','-R',d,'-M','12000','-DElab.async=false','-DautoImplicit=false','-DwarningAsError=true','-o',o,f],env=env,capture_output=True,text=True); return c.returncode,c.stdout+c.stderr
MODS='TopWeight GenRot PairAction EvenReference EvenTarget TopSpan OrbitAlgebra TurnRot OrbitSpan OrbitLevel EvenSpan SameLevel'.split()
j=dict(date='2026-12-27',lean='4.34.1',mathlib='d13f23b7',status='local, not qualified',modules={},controls_number_of_errors={})
for m in MODS:
    f=B+m+'.lean'; rc,x=lean(f,B,f'{O}/{m}.olean'); ax={n:sorted(a.strip() for a in s.split(',')) for n,s in re.findall(r"^'(\S+)'\s+depends on axioms:\s+\[([^\]]*)\]",x,re.M)}
    r=subprocess.run([L+'leanchecker','-v',m],env=env,capture_output=True,text=True)
    ok=rc==0 and r.returncode==0 and f'replaying {m}' in r.stdout+r.stderr and all(a==['Classical.choice','Quot.sound','propext'] for a in ax.values()) and len(ax)==len(re.findall('^#print axioms',open(f).read(),re.M))>0
    print(m,'ok' if ok else 'BAD',list(ax),(x+r.stdout+r.stderr)[:400] if not ok else '',flush=True)
    j['modules'][m]=dict(blob=subprocess.check_output(['git','hash-object',f],text=True).strip(),olean_sha256=hashlib.sha256(open(f'{O}/{m}.olean','rb').read()).hexdigest(),replay='pass' if ok else 'FAIL',roots=list(ax))
for n,m,a,b in [
 ('no_transverse_equations','EvenTarget','(hu : WeakHW (rot M) (coreToL2 (N := 2)) (2 * m : ℂ) (u : FullL2 2)) : u','(hu : (∀ φ, inner ℂ (coreToL2 (N := 2) (rot M 8 7 φ)) (u : FullL2 2) = (2 * m : ℂ) * inner ℂ (coreToL2 φ) (u : FullL2 2)) ∧ (∀ k, k ≠ 8 → k ≠ 7 → ∀ φ, inner ℂ (coreToL2 (N := 2) (rot M 8 k φ)) (u : FullL2 2) = (-Complex.I) * inner ℂ (coreToL2 (N := 2) (rot M 7 k φ)) (u : FullL2 2))) : u'),
 ('odd_weight','EvenTarget','(coreToL2 (N := 2)) (2 * m : ℂ) (u : FullL2 2)) : u','(coreToL2 (N := 2)) (2 * m + 1 : ℂ) (u : FullL2 2)) : u'),
 ('zero_reference','TopWeight','(p0 : p ≠ 0) (hf','(p0 : True) (hf'),
 ('wrong_space','EvenSpan','V (wave m) = (D m).topologicalClosure','V (wave m) = (D (m + 1)).topologicalClosure'),
 ('same_m_orthogonal','EvenSpan','theorem level_orthogonal {m n : ℕ} (hmn : m ≠ n)','theorem level_orthogonal {m n : ℕ} (hmn : True)')]:
    s=open(B+m+'.lean').read(); assert s.count(a)==1,(n,s.count(a)); d=tempfile.mkdtemp(); open(f'{d}/C.lean','w').write(s.replace(a,b)); rc,x=lean(f'{d}/C.lean',d,f'{d}/C.olean')
    e=re.findall(r'C\.lean:\d+:\d+: error.*',x); j['controls_number_of_errors'][n]=len(e); print('CONTROL',n,rc,len(e),e[:2],flush=True); assert rc
json.dump(j,open(B+'LOCAL_RECEIPT_EVEN_2026_12_27.json','w'),indent=1,ensure_ascii=False)
