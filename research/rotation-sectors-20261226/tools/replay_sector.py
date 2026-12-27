"""Strict compile, leanchecker replay and controls for the sector modules. Paths are those of the working container."""
import os,subprocess,json,hashlib,re,tempfile
B='/home/claude/repos/math/research/rotation-sectors-20261226/lean/'; O='/tmp/q1/out'; L=os.path.expanduser('~/.elan/toolchains/leanprover--lean4---v4.34.1/bin/'); os.environ['PATH']=L+':'+os.environ['PATH']
P=open('/tmp/nuo/lean_path.txt').read().strip().replace('/home/claude/repos/math/lean/.lake/build/lib/lean','/tmp/rwe/oai')+f':{O}:/tmp/nsq/by/bu'; env={**os.environ,'LEAN_PATH':P}
def lean(f,d,o):
    c=subprocess.run([L+'lean','-R',d,'-M','12000','-DElab.async=false','-DautoImplicit=false','-DwarningAsError=true','-o',o,f],env=env,capture_output=True,text=True); return c.returncode,c.stdout+c.stderr
MODS='SectorAlgebra Sector SectorStatements'.split()
j=dict(date='2026-12-27',lean='4.34.1',mathlib='d13f23b7',status='local, not qualified',modules={},controls_number_of_errors={})
for m in MODS:
    f=B+m+'.lean'; rc,x=lean(f,B,f'{O}/{m}.olean'); ax={n:sorted(a.strip() for a in s.split(',')) for n,s in re.findall(r"^'(\S+)'\s+depends on axioms:\s+\[([^\]]*)\]",x,re.M)}
    r=subprocess.run([L+'leanchecker','-v',m],env=env,capture_output=True,text=True)
    ok=rc==0 and r.returncode==0 and f'replaying {m}' in r.stdout+r.stderr and all(a==['Classical.choice','Quot.sound','propext'] for a in ax.values()) and len(ax)==len(re.findall('^#print axioms',open(f).read(),re.M))>0
    print(m,'ok' if ok else 'BAD',list(ax),(x+r.stdout+r.stderr)[:400] if not ok else '',flush=True)
    j['modules'][m]=dict(blob=subprocess.check_output(['git','hash-object',f],text=True).strip(),olean_sha256=hashlib.sha256(open(f'{O}/{m}.olean','rb').read()).hexdigest(),replay='pass' if ok else 'FAIL',roots=list(ax))
for n,m,a,b in [
 ('sector_of_another_weight','Sector','theorem isotypic (h : Top ℓ p) : K ℓ =','theorem isotypic (h : Top ℓ p) : K (ℓ + 1) ='),
 ('irreducible_without_nonzero','SectorAlgebra','(h0 : U ≠ ⊥) : U = cyc J p','(h0 : True) : U = cyc J p'),
 ('same_weight_orthogonal','Sector','theorem K_orthogonal {ℓ ℓ\' : ℕ} (hne : ℓ ≠ ℓ\')','theorem K_orthogonal {ℓ ℓ\' : ℕ} (hne : True)'),
 ('even_without_zero','SectorStatements','{z : ℂ | z.im = 0 ∧ 0 ≤ z.re}','{z : ℂ | z.im = 0 ∧ 0 < z.re}'),
 ('finitely_many_odd_levels','SectorStatements','∃ l ∈ Λ, z = (l : ℝ)} ∧ Λ.Infinite','∃ l ∈ Λ, z = (l : ℝ)} ∧ Λ.Finite'),
 ('one_direction_of_relations','SectorAlgebra','(h : ∀ c, total ρ v c = 0 ↔ total ρ p c = 0)','(h : ∀ c, total ρ v c = 0 → total ρ p c = 0)')]:
    s=open(B+m+'.lean').read(); assert s.count(a)==1,(n,s.count(a)); d=tempfile.mkdtemp(); open(f'{d}/C.lean','w').write(s.replace(a,b)); rc,x=lean(f'{d}/C.lean',d,f'{d}/C.olean')
    e=re.findall(r'C\.lean:\d+:\d+: error.*',x); j['controls_number_of_errors'][n]=len(e); print('CONTROL',n,rc,len(e),e[:2],flush=True); assert rc
json.dump(j,open(B+'LOCAL_RECEIPT_SECTOR_2026_12_27.json','w'),indent=1,ensure_ascii=False)
