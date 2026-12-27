import os,subprocess,json,hashlib,re,tempfile
B='/home/claude/repos/math/research/rotation-sectors-20261226/lean/'; O='/tmp/q1/out'; L=os.path.expanduser('~/.elan/toolchains/leanprover--lean4---v4.34.1/bin/'); os.environ['PATH']=L+':'+os.environ['PATH']
P=open('/tmp/nuo/lean_path.txt').read().strip().replace('/home/claude/repos/math/lean/.lake/build/lib/lean','/tmp/rwe/oai')+f':{O}:/tmp/nsq/by/bu'; env={**os.environ,'LEAN_PATH':P}
def lean(f,d,o): 
    c=subprocess.run([L+'lean','-R',d,'-M','12000','-DElab.async=false','-DautoImplicit=false','-DwarningAsError=true','-o',o,f],env=env,capture_output=True,text=True); return c.returncode,c.stdout+c.stderr
j=json.load(open(B+'LOCAL_RECEIPT_2026_12_26.json'))
for m in ('VectorFamily','OddFamily','OddTurn','OddNonzero'):
    f=B+m+'.lean'; rc,x=lean(f,B,f'{O}/{m}.olean'); ax={n:sorted(a.strip() for a in s.split(',')) for n,s in re.findall(r"^'(\S+)'\s+depends on axioms:\s+\[([^\]]*)\]",x,re.M)}
    r=subprocess.run([L+'leanchecker','-v',m],env=env,capture_output=True,text=True); ok=rc==0 and r.returncode==0 and f'replaying {m}' in r.stdout+r.stderr and all(a==['Classical.choice','Quot.sound','propext'] for a in ax.values()) and len(ax)==len(re.findall('^#print axioms',open(f).read(),re.M))
    print(m,'ok' if ok else 'BAD',list(ax),x[:300] if not ok else '')
    j['modules'][m]=dict(blob=subprocess.check_output(['git','hash-object',f],text=True).strip(),olean_sha256=hashlib.sha256(open(f'{O}/{m}.olean','rb').read()).hexdigest(),replay='pass' if ok else 'FAIL',roots=list(ax))
ctl=j['controls_number_of_errors']
for n,m,a,b in [('wrong_sign_top','VectorFamily','def top (v : Fin 9 → V) : V := v 8 + Complex.I • v 7','def top (v : Fin 9 → V) : V := v 8 - Complex.I • v 7'),
 ('symmetric_product','OddFamily','  x (k, p.2 + 1) * x (p.1, p.2 + 2) - x (k, p.2 + 2) * x (p.1, p.2 + 1)\n\ntheorem','  x (k, p.2 + 1) * x (p.1, p.2 + 2) + x (k, p.2 + 2) * x (p.1, p.2 + 1)\n\ntheorem'),
 ('axis_eight_plane','OddTurn','theorem fibre_L (i : SpaceIndex) (hi : i ≠ 8)','theorem fibre_L (i : SpaceIndex) (hi : i ≠ 7)'),
 ('commuting_point','OddNonzero','def pt : B := EuclideanSpace.single ((8 : Fin 9), (0 : Fin 3)) (1 / 2) + EuclideanSpace.single ((0 : Fin 9), (1 : Fin 3)) (1 / 2)','def pt : B := EuclideanSpace.single ((8 : Fin 9), (0 : Fin 3)) (1 / 2) + EuclideanSpace.single ((0 : Fin 9), (0 : Fin 3)) (1 / 2)'),
 ('constant_weight','OddNonzero','(hb : ∀ x y : Boson N, b x = b y → ‖x‖ = ‖y‖)','(hb : ∀ x y : Boson N, b x = b y → True)')]:
    s=open(B+m+'.lean').read(); assert s.count(a)==1,(n,s.count(a)); d=tempfile.mkdtemp(); open(f'{d}/C.lean','w').write(s.replace(a,b)); rc,x=lean(f'{d}/C.lean',d,f'{d}/C.olean')
    e=re.findall(r'C\.lean:\d+:\d+: error.*',x); ctl[n]=len(e); print('CONTROL',n,rc,len(e),e[0][:160] if e else '')
j['controls_number_of_errors']=ctl; json.dump(j,open(B+'LOCAL_RECEIPT_2026_12_26.json','w'),indent=1,ensure_ascii=False)
