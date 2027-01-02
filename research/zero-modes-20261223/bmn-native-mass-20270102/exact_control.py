#!/usr/bin/env python3
"""Rational angle orientation/mass covariance check, not an all-angle proof."""
import argparse, hashlib, json, re, subprocess
from fractions import Fraction as F
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('gamma');a=p.parse_args()
data=Path(a.gamma).read_bytes()
assert subprocess.check_output(['git','hash-object',a.gamma],text=True).strip()=='b9b8192055c70f0d001d7982669b9823c55562ed'
s=data.decode()
def table(name):
 i=s.index('private def '+name);end=s.index('\n\n',i)
 vals=re.findall(r'\|\s*(\d+)\s*=>\s*!\[([^\]]+)\]',s[i:end])
 assert [int(k) for k,_ in vals]==list(range(9))
 rows=[[int(x) for x in re.findall(r'-?\d+',v)] for _,v in vals]
 assert all(len(v)==16 for v in rows);return rows
perms,signs=table('perm'),table('sign')
G=[[[F(signs[k][i]) if perms[k][i]==j else F(0) for j in range(16)] for i in range(16)] for k in range(9)]
def eye(n):return [[F(i==j) for j in range(n)] for i in range(n)]
def add(A,B):return [[a+b for a,b in zip(x,y)] for x,y in zip(A,B)]
def scale(a,A):return [[a*x for x in r] for r in A]
def prod(A,B):return [[sum((a*b for a,b in zip(row,col)),F(0)) for col in zip(*B)] for row in A]
def mat_sum(terms):
 z=scale(F(0),eye(16))
 for t in terms:z=add(z,t)
 return z
def trans(A):return list(map(list,zip(*A)))
def column(A,k):return [r[k] for r in A]
def diff(A,B):return sum(a!=0 for row in add(A,scale(-1,B)) for a in row)
def field(x,w,T):return mat_sum(scale(w[i]*x[i],prod(G[i],T)) for i in range(9))
c,sn=F(3,5),F(4,5);C,SN=c*c-sn*sn,2*c*sn
S=add(scale(c,eye(16)),scale(sn,prod(G[7],G[8])))
R=eye(9);R[7][7]=R[8][8]=C;R[7][8]=SN;R[8][7]=-SN
T=prod(prod(G[0],G[1]),G[2]);w=[F(2) if i<3 else F(-1) for i in range(9)]
assert prod(R,trans(R))==eye(9)
gamma=[diff(prod(S,G[i]),prod(mat_sum(scale(R[j][i],G[j]) for j in range(9)),S)) for i in range(9)]
assert gamma==[0]*9
assert prod(S,T)==prod(T,S)
def check(Rpull,W,pol):
 return [diff(prod(S,field(column(Rpull,k),W,pol)),prod(field(column(eye(9),k),W,pol),S)) for k in range(9)]
good=check(trans(R),w,T);wrong_orientation=check(R,w,T)
badw=w.copy();badw[7]=F(2)
wrong_weight=check(trans(R),badw,T);wrong_pol=check(trans(R),w,prod(prod(G[0],G[1]),G[7]))
assert good==[0]*9 and any(wrong_orientation) and any(wrong_weight) and any(wrong_pol)
print(json.dumps({'gamma_blob':'b9b8192055c70f0d001d7982669b9823c55562ed','gamma_sha256':hashlib.sha256(data).hexdigest(),'half_angle':[str(c),str(sn)],'full_angle':[str(C),str(SN)],'gamma_mismatch_entries':gamma,'mass_mismatch_entries_per_coordinate':good,'wrong_pullback_mismatches':wrong_orientation,'wrong_weight_mismatches':wrong_weight,'wrong_polarization_mismatches':wrong_pol},indent=2))
