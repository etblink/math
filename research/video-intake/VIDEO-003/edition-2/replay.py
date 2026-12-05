"""VIDEO-003: independently reconstructed exact controls (SymPy, no source code reuse)."""
import sympy as s
from random import Random
M=s.Matrix

def incidence(n, edges):
    B=s.zeros(n,len(edges))
    for j,(a,b) in enumerate(edges):
        B[a,j]=-1; B[b,j]=1
    return B

def pair_sum(L): return sum(L[i,j] for i in range(L.rows) for j in range(i+1,L.cols))
def charge(L,W): return s.trace(W*L)/2

# 03:00-13:00: source square and filled square
B=incidence(4,[(0,1),(1,2),(2,3),(3,0),(0,2)])
assert list(s.ones(1,4)*B)==[0]*5
assert list(abs(B)*s.ones(5,1))==[3,2,3,2]
G=B*B.T
assert G==M([[3,-1,-1,-1],[-1,2,-1,0],[-1,-1,3,-1],[-1,0,-1,2]])
assert G.eigenvals()=={0:1,2:1,4:2}
F=M([[1,0],[1,0],[0,1],[0,1],[-1,1]])
assert B*F==s.zeros(4,2) and F.rank()==2 and F.T*B.T==s.zeros(2,4)
assert B[:,:4].rank()==3 and B.rank()==3
assert F*s.ones(2,1)==M([1,1,1,1,0])
print('square: degree [3,2,3,2], spectrum 0,2,4,4; cycle/cut dimensions 2/3; H1 ranks hollow=1, filled=0 PASS')
# 16:00: transcribed edge weights and face reroute
K9=s.zeros(9)
for i,j,v in [(0,5,2),(0,6,1),(3,5,2),(3,6,1)]: K9[i,j]=K9[j,i]=v
c=M([1,1,1,0,0,0,0,0,0]); d=M([0,0,0,0,0,1,-1,1,0]); f=M([-1,0,0,1,1,0,0,0,0])
assert (c.T*K9*d)[0]==1 and K9*f==s.zeros(9,1) and (c+f).T*K9*d==c.T*K9*d
print('face reroute: pairing 1, Kf=0 PASS')
# 26:00: K4, use spanning tree AD, BD, CD; chords AB, BC, CA
B4=incidence(4,[(0,1),(1,2),(2,0),(0,3),(1,3),(2,3)])
C4=M([[1,0,0],[0,1,0],[0,0,1],[-1,0,1],[1,-1,0],[0,1,-1]])
R4=s.eye(6)[:3,:]; W=s.ones(3)-s.eye(3)
assert B4*C4==s.zeros(4,3) and R4*C4==s.eye(3)
assert C4.T*(R4.T*W*R4)*C4==W and pair_sum(W)==3
print('K4 lift: cycle rank 3; every pair linked once; relational sum 3 PASS')
# 27:30-30:00: exact source five vertex, seven edge example
B=incidence(5,[(0,1),(1,2),(2,3),(3,4),(4,0),(0,2),(4,2)])
C=M([[1,-1,0],[1,-1,0],[1,0,1],[1,0,1],[1,0,0],[0,1,0],[0,0,1]])
K=s.zeros(7); K[0,2]=K[2,0]=1; K[4,4]=-2; K[4,5]=K[5,4]=3
R=s.eye(7)[4:,:]
assert B*C==s.zeros(5,3) and B.rank()==4 and R*C==s.eye(3)
L=C.T*K*C
assert L==M([[0,2,1],[2,0,-1],[1,-1,0]]) and charge(L,W)==2
U=M([[1,1,0],[0,1,1],[0,0,1]])
Cp=C*U; Lp=U.T*L*U; Wp=U.inv()*W*U.inv().T
assert Lp==M([[0,2,3],[2,4,2],[3,2,-2]])
assert Wp==M([[-2,2,0],[2,-2,1],[0,1,0]])
assert pair_sum(Lp)==7 and charge(Lp,Wp)==2
print('source 7-edge: L=',L.tolist(),'; Q=2, naive basis sum=7, transported Q=2 PASS')
# 30:00-31:00: orientation and subdivision, exact rational averaging
D=s.diag(-1,1,1,1,1,1,1); Bf=B*D; Cf=D*Cp; Kf=D*K*D
assert Bf*Cf==s.zeros(5,3) and Cf.T*Kf*Cf==Lp
S=s.zeros(8,7); S[:7,:]=s.eye(7); S[7,0]=1
P=(S.T*S).inv()*S.T
assert P*S==s.eye(7)
Bs=incidence(6,[(5,0),(1,2),(2,3),(3,4),(4,0),(0,2),(4,2),(1,5)])
# source orientation reversed edge 1: original 1->0 is now 1->5->0
assert Bs*S==Bf.col_join(s.zeros(1,7))
Cs=S*Cf; Ks=P.T*Kf*P
assert Bs*Cs==s.zeros(6,3) and Cs.T*Ks*Cs==Lp and charge(Cs.T*Ks*Cs,Wp)==2
assert Ks[0,2]==-s.Rational(1,2) and Ks[7,2]==-s.Rational(1,2)
print('orientation and subdivision: exact transported charge 2; fractional edge weights, integral cycle pairing PASS')
# independent adversarial control: every symmetric integer pairing on the cycle lattice can be selected at fixed B
for a,b,cval in [(0,0,0),(1,1,1),(2,1,-1),(-3,1,7),(19,0,0)]:
    A=M([[0,a,b],[a,0,cval],[b,cval,0]])
    assert C.T*(R.T*A*R)*C==A
    assert charge(A,W)==a+b+cval
rng=Random(20261204)
for _ in range(100):
    T=s.eye(3)
    for __ in range(5):
        i,j=rng.sample(range(3),2); E=s.eye(3); E[i,j]=rng.choice([-2,-1,1,2]); T=T*E
    assert T.det()==1
    assert charge(T.T*L*T,T.inv()*W*T.inv().T)==2
print('fixed B, 5 different pairings; 100 unimodular covariance checks PASS')
# discrete surgery: 34:10 frame shows the diagonal BEFORE removal; 34:15 is a transition frame.
Bpre=incidence(4,[(0,1),(1,2),(2,3),(3,0),(2,0)])
Cpre=M([[1,0],[1,0],[0,1],[0,1],[1,-1]])
Rpre=s.eye(5)[[0,2],:]; A=M([[0,1],[1,0]])
Kpre=Rpre.T*A*Rpre
assert Bpre*Cpre==s.zeros(4,2) and Cpre.rank()==2 and Cpre.T*Kpre*Cpre==A
Bsquare=Bpre[:,:4]; fused=Cpre*s.ones(2,1); assert fused==M([1,1,1,1,0])
assert 5-Bpre.rank()==2 and 4-Bsquare.rank()==1
assert (fused.T*Kpre*fused)[0]==2 and pair_sum(M([[2]]))==0
print('surgery: diagonal deletion reduces cycle rank 2->1; fused self-pairing 2, mutual-pair sum 1->0 PASS')
# graph relaxation and stoichiometric kernel
G=B*B.T; x=M([s.Rational(1,10),s.Rational(92,100),s.Rational(38,100),s.Rational(70,100),s.Rational(40,100)])
assert sum(x)/5==s.Rational(1,2)
assert (x.T*G*(-G*x))[0]==-(G*x).dot(G*x)
N=M([[-1,1,0,0],[-1,1,0,0],[1,-1,-1,1],[0,0,1,-1]])
assert N.rank()==2 and N*M([1,1,0,0])==s.zeros(4,1) and N*M([0,0,1,1])==s.zeros(4,1)
print('relaxation identity and mean=1/2; reaction balanced-flux rank=2 PASS')
print('ALL ASSERTIONS PASS (finite replay; not Lean or continuum validation)')
