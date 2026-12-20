# HPC-DM-05 — Yukawa torque, initial curvature and finite-time regularity

2026-12-20 Pacific. Exploratory analytical derivation and executed exact integer coefficient check. Follow-up to HPC-DM-04 (0aa99750018531107a6a7d1d29bc3f93c57f0ec5). No new native Lean qualification, CI, time-evolution simulation or dark matter claim. FIXED52 unaffected.

## Source and conventions
Use H=-Delta/2+u+Y on literal original invariant compact smooth core, with Y=sum_{i,a} X_i^a Y_i^a, Y_i^a=i/sqrt(2) sum_{alpha,beta} Gamma_i[alpha,beta] chi_(alpha,a+1) chi_(beta,a+2), cyclic colors. This is the reviewed differential action in local-exact/FINAL_ANALYTICAL_AUDIT.md (section 1–3) and HPCART_V0_3_ALL_TIME_TRANSFER_AND_PERSISTENCE_2026_12_04.md; relies on their source/normalization/domain identification, not requalified here. The paired Majoranas chi=sqrt(2) theta obey {chi,chi}=2delta. On 48 real coefficient dimensions define F(L)=i/4 sum_{p,q} L_pq chi_p chi_q for skew L. Q(A)=F(A tensor I3) as in DM04. With C_a[b,c]=+1, C_a[c,b]=-1 for b=a+1,c=a+2 mod3, Y_i^a=F(sqrt(2) Gamma_i tensor C_a). Gamma9 donor blob b9b8192055c70f0d001d7982669b9823c55562ed. BIL-0C color quadratic commutation donor cfd3e1eeed420ce92ca54821816f4a53e073ad4a.

## Algebraic result
CAR gives [F(L),chi(v)]=i chi(Lv) and [F(L),F(K)]=i F([L,K]). The latter follows by applying the first identity to both factors in F(K), using L^T=-L. For A=Gamma_r Gamma_s, r<s, [A,Gamma_i]=2(delta_si Gamma_r-delta_ri Gamma_s). Therefore
[Q(A),Y_i^a]=2i(delta_si Y_r^a-delta_ri Y_s^a),
[H,Q(A)]=2i sum_a(X_r^a Y_s^a-X_s^a Y_r^a)
on invariant smooth core. Bosonic scalar differential terms commute with Q. Consequently d/dt <Q>=2 sum_a <X_s^a Y_r^a-X_r^a Y_s^a>, at times when domain and integrability justify commutator differentiation. This is fermionic torque, not a failure of simultaneous rotation symmetry. No assertion that the bounded fermionic Q is the full normalized angular generator (its factor is twice the usual half-angle spin part).

Compute sum_a C_a²=-2 I3 and sum_i [Gamma_i,[Gamma_i,A]]=8A (only i=r,s contribute, 4A each). Thus sum_{i,a}[sqrt2 Gamma_i tensor C_a,[sqrt2 Gamma_i tensor C_a,A tensor I3]]=-32 A tensor I3. The operator double commutator reverses sign from i²:
sum_{i,a} [Y_i^a,[Y_i^a,Q(A)]]=32 Q(A).

## Actual physical product state counterexample to conservation
Let psi=f(X) eta with f real normalized radial C_c^infty on R27, eta the DM04 gauge-singlet normalized Fock vector. Then psi is an original invariant-core vector, and H maps that core into itself using the reviewed differential action. Q preserves it by color gauge commutation. In particular psi lies in D(H²), sufficient for second differentiation at zero of the bounded Q expectation. Mean X is zero; <X_i^a X_j^b>=sigma² delta_ij delta_ab with sigma²=int |X|² |f|²/27>0. Hence first derivative of every Q expectation vanishes at zero. Second derivative equals -<[H,[H,Q]]>. The scalar potential commutes with the first commutator, and the kinetic part has zero product-state expectation since [-Delta/2,X_i^a]=-partial_(i,a) and int f partial f=0 by compact support and reality. Only the Y-Y term survives, contracting via sigma²:
M'(0)=0,
M''(0)=-32 sigma² M(0).
In particular the DM04 regular M is not conserved even in the physical gauge-singlet space, and M(t)=(1-16 sigma² t²) M(0)+o(t²) entrywise and in any matrix norm. This is an initial local curvature, not monotone decay, a lifetime, exponential law, or proof of an actual gap crossing. With scalar leading contraction all nonzero distinct frequencies initially decrease at order t²; they do not coincide for sufficiently small t.

## Quantitative regularity without derivative expansion
For orthonormal real u,v in R9, u^T M(psi) v=<psi,Q(Gamma(u)Gamma(v))psi>. Gamma(u)Gamma(v) is an orthogonal complex structure, eight real planes per color. By CAR diagonalization Q is sum of 24 commuting +/-1/2 mode operators, norm <=12 (indeed equality on full carrier). For normalized psi,phi, |difference|<=24 ||psi-phi|| by two-term expansion. Since Mdiff is skew, its operator norm is supremum of |u^T Mdiff v| over orthonormal u,v. Thus ||M(psi)-M(phi)||_op<=24||psi-phi||, without entry-count loss. Expectation is insensitive to global phase. For psi in D(H), Delta_H=||(H-<H>)psi||, spectral calculus yields ||e^(-it(H-<H>))psi-psi||<=|t| Delta_H. Therefore ||M(t)-M(0)||_op<=24 |t| Delta_H. The eigenvalues of Hermitian iM shift by at most this amount (Weyl). For DM04 frequencies 3/2,3,9/2,6, minimum spacing between distinct eigenvalues (including zero and negatives) is 3/2. If |t|<1/(32 Delta_H), perturbation is <3/4, so no neighboring eigenvalues coincide and no positive frequency reaches zero. If Delta_H=0 the state is stationary up to phase and M constant. For the specific radial nonzero-M witness the nonzero second derivative excludes Delta_H=0. No numerical Delta_H is computed here; the bound is in original model time units and is conservative. A general state in D(H) with minimum initial spacing d has sufficient interval |t|<d/(48 Delta_H).

## Exact check and assurance
Executed python /mnt/data/hpc_dm_05_check.py, exit 0. Output:
Clifford symmetry: 9/9; CAR: 81/81
Spin-Yukawa coefficient commutators: 972 / 972
Double commutator coefficient identities: 36/36, -32 Q
DM-04 expectation (times 8): [48, 12, -24, 36]
PASS
Preserved equivalent script hpc_dm_05_check.py. Integer NumPy int64 matrices use only signed permutation gamma entries, very small bounded sums (even crude bound for 48x48 products through nested commutators and 27 sums is far below 2^63); no eigensolver, floats or large Fock vectors. Independent Cartan sign-sum readback of DM04 weights; not independent reconstruction of its full state. The checked identities are coefficient-matrix identities; CAR lift and physical core calculation are analytical. No new Lean verification.

## Next question
Can conserved total rotation information provide a persistent *relational* readout even while the fermionic subsystem changes? Distinguish the unbounded total angular momentum generators with domain conditions, from bounded fermionic observables and from an actual spatial map S³->regular orbit. Total charge conservation by itself says nothing about spatial texture, local gauge quotient, formation, or soliton stability. Check whether invariant conditional observables or a state-dependent torque bound are genuinely useful before imposing a new field or symmetry. No physical identification with dark matter.
