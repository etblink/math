# HPC-DM-03 — Four-spinor regular bivector witness

2026-12-20 Pacific. Exploratory analytical and exact finite computation, not Lean qualified. Follow-up to HPC-DM-02 (85557737f3400649033e68e82ab74b8e9a02c91a). No change to active FIXED52 research. Gamma9 source blob b9b8192055c70f0d001d7982669b9823c55562ed fetched; real Pauli words copied in its stated order. Literature background: Parton and Piccinni, The Role of Spin(9) in Octonionic Geometry, https://www.mdpi.com/2075-1680/7/4/72.

## Minimality within alternating bilinear class

Let B(s,t)_ij = s^T Gamma_i Gamma_j t for i<j, extend skew-symmetrically with zero diagonal. Symmetry and CAR give alternating bilinearity; Clifford conjugation gives vector bivector equivariance (with consistent vector action convention). For nonzero real spinor pair, fixed norms put the pair in a 30-dimensional product of spheres; orbit dimension <=30, hence stabilizer dimension >=6 since dim Spin(9)=36. Zero spinors give zero. Equivariance implies source stabilizer contained in output stabilizer. A regular rank-eight skew matrix has preimage torus stabilizer dimension 4; impossible for a pair. This argument excludes any equivariant map of two real spinors to the regular stratum, not merely this bilinear. For three spinors, a fixed skew coefficient matrix C is decomposable (rank <=2); any sum sum_{a<b} C_ab B(s_a,s_b) reduces to B of two linear combinations. This is pointwise even if the scalar coefficients vary. Four is necessary in this class, not for all nonlinear constructions from three spinors.

## Exact positive witness

Zero-based standard basis e_j of R^16. s=e0, t=e1, u=e2, v=2(e4+e8). M=B(s,t)+B(u,v).
Exact integer matrix (rows):
0 0 0 0 0 -2 0 1 0
0 0 0 -1 0 0 2 0 0
0 0 0 0 0 1 0 -2 0
0 1 0 0 2 0 0 0 2
0 0 0 -2 0 0 1 0 0
2 0 -1 0 0 0 0 0 0
0 -2 0 0 -1 0 0 0 0
-1 0 2 0 0 0 0 0 0
0 0 0 -2 0 0 0 0 0
charpoly x(x²+1)(x²+9)(x⁴+14x²+29).
Squared frequencies 1,9,7-2sqrt5,7+2sqrt5, all positive and distinct. Rank 8. Negative control single pair B(e0,e1) has charpoly x(x²+1)^4, showing rank alone insufficient. Search over 91 choices of second disjoint basis pair (weight 2, first pair fixed) found no regular spectrum; adding one basis component gave witness. No global inference from that search.

Exact differential of F(s,t,u,v)=B(s,t)+B(u,v) at witness has rank 36 (36x64 matrix of partials). Hence F is locally onto an open neighborhood of M by submersion theorem. Infinitesimal Spin(9) action on ordered quadruple has rank 36 (64x36 matrix with columns stacked Gamma_i Gamma_j actions), so stabilizer is finite. Both ranks computed exactly using SymPy, not float SVD. The calculations were executed in container from the Pauli words; standalone reproduction script hpc_dm_03_gamma9_witness.py preserved alongside this memo (equivalent fixed-witness replay, not the original search script). No kernel checking.

## Topological realization and boundary

Let q be witness quadruple, H its stabilizer, T preimage of output torus. H subset T, finite. F maps Spin(9)/H to Spin(9)/T equivariantly. Both quotient maps from Spin(9) induce isomorphisms on pi3 by long exact sequences (finite H and torus T have zero pi2/pi3). Thus F on this actual ordered quadruple orbit induces an isomorphism on pi3 = Z, not merely an isolated regular output. A generator can be realized by a continuous texture of the quadruple in this orbit, with fixed asymptotic value. It is not a soliton solution. Unrestricted real spinor tuple space is contractible; even the fixed individual-norm product of four S^15 has pi3=0. Protection requires restricted dynamics keeping output regular. Global symmetry assumed, local gauge quotient needs separate analysis.

## Physical-source boundary

Real commuting spinors are auxiliary classical variables here, not actual BFSS fermionic operators or physical spinor fields. Original paired SU(2) BFSS has three adjoint-color components of a 16-spinor, not four independent classical color spinors. No inference of rank8 obstruction for all quantum expectations from classical bilinear minimality. A next route is the actual gauge-contracted Hermitian fermion bivector observable (sum color Majorana bilinears with Gamma_i Gamma_j), subject to physical gauge singlet, state positivity and actual Fock constraints. Ask whether its expectation has regular skew spectrum on a gauge-invariant state, and what dynamical/observable field would carry spatial winding. Fixed Haar-invariant states have zero expectation of a nontrivial spatial bivector by symmetry; must distinguish expectation in an invariant state from covariance of operator family, possible conditioned readouts and noninvariant states. BFSS time-only matrix mechanics does not supply a 3D spatial texture by itself. No dark matter identification, no CI or Lean qualification.
