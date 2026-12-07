# FPQ-1B — all-fiber reconstruction and clutching from the exact Hopf polynomial

Date 2026-12-06 Pacific. **INTERNAL_ANALYTICAL_DERIVATION**, not a new native Lean theorem, no claim of novelty. This is a direct classical calculation from the externally inspected coordinate formula, complementing [FPQ-1](FPQ1_SOURCE_CONVENTION_AND_PARITY_2026_12_06.md) and [HPC-EXOTIC-02](../hopf-persistence/HPC_EXOTIC_SYMMETRY_AND_OCTONION_OBSTRUCTION_2026_12_05.md). It is useful precisely because FPQ-H1's inspected range theorem identifies one special fiber, while arbitrary-fiber and smooth-local-triviality obligations should not be inferred from that theorem alone.

Let A be R,C,H,O, r=1,2,4,8, respectively, with standard positive norm and conjugation. In the ordered PaperLib convention
    P(u,v)=(t,w)=(|u|²-|v|², 2 v conjugate(u)),
with |u|²+|v|²=1. Norm multiplicativity gives t²+|w|²=1. The multiplication is alternative, and q conjugate(q)=1 on the unit sphere; the inverse-property identities (xq)conjugate(q)=x and (x conjugate(q))q=x follow by alternativity because conjugate(q) is in span(1,q). No reassociation of arbitrary triple products is allowed.

## Two smooth charts

On U_N={t>-1} in S^r, set a=sqrt((1+t)/2). Define
    F_N((t,w),q)=(a q,(w q)/(2a)), |q|=1.
Then |a q|²=(1+t)/2 and |w q/(2a)|²=(1-t)/2, and 2v conjugate(u)=(w q)conjugate(q)=w. Inverse on the full preimage is ((t,w),u/a): from w=2v conjugate(u)=2a v conjugate(q) multiply on the right by q. Thus F_N is a bijection with explicitly smooth inverse (positive a, polynomial operations). On U_S={t<1}, b=sqrt((1-t)/2) and
    F_S((t,w),q)=((conjugate(w) q)/(2b),b q).
The conjugated mixed equation 2u conjugate(v)=conjugate(w) proves the corresponding identities; the inverse is ((t,w),v/b). Smoothness here is ordinary sphere manifold smoothness, with no appeal to the uncompiled PaperLib section theorem.

Both charts preserve P exactly, so all fibers are smoothly S^(r-1). On the overlap, the transition is
    q_S = (w q_N)/(2ab) = (w/|w|) q_N.
This is a real-linear isometry L_z for unit z=w/|w|. It produces the rank-r real vector bundle with that transition and P as its unit sphere bundle. It is not a claim that L_z forms a group representation for octonions. Compose the FPQ-1 source coordinate isometries for the analogous original-Gamma9 analytical map, conditional on the inherited source polynomial crosswalk; not a new native equivalence.

## Charge and all four cases

The restriction of the overlap transition to t=0 is the clutching map z -> L_z. For r>=2, S^(r-1) is connected and L_1=id, so every L_z is orientation-preserving. The Euler obstruction of the resulting oriented rank-r bundle is the degree of the clutching map evaluated on a fixed unit vector (up to the conventional orientation sign). Evaluating at 1 gives z -> z, hence absolute Euler number 1. This invokes the classical Euler obstruction/clutching characterization, not a Lean-certified characteristic class calculation; an oriented comparison still must track FPQ-1 determinants. For r=1, the transition on the two equatorial points is +1 and -1; the line bundle is nonorientable with nonzero first Stiefel-Whitney class. Its unit sphere bundle is the connected double cover S1 -> RP1 ≅ S1. No global continuous section exists in any case (for r>=2 by nonzero Euler class, for r=1 by nontrivial double cover).

For R,C,H the simultaneous unit right multiplication (u,v) -> (u q,v q) preserves P by associativity and gives the standard principal group fibers. For O the same formula is NOT generally fiber-preserving. Exact counterexample in the inspected Fano convention: u=e1/sqrt(2), v=e2/sqrt(2), q=e4. Before multiplying, t=0 and w=e3. After simultaneous right multiplication, u'=e5/sqrt(2), v'=e6/sqrt(2), and w'= -e3. Indeed cycles 145,246,365 give the products; norm unchanged, base changed. This is an algebraic negative control, not a classification of possible exotic actions. It blocks the naive principal-S7 analogy, in agreement with HPC-EXOTIC-02. The correct local chart fiber coordinate is still the full S7.

## Application boundaries

This direct construction offers a small donor-independent route to the all-fiber chart and clutching geometry on the original coordinate carrier, useful if native PaperLib import is incompatible. It preserves all four classical cases, provides local frame transitions for ART/HPC, and gives an independent route to the non-splitting Euler obstruction already recorded in HPC-EXOTIC-02. No new physical observable, arbitrary-state persistence, global charge conservation, signed characteristic-class equivalence, smooth exotic classification, or zero-mode conclusion follows.

Next native work requires explicit original source map identification and chart-level independent consumers; do not skip those gates. No main modification or native CI activation.
