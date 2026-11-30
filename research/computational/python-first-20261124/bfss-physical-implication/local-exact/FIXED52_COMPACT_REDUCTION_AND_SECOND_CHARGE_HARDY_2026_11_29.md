# Compact projection and second-charge Hardy on the original domain

November 29, 2026 Pacific. Reviewed baseline af80f3975d6db556c0f5a44c1db96a3e5830461b. This is an analytical review from the original source contracts. It checks the reducing projection and individual Hardy premises used by the literal fixed52 argument. The endpoint remains **AUDITED_COMPUTER_ASSISTED_ARGUMENT**.

## From the literal rotation to the original closed Hamiltonian

Let $P$ denote the original paired physical Hilbert space, $H$ the original normalized Hamiltonian, $Q_a$ its closed individual charges and $E=D(Q_a)=D(H^{1/2})$ their common form domain. The [literal smooth-core closure](../../../../../lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/BFSSNAG3OriginalIndividualCoreClosure.lean) and [common natural square receipt](../CSQF2_R1_GREEN_QUALIFIED_2026_11_27.md) supply a common core and the domain and action of $Q_a^2=H$. The [normalized pairing](../../../../../lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/BFSSCSQF1OriginalNativeChargeForm.lean) identifies $h(u,v)=\langle Q_a u,Q_a v\rangle$ with the averaged sixteen-charge form.

For a spatial plane, use the orbital generator $B=E_{rs}-E_{sr}$, the spinor generator $A=\gamma_r\gamma_s/2$ and the [original skew-adjoint Fock generator](../../../../../lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/P3M4LB1SOriginalSource48SkewMatrixFockBivector.lean) $K$ for the color-repeated coefficient $A$. The [original gamma commutators](../../../../../lean/OAI/MathematicalPhysics/BFSS/SpinPlaneCovariance.lean) and the [original Fock Majorana commutator](../../../../../lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/P3M4LB1C1OriginalSource48SkewKMajoranaCovariance.lean) give the finite conjugation identities by differentiating matrix exponentials. For example, $e^{tK}\Gamma_p e^{-tK}$ and $\sum_q(e^{t\bar A})_{qp}\Gamma_q$ solve the same finite linear ODE with the same initial value. Here $\bar A$ is the coefficient repeated on the three colors and $\Gamma=\sqrt2\,\theta$. This uses the literal finite carrier for each exponential. The closure $G$ of products of the triples $(O,S,V)=(e^{tB},e^{tA},e^{tK})$ in the orthogonal and unitary matrix groups is compact, and the conjugation identities pass to this closure.

In the color-by-space row convention $W(O,S,V)u(X)=V u(XO)$. Both $X_{ai}$ and $\partial_{ia}$ conjugate with the coefficient $O_{ji}$ for output axis $j$. The identity $\sum_i O_{ji}\gamma_i S^\mathsf T=S^\mathsf T\gamma_j$ checks the orientation of the kinetic term. Applying the two-index version to the antisymmetrized gamma products checks the potential term with its original factor. The color-contracted spin generator commutes with the original fiber gauge action, because the two repeated color indices contract against an orthogonal color matrix and its transpose. The spatial pullback commutes with the bosonic color action. Thus $W$ preserves the original physical equalizer and its smooth invariant core. [Gauge source](../../../../../lean/OAI/MathematicalPhysics/BFSS/GaugeCore.lean) · [Charge source](../../../../../lean/OAI/MathematicalPhysics/BFSS/Core.lean) · [Compact-flow source derivation](../COMPACT_FLOW_COLUMN_HARDY_SOURCE_AUDIT_2026_11_28.md)

On that core $W Q_a W^{-1}=\sum_b S_{ba}Q_b$. Approximating in the common form norm and applying closedness of each $Q_b$ extends $Q_aWu=\sum_b S_{ab}WQ_bu$ to $E$. Applying the inverse gives $WE=E$, and orthogonal mixing gives form invariance. Now take $u\in D(H)$ and $v\in E$. Then

$
\langle Q_a v,Q_a W u\rangle
=h(W^{-1}v,u)=\langle W^{-1}v,Hu\rangle=\langle v,W Hu\rangle .
$

Self-adjointness of $Q_a$ puts $Q_a W u$ in $D(Q_a)$ with second output $W Hu$. The natural-square theorem now gives $Wu\in D(H)$ and $HWu=WHu$. This uses the actual second-charge domain.

Write $\Pi u=\int_G W(g)u\,dg$ for normalized Haar averaging. Unitarity and Haar invariance give its orthogonal projection onto $P^G$, including $\Pi^*=\Pi$ by inversion. For $u\in D(H)$ the map $g\mapsto(W(g)u,W(g)Hu)$ is continuous into the graph of $H$. Strong $L^2$ continuity follows from smooth compact sections, density and unitarity. Closedness of the graph makes its integral a graph element. Consequently

$
\Pi D(H)\subseteq D(H),\qquad H\Pi u=\Pi Hu .
$

The orthogonal projection is contractive and fixes a vector exactly when the compact action fixes it. These are the reducing-map hypotheses in [RD1A](../../../../../lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/BFSSRD1AOriginalWeightedRange.lean).

## Hardy on the original spinor columns

Consider a column map $T:\mathbb C^{16}\to E$ with $W(g)T=TS(g)$. Approximate its sixteen columns in the common form norm by original invariant-core vectors and average the approximants with $W(g)$ on the left and $S(g)^{-1}$ on the right. The averaged maps converge in the column form norm and satisfy the same intertwining relation. Each averaged core column stays smooth and compactly supported: all rotated supports lie in a common ball, and the derivatives are uniformly bounded there over the compact group. Pointwise gauge equivariance passes through the integral.

Let $f=(r^2+\delta^2)^{-1}$ for $\delta>0$. Compress the $f$-weighted inner product and the charge form by an intertwining column map. They commute with the spin factors of the half-turns, including the eight bivectors $\gamma_i\gamma_8$. [G18B](../../../../../lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/P3AuxHardyG18BComplexStarCommutant.lean) gives scalarity on $\mathbb C^{16}$. Each compressed multiplication by $f^2\sum_a X_{ai}^2$ is scalar for the same reason, and quarter-turns exchange its axes. Each of the nine axis contributions is therefore one ninth of the total. This proves the isotropy used below for the actual intertwining columns.

For the four disjoint planes $(0,1),(2,3),(4,5),(6,7)$, put $P_j=\gamma_{2j}\gamma_{2j+1}$. The four $P_j$ commute and square to $-I$. The product $\prod_j(I-iP_j)/2$ is an orthogonal projector of trace one. Every nonconstant term in the expansion is a product of distinct gammas of even positive length and changes sign under conjugation by one of its factors. Its trace is zero. If $v_+$ is a unit vector in the projector range and $\eta=T v_+$ for a smooth averaged map, differentiation of the four plane flows gives $J\eta=2\eta$. The sign and normalization agree with the [G14 full-core identity](../../../../../lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/P3AuxHardyG14OriginalCoreAnticommutatorCollapse.lean): $-i$ times the orbital derivative and the Fock coefficient $\frac14\sum(\gamma_r\gamma_s)_{\beta d}\theta_{\beta a}\theta_{da}$. The [exact projector check](audit_hardy_spinor_projector.py) confirms trace one and eigenvalue $2$ on the original gamma words. Reversing one plane gives eigenvalue $1$. Running `python3 audit_hardy_spinor_projector.py` from this directory reproduces output blob `0c1fadceeffb5db9b41d6e24dafe8325ed137ebd`.

Set $a=\|\sqrt f\,\eta\|^2$. The qualified [G16 pointwise weights](../../../../../lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/P3AuxHardyG16TauCoefficientJoin.lean) and nine-axis isotropy give $\sum_b\|f\tau_b\eta\|^2\le a/28$. The exact coefficient is $(61-45/9)/1568=1/28$, and $f^2r^2\le f$. The [X0 symbol norm and cutoff rule](../../../../../lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/P3AuxHardyX0OriginalXiNormAndCutoff.lean) give $\sum_b\|f\Xi_b\eta\|^2\le8a$ and the product term $+2i f^2\Xi_b\tau_b$ because $\nabla f=-2 f^2 X$. The [G15 coefficient operators](../../../../../lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/P3AuxHardyG15OriginalTauCoefficientNormReduction.lean) are self-adjoint and hence so is their four-plane sum $\tau_b$. The symbol $\Xi_b$ is self-adjoint by its real theta coefficients. For smooth $\eta$, use the **full** smooth-core symmetry of the source charge to move it across $f\tau_b\eta$. This placement requires a full-core vector, which follows from smoothness and compact support. Real parts and Cauchy–Schwarz give

$
2a\le 8\sqrt{h[\eta]a/28}+2\sqrt{8/28}\,a .
$

Rearrangement gives $a\le\kappa h[\eta]$ with $\kappa=4/(\sqrt7-\sqrt2)^2=(36+8\sqrt{14})/25<66/25$ since $64\cdot14=896<900$. The zero case is immediate. Scalar compression transfers this inequality from $v_+$ to every column of each averaged map. Boundedness of $f$ and convergence in the form norm give the same estimate for the original map.

## Match to the literal second-charge input

For $u\in D(H)$ with $\Pi u=u$, the natural-square identity gives $Q_a u\in E$ and $Q_a(Q_a u)=Hu$. Set $T_u e_a=Q_a u$. Fixedness of $u$ and the verified coefficient $S_{ba}$ give $W(g)T_u=T_uS(g)$. The estimate above therefore applies to each actual second-charge input:

$
\|w_\delta^{-1}Q_a u\|^2\le\kappa\|Hu\|^2,\qquad
w_\delta=\sqrt{r^2+\delta^2}.
$

[RD1B](../../../../../lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/BFSSRD1BOriginalIndividualHardy.lean) is the exact native adapter for these per-charge inequalities. It gives the factor $16$ in the aggregate bound. The [range-duality derivation](RANGE_DUALITY_FIDELITY_AUDIT_2026_11_28.md) then applies the reducing projection and the qualified reciprocal pairing to the fixed, normalized weighted trial. The existing fixed52 strict margin gives the conditional squared kernel-overlap bound of about $0.00444954$.

This reviews both analytical premises on the original closed-domain route. The full result uses the audited literal trial and exact occupation reconstruction, with the finite exponential, graph averaging, and Hardy argument derived analytically. [Fixed52 premise map](FIXED52_PREMISE_MAP_AND_REPLAY_2026_11_29.md) · [Blocked native finite-covariance interface](../G18HB_R6_RED_ARCHITECTURE_STOP_2026_11_29.md)
