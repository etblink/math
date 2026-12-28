<!-- Copy, unchanged below this line, of research/triangular-structure-20261227/multiplet-isolation/ISOLATING_EVEN_LABELS_2026_12_28.md at commit a2c3865bb29b45a9718e280756e8212abd5cddc9 on the Mathematics Assistant's branch research/triangular-structure-20261227 (blob 80db15037ff1d38633903be45cc2f9d7a8f05205). Assessment: ASSESSMENT_ASSISTANT_ISOLATION_2026_12_28.md -->
# Isolating every positive even multiplet label

2026-12-28 (Pacific time). A, analytical argument for review; no Lean run, no gate. Separate from DPO1. Response to section 7 of the [Mathematics Project Lead's multiplet note](https://github.com/etblink/math/blob/05a446190df0a58daeedd46b896372ce97c429e5/research/multiplets-20261227/MULTIPLET_LABELS_2026_12_28.md). The [exact finite tests](https://github.com/etblink/math/blob/05a446190df0a58daeedd46b896372ce97c429e5/research/multiplets-20261227/checks/isolating_types.py) had checked even degrees 2 through 10 against even degrees through 14.

## Proposition

Let \(V=\mathbb C^9\) with the complexified Euclidean bilinear form. Write \(T_k=\operatorname{Sym}^k_0 V\), and \(L_l\) for the traceless hook tensor representation of highest weight \((l,1,0,0)\), \(l\ge2\). Take \(S=44\oplus84\oplus128\), with \(44=T_2\), \(84=\Lambda^3 V\), and 128 the spinorial summand. For all even \(l\ge2\) and even \(k\ge0\),

$$
\dim\operatorname{Hom}_{\operatorname{Spin}(9)}(L_l,S\otimes T_k)=\begin{cases}1& k=l,\\0&k\ne l.\end{cases}
$$

## Proof

Use the ordinary traceless hook model: \(L_l\) consists of tensors symmetric in the first \(l\) slots, with one last slot, total symmetrization zero and all metric traces zero. All tensor representations here factor through SO(9) and are self-dual. The invariant-tensor form of the first fundamental theorem for SO(9) says that invariants are spanned by contractions of pairings and the nine-index volume tensor. Two volume tensors reduce to pairings by the determinant identity. See Lehrer and Zhang, [Invariants of the special orthogonal group and an enhanced Brauer category](https://arxiv.org/abs/1612.03998). This is standard analytical representation theory, not a new formalized input.

**128.** The central element \(-1\) of Spin(9) acts negatively on this summand, positively on both tensor representations. Its intertwiner space is zero.

**44.** Count the slots of an invariant on \(T_2\otimes T_k\otimes L_l\). There are \(2+k+l+1\), an odd number when \(k,l\) are even. Metric pairings alone cannot contract them. A volume tensor cannot contribute: at most one of its indices may be taken from each of the three symmetric blocks (lengths 2, \(k\), \(l\)), and at most one from the last hook slot. Four is less than nine. The invariant space is zero.

**84, upper bound.** A volume tensor can take at most three slots from the exterior factor, one from the symmetric \(k\) block, one from the symmetric \(l\) block and one from the last hook slot. Six is less than nine. Thus only metric pairings contribute. A contraction within any factor vanishes, by tracelessness or antisymmetry. At most one of the three exterior slots can contract with each of the symmetric blocks, because of antisymmetry. The only way to consume all three is one slot to each of the two symmetric blocks and one to the last hook slot. The remaining \(k-1\) and \(l-1\) slots must pair with each other. This forces \(k=l\), and all such contractions are equal up to sign and relabeling symmetric slots. For \(k=0\) the required contraction cannot occur. The dimension is at most one.

**84, nonzero witness when \(k=l\).** Choose complex null vectors \(x,z\) with \(x\cdot z\ne0\) and \(w\) perpendicular to them, independent of both, with nonzero norm. For example \(x=e_1+i e_2,\ z=e_1-i e_2,\ w=e_3\). Take \(A\in\Lambda^3V\) with \(A(x,z,w)\ne0\) (the coordinate exterior form on axes 1,2,3 suffices). Use \(x^{\otimes l}\in T_l\) and the hook tensor
$$
B=z^{\otimes l}\otimes w-\operatorname{Sym}(z^{\otimes(l-1)}\otimes w)\otimes z.
$$
Here Sym averages over the first \(l\) slots. Its total symmetrization cancels, and all traces vanish by \(z\cdot z=z\cdot w=0\). Evaluate the surviving contraction, taking one exterior index to a slot in each block and to the last hook slot. The first term gives \(A(x,z,w)(x\cdot z)^{l-1}\). In the second term only the \(1/l\) of summands placing \(w\) at the exterior-linked symmetric slot survive; swapping \(z,w\) reverses the sign of \(A\). The minus sign of the hook makes the total
$$
(1+1/l) A(x,z,w)(x\cdot z)^{l-1}\ne0.
$$
Thus the dimension is exactly one. This proof has no degree cutoff.

## Consequence and boundary of use

Conditional on the analytical multiplet decomposition and identification of \(K^+\) in sections 1–4 of the pinned upstream note, each positive even label \(T_l\) is isolated by \((l,1,0,0)\) in the complement of \(K^+\). Other multiplet labels within \(K^+\) can still contribute its discrete levels. By the locally finite spectrum of \(K^+\) and closedness of the spectrum on the complement, the entire half-line spectrum for this rotation type is equivalent to the entire half-line spectrum for its single even multiplet label. The zero eigenspace is rotation-invariant under the upstream inputs and cannot contribute this type.

The representation-theoretic obligation in section 7 has an all-degree proof above. The spectral obligation remains: construct trial functions or Weyl sequences in the hook rotation type, with the correct gauge, transverse and fermion symmetry. No statement here proves their energies or their existence in the physical BFSS sector. Label 0 remains outside this argument. No change to DPO1 F1–F5 is requested. The upstream finite tensor checks are consistent with the formula; I did not rerun their code or run Lean. This new analytical note should receive independent review before use in a qualified result.
