# Fixed52 source review of the weighted charge norm

November 29, 2026 Pacific. Source baseline ea1a7233dda0f878d8bf289bc9359badfb136b61. This review rederives the weighted form, traces the ordered section coefficients to the executed code, and checks the weighted-graph step from the literal trial's stated smoothness and gauge equivariance. The fixed52 endpoint remains **AUDITED_COMPUTER_ASSISTED_ARGUMENT**. The scalar integral still uses the archived occupation contractions and their global polynomial identification.

## Source charge and integration by parts

Write $t_{\beta a}=\sqrt 2\,\theta_{\beta a}$, so these generators square to $1$. In [Core.lean](../../../../../lean/OAI/MathematicalPhysics/BFSS/Core.lean), the derivative coefficient is $-i$, and the potential term is a sum over ordered spatial pairs with factor $1/2$. The [paired algebra data](../../../../../lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/OperatorDependencies/SU2BFSSG1APairedThetaProbe.lean) use the original gamma matrices and normalized Pauli colors. The [Pauli color computation](../../../../../lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/SU2ColorCrossProbe.lean) gives $+\sqrt 2\,\epsilon_{abc}$. For unequal spatial indices the antisymmetrized gamma product is $\gamma_i\gamma_j$. The two reverse-order contributions agree because both that product and the color cross product change sign. With $d=(a,i)$ the resulting literal charge is

$$
Q_\alpha=-\frac{i}{\sqrt2}\sum_d T_{\alpha d}\partial_d+B_\alpha,\qquad
T_{\alpha,(a,i)}=\sum_\beta(\gamma_i)_{\alpha\beta}t_{\beta a},\qquad
B_\alpha=\sum_{j<k,a,\beta}
(\gamma_j\gamma_k)_{\alpha\beta}(X_j\times X_k)_a t_{\beta a}.
$$

Put $A_{de}=\sum_\alpha T_{\alpha d}T_{\alpha e}$ and $C_d=\sum_\alpha T_{\alpha d}B_\alpha$. CAR and the Clifford traces give $A_{de}+A_{ed}=32\delta_{de}$, $\sum_\alpha B_\alpha^2=16u$ for $u=e_2(XX^\mathsf{T})$, and $C_d^\dagger=-C_d$. In the divergence of $C$, differentiation hits the two slots of $X_j\times X_k$. When the derivative hits the second slot, the reversed color sign cancels $\gamma_k\gamma_j\gamma_k=-\gamma_j$. Each remaining spatial index has eight partners. The sum over the other two colors gives $-2t_{\beta,c+1}t_{\gamma,c+2}$ after contraction with the symmetric gamma matrix. Thus $\sum_d\partial_d C_d=16iZ$ with the frozen $Z=i\sum_{i,c,\beta,\gamma}X_{ci}(\gamma_i)_{\beta\gamma}t_{\beta,c+1}t_{\gamma,c+2}$. A fresh run of the [pinned Clifford polynomial audit](../../bfss-charge-symbolic/audit.py) reproduced its [exact result](../../bfss-charge-symbolic/results.json) byte for byte. It checked all 729 kinetic blocks, 729 symmetry identities and 27 cross anticommutators, among its other checks.

Use the inner product conjugate-linear in its first slot, and integrate its real part. The kinetic term before integration by parts is $\frac1{32}\sum_{d,e}\langle\partial_d\psi,A_{de}\partial_e\psi\rangle$. The Hessian contraction of the off-diagonal part vanishes by antisymmetry, leaving the derivative of the weight with a minus sign. For the mixed term, skew-adjointness gives

$$
2\operatorname{Re}\bigl(i\langle\partial_d\psi,C_d\psi\rangle\bigr)
=\operatorname{Re}\bigl(i\partial_d\langle\psi,C_d\psi\rangle
           -i\langle\psi,(\partial_d C_d)\psi\rangle\bigr).
$$

The coefficient of the right-hand side in the normalized charge sum is $1/(16\sqrt2)$. The divergence $16iZ$ therefore contributes $+Y=Z/\sqrt2$. With Gaussian decay, integration by parts for $W=1$ and $W=s=r^2$ gives

$$
\begin{aligned}
\frac1{16}\sum_\alpha\|\sqrt W Q_\alpha\psi\|^2
={}&\int W\left(\tfrac12\|\nabla\psi\|^2+
   \operatorname{Re}\langle\psi,(u+Y)\psi\rangle\right)\\
&-\tfrac1{32}\operatorname{Re}\int
  \sum_{d\ne e}(\partial_d W)\langle\psi,A_{de}\partial_e\psi\rangle\\
&-\tfrac1{16\sqrt2}\operatorname{Re}\int
  i\sum_d(\partial_d W)\langle\psi,C_d\psi\rangle .
\end{aligned}
$$

For $W=1$ the last two terms vanish. For $W=s$ they become $-\frac1{16}\operatorname{Re}\sum_e\langle\psi,B2_e\partial_e\psi\rangle$ and $-\frac1{8\sqrt2}\operatorname{Re}\langle\psi,CV\psi\rangle$ under the integral, where $B2_e=\sum_{d\ne e}X_d A_{de}$ and $CV=i\sum_d X_d C_d$.

## Ordered section coefficients

For a left section with polynomial $P_\ell$ and Gaussian matrix $L$, and a right section with $P_r$ and matrix $R$, the stripped right gradient is $\partial_{bi}P_r-(RX)_{bi}P_r$. The left gradient has the corresponding $L$. In the table, a width-matrix contraction includes the indicated sum over color.

| Quantity in the integrator | Factor and source of the term |
|---|---|
| `tau` | $+1/2$ from the product of polynomial derivatives. |
| `mass` with `BA` | $+1/2$ from the product of both profile derivatives, giving $\operatorname{tr}(RLXX^\mathsf T)$. |
| `nu` | $-1/2$ on the forward pair with $L$, and $-1/2$ on the reverse pair with $R$. A forward record has the derivative on the right polynomial. |
| `mass` with $u$ and `y` | $+1$ for each potential contribution. These terms and the ordinary gradient terms are used in $E_0$ and multiplied by $s$ in $E_s$. |
| `beta` | $-1/8$ in $E_s$ from $-\frac12\operatorname{Re}\langle B2_e P_\ell,\partial_eP_r\rangle=\frac12\operatorname{Re}\langle P_\ell,B2_e\partial_eP_r\rangle$. |
| `t` | $+1/8$ in $E_s$, contracted with the **right** matrix $R$. The sign comes from differentiating the right Gaussian inside the negative $B2$ contribution. |
| `v` | $-1/8$ in $E_s$ because the stored insertion is $CV/\sqrt2$. |

[Section construction](full_sections.py) computes the indicated ordered `nu`, `beta`, and `t` inputs. In the integer grouping, a homogeneous section of degree $D$ has denominator $330\cdot16\sqrt{8072064}\,(\sqrt2)^{D\bmod 2}$. The two odd sections give an extra $2$ in a pair. The nonzero odd-insertion records `y` and `v` pair opposite parities and have the extra $1/\sqrt2$ from the operator, again giving a divisor $2$. The [grouped integrator](integrate_grouped_sections.mjs) applies the table and adds the three weight-derivative corrections only to the $W=s$ total. Its common Gaussian scale cancels in the ratio. The two literal profiles share the same $b=29/20$, so their common amplitude convention also cancels. [Frozen manifest](../LITERAL_FIXED52_TRIAL_001.json)

Run `python3 audit_weighted_pair_coefficients.py` for the [exact ordered-pair control](audit_weighted_pair_coefficients.py) checks direct differentiation against that decomposition in both orders of a synthetic pair with distinct, nondiagonal profiles. The weighted values were $9633/16$ and $10717/16$. All seven deliberate changes produced nonzero residuals in each order, including swapped profile assignments for `nu` and `t`, reversed `beta` and `v`, omitted `t`, reapplying $s$ to the corrections, and using $\delta$ in place of $\delta^2$. The fixture tests the bookkeeping on ordered terms. Repeated execution reproduced output Git blob `ca32578d38d3986984efe1a0a666cf657a2e2b8e`.

## Original weighted graph and result

Use the literal trial from the [admissibility audit](../LITERAL_FIXED52_WEIGHTED_ADMISSIBILITY_2026_11_28.md). Each Gaussian matrix is bounded below by $(29/20)I$. Differentiation under the sphere average preserves polynomial times Gaussian decay, so the literal derivative and potential outputs are in weighted $L^2$. Multiply by a smooth radial cutoff $\chi_R$ that equals one on the ball of radius $R$ and is supported in the ball of radius $2R$. Radiality preserves the trial's gauge equivariance. On the cutoff annulus the product $w_\delta|\nabla\chi_R|$ is uniformly bounded for $R\ge1$. The weighted charge product-rule error tends to zero with the $L^2$ tail. The cutoff sequence therefore identifies the closed physical charge outputs by their common literal-core closure. The [native charge-form adapter](../../../../../lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/BFSSCSQF1OriginalNativeChargeForm.lean) identifies those coordinates in the original charge column. The [weighted graph definition and uniqueness](../../../../../lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/P3AuxRADC3OriginalPhysicalWeightedChargeGraph.lean) identify its output as $z=(w_\delta Q_\alpha\psi)_\alpha$, since the reciprocal multiplier takes $z$ back to the unweighted column.

The cutoff argument explicitly uses the stated gauge equivariance of the literal trial. Together with the coefficient trace, it gives the following equality provided the recovered contraction polynomials agree with the literal trial:

$$
\frac{E_s+E_0/16}{M}
=\frac{\|z\|^2}{16\|\psi_{\mathrm{raw}}\|^2},
\qquad \psi=\psi_{\mathrm{raw}}\ \text{in the definition of }z.
$$

The component review found matching signs, factors and weight conventions. The remaining independent check at this junction is that the recovered global contraction polynomials are exactly those of the literal trial. Prioritize the ordered H3 source binding and the equivariant extension from the diagonal fixtures before treating the numerical value as independently verified on the original carrier. Compact-flow reducing-space covariance and the individual Hardy estimate remain separate conditions of the endpoint. [Premise map and replay](FIXED52_PREMISE_MAP_AND_REPLAY_2026_11_29.md)
