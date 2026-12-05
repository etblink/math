# AH4-C1 — Separate parity-resolved Shimura lifts, exact height formulas and asymptotic type laws

Date 2026-12-04 Pacific. Baseline 800e8287963a17a7ebdf3b5619581d989f4f29b8 (AH4-C0). Source Gamma9 blob b9b8192055c70f0d001d7982669b9823c55562ed from AH2/AH4-B. Status: internal analytical derivations using classical theta/extended Shimura theory and bounded exact replay, conditional on inherited source-specific type identification (AH2/AH4-A/B pending independent audit). No new Lean theorem, no claim of novelty, no physical arithmetic transfer. External RH/Dirichlet GRH dependency used only in section 5. All previous artifacts preserved.

## 1. Five lifts at weight eight, level at most four

Put q0=exp(2 pi i z), theta(z)=sum_{n in Z} q0^(n^2), E(z)=theta(4z), O(z)=theta(z)-theta(4z). For w=1,4,5,8,9 set G_w=O^w E^(9-w), and R_w(h)=[q0^(h^2)]G_w. These are the specified-support counts of AH4-B. Both E and O are weight 1/2 forms on Gamma0(16) with the usual theta multiplier and trivial Dirichlet character: the square dilation by 4 raises level from 4 to 16 and has trivial character on odd units. Equivalently for gamma=(a,b;c,d) in Gamma0(16), the conjugated matrix (a,4b;c/4,d) belongs to Gamma0(4), and (4/d)=1, so both theta functions have the same automorphy. Holomorphy at cusps follows by the usual theta dilation result. Thus G_w belongs to M_(9/2)(16,1).

Use the extended, noncuspidal Shimura lifting theorem, not the cusp-only theorem: S. Tsuyumine, On Shimura lifting of modular forms, Tsukuba J. Math. 23 (1999), 465–483, Theorem 2 (k>2), author-uploaded text https://www.researchgate.net/publication/50887374_On_Shimura_lifting_of_modular_forms . With k=4, level N=16, t=1 and principal character mod 16, the lift is in M_8(Gamma0(8),1). Its positive coefficients are
 S_w(n)=sum_{d|n, d odd} d^3 R_w(n/d).
The odd restriction is essential; the character is the principal character of level 16, not the everywhere-one arithmetic function. No assumption that G_w is cuspidal. The classical extended theorem supplies modularity, not the particular coefficients below.

Let E8mod(z)=1+480 sum sigma_7(n) q0^n and f(z)=eta(z)^8 eta(2z)^8, normalized level-2 weight-8 newform 2.8.a.a, https://www.lmfdb.org/ModularForm/GL2/Q/holomorphic/2/8/a/a/ . Define modular forms
 J=(E8mod(z)-129 E8mod(2z)+128 E8mod(4z))/4080,
 K=(8/255)(E8mod(2z)-E8mod(4z)),
 F=f(z)+8 f(2z).
Then the exact lifts are:
 Sh_1 G_1=J+(32/17)F,
 Sh_1 G_4=K+(16/17)f(2z),
 Sh_1 G_5=J-(2/17)F,
 Sh_1 G_8=K-(256/17)f(2z),
 Sh_1 G_9=2J-(4/17)F.
All lie in the smaller space M_8(Gamma0(4)). No new level-8 cusp forms needed for this family.

Proof: initial exact linear algebra on coefficient expansions suggested the identities. Independently compute all positive coefficients n=1..16 using integer parity-theta convolution and the divisor convolution defining S_w, and compare after multiplying by 17:
 let a=sigma_7(n), b=sigma_7(n/2), c=sigma_7(n/4) (zero for nonpositive or nonintegral arguments), g=a_f(n), j=a_f(n/2), H=2(a-129b+128c).
 17 S_1=H+32(g+8j)
 17 S_4=256(b-c)+16j
 17 S_5=H-2(g+8j)
 17 S_8=256(b-c)-256j
 17 S_9=2[H-2(g+8j)].
The finite input is printed by the committed replay; it is not a fit used as a proof of infinitely many coefficients. To avoid any uncertainty about normalization of the constant coefficient of the extended lift, let D be the difference of a lift and its proposed modular expression, a form of weight 8 on Gamma0(8). Its positive coefficients through 16 vanish. Then D(z)-D(2z) lies in M_8(Gamma0(16)), has zero constant and vanishes through coefficient 16. The index of Gamma0(16) is 24, so the weight-8 valence/Sturm bound is 16. Hence D(z)=D(2z) identically. Its positive coefficients all vanish by recursion, making D constant; no nonzero constant is a modular form of positive weight for Gamma0(8). Thus D=0 including its constant. This is a finite certificate plus a classical analytic theorem, rather than assuming a constant convention or a level drop. See Sturm bound https://www.lmfdb.org/knowledge/show/cmf.sturm_bound .

## 2. Exact primitive square-index Dirichlet series

Write zeta_o(s)=(1-2^(-s))zeta(s) and L_o(f,s)=(1+8*2^(-s)) L(f,s), since a_f(2)=-8 and the newform local factor at 2 is (1+8*2^(-s))^(-1). Put
 U(s)=zeta_o(s-7)/zeta_o(s-3),
 V(s)=L_o(f,s)/(zeta_o(s) zeta_o(s-3)).
Both supported on odd integers. Write P_w(s)=sum_{h>=1} P_w(h) h^(-s) with P_w(h) the primitive per-support count. In Re(s)>8 use the Shimura divisor formula and AH4-B's odd-divisor Mobius inversion: Dirichlet series of S_w equals zeta_o(s-3) times that of R_w; series of P_w is series of R_w divided by zeta_o(s). Thus exactly, with x=2^(-s),
 17 P_1(s)=2U(s)+32V(s),
 17 P_5(s)=2U(s)-2V(s),
 P_9(s)=2P_5(s),
 17 P_4(s)=256 x U(s)/(1-128x)+16 x V(s)/(1+8x),
 17 P_8(s)=256 x U(s)/(1-128x)-256 x V(s)/(1+8x).
The ratios with 1-128x and 1+8x should be read by cancellation using the original zeta and L factors (in particular no artificial line of poles at Re(s)=7). These are explicit continuations of all five series; substituting AH4-B's A,B,D,C,F linear combinations gives the separate type-height series. This establishes the individual analytic continuation missing from AH4-B. The only global families are the same Eisenstein and cuspidal contributions, with different dyadic factors. No new independent zero condition on the ordinary zeta function follows.

## 3. Pointwise height law and intrinsic parity contrast

Let u(m),v(m) be the Dirichlet coefficients of U,V, respectively. They are multiplicative on odd integers:
 u(m)=m^7 product_{p|m}(1-p^(-4)), including u(1)=1,
 v(m)=sum_{abc=m} a_f(a) mu(b) mu(c) c^3, including v(1)=1.
Indeed the first is convolution id^7 * (mu id^3) on odd integers. The second follows from the reciprocal zeta series; at odd primes the newform coefficients are multiplicative. For h=2^e m, m odd, the complete exact formulas are
 e=0: P1=(2u+32v)/17, P5=(2u-2v)/17, P9=2P5, P4=P8=0.
 e>=1: let T=256*128^(e-1)u and B=(-8)^(e-1)v; P4=(T+16B)/17, P8=(T-256B)/17, P1=P5=P9=0.
All u,v arguments are m. The formula follows by geometric-series expansion of the dyadic factors (absolutely in Re(s)>8). It gives every primitive height count without enumerating 9D lattice points.

Exact contrasts P1(m)-P5(m)=2v(m) and P4(2^e m)-P8(2^e m)=16(-8)^(e-1)v(m) isolate the cusp fluctuation, not just the weighted incidence combination. Thus the Dirichlet series of the odd-height contrast is 2V(s). In 0<Re(s)<1, by AH4-B's functional equation argument L(f,s) is nonzero, as are 1+8x, 1-x, 1-8x and zeta(s-3) (their possible local-factor zeros lie on Re=3 or 0). Consequently the critical-strip poles of this contrast coincide, with multiplicity, with the zeros of zeta(s). This is a second, simpler arithmetic pole correspondence, using specified-support primitive counts alone. It is not a new proof of RH or a claim that every L-function satisfies GRH.

## 4. Height-specific type populations (no RH dependency)

Let total N(h)=A+B+D+C+F in the AH4-B notation, and combine cubic scale classes A+B for the type Z8. For odd h=m the type vector (Z8,D8,D4+D4,E8) is
 (9P1+56P5,2P5,14P5,56P5).
For even h=2^e m it is
 (56P4+8P8,P8,14P4,56P4).
The exact P formulas give asymptotic type proportions as h tends to infinity separately by parity:
 odd: (65,2,14,56)/137;
 even: (64,1,14,56)/135.
Moreover the error is O_epsilon(h^(-7/2+epsilon)) in each component for any 0<epsilon<7/2, uniform in e. Proof: Deligne's newform bound |a_f(n)|<=tau(n)n^(7/2) implies |v(m)|<=tau_4(m)m^(7/2) (sum tau(a) over abc=m). u(m)>=m^7/zeta(4). Thus |v/u|<<_epsilon m^(-7/2+epsilon). For e>=1 the relative cusp size contains the additional factor (8/128)^(e-1)=16^(-(e-1)), giving the claimed uniform height decay. Normalize the type vector by its total, whose leading positive coefficient is nonzero; finitely many small heights may be absorbed into the constant. This does not depend on RH; it uses classical Ramanujan-Petersson for the weight-8 cusp form. See https://link.springer.com/article/10.1007/s12188-026-00303-4 for the cited coefficient bound. The ratio E8=4(D4+D4) stays exact. No physical distribution or selection of an integral lattice is inferred.

## 5. Smoothed unweighted populations (external RH dependency)

Apply AH4-C0's Mellin contour argument to the explicit separate series above, now with *unweighted* type counts (not W's weighted coefficients). Use the externally verified RH theorem as in C0. For fixed smooth compactly supported phi on (0,infinity), Mellin transform Phi(s), and fixed epsilon>0, the only pole in Re(s)>7/2 is at 8 from the Eisenstein sector. After canceling dyadic factors, all other denominators are zeta(s), zeta(s-3) and finite local factors with zeros on Re<=3. Each series has polynomial growth on the contour by C0. The residue of U at 8 is 16/(31 zeta(5)); P1,P4,P5,P8 each have residue r0=32/(527 zeta(5)); P9 residue is 2r0. Therefore
 sum_{h>=1} (N_Z8(h),N_D8(h),N_D4+D4(h),N_E8(h)) phi(h/X)
 = r0 (129,3,28,112) Phi(8) X^8 + O_{phi,epsilon}(X^(7/2+epsilon))
 componentwise.
Total main constant 512/(31 zeta(5)), times Phi(8) X^8. For nonnegative nonzero phi the limiting smoothed proportions are (129,3,28,112)/272. This is different from the odd/even fixed-height limits because the smoothing includes both parities and the total height populations. No unsmoothed error term at this exponent is claimed. The proof uses externally verified RH, not independent internal qualification; no GRH for the cusp form is required.

## 6. Replay, scope and next milestone

Executed exact JS replay c03086a9ff2396ee3a3205d5cd11f8ee82d97b4a, ah4c1_shimura_height_replay.js. 872/872 assertions: 320 lift coefficients, 320 primitive formulas, 192 relations/contrasts, 40 multiplicativity checks for selected coprime odd factorizations. Heights 1..64, squared norms through 4096. Source-independent parity theta convolution uses coordinate counts and BigInt arithmetic; formula side uses eta product, divisor sums and exact Dirichlet convolution, not fitted values. Separate initial local Python exact linear solve on heights 1..48 found a solution within Eisenstein shifts and oldforms from level 2; no additional basis required. That exploratory computation motivated the finite Sturm certificate; the executed preserved JS audit is the qualification evidence. Theorem relies on Tsuyumine's full-space lift (not a false assumption that G_w is cuspidal) and Sturm/valence, and on the earlier type/scale argument for interpreting counts as source Hopf lattices. No reuse of unqualified external code: verified RH imported only as an analytical dependency; no Lean toolchain change.

AH4-C1 analytical derivation complete internally for resolved height series and distributions, subject to independent review of classical normalization and inherited AH2/AH4-B premises. The appropriate next step is a source-exact marked harmonic theta correspondence: choose nonconstant harmonic polynomials on the base or spinor space, form their parity-resolved theta series, and distinguish genuine angular/marked data from the scalar type frequencies. Scalar classification is now exhausted for these five functions. Test the first surviving degree (degree two on the base, degree four on spinors) against signed-permutation and exchange controls; avoid conflating this with the external proof's bosonic Fock dual pair or a physical selection mechanism. The AH5 continuous-readout obstruction remains unchanged. No changes to main, no Lean modifications or CI dispatch.
