# AH4-B — Global marked type-height counting and the Riemann pole correspondence

Date 2026-12-04 Pacific. Baseline b1dab6d22da3201e9c94d1e5e32610ea19cd16c1; source Gamma9 blob b9b8192055c70f0d001d7982669b9823c55562ed. Status: internal analytical derivations, exact finite replay. The type/scale identification inherits AH2 and AH4-A (independent proof audit and novelty review pending). Classical modular form identity proved by Sturm bound. No RH proof, physical arithmetic transfer, Lean qualification or novelty assertion.

## 1. Rational numerator parity is the complete type-scale marker

For b=a/h on S8(Q), h=H(b)>0, a in Z^9, a.a=h^2, gcd(a_1,...,a_9,h)=1, let j be the number of odd entries in a'=a[1:8] (first eight, 1-based). Then exactly five possibilities occur:
- j=0: cubic Z8, squared scale lambda=h.
- j odd: cubic Z8, lambda=2h.
- j=8: D8, lambda=h.
- j=4 and rank A(a') mod 2=2: D4+D4, lambda=h.
- j=4 and rank A(a') mod 2=4: E8, lambda=2h.

Proof: the poles are j=0, h=1. Otherwise choose primitive p/k=a'/(h-a_9) as in AH4-A, with q=p.p and N=q+k^2. The primitive numerator is (2kp,q-k^2)/delta, delta=gcd(N,2kp_1,...,2kp_8,q-k^2). Its odd-prime valuations are those of gcd(k,q). If k odd and q even, v2(delta)=0 and a' is even. If k and q odd, v2(delta)=1, so a' has the binary mask of p, of odd weight. If e=v2(k)>0 and t=v2(q)<=e, v2(delta)=t and a' is even. If t>e>0 then v2(delta)=e+1, so a' has exactly the mask of p, which is nonzero and of weight divisible by four (q=0 mod 4). The source binary replay (AH2-E1) shows rank 1 for the unique weight-8 mask, rank 2 for 14 of the 70 weight-4 masks, and rank 4 for the remaining 56. Equivalently rank-2 weight-four supports are affine planes of the XOR labels (1,3,6,2,4,7,5,0). Apply AH4-A's absolute scale classification. This proves the rule without selecting a preferred continuous direction. The fixed source marking and integral lattice remain part of its premises.

## 2. Exact counts at arbitrary height

Let u be a formal variable, E(u)=sum_{n even}u^(n^2), O(u)=sum_{n odd}u^(n^2). For w in {1,4,5,8,9}, let
 R_w(h)=[u^(h^2)] O(u)^w E(u)^(9-w).
This counts representations with a specified odd support of size w, before primitive filtering. Every common divisor of coordinates is odd since w>0, and divides h. Dividing by any odd divisor preserves parity; consequently the primitive count per specified support is
 P_w(h)=sum_{d|h, d odd} mu(d) R_w(h/d).
Equivalently P_w(h)=R_w(h)-sum_{d|h,d odd,d>1} P_w(h/d). Permutation symmetry makes P_w independent of which support was specified. Mod 4 gives w=1,5,9 for odd h and w=4,8 for even h; w=0 is excluded for primitive numerator (then h even and all entries even). All other w are zero.

Define five height counts A,B,D,C,F in the order (Z8,lambda=h), (Z8,lambda=2h), (D8,lambda=h), (D4+D4,lambda=h), (E8,lambda=2h). Then
 A(h)=P_1(h)
 B(h)=8 P_1(h)+56[P_4(h)+P_5(h)]+8 P_8(h)
 D(h)=P_8(h)+P_9(h)
 C(h)=14[P_4(h)+P_5(h)]
 F(h)=56[P_4(h)+P_5(h).
Proof: count which odd supports include coordinate 9. For w=1 there is one all-even first-eight mask and 8 odd first-eight singleton masks. For w=4,5 there are 70 weight-four first-eight masks (14 rank 2, 56 rank 4) and 56 first-eight odd masks (weight 3 or 5). For w=8 there are one weight-eight and eight weight-seven masks; w=9 is the unique all-odd mask. This accounts for all binomial coefficients choose(9,w). In particular F=4C exactly at every height, not only in a limit. Counts include b and -b separately, consistent with the marked S8 base, not RP8.

First eight height records in order A,B,D,C,F:
1: 2,16,0,0,0.
2: 0,896,0,224,896.
3: 224,16128,512,3584,14336.
4: 0,123904,2048,26880,107520.
5: 8544,584448,18432,129024,516096.
6: 0,2082816,32768,455168,1820672.
7: 98112,6203904,193536,1354752,5419008.
8: 0,15785984,245760,3454976,13819904.

## 3. Global weighted incidence Dirichlet series

For a height count sequence X use X_s=sum_{h>=1} X(h) h^(-s). Define x=2^(-s) and
 W(s)=16(1-2x+16x^2)(A_s+x B_s)+16x(7+8x)D_s+48x(1+4x)C_s+240x^2 F_s.
This is the weighted type-height combination, with the extra scale factor x for B,F. In particular F_s=4C_s simplifies the exceptional pair contribution to 48x(1+24x)C_s. W is not an unweighted point-count series and no Euler product for individual type series is asserted.

The Hopf quadratic map partitions every nonzero vector in Z16 into a unique rational direction. For real sigma>8 the nonnegative partition sums of Z_Z16(sigma) are finite, and each fiber has a nonempty shortest shell of squared norm <=4h. Thus the unweighted height count series converges absolutely for Re(s)>8 as well (use a lower bound (4h)^(-sigma) per fiber). This justifies all the separate series and rearrangements. AH4-A's exact scalar formulas imply
 W(s)=Z_Z16(s)/(zeta(s) zeta(s-3)), Re(s)>8.
No claim of a globally unweighted series quotient. The equality describes the particular marked weighted incidence combination.

## 4. Modular decomposition of sixteen squares

Use q0=exp(2 pi i z), theta(z)=sum_n q0^(n^2), normalized Eisenstein E_8^mod(z)=1+480 sum_{n>=1} sigma_7(n) q0^n (distinguish from the E8 lattice theta, which is weight 4). Let f(z)=eta(z)^8 eta(2z)^8=sum a_f(n) q0^n be the unique normalized weight-8 level-2 newform with trivial character (LMFDB label 2.8.a.a, https://www.lmfdb.org/ModularForm/GL2/Q/holomorphic/2/8/a/a/).
The exact identity is
 theta(z)^16 = [E_8^mod(z)-2 E_8^mod(2z)+256 E_8^mod(4z)]/255
              +(512/17) f(z)+(8192/17) f(2z).

Proof: all five forms and theta^16 belong to M_8(Gamma0(4),trivial). Theta modularity, weight-8 Eisenstein modularity, eta-product cusp criterion and degeneracy maps are classical. The index of Gamma0(4) is 6; Sturm bound floor(8*6/12)=4. The difference after clearing denominator 255 has zero coefficients through q0^4, including constant. The theta coefficients there are 1,32,480,4480,29152; f begins q0-8q0^2+12q0^3+64q0^4. Substitution proves the identity (or solve the exact five coefficient linear equations to find the displayed weights). The replay checked the first 128 nonconstant coefficients independently by coordinate convolution, divisor sums and eta product expansion. This is a classical modular decomposition, not a claim of novelty for sums of sixteen squares.

Termwise Mellin/Dirichlet transformation in the absolute convergence region yields
 Z_Z16(s)=(32/17)(1-2x+256x^2) zeta(s)zeta(s-7)
          +(512/17)(1+16x) L(f,s),
where L(f,s)=sum a_f(n)n^(-s) is in arithmetic (not unitary) normalization.
Consequently the meromorphic continuation of W is
 W(s)=(32/17)(1-2x+256x^2) zeta(s-7)/zeta(s-3)
      +(512/17)(1+16x) L(f,s)/[zeta(s) zeta(s-3)].
The global series retains a cusp-form term absent from each individual fiber scalar zeta. The term is fixed by the classical sixteen-square theta series, not a new L-function. No pointwise decomposition into separately meromorphic A_s,B_s,D_s,C_s,F_s follows from this one identity.

## 5. Exact noncancellation theorem in the Riemann critical strip

For 0<Re(s)<1, zeta(s-3) has no zero or pole: -3<Re(s-3)<-2, outside the critical strip and all trivial zeros, by the zeta functional equation. Zeta(s-7) is also holomorphic there, so the first term of W is holomorphic. The factor 1+16x cannot vanish there since |16x|>8. Finally L(f,s) is nonzero in this strip: its completed L-function satisfies Lambda(f,s)=epsilon Lambda(f,8-s), with conductor 2 and gamma factor Gamma(s), f self-dual. On the reflected strip 7<Re(8-s)<8 the Euler product converges absolutely and is nonzero (Deligne's bound gives nonvanishing for Re>9/2). Gamma(s) and Gamma(8-s) are finite and nonzero in these strips; conductor and 2pi factors never vanish. Hence no cancellation is possible at a zero rho of zeta(s) in 0<Re(s)<1. W has a pole of exactly the same order there, and no other poles in this open strip.

For a simple rho,
 Res_{s=rho} W(s)=(512/17)(1+16*2^(-rho)) L(f,rho) / [zeta'(rho) zeta(rho-3)].
For a zero of higher multiplicity m, the pole has order m, with nonzero leading Laurent coefficient obtained from the first nonzero zeta derivative. No simplicity assumption is made in the theorem.

Thus RH is equivalent to all poles of this *particular* global weighted Hopf incidence series in 0<Re(s)<1 lying on Re(s)=1/2. Equivalently W is holomorphic in 1/2<Re(s)<1, by the ordinary zeta functional equation. This is an exact pole correspondence, not evidence for or proof of RH. It uses classical analytic continuation and functional equations and merely transports the hard zero-location problem to an incidence-derived series. A substantive next step would require independent analytic control of W from its counting law, without assuming RH or a zero-free region equivalent to it. Shifted denominator zeta(s-3) also introduces potential singularities in a different strip, so one must not naively infer RH from an unsmoothed counting asymptotic. No implication about BFSS spectral zeros, physical Hopf charge quantization, or HoE.

References (checked): LMFDB newform orbit 2.8.a.a above; Sturm bound https://www.lmfdb.org/knowledge/show/cmf.sturm_bound ; modular-form L-functions functional equation and Euler product https://www.cs.uleth.ca/~akbary/paper2.pdf ; existing literature on sums of squares https://pmc.ncbi.nlm.nih.gov/articles/PMC26345/ ; recent rational sphere counts https://link.springer.com/article/10.1007/s40993-026-00785-4 . These support classical ingredients, not novelty of the source-marked counting law. RH remains open.

## 6. Exact executed replay and stopping rule

Commit 23ddb7971d1db64d4751ac37554bce5dcb76c2b3, ah4b_global_incidence_replay.js. Node-compatible JS executed in the tool runtime with exact BigInt coefficients; direct shell enumeration uses bounded safe integer numbers. 6,130,143 passed assertions: 5,945,138 directly enumerated primitive base directions for heights 1..6 compared between stereographic and numerator-parity classifications; 30 height/type count comparisons; 32 aggregate incidence coefficient comparisons through squared norm 32; 174,880 original gamma quadratic-map norm comparisons on spinors for squared norms 1..5; 9,930 direct occupied shell-fiber cardinality comparisons; 5 total spinor shell counts; 128 modular coefficient comparisons. Height count formulas were computed up to height 32 by parity-restricted coefficient convolution and odd-divisor primitive subtraction. The direct spinor audit uses the original source signed Pauli words, not a fitted octonion approximation. The exact coefficient count proof depends on AH2/AH4-A; replay does not prove an unbounded classification on its own. No numerical RH test was performed; the noncancellation argument is analytical.

AH4-B internal derivation complete for type-height counts and the combined series; individual resolved series factorization/analytic continuation and independent proof/novelty review still open. AH5 remains open under the AH4-A continuous-readout obstruction. Preserve previous records, main unchanged, no new Lean or CI dispatch. Next proposed AH4-C: derive independent height-count analytic control using parity-resolved half-integral-weight theta series and their square-index Shimura lifts; explicitly track known versus genuinely new factors and whether any control is independent of the RH-equivalent quotient. Do not treat pole correspondence as a solution.
