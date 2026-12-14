# Linearisability of Higher-Dimensional Dispersionless Hirota Equations (FKN-5D)

Standalone, Palomar-ready Lean 4 (`v4.36.0`) formalization of the main verified results of
the companion manuscript *Linearisability of higher-dimensional dispersionless Hirota
equations: two-flat hyperplane sections of Lagrangian Grassmannians*
(`paper/fkn-5d-linearizability.pdf`).

## Selected Comparator Results (`Challenge.lean` / `Solution.lean` / `comparator.json`)

1. **`FKNChallenge.thm1_1_gt_linearizes_connected`** (Manuscript Theorem 1.4, second-order-normalised
   definite-symbol real-analytic continuation core, $d \ge 5$): given a real-analytic defining
   function $F(U) = 0$ on an open set $\Omega \ni 0$ normalized at $0$ to the **definite**
   identity symbol (`fderiv ℝ F 0 M = M.trace`) and **vanishing base-point Hessian**
   (`iteratedFDeriv ℝ 2 F 0 ![X, Y] = 0` on trace-free symmetric matrices, and full vanishing on
   $\operatorname{Sym}_d(\mathbb{R})$ via `(data 0).H = 0` in `RealTaylorFamily`), with
   supplied pointwise third-order complex Taylor data passing `GTFormalTest` and matched to $F$
   via `RealTaylorFamily`, $F$ vanishes identically on the connected component of $0$ in
   $\Omega \cap \{U \in \operatorname{Sym}_d(\mathbb{R}) : \operatorname{tr} U = 0\}$.
   (Shear-and-gauge reduction of a general definite germ to this second-order normal form, the
   pointwise step from the GT test to two-flatness at $0$, indefinite-symbol equations
   $G(0) = J \neq \pm I$, general symplectic linearisation of real/complex equations, and the
   hydrodynamic-reduction bridge in Proposition 5.1 remain paper proofs in the manuscript.)
2. **`FKNChallenge.thm1_2_twoFlat_local_trichotomy`** (Manuscript Theorem 1.5(i), local
   second-order-normalised definite-symbol real-analytic case, $n \ge 4$): every real-analytic
   (`ContDiffAt ℝ ⊤ F 0`) defining function normalized at $0$ to the **definite** identity
   symbol (`fderiv ℝ F 0 M = M.trace`) and **vanishing base-point Hessian on trace-free
   symmetric directions** (`hD2 : iteratedFDeriv ℝ 2 F 0 ![X, Y] = 0`) with pointwise
   decomposable (two-flat) Hessian along $\{F = 0\}$ near $0$ agrees locally with the trace
   hyperplane $\{\operatorname{tr} U = 0\}$, the split Cayley/determinant hypersurface
   $\{\det(I+\sqrt{c}\,U)=\det(I-\sqrt{c}\,U)\}$, or the conjugate Cayley hypersurface
   $\{\operatorname{Im}\det(I+i\sqrt{c}\,U)=0\}$. (Shear-and-gauge reduction to this
   second-order normal form, indefinite-signature Cayley models with $G(0) = J \neq \pm I$,
   real $C^4$ and complex holomorphic germs, and the global complex classification remain paper
   proofs in the manuscript.)
3. **`FKNChallenge.thm1_3_real_orbit_analytic_nonflat`** (Manuscript Theorem 1.7(ii),
   explicit-example core, $n \ge 4$): constructs an explicit real-analytic solution near $0$
   for every canonical real determinant orbit whose symbol metric is nondegenerate at $0$ and
   has non-Ricci-type Riemann curvature. (The stronger assertions in the final sentence of
   manuscript Theorem 1.7(ii)—pointwise existence at every real nondegenerate point via
   Cauchy–Kovalevskaya and nonvanishing of the complexified Gibbons–Tsarev residual
   $\mathcal{E}$—are paper proofs and are not formalized here.)
4. **`FKNChallenge.thm1_4_real_orbit_classification`** &
   **`FKNChallenge.thm1_4_canonical_presentation_exists`** (Manuscript Theorem 1.7(ii) [second sentence (orbit-classification clause)] & Lemma 2.3(ii), $n \ge 3$): every conjugation-invariant
   $\operatorname{Sp}(2n,\mathbb{C})$-transform of $\{\det U = 1\}$ is
   $\operatorname{Sp}(2n,\mathbb{R})$-equivalent to a unique canonical real orbit index
   (`thm1_4_real_orbit_classification`), and every canonical index is realized by an explicit
   complex symplectic presentation (`thm1_4_canonical_presentation_exists`), together
   establishing the exact real-orbit count ($\lfloor n/2\rfloor + 2$ for odd $n$, $n/2 + 3$
   for even $n$). (Theorem 1.7(i) and Lemma 2.3(i) remain paper proofs.)
5. **`FKNChallenge.thm1_5_degenerate_gt_linearizable_germ`** &
   **`FKNChallenge.thm1_5_degenerate_rank_locally_constant_germ`** (Manuscript Theorem 1.8,
   raw-$C^3$ degenerate-symbol results for symbol rank $\ge 5$): every $C^3$ defining
   function $F$ on an open set $U \subseteq \operatorname{Mat}_d(\mathbb{R})$ whose
   characteristic symbol at a symmetric zero $p$ has rank $\ge 5$ and which satisfies the
   cleared Gibbons–Tsarev identity (`ClearedGT`) along the symmetric zero locus is locally
   linearized on $\operatorname{Sym}_d$ by a single constant real symmetric shear $S_0$,
   and its characteristic symbol rank is locally constant along the symmetric zero locus
   near $p$. (Low symbol rank $r \le 4$ remains open as Problem 8.1 in the manuscript.)

## Verification

- `python3 scripts/check-lean-sources.py`
- `ruby scripts/validate-formalization.rb formalization.yaml`
- `lake build`
- `scripts/verify-comparator.sh` (Lean kernel + `con-ron` + `nanoda`)

All 55 modules under `IntegrableSystems/HeavenlyLattice/` use the Lean 4.36 `module`
system and depend only on standard foundational axioms (`propext`, `Classical.choice`,
`Quot.sound`).
