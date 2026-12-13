# Linearisability of Higher-Dimensional Dispersionless Hirota Equations (FKN-5D)

Standalone, Palomar-ready Lean 4 (`v4.36.0`) formalization of the companion manuscript
*Linearisability of higher-dimensional dispersionless Hirota equations: two-flat
hyperplane sections of Lagrangian Grassmannians* (`paper/fkn-5d-linearizability.pdf`).

## Main Verified Results (`Challenge.lean` / `Solution.lean`)

1. **`FKNChallenge.thm1_1_gt_linearizes_connected`** ($d \ge 5$): every normalized
   real-analytic defining function $F(U) = 0$ passing the formal three-phase
   Gibbons–Tsarev compatibility test vanishes identically on the connected component of
   $0$ in $\Omega \cap \{U \in \operatorname{Sym}_d(\mathbb{R}) : \operatorname{tr} U = 0\}$.
2. **`FKNChallenge.thm1_2_twoFlat_local_trichotomy`** ($n \ge 4$): every smooth
   normalized defining function with pointwise decomposable (two-flat) Hessian near $0$
   agrees locally with the trace hyperplane $\{\operatorname{tr} U = 0\}$, the split
   Cayley/determinant hypersurface $\{\det(I+\sqrt{c}\,U)=\det(I-\sqrt{c}\,U)\}$, or the
   conjugate Cayley hypersurface $\{\operatorname{Im}\det(I+i\sqrt{c}\,U)=0\}$.
3. **`FKNChallenge.thm1_3_real_orbit_analytic_nonflat`** ($n \ge 4$): every canonical
   real determinant orbit admits an explicit real-analytic solution whose symbol metric
   is nondegenerate and has non-Ricci-type Riemann curvature.
4. **`FKNChallenge.thm1_4_real_orbit_classification`** ($n \ge 3$): every
   conjugation-invariant $\operatorname{Sp}(2n,\mathbb{C})$-transform of $\{\det U = 1\}$
   is $\operatorname{Sp}(2n,\mathbb{R})$-equivalent to a unique canonical real orbit
   (count $\lfloor n/2\rfloor + 2$ odd, $n/2 + 3$ even).

## Verification

- `python3 scripts/check-lean-sources.py`
- `ruby scripts/validate-formalization.rb formalization.yaml`
- `lake build`
- `scripts/verify-comparator.sh` (Lean kernel + `con-ron` + `nanoda`)

All 55 modules under `IntegrableSystems/HeavenlyLattice/` use the Lean 4.36 `module`
system and depend only on standard foundational axioms (`propext`, `Classical.choice`,
`Quot.sound`).
