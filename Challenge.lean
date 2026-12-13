module

public import FKNStatement

/-!
# Comparator challenge: FKN-5D Higher-Dimensional Linearizability

Trusted statements of the four main theorems of
*Linearisability of higher-dimensional dispersionless Hirota equations*
(all definitions in `FKNStatement`, importing ONLY Mathlib),
judged by `lake comparator` (Lean + NanoDa + `con-ron`) against `Solution.lean`.
-/

@[expose] public section

namespace FKNChallenge

open Matrix Filter
open scoped Topology Matrix.Norms.Elementwise

/-- **Theorem 1.1 (Global connected Gibbons–Tsarev linearizability, `d ≥ 5`).**
Every normalized real-analytic defining function `F(U) = 0` on a connected open set
`Ω` containing `0` that passes the formal three-phase Gibbons–Tsarev test vanishes
identically along the entire connected component of `0` in `Ω ∩ {U | Uᵀ = U ∧ tr U = 0}`. -/
theorem thm1_1_gt_linearizes_connected {n : ℕ} (hn : 5 ≤ n) {F : Mat ℝ n → ℝ}
    {Ω : Set (Mat ℝ n)} (h0 : (0 : Mat ℝ n) ∈ Ω) (hFan : ∀ U ∈ Ω, AnalyticAt ℝ F U)
    (hF0 : F 0 = 0) (hDF : ∀ M, M.IsSymm → fderiv ℝ F 0 M = M.trace)
    (hD2F : ∀ X Y, IsTraceFreeSymm X → IsTraceFreeSymm Y →
      iteratedFDeriv ℝ 2 F 0 ![X, Y] = 0)
    {data : Mat ℝ n → TaylorData n} (test : GTFormalTest data)
    (hreal : RealTaylorFamily F data) :
    ∀ U ∈ connectedComponentIn (Ω ∩ {U | IsTraceFreeSymm U}) 0, F U = 0 := by
  sorry

/-- **Theorem 1.2 (Local two-flat trichotomy, `n ≥ 4`).**
Every smooth normalized defining function `F` with pointwise decomposable (two-flat)
Hessian along `{F = 0}` near `0` agrees near `0` with the trace hyperplane `{tr U = 0}`,
the split Cayley/determinant hypersurface `{det(I + √c U) = det(I - √c U)}`, or the
conjugate Cayley hypersurface `{Im det(I + i√c U) = 0}`. -/
theorem thm1_2_twoFlat_local_trichotomy {n : ℕ} (hn : 4 ≤ n) {F : Mat ℝ n → ℝ}
    (hF : ContDiffAt ℝ ⊤ F 0) (hF0 : F 0 = 0)
    (hDF : ∀ M, M.IsSymm → fderiv ℝ F 0 M = M.trace)
    (hD2 : ∀ X Y, IsTraceFreeSymm X → IsTraceFreeSymm Y →
      iteratedFDeriv ℝ 2 F 0 ![X, Y] = 0)
    (hdec : ∀ᶠ U in 𝓝 0, U.IsSymm → F U = 0 → ∃ G B S : Mat ℝ n,
      G.IsSymm ∧ B.IsSymm ∧ S.IsSymm ∧ G.trace ≠ 0 ∧
      (∀ M, M.IsSymm → fderiv ℝ F U M = (G * M).trace) ∧
      ∀ M N, M.IsSymm → N.IsSymm → iteratedFDeriv ℝ 2 F U ![M, N] =
        gaugeHessian G B M N + ricciHessian G S M N) :
    ∃ f : Mat ℝ n → ℝ, f 0 = 0 ∧ (∀ᶠ W in 𝓝 0, ContDiffAt ℝ ⊤ f W) ∧
      (∀ᶠ W in 𝓝 0, IsTraceFreeSymm W → F (W + f W • 1) = 0) ∧
      ((∀ᶠ W in 𝓝 0, IsTraceFreeSymm W → F W = 0) ∨
       (∃ c : ℝ, 0 < c ∧ ∀ᶠ W in 𝓝 0, IsTraceFreeSymm W →
          (1 + Real.sqrt c • (W + f W • 1)).det =
            (1 - Real.sqrt c • (W + f W • 1)).det) ∨
       (∃ c : ℝ, 0 < c ∧ ∀ᶠ W in 𝓝 0, IsTraceFreeSymm W →
          ((1 + (Complex.I * (Real.sqrt c : ℂ)) •
            (W + f W • 1).map Complex.ofReal).det).im = 0)) := by
  sorry

/-- **Theorems 1.3 & 1.4 (Explicit real-analytic non-flat solutions on every real orbit, `n ≥ 4`).**
For every dimension `n ≥ 4` and every canonical real determinant orbit `o`, there exists
an explicit real-analytic solution `u` near `0` whose characteristic symbol metric is
nondegenerate at `0` and has non-Ricci-type Riemann curvature. -/
theorem thm1_3_real_orbit_analytic_nonflat {n : ℕ} (hn : 4 ≤ n) (o : RealDetOrbit n) :
    ∃ u : Vec ℝ n → ℝ, AnalyticAt ℝ u 0 ∧
      (∀ᶠ x in 𝓝 0, canonicalGraphEq o (solutionHessian u x)) ∧
      (realOrbitMetric o u 0).det ≠ 0 ∧
      ¬ ∃ S : Mat ℝ n, S.IsSymm ∧ metricRiemann (realOrbitMetric o u) 0 =
        kulkarniNomizu (realOrbitMetric o u 0) S := by
  sorry

/-- **Theorem 1.4 (Complete real determinant orbit classification, `n ≥ 3`).**
Every conjugation-invariant complex $\operatorname{Sp}(2n, \mathbb{C})$-transform of
$\{\det U = 1\}$ is $\operatorname{Sp}(2n, \mathbb{R})$-equivalent to a unique canonical
real orbit `o : RealDetOrbit n`. -/
theorem thm1_4_real_orbit_classification {n : ℕ} (hn : 3 ≤ n)
    (g : symplecticGroup (Fin n) ℂ)
    (hzero : ∀ F : Frame ℂ n, IsLagrangian F →
      (sectionValue (g.val * conjugateFrame F) = 0 ↔ sectionValue (g.val * F) = 0)) :
    ∃! o : RealDetOrbit n,
      RealEquivalent {F | sectionValue (g.val * F) = 0} (canonicalZeroSet o) := by
  sorry

end FKNChallenge
