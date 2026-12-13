module

public import Mathlib
public import IntegrableSystems.HeavenlyLattice.FKNAnalyticBridge

public section

/-!
# Finite-type uniqueness by radial ODEs and analytic continuation

This module discharges `FKNAnalyticBridge.FiniteTypeUniqueness m` for every
natural number `m`, including zero, using actual derivatives and jet lifts.

Main theorems and exact scope:

* `firstOrder_germ_unique`: two continuously differentiable maps solving the
  same first-order system near zero, with the same initial value, agree near
  zero when the system's coefficient map is jointly continuously differentiable.
  The proof restricts to short radial segments and uses Mathlib ODE uniqueness.
  This closes the solved-system radial uniqueness part of Astra M3/L3/L7.
* `threeJetState_contDiff`: the actual value/first/second/third derivative lift
  of a real `C⁴` function is `C¹`. No independently supplied jet is substituted.
* `radialODE_unique`: the precise radial field of the analytic interface follows
  from the preceding first-order theorem applied to those actual third jets.
  This closes the radial uniqueness obligation of Astra M3/L3/L7.
* `analytic_continuation`: equality of real analytic functions near a point in
  a preconnected domain extends throughout that domain by the identity principle.
  This closes the coordinate-function continuation obligation of Astra L2/L7
  and supplies the analytic identity step used in M6.
* `analytic_eqOn_of_same_third_jet`: on a preconnected analytic coordinate
  domain containing zero, two solutions of the same solved jet equation with
  the same initial third jet coincide everywhere on the domain (M3/L7).
* `finiteTypeUniqueness`: both fields of the existing interface hold for all `m`.

The common neighborhood in the radial proof is chosen before the direction.
Joint `C¹` regularity supplies a Lipschitz neighborhood of the initial state.
Continuity puts both solution graphs in that neighborhood on a common ball.
For each endpoint `x` in that ball, the parameterization `t ↦ t • x`, with
`0 ≤ t ≤ 1`, stays in the ball. The state domain for the ODE is the slice of
that same Lipschitz neighborhood above `t • x`; evaluating a continuous linear
map on `x` multiplies its Lipschitz constant by `‖x‖`. Mathlib uniqueness then
compares the two curves at `t = 1`, giving equality on the whole common ball.

The remaining geometric scope is unchanged: this module does not construct the
solved fourth-derivative equation from the hypersurface's algebraic conditions,
identify geometric prolongations, or construct a single symplectic map across
Grassmannian charts. Those parts of M3/L3 and M6 require their own bridge proofs.
The continuation result here concerns analytic functions on a fixed coordinate
domain, exactly as in the imported interface; it does not assert projective
section identification or absence of chart poles. ODE uniqueness compares two
existing solutions and asserts no existence for arbitrary initial data.
-/

noncomputable section

namespace IntegrableSystems.HeavenlyLattice.FKNFiniteTypeUniqueness

open Filter Set
open scoped Topology NNReal
open FKNAnalyticBridge

section FirstOrder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Every radial segment to a point of a ball centered at zero stays in that ball. -/
theorem smul_mem_ball_zero {r : ℝ} {x : E} (hx : x ∈ Metric.ball 0 r)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : t • x ∈ Metric.ball 0 r := by
  rw [Metric.mem_ball, dist_zero_right] at hx ⊢
  calc
    ‖t • x‖ = t * ‖x‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg x)
    _ < r := by simpa using hx

/-- The derivative of a map restricted to a real radial segment is directional. -/
theorem hasDerivAt_radial {A : E → F} (hA : Differentiable ℝ A) (x : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ A (s • x)) (fderiv ℝ A (t • x) x) t := by
  exact (hA (t • x)).hasFDerivAt.comp_hasDerivAt t (by simpa using (hasDerivAt_id t).smul_const x)

/-- A jointly Lipschitz coefficient is Lipschitz in the state after evaluation
on a fixed direction. The state set is the appropriate slice of the joint set. -/
theorem lipschitzOnWith_slice_apply
    {Φ : E → F → E →L[ℝ] F} {s : Set (E × F)} {K : ℝ≥0}
    (hΦ : LipschitzOnWith K (fun p : E × F ↦ Φ p.1 p.2) s) (y x : E) :
    LipschitzOnWith (K * ‖x‖₊) (fun z ↦ Φ y z x) {z | (y, z) ∈ s} := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro z hz w hw
  have h := hΦ.dist_le_mul (y, z) hz (y, w) hw
  simp only [Prod.dist_eq, dist_self, max_eq_right (dist_nonneg : 0 ≤ dist z w)] at h
  calc
    dist (Φ y z x) (Φ y w x) = ‖(Φ y z - Φ y w) x‖ := by
      rw [dist_eq_norm, sub_apply]
    _ ≤ ‖Φ y z - Φ y w‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (K * dist z w) * ‖x‖ :=
      mul_le_mul_of_nonneg_right (by simpa only [dist_eq_norm] using h) (norm_nonneg x)
    _ = (K * ‖x‖₊ : ℝ≥0) * dist z w := by
      simp only [NNReal.coe_mul, coe_nnNorm]
      ring

/-- Uniqueness for a solved first-order system, with only standard regularity
and initial-value assumptions. The neighborhood is common to all radial rays. -/
theorem firstOrder_germ_unique
    (Φ : E → F → E →L[ℝ] F)
    (hΦ : ContDiff ℝ 1 (fun p : E × F ↦ Φ p.1 p.2))
    (A B : E → F) (hA : ContDiff ℝ 1 A) (hB : ContDiff ℝ 1 B)
    (hDA : ∀ᶠ y in 𝓝 0, fderiv ℝ A y = Φ y (A y))
    (hDB : ∀ᶠ y in 𝓝 0, fderiv ℝ B y = Φ y (B y))
    (hzero : A 0 = B 0) : A =ᶠ[𝓝 0] B := by
  obtain ⟨K, s, hs, hKs⟩ :=
    (hΦ.contDiffAt : ContDiffAt ℝ 1 _ ((0 : E), A 0)).exists_lipschitzOnWith
  have hAs : ∀ᶠ y in 𝓝 (0 : E), (y, A y) ∈ s :=
    (continuous_id.prodMk hA.continuous).continuousAt.preimage_mem_nhds hs
  have hBs : ∀ᶠ y in 𝓝 (0 : E), (y, B y) ∈ s := by
    have hsB : s ∈ 𝓝 ((0 : E), B 0) := by rwa [← hzero]
    exact (continuous_id.prodMk hB.continuous).continuousAt.preimage_mem_nhds hsB
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hDA.and (hDB.and (hAs.and hBs)))
  filter_upwards [Metric.ball_mem_nhds (0 : E) hr] with x hx
  have hseg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :=
    hball (smul_mem_ball_zero hx ht)
  have hderA (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
      HasDerivWithinAt (fun u : ℝ ↦ A (u • x))
        (Φ (t • x) (A (t • x)) x) (Ici t) t := by
    have hd := hasDerivAt_radial (hA.differentiable one_ne_zero) x t
    rw [(hseg t ⟨ht.1, ht.2.le⟩).1] at hd
    exact hd.hasDerivWithinAt
  have hderB (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
      HasDerivWithinAt (fun u : ℝ ↦ B (u • x))
        (Φ (t • x) (B (t • x)) x) (Ici t) t := by
    have hd := hasDerivAt_radial (hB.differentiable one_ne_zero) x t
    rw [(hseg t ⟨ht.1, ht.2.le⟩).2.1] at hd
    exact hd.hasDerivWithinAt
  have heq : EqOn (fun t : ℝ ↦ A (t • x)) (fun t : ℝ ↦ B (t • x)) (Icc 0 1) :=
    ODE_solution_unique_of_mem_Icc_right
      (s := fun t ↦ {z | (t • x, z) ∈ s})
      (K := K * ‖x‖₊)
      (fun t _ ↦ lipschitzOnWith_slice_apply hKs (t • x) x)
      (hA.continuous.comp (continuous_id.smul continuous_const)).continuousOn
      hderA (fun t ht ↦ (hseg t ⟨ht.1, ht.2.le⟩).2.2.1)
      (hB.continuous.comp (continuous_id.smul continuous_const)).continuousOn
      hderB (fun t ht ↦ (hseg t ⟨ht.1, ht.2.le⟩).2.2.2)
      (by simpa using hzero)
  simpa using heq (show (1 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num)

end FirstOrder

section JetUniqueness

variable {m : ℕ}

/-- Four continuous derivatives provide one continuous derivative of the actual
third-jet lift, in the product norm used by the imported interface. -/
theorem threeJetState_contDiff {f : Vec ℝ m → ℝ} (hf : ContDiff ℝ 4 f) :
    ContDiff ℝ 1 (threeJetState f) := by
  exact (hf.of_le (by norm_num)).prodMk
    ((hf.fderiv_right (by norm_num)).prodMk
      ((hf.iteratedFDeriv_right (by norm_num)).prodMk
        (hf.iteratedFDeriv_right (by norm_num))))

/-- The solved jet equation and the initial actual third jet determine the
scalar germ. Its hypotheses are exactly those of the radial interface field. -/
theorem radialODE_unique
    (Φ : Vec ℝ m → ThreeJetState m → Vec ℝ m →L[ℝ] ThreeJetState m)
    (hΦ : ContDiff ℝ 1 (fun p : Vec ℝ m × ThreeJetState m ↦ Φ p.1 p.2))
    (f g : Vec ℝ m → ℝ) (hf : ContDiff ℝ 4 f) (hg : ContDiff ℝ 4 g)
    (hDf : ∀ᶠ x in 𝓝 0, fderiv ℝ (threeJetState f) x = Φ x (threeJetState f x))
    (hDg : ∀ᶠ x in 𝓝 0, fderiv ℝ (threeJetState g) x = Φ x (threeJetState g x))
    (hzero : threeJetState f 0 = threeJetState g 0) : f =ᶠ[𝓝 0] g := by
  have h := firstOrder_germ_unique Φ hΦ (threeJetState f) (threeJetState g)
    (threeJetState_contDiff hf) (threeJetState_contDiff hg) hDf hDg hzero
  exact h.mono (fun _ hx ↦ congrArg Prod.fst hx)

end JetUniqueness

/-- Identity principle on a preconnected coordinate domain. Openness is not
needed when analyticity is already asserted on a neighborhood of every point. -/
theorem analytic_continuation {m : ℕ} (S : Set (Vec ℝ m)) (f g : Vec ℝ m → ℝ)
    (hS : IsPreconnected S) (hf : AnalyticOnNhd ℝ f S) (hg : AnalyticOnNhd ℝ g S)
    (hfg : ∃ x ∈ S, f =ᶠ[𝓝 x] g) : Set.EqOn f g S := by
  obtain ⟨x, hx, hfg⟩ := hfg
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg hS hx hfg

/-- The complete existing analytic interface, for every coordinate dimension.
The supplied field is a proved proposition and adds no new assumptions. -/
theorem finiteTypeUniqueness (m : ℕ) : FiniteTypeUniqueness m where
  radialODE := radialODE_unique
  continuation := fun S f g _ hS hf hg hfg ↦ analytic_continuation S f g hS hf hg hfg

/-- A direct application combining the two interface fields. Once the solved
jet equation is supplied near zero, equality of the actual third jets fixes the
analytic functions throughout a preconnected coordinate domain containing zero.
No solved equation is required outside the initial neighborhood. -/
theorem analytic_eqOn_of_same_third_jet {m : ℕ}
    (S : Set (Vec ℝ m)) (hS : IsPreconnected S) (h0 : (0 : Vec ℝ m) ∈ S)
    (Φ : Vec ℝ m → ThreeJetState m → Vec ℝ m →L[ℝ] ThreeJetState m)
    (hΦ : ContDiff ℝ 1 (fun p : Vec ℝ m × ThreeJetState m ↦ Φ p.1 p.2))
    (f g : Vec ℝ m → ℝ) (hf : ContDiff ℝ 4 f) (hg : ContDiff ℝ 4 g)
    (haf : AnalyticOnNhd ℝ f S) (hag : AnalyticOnNhd ℝ g S)
    (hDf : ∀ᶠ x in 𝓝 0, fderiv ℝ (threeJetState f) x = Φ x (threeJetState f x))
    (hDg : ∀ᶠ x in 𝓝 0, fderiv ℝ (threeJetState g) x = Φ x (threeJetState g x))
    (hzero : threeJetState f 0 = threeJetState g 0) : Set.EqOn f g S := by
  exact analytic_continuation S f g hS haf hag
    ⟨0, h0, radialODE_unique Φ hΦ f g hf hg hDf hDg hzero⟩

end IntegrableSystems.HeavenlyLattice.FKNFiniteTypeUniqueness
