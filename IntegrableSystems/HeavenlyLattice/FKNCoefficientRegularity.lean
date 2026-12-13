module

public import Mathlib
public import IntegrableSystems.HeavenlyLattice.FKNTangentCurves
public import IntegrableSystems.HeavenlyLattice.FKNHessianReconstruction

public section

/-!
# Local regularity of the FKN Hessian coefficients

This module addresses the coefficient-choice part of Astra M3/L3/L7.

* `local_coefficient_choice` constructs a differentiable local coefficient choice
  for a differentiable family of injective finite-dimensional linear maps. Only
  injectivity at the base point is required. No regularity of pointwise lifts is
  assumed (L3, coefficient-choice step).
* `coefficient_map_injective` obtains that injectivity at the identity symbol
  from `hessian_decomposition_unique`, in dimension at least three (M3).
* `exists_differentiable_coefficients` produces symmetric ambient fields,
  differentiable at zero, recovering the pointwise zero-set decompositions (M3/L3).
* `exists_normalizedData` constructs the data required by first geometric
  prolongation from a C³ defining function, a differentiable symbol equal to the
  identity at zero, a zero Hessian on symmetric arguments at zero, and pointwise
  symmetric Hessian decompositions on the nearby zero set. Its additional inputs
  are exactly `F 0 = 0` and the trace normalization of the first derivative
  (L3/L7, coefficient inputs to the first-jet interface).

All derivatives are over an arbitrary `RCLike` field, including ℝ and ℂ. The
complex assertion uses complex differentiability. The coefficient fields are
defined on the ambient matrix space, symmetric everywhere, and differentiable
at zero. Their decomposition is asserted only on the nearby zero set, precisely
where pointwise decomposability is assumed. No differentiable lift or
differentiated decomposition is an input. The construction uses a fixed linear
left inverse and inversion of a nearby endomorphism.

`thirdDerivative_of_pointwise_decomposition` combines this construction with
`FKNTangentCurves`. It does not normalize an arbitrary defining function,
establish the varying tangent-kernel quotient, or construct the solved jet equation.
-/

noncomputable section

namespace IntegrableSystems.HeavenlyLattice.FKNCoefficientRegularity

open Matrix Filter
open scoped Topology BigOperators Matrix.Norms.Elementwise
open FKNProlongation FKNHessianReconstruction FKNFirstJetDifferentiation

variable {K : Type*} [RCLike K]

/-- A fixed retraction and inversion give local coefficients without choosing
pointwise lifts continuously. The conclusion recovers every existing lift. -/
theorem local_coefficient_choice
    {X E V : Type*} [NormedAddCommGroup X] [NormedSpace K X]
    [NormedAddCommGroup E] [NormedSpace K E] [FiniteDimensional K E]
    [NormedAddCommGroup V] [NormedSpace K V] [FiniteDimensional K V]
    (L : X → E →L[K] V) (H : X → V)
    (hL : DifferentiableAt K L 0) (hH : DifferentiableAt K H 0)
    (hi : Function.Injective (L 0)) (h0 : H 0 = 0) :
    ∃ c : X → E, DifferentiableAt K c 0 ∧ c 0 = 0 ∧
      ∀ᶠ x in 𝓝 0, ∀ v, L x v = H x → c x = v := by
  let : CompleteSpace E := FiniteDimensional.completeSpace K E
  obtain ⟨A, hA⟩ :=
    ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional hi
  let T : X → E →L[K] E := fun x ↦ A.comp (L x)
  have hT0 : T 0 = 1 := by
    ext v
    exact hA v
  have hT : DifferentiableAt K T 0 := (differentiableAt_const A).clm_comp hL
  have hu : IsUnit (T 0) := hT0 ▸ isUnit_one
  let c : X → E := fun x ↦ Ring.inverse (T x) (A (H x))
  refine ⟨c, (hT.inverse hu).clm_apply (A.differentiableAt.comp 0 hH), ?_, ?_⟩
  · simp [c, h0]
  · have he : ∀ᶠ x in 𝓝 0, IsUnit (T x) :=
      hT.continuousAt (Units.isOpen.mem_nhds hu)
    filter_upwards [he] with x hx v hv
    change Ring.inverse (T x) (A (H x)) = v
    rw [← hv]
    change (Ring.inverse (T x) * T x) v = v
    rw [Ring.inverse_mul_cancel _ hx]
    rfl

variable {n : ℕ}
local notation "M" => Matrix (Fin n) (Fin n) K

-- Use the normed-space superclasses also when forming bundled linear maps.
@[reducible] local instance : AddCommGroup M :=
  (inferInstance : NormedAddCommGroup M).toAddCommGroup
@[reducible] local instance : AddCommMonoid M :=
  (inferInstance : NormedAddCommGroup M).toAddCommMonoid
@[reducible] local instance : TopologicalSpace M :=
  (inferInstance : NormedAddCommGroup M).toUniformSpace.toTopologicalSpace
@[reducible] local instance : Module K M := (inferInstance : NormedSpace K M).toModule

/-- Symmetric matrices as an actual finite-dimensional linear subspace. -/
@[expose] def symmetricMatrices : Submodule K M where
  carrier := {A | A.IsSymm}
  zero_mem' := Matrix.isSymm_zero
  add_mem' := fun ha hb ↦ ha.add hb
  smul_mem' := fun a _ ha ↦ ha.smul a

/-- Both coefficients belong to the symmetric matrix subspace. -/
abbrev Coefficients (K : Type*) [RCLike K] (n : ℕ) :=
  (symmetricMatrices (K := K) (n := n)) × (symmetricMatrices (K := K) (n := n))

/-- A finite array of evaluations on symmetric matrix units. -/
abbrev Samples (K : Type*) (n : ℕ) :=
  Fin n → Fin n → Fin n → Fin n → K

/-- For a fixed symbol, the symmetric coefficients give Hessian samples linearly. -/
@[expose] def coefficientLinear (G : M) : Coefficients K n →ₗ[K] Samples K n where
  toFun p a b c d :=
    gaugeHessian G p.1 (symPair a b) (symPair c d) +
      ricciHessian G p.2 (symPair a b) (symPair c d)
  map_add' p q := by
    funext a b c d
    simp [gaugeHessian, ricciHessian, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]
    ring
  map_smul' t p := by
    funext a b c d
    simp [gaugeHessian, ricciHessian, Matrix.trace_smul]
    ring

/-- The sampled Hessian model depends linearly on the symbol. -/
@[expose] def coefficientFamily : M →L[K] (Coefficients K n →L[K] Samples K n) := by
  let L : M →ₗ[K] (Coefficients K n →L[K] Samples K n) :=
    { toFun := fun G ↦ LinearMap.toContinuousLinearMap (coefficientLinear G)
      map_add' := by
        intro G J
        apply ContinuousLinearMap.ext
        intro p
        funext a b c d
        simp [coefficientLinear, gaugeHessian, ricciHessian, Matrix.add_mul, Matrix.trace_add]
        ring
      map_smul' := by
        intro t G
        apply ContinuousLinearMap.ext
        intro p
        funext a b c d
        simp [coefficientLinear, gaugeHessian, ricciHessian, Matrix.trace_smul]
        ring }
  exact LinearMap.toContinuousLinearMap (𝕜 := K) L

/-- Evaluation formula for the finite-dimensional coefficient map. -/
theorem coefficientFamily_apply (G : M) (p : Coefficients K n) (a b c d : Fin n) :
    coefficientFamily (K := K) G p a b c d =
      model G p.1 p.2 (symPair a b) (symPair c d) := by
  exact (model_apply G (p.1 : M) (p.2 : M) (symPair a b) (symPair c d)).symm

/-- Symmetric-unit samples detect a bilinear form on symmetric matrices. -/
theorem samples_determine (H J : Hess K n)
    (he : ∀ a b c d, H (symPair a b) (symPair c d) =
      J (symPair a b) (symPair c d))
    (X Y : M) (hX : X.IsSymm) (hY : Y.IsSymm) : H X Y = J X Y := by
  rw [symmetric_expansion X hX, symmetric_expansion Y hY]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, he]

/-- Injectivity at the identity uses the genuine algebraic uniqueness theorem. -/
theorem coefficient_map_injective (hn : 3 ≤ n) :
    Function.Injective (coefficientFamily (K := K) (1 : M)) := by
  intro p q hpq
  have he : ∀ X Y : M, X.IsSymm → Y.IsSymm →
      model 1 p.1 p.2 X Y = model 1 q.1 q.2 X Y := by
    intro X Y hX hY
    refine samples_determine _ _ ?_ X Y hX hY
    intro a b c d
    simpa only [coefficientFamily_apply] using congrFun (congrFun
      (congrFun (congrFun hpq a) b) c) d
  have hu := hessian_decomposition_unique hn (1 : M) (model 1 p.1 p.2)
    Matrix.isSymm_one (by simp) p.1 p.2 q.1 q.2
    p.1.property p.2.property q.1.property q.2.property
    (fun X Y _ _ ↦ model_apply _ _ _ X Y)
    (fun X Y hX hY ↦ (he X Y hX hY).trans (model_apply _ _ _ X Y))
  exact Prod.ext (Subtype.ext hu.1) (Subtype.ext hu.2)

/-- Actual Hessian samples, with no supplied coefficient fields. -/
@[expose] def hessianSamples (F : M → K) (U : M) : Samples K n :=
  fun a b c d ↦ hessian F U (symPair a b) (symPair c d)

/-- C³ regularity gives first differentiability of the sampled Hessian. -/
theorem hessianSamples_differentiable (F : M → K) (hF : ContDiffAt K 3 F 0) :
    DifferentiableAt K (hessianSamples F) 0 := by
  have hc : ContDiffAt K 1 (fderiv K (fderiv K F)) 0 :=
    (hF.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)
  apply differentiableAt_pi.mpr
  intro a
  apply differentiableAt_pi.mpr
  intro b
  apply differentiableAt_pi.mpr
  intro c
  apply differentiableAt_pi.mpr
  intro d
  exact (hc.differentiableAt_one.clm_apply (differentiableAt_const _)).clm_apply
    (differentiableAt_const _)

/-- Pointwise decomposability on the nearby equation is sufficient for ambient
coefficient fields differentiable at zero. Both fields are symmetric everywhere. -/
theorem exists_differentiable_coefficients (hn : 3 ≤ n) (F : M → K) (G : M → M)
    (hF : ContDiffAt K 3 F 0) (hG : DifferentiableAt K G 0) (hG0 : G 0 = 1)
    (hH0 : ∀ X Y : M, X.IsSymm → Y.IsSymm → hessian F 0 X Y = 0)
    (hpoint : ∀ᶠ U in 𝓝 0, F U = 0 → ∃ B S : M,
      B.IsSymm ∧ S.IsSymm ∧ ∀ X Y, X.IsSymm → Y.IsSymm →
        hessian F U X Y = gaugeHessian (G U) B X Y + ricciHessian (G U) S X Y) :
    ∃ B S : M → M, DifferentiableAt K B 0 ∧ DifferentiableAt K S 0 ∧
      B 0 = 0 ∧ S 0 = 0 ∧ (∀ U, (B U).IsSymm ∧ (S U).IsSymm) ∧
      ∀ᶠ U in 𝓝 0, F U = 0 → ∀ X Y, X.IsSymm → Y.IsSymm →
        hessian F U X Y =
          gaugeHessian (G U) (B U) X Y + ricciHessian (G U) (S U) X Y := by
  have hpair (a b : Fin n) : (symPair (K := K) a b).IsSymm := by
    simp [symPair, Matrix.IsSymm, Matrix.transpose_add,
      Matrix.transpose_single, add_comm]
  have hi : Function.Injective (coefficientFamily (K := K) (G 0)) := by
    rw [hG0]
    exact coefficient_map_injective hn
  have hz : hessianSamples F 0 = 0 := by
    funext a b c d
    exact hH0 _ _ (hpair a b) (hpair c d)
  obtain ⟨c, hc, hc0, hrecover⟩ := local_coefficient_choice
    (fun U ↦ coefficientFamily (K := K) (G U)) (hessianSamples F)
    ((coefficientFamily (K := K) (n := n)).differentiableAt.comp 0 hG)
    (hessianSamples_differentiable F hF) hi hz
  let B : M → M := fun U ↦ (c U).1
  let S : M → M := fun U ↦ (c U).2
  refine ⟨B, S,
    ((symmetricMatrices (K := K) (n := n)).subtypeL.differentiableAt.comp 0 hc.fst),
    ((symmetricMatrices (K := K) (n := n)).subtypeL.differentiableAt.comp 0 hc.snd),
    ?_, ?_, ?_, ?_⟩
  · simp [B, hc0]
  · simp [S, hc0]
  · exact fun U ↦ ⟨(c U).1.property, (c U).2.property⟩
  · filter_upwards [hpoint, hrecover] with U hp hr
    intro hzero X Y hX hY
    obtain ⟨B₀, S₀, hB₀, hS₀, he⟩ := hp hzero
    let p : Coefficients K n := (⟨B₀, hB₀⟩, ⟨S₀, hS₀⟩)
    have hv : coefficientFamily (K := K) (G U) p = hessianSamples F U := by
      funext a b c d
      rw [coefficientFamily_apply, model_apply]
      exact (he _ _ (hpair a b) (hpair c d)).symm
    have hcp : c U = p := hr p hv
    change hessian F U X Y = gaugeHessian (G U) (c U).1 X Y +
      ricciHessian (G U) (c U).2 X Y
    rw [hcp]
    exact he X Y hX hY

/-- The normalized first-jet interface follows from ordinary regularity and
pointwise algebraic decomposability. No coefficient lift is an input. -/
theorem exists_normalizedData (hn : 3 ≤ n) (F : M → K) (G : M → M)
    (hF : ContDiffAt K 3 F 0) (hbase : F 0 = 0)
    (hdF : ∀ X, fderiv K F 0 X = X.trace)
    (hG : DifferentiableAt K G 0) (hG0 : G 0 = 1)
    (hH0 : ∀ X Y : M, X.IsSymm → Y.IsSymm → hessian F 0 X Y = 0)
    (hpoint : ∀ᶠ U in 𝓝 0, F U = 0 → ∃ B S : M,
      B.IsSymm ∧ S.IsSymm ∧ ∀ X Y, X.IsSymm → Y.IsSymm →
        hessian F U X Y = gaugeHessian (G U) B X Y + ricciHessian (G U) S X Y) :
    ∃ B S : M → M, NormalizedData F G B S ∧ ∀ U, (B U).IsSymm ∧ (S U).IsSymm := by
  obtain ⟨B, S, hB, hS, hB0, hS0, hsymm, he⟩ :=
    exists_differentiable_coefficients hn F G hF hG hG0 hH0 hpoint
  exact ⟨B, S, ⟨hF, hbase, hdF, hG0, hB0, hS0, hG, hB, hS,
    Filter.Eventually.of_forall (fun U ↦ (hsymm U).2), he⟩, hsymm⟩

/-- The normalized tangent cubic follows from pointwise decompositions alone:
neither a differentiable coefficient lift nor tangent curves are hypotheses. -/
theorem thirdDerivative_of_pointwise_decomposition (hn : 4 ≤ n) (F : M → K) (G : M → M)
    (hF : ContDiffAt K 3 F 0) (hbase : F 0 = 0)
    (hdF : ∀ X, fderiv K F 0 X = X.trace)
    (hG : DifferentiableAt K G 0) (hG0 : G 0 = 1)
    (hH0 : ∀ X Y : M, X.IsSymm → Y.IsSymm → hessian F 0 X Y = 0)
    (hpoint : ∀ᶠ U in 𝓝 0, F U = 0 → ∃ B S : M,
      B.IsSymm ∧ S.IsSymm ∧ ∀ X Y, X.IsSymm → Y.IsSymm →
        hessian F U X Y = gaugeHessian (G U) B X Y + ricciHessian (G U) S X Y) :
    ∃ b : K, ∀ Z X Y, IsTraceFreeSymm Z → IsTraceFreeSymm X → IsTraceFreeSymm Y →
      thirdDerivative F Z X Y = b * traceCubePolar X Y Z := by
  obtain ⟨B, S, D, _⟩ := exists_normalizedData (by omega) F G hF hbase hdF hG hG0 hH0 hpoint
  exact FKNTangentCurves.thirdDerivative_eq_traceCubePolar F G B S hn D

end IntegrableSystems.HeavenlyLattice.FKNCoefficientRegularity
