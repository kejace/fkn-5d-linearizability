module

public import IntegrableSystems.HeavenlyLattice.FKNDegenerateGTMain
import Mathlib
import all IntegrableSystems.HeavenlyLattice.FKNRiccatiIntegration

/-!
# Analytic ingredients for the degenerate-symbol germ bridge

All regularity statements use real Fréchet derivatives and the elementwise
matrix norm. Rank persistence uses a fixed invertible minor after constant
changes of row and column frame. The symbol itself is never inverted.

This is a partial bridge: the raw third-jet-to-Riccati PDE, `RiccatiPath`
construction, and the final linearization and rank-constancy germ theorems
are not proved in this module.
-/

noncomputable section

namespace IntegrableSystems.HeavenlyLattice.FKNDegenerateGermBridge

open Matrix Set Filter FKNDegenerateGTMain FKNRiccatiIntegration
open scoped Topology BigOperators Matrix.Norms.Elementwise

variable {d : ℕ}
public abbrev Mat := Matrix (Fin d) (Fin d) ℝ

@[reducible] local instance : AddCommGroup (Mat (d := d)) :=
  (inferInstance : NormedAddCommGroup (Mat (d := d))).toAddCommGroup
@[reducible] local instance : AddCommMonoid (Mat (d := d)) :=
  (inferInstance : NormedAddCommGroup (Mat (d := d))).toAddCommMonoid
@[reducible] local instance : TopologicalSpace (Mat (d := d)) :=
  (inferInstance : NormedAddCommGroup (Mat (d := d))).toUniformSpace.toTopologicalSpace
@[reducible] local instance : Module ℝ (Mat (d := d)) :=
  (inferInstance : NormedSpace ℝ (Mat (d := d))).toModule

/-- Matrix rank cannot decrease near a point of continuity. A single maximal
minor in fixed row and column frames witnesses the lower bound throughout
the resulting neighborhood. -/
public theorem symbol_rank_eventually_ge
    {X : Type*} [TopologicalSpace X] (G : X → Mat (d := d)) (p : X)
    (hG : ContinuousAt G p) : ∀ᶠ u in 𝓝 p, (G p).rank ≤ (G u).rank := by
  classical
  obtain ⟨A, B, e, hA, hB, he⟩ := Matrix.exists_rank_normal_form (G p)
  let ι : Fin (G p).rank → Fin d := fun i ↦ e.symm (Sum.inl i)
  let minor := fun u ↦ (A * G u * B).submatrix ι ι
  have hm : minor p = 1 := by
    ext i j
    simp [minor, he, ι, Matrix.one_apply]
  have hc : ContinuousAt (fun u ↦ (minor u).det) p := by
    apply (continuous_id.matrix_det.continuousAt).comp
    apply continuousAt_pi.mpr
    intro i
    apply continuousAt_pi.mpr
    intro j
    change ContinuousAt (fun u ↦ (A * G u * B) (ι i) (ι j)) p
    fun_prop
  have hn : ∀ᶠ u in 𝓝 p, (minor u).det ≠ 0 :=
    hc.eventually_ne (by rw [hm, Matrix.det_one]; exact one_ne_zero)
  filter_upwards [hn] with u hu
  have hr : (minor u).rank = (G p).rank := by
    simpa using Matrix.rank_of_det_ne_zero hu
  calc (G p).rank = (minor u).rank := hr.symm
    _ ≤ (A * G u * B).rank := Matrix.rank_submatrix_le _ ι ι
    _ = (G u).rank := by
      rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _
        ((Matrix.isUnit_iff_isUnit_det _).mp hB),
        Matrix.rank_mul_eq_right_of_isUnit_det _ _
        ((Matrix.isUnit_iff_isUnit_det _).mp hA)]

/-- Rank persistence and shear invertibility can be imposed simultaneously
inside any prescribed open neighborhood. -/
public theorem exists_rank_shear_neighborhood
    {X : Type*} [TopologicalSpace X] (G V : X → Mat (d := d))
    (p : X) (S₀ : Mat (d := d)) (U : Set X)
    (hU : IsOpen U) (hp : p ∈ U) (hG : ContinuousAt G p)
    (hV : ContinuousAt V p) (hVp : V p = 0) (hr : 5 ≤ (G p).rank) :
    ∃ W : Set X, IsOpen W ∧ p ∈ W ∧ W ⊆ U ∧
      ∀ u ∈ W, 5 ≤ (G u).rank ∧ IsUnit (1 + S₀ * V u) := by
  have hi : ∀ᶠ u in 𝓝 p, (1 + S₀ * V u).det ≠ 0 := by
    have hv : Tendsto V (𝓝 p) (𝓝 0) := hVp ▸ hV
    exact hv.eventually (shear_denominator_eventually_invertible S₀)
  have hall : ∀ᶠ u in 𝓝 p,
      u ∈ U ∧ 5 ≤ (G u).rank ∧ IsUnit (1 + S₀ * V u) := by
    filter_upwards [hU.mem_nhds hp, symbol_rank_eventually_ge G p hG, hi] with u hu hg hi
    exact ⟨hu, hr.trans hg, (Matrix.isUnit_iff_isUnit_det _).mpr hi.isUnit⟩
  obtain ⟨W, hW, hWo, hpW⟩ := mem_nhds_iff.mp hall
  exact ⟨W, hWo, hpW, fun u hu ↦ (hW hu).1, fun u hu ↦ (hW hu).2⟩

open FKNCoefficientRegularity FKNFirstJetDifferentiation FKNProlongation
  FKNHessianReconstruction

/-- The symmetric trace-dual of the actual first derivative. The half-weight
on off-diagonal symmetric units is built into `symPair`. -/
@[expose] public def rawSymbol (F : Mat (d := d) → ℝ) (u : Mat (d := d)) : Mat (d := d) :=
  fun i j ↦ fderiv ℝ F u (symPair i j)

/-- The canonical symbol is symmetric, including away from the zero set. -/
public theorem rawSymbol_isSymm (F : Mat (d := d) → ℝ) (u : Mat (d := d)) :
    (rawSymbol F u).IsSymm := by
  ext i j
  simp [rawSymbol, symPair, add_comm]

/-- The trace convention agrees with the actual differential on symmetric
directions. No extension of the defining function to skew directions enters. -/
public theorem rawSymbol_trace (F : Mat (d := d) → ℝ) (u Z : Mat (d := d))
    (hZ : Z.IsSymm) : (rawSymbol F u * Z).trace = fderiv ℝ F u Z := by
  classical
  conv_rhs => rw [symmetric_expansion Z hZ]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, rawSymbol,
    map_sum, map_smul, smul_eq_mul, hZ.apply]
  congr 1
  funext i
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

/-- A raw `C³` function has a `C²` symbol. -/
public theorem rawSymbol_contDiffAt (F : Mat (d := d) → ℝ) (p : Mat (d := d))
    (hF : ContDiffAt ℝ 3 F p) : ContDiffAt ℝ 2 (rawSymbol F) p := by
  apply contDiffAt_pi.mpr
  intro i
  apply contDiffAt_pi.mpr
  intro j
  exact (hF.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const

/-- A nonzero symbol entry supplies a symmetric transverse vector with
unit defining derivative. In particular the rank-five hypothesis supplies
the regularity input to a hypersurface chart. -/
public theorem exists_symmetric_normal_of_rank
    (F : Mat (d := d) → ℝ) (p : Mat (d := d)) (hr : 5 ≤ (rawSymbol F p).rank) :
    ∃ N : Mat (d := d), N.IsSymm ∧ fderiv ℝ F p N = 1 := by
  classical
  have hg : rawSymbol F p ≠ 0 := by
    intro hz
    simp [hz] at hr
  obtain ⟨i, j, hij⟩ : ∃ i j, rawSymbol F p i j ≠ 0 := by
    by_contra! hh
    apply hg
    ext i j
    exact hh i j
  have hs : (symPair (K := ℝ) i j).IsSymm := by
    simp [symPair, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_single, add_comm]
  refine ⟨(rawSymbol F p i j)⁻¹ • symPair i j, hs.smul _, ?_⟩
  simpa only [map_smul, smul_eq_mul, rawSymbol] using inv_mul_cancel₀ hij

/-- The actual second derivative has `C¹` symmetric-unit samples. -/
public theorem hessianSamples_contDiffAt (F : Mat (d := d) → ℝ) (p : Mat (d := d))
    (hF : ContDiffAt ℝ 3 F p) : ContDiffAt ℝ 1 (hessianSamples F) p := by
  have hc : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ F)) p :=
    (hF.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)
  apply contDiffAt_pi.mpr
  intro a
  apply contDiffAt_pi.mpr
  intro b
  apply contDiffAt_pi.mpr
  intro c
  apply contDiffAt_pi.mpr
  intro e
  exact (hc.clm_apply contDiffAt_const).clm_apply contDiffAt_const

private theorem local_C1_lift
    {K X E Y : Type*} [RCLike K]
    [NormedAddCommGroup X] [NormedSpace K X]
    [NormedAddCommGroup E] [NormedSpace K E] [FiniteDimensional K E]
    [NormedAddCommGroup Y] [NormedSpace K Y] [FiniteDimensional K Y]
    (L : X → E →L[K] Y) (H : X → Y) (p : X)
    (hL : ContDiffAt K 1 L p) (hH : ContDiffAt K 1 H p)
    (hi : Function.Injective (L p)) :
    ∃ c : X → E, ContDiffAt K 1 c p ∧
      ∀ᶠ u in 𝓝 p, ∀ v, L u v = H u → c u = v := by
  let : CompleteSpace E := FiniteDimensional.completeSpace K E
  obtain ⟨A, hA⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional hi
  let T : X → E →L[K] E := fun u ↦ A.comp (L u)
  have hT : ContDiffAt K 1 T p := contDiffAt_const.clm_comp hL
  have hTp : T p = 1 := by ext v; exact hA v
  have hinv : ContDiffAt K 1 Ring.inverse (T p) := by
    rw [hTp]
    exact contDiffAt_ringInverse K (1 : (E →L[K] E)ˣ)
  let c : X → E := fun u ↦ Ring.inverse (T u) (A (H u))
  refine ⟨c, (hinv.comp p hT).clm_apply (A.contDiff.contDiffAt.comp p hH), ?_⟩
  have hu : ∀ᶠ u in 𝓝 p, IsUnit (T u) :=
    hT.continuousAt (Units.isOpen.mem_nhds (hTp ▸ isUnit_one))
  filter_upwards [hu] with u hu v hv
  change Ring.inverse (T u) (A (H u)) = v
  rw [← hv]
  change (Ring.inverse (T u) * T u) v = v
  rw [Ring.inverse_mul_cancel _ hu]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem family_contDiffAt
    {K X : Type*} [RCLike K] [NormedAddCommGroup X] [NormedSpace K X]
    (G : X → Matrix (Fin d) (Fin d) K) (p : X) (hG : ContDiffAt K 1 G p) :
    ContDiffAt K 1 (fun u ↦ coefficientFamily (K := K) (G u)) p :=
  ((FKNRiccatiIntegration.regularityFamily (K := K) (d := d)).contDiff.contDiffAt.comp p hG)

/-- A fixed left inverse gives ambient `C¹` fields recovering every pointwise
reconstruction wherever it exists. In particular, decomposition need only
hold on the hypersurface, rather than on an ambient open neighborhood. -/
public theorem exists_contDiffAt_coefficient_lift
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (G : X → Mat (d := d)) (H : X → Samples ℝ d) (p : X)
    (hG : ContDiffAt ℝ 1 G p) (hH : ContDiffAt ℝ 1 H p)
    (hs : (G p).IsSymm) (hr : 5 ≤ (G p).rank) :
    ∃ c : X → Coefficients ℝ d, ContDiffAt ℝ 1 c p ∧
      ∀ᶠ u in 𝓝 p, ∀ v : Coefficients ℝ d,
        coefficientFamily (K := ℝ) (G u) v = H u → c u = v := by
  apply local_C1_lift (fun u ↦ coefficientFamily (K := ℝ) (G u)) H p
    (family_contDiffAt G p hG)
    hH
    (degenerate_coefficient_map_injective_real (G p) hs hr)

/-- Rank five and raw `C³` regularity give a regular ambient selector for the
coefficient samples, without assuming regularity of any pointwise choice. -/
public theorem raw_C3_coefficient_lift
    (F : Mat (d := d) → ℝ) (p : Mat (d := d))
    (hF : ContDiffAt ℝ 3 F p) (hr : 5 ≤ (rawSymbol F p).rank) :
    ∃ c : Mat (d := d) → Coefficients ℝ d, ContDiffAt ℝ 1 c p ∧
      ∀ᶠ u in 𝓝 p, ∀ v : Coefficients ℝ d,
        coefficientFamily (K := ℝ) (rawSymbol F u) v = hessianSamples F u → c u = v :=
  exists_contDiffAt_coefficient_lift (rawSymbol F) (hessianSamples F) p
    ((rawSymbol_contDiffAt F p hF).of_le (by norm_num))
    (hessianSamples_contDiffAt F p hF) (rawSymbol_isSymm F p) hr

/-- The actual second Fréchet derivative, bundled for the cleared GT test. -/
@[expose] public def rawHessian (F : Mat (d := d) → ℝ) (u : Mat (d := d)) :
    Mat (d := d) →ₗ[ℝ] Mat (d := d) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun A B ↦ fderiv ℝ (fderiv ℝ F) u A B)
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)

private theorem complexify_restrict
    (H : Mat (d := d) →ₗ[ℝ] Mat (d := d) →ₗ[ℝ] ℝ) (A B : Mat (d := d)) :
    complexifyHessian H (A.map Complex.ofReal) (B.map Complex.ofReal) = (H A B : ℂ) := by
  classical
  have expand (M : Mat (d := d)) :
      M = ∑ i : Fin d × Fin d, M i.1 i.2 • Matrix.single i.1 i.2 1 := by
    simpa only [Fintype.sum_prod_type, Matrix.smul_single, smul_eq_mul, mul_one] using
      Matrix.matrix_eq_sum_single M
  have he : H A B = ∑ i : Fin d × Fin d, ∑ j : Fin d × Fin d,
      H (Matrix.single i.1 i.2 1) (Matrix.single j.1 j.2 1) * A i.1 i.2 * B j.1 j.2 := by
    conv_lhs => rw [expand A, expand B]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [FKNRiccatiIntegration.complexify_apply, he]
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Matrix.map_apply]

private theorem symPair_rankOne {K : Type*} [Field K] [CharZero K] (i j : Fin d) :
    symPair (K := K) i j = (1 / 2 : K) •
      (FKNGibbonsTsarev.rankOne (Pi.single i 1 + Pi.single j 1) -
        FKNGibbonsTsarev.rankOne (Pi.single i 1) -
        FKNGibbonsTsarev.rankOne (Pi.single j 1)) := by
  classical
  ext a b
  simp [symPair, FKNGibbonsTsarev.rankOne, Matrix.single_apply, Pi.single_apply,
    Pi.add_apply, ite_and, eq_comm]; split_ifs <;> norm_num

private theorem rankOne_determines_samples {K : Type*} [Field K] [CharZero K]
    (H J : Matrix (Fin d) (Fin d) K →ₗ[K] Matrix (Fin d) (Fin d) K →ₗ[K] K)
    (he : ∀ x y, H (FKNGibbonsTsarev.rankOne x) (FKNGibbonsTsarev.rankOne y) =
      J (FKNGibbonsTsarev.rankOne x) (FKNGibbonsTsarev.rankOne y)) (a b c e : Fin d) :
    H (symPair a b) (symPair c e) = J (symPair a b) (symPair c e) := by
  rw [symPair_rankOne a b, symPair_rankOne c e]
  simp only [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, he]

set_option backward.isDefEq.respectTransparency false in
/-- The complex GT test on an arbitrary tested subset supplies real `C¹`
coefficient fields. The pair retains the sampled convention `(C, -S)`.
No regularity of pointwise algebraic choices is assumed. -/
public theorem raw_C3_gt_coefficient_fields
    (F : Mat (d := d) → ℝ) (p : Mat (d := d)) (Ω : Set (Mat (d := d)))
    (T : Mat (d := d) → Matrix (Fin d) (Fin d) ℂ →
      Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ → ℂ)
    (hF : ContDiffAt ℝ 3 F p) (hr : 5 ≤ (rawSymbol F p).rank)
    (hGT : ∀ᶠ u in 𝓝 p, u ∈ Ω → ClearedGT
      ((rawSymbol F u).map Complex.ofReal) (complexifyHessian (rawHessian F u)) (T u)) :
    ∃ c : Mat (d := d) → Coefficients ℝ d, ContDiffAt ℝ 1 c p ∧
      ∀ᶠ u in 𝓝 p, u ∈ Ω → ∀ x y : Fin d → ℂ,
        complexifyHessian (rawHessian F u) (FKNGibbonsTsarev.rankOne x)
          (FKNGibbonsTsarev.rankOne y) = FKNSymbolRiccati.hSC
            ((rawSymbol F u).map Complex.ofReal)
            ((-(c u).2 : Mat (d := d)).map Complex.ofReal)
            (((c u).1 : Mat (d := d)).map Complex.ofReal) x y := by
  obtain ⟨c, hc, hec⟩ := raw_C3_coefficient_lift F p hF hr
  refine ⟨c, hc, ?_⟩
  filter_upwards [hec, hF.eventually (by simp), hGT,
    symbol_rank_eventually_ge (rawSymbol F) p (rawSymbol_contDiffAt F p hF).continuousAt]
    with u hu hFu hgt hru hΩ
  have hs : ∀ A B, rawHessian F u A B = rawHessian F u B A := by
    intro A B
    exact (hFu.isSymmSndFDerivAt (by norm_num)) A B
  obtain ⟨sc, hsc, _⟩ := degenerate_gt_reconstruction_real (rawSymbol F u)
    (rawSymbol_isSymm F u) (hr.trans hru) (rawHessian F u) (T u) hs (hgt hΩ)
  let v : Coefficients ℝ d := (⟨sc.2, hsc.2.1⟩, ⟨-sc.1, hsc.1.neg⟩)
  have hm : ∀ x y : Fin d → ℂ,
      complexifyHessian (rawHessian F u) (FKNGibbonsTsarev.rankOne x)
        (FKNGibbonsTsarev.rankOne y) = model ((rawSymbol F u).map Complex.ofReal)
          (sc.2.map Complex.ofReal) ((-sc.1).map Complex.ofReal)
          (FKNGibbonsTsarev.rankOne x) (FKNGibbonsTsarev.rankOne y) := by
    intro x y
    rw [FKNRiccatiIntegration.model_rankOne _ _ _
      ((rawSymbol_isSymm F u).map _) (hsc.1.neg.map _)]
    have hn : -((-sc.1).map Complex.ofReal) = sc.1.map Complex.ofReal := by
      ext i j
      simp
    rw [hn]
    exact hsc.2.2 x y
  have hv : coefficientFamily (K := ℝ) (rawSymbol F u) v = hessianSamples F u := by
    funext a b e f
    rw [coefficientFamily_apply]
    change model (rawSymbol F u) sc.2 (-sc.1) (symPair a b) (symPair e f) =
      rawHessian F u (symPair a b) (symPair e f)
    apply Complex.ofReal_injective
    have hh := rankOne_determines_samples _ _ hm a b e f
    rw [← FKNRiccatiIntegration.symPair_complex a b,
      ← FKNRiccatiIntegration.symPair_complex e f, complexify_restrict,
      ← FKNRiccatiIntegration.model_complex] at hh
    exact hh.symm
  have hcv : c u = v := hu v hv
  rw [hcv]
  simpa only [v, neg_neg, FKNSymbolRiccati.hSC] using hsc.2.2

/-- Real tangent identities extend to complex tangent directions by taking
real and imaginary parts. No density of real null vectors is required. -/
public theorem complex_tangent_vanishing
    {Y : Type*} [AddCommGroup Y] [Module ℂ Y]
    (G : Mat (d := d)) (L : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Y)
    (hL : ∀ Z : Mat (d := d), Z.IsSymm → (G * Z).trace = 0 →
      L (Z.map Complex.ofReal) = 0)
    (Z : Matrix (Fin d) (Fin d) ℂ) (hs : Z.IsSymm)
    (ht : (G.map Complex.ofReal * Z).trace = 0) : L Z = 0 := by
  have hre : (G * Z.map Complex.re).trace = 0 := by
    have hh := congrArg Complex.re ht
    simpa [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.mul_re] using hh
  have him : (G * Z.map Complex.im).trace = 0 := by
    have hh := congrArg Complex.im ht
    simpa [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.mul_im] using hh
  have hd : Z = (Z.map Complex.re).map Complex.ofReal +
      Complex.I • (Z.map Complex.im).map Complex.ofReal := by
    ext i j
    simpa [smul_eq_mul, mul_comm] using (Complex.re_add_im (Z i j)).symm
  rw [hd, map_add, map_smul, hL _ (hs.map _) hre, hL _ (hs.map _) him,
    smul_zero, add_zero]

/-- The ordinary chain rule gives tangency for a curve lying in the equation
near the differentiation parameter. -/
public theorem rawSymbol_curve_tangent
    (F : Mat (d := d) → ℝ) {γ : ℝ → Mat (d := d)} {Z : Mat (d := d)} {t : ℝ}
    (hF : DifferentiableAt ℝ F (γ t)) (hγ : HasDerivAt γ Z t)
    (hZ : Z.IsSymm) (hz : ∀ᶠ s in 𝓝 t, F (γ s) = 0) :
    (rawSymbol F (γ t) * Z).trace = 0 := by
  rw [rawSymbol_trace F (γ t) Z hZ]
  exact (hF.hasFDerivAt.comp_hasDerivAt t hγ).unique
    ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hz)

set_option backward.isDefEq.respectTransparency false in
/-- Differentiating the actual reconstructed Hessian along a real curve
produces precisely the variation in the algebraic Riccati theorem. -/
public theorem differentiate_hSC_on_curve
    (F : Mat (d := d) → ℝ) (G S C : ℝ → Mat (d := d))
    {γ : ℝ → Mat (d := d)} {Z D sigma dC : Mat (d := d)} {t : ℝ}
    (hF : ContDiffAt ℝ 3 F (γ t)) (hγ : HasDerivAt γ Z t)
    (hG : HasDerivAt G D t) (hS : HasDerivAt S sigma t) (hC : HasDerivAt C dC t)
    (x y : Fin d → ℝ)
    (he : ∀ᶠ s in 𝓝 t, hessian F (γ s)
      (FKNGibbonsTsarev.rankOne x) (FKNGibbonsTsarev.rankOne y) =
        FKNSymbolRiccati.hSC (G s) (S s) (C s) x y) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ F)) (γ t) Z
      (FKNGibbonsTsarev.rankOne x) (FKNGibbonsTsarev.rankOne y) =
        FKNSymbolRiccati.hSCVariation (G t) (S t) (C t) D sigma dC x y := by
  have hc : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ F)) (γ t) :=
    (hF.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)
  have hd := hc.differentiableAt_one.hasFDerivAt.comp_hasDerivAt t hγ
  have hh := (hd.clm_apply (hasDerivAt_const t (FKNGibbonsTsarev.rankOne x))).clm_apply
    (hasDerivAt_const t (FKNGibbonsTsarev.rankOne y))
  simpa only [map_zero, add_zero] using
    hh.unique ((hSC_hasDerivAt hG hS hC x y).congr_of_eventuallyEq he)

section ZeroSetChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

@[reducible] local instance : AddCommGroup ℝ :=
  (inferInstance : NormedAddCommGroup ℝ).toAddCommGroup
@[reducible] local instance : Module ℝ ℝ :=
  (inferInstance : NormedSpace ℝ ℝ).toModule

set_option backward.isDefEq.respectTransparency false in
private theorem zero_chart_inverse (F : E → ℝ) (p N : E)
    (hF : ContDiffAt ℝ 3 F p) (hp : F p = 0) (hN : fderiv ℝ F p N = 1) :
    ∃ ψ g : E → E, ψ 0 = 0 ∧ g 0 = 0 ∧ ContDiffAt ℝ 3 g 0 ∧
      HasFDerivAt g (ContinuousLinearMap.id ℝ E) 0 ∧ ContinuousAt ψ 0 ∧
      (∀ v, fderiv ℝ F p (ψ v) = F (p + v)) ∧
      (∀ᶠ v in 𝓝 0, ψ (g v) = v) ∧ ∀ᶠ v in 𝓝 0, g (ψ v) = v := by
  let L := fderiv ℝ F p
  let ψ : E → E := fun v ↦ v + (F (p + v) - L v) • N
  have hψ0 : ψ 0 = 0 := by simp [ψ, hp]
  have ht : HasFDerivAt (fun v : E ↦ F (p + v)) L 0 := by
    have hf : HasFDerivAt F L (p + (0 : E)) := by
      simpa only [add_zero] using (hF.differentiableAt (by norm_num)).hasFDerivAt
    simpa only [ContinuousLinearMap.comp_id, Function.comp_def] using
      hf.comp 0 ((hasFDerivAt_id (𝕜 := ℝ) (0 : E)).const_add p)
  have hz : HasFDerivAt (fun v : E ↦ F (p + v) - L v) (0 : E →L[ℝ] ℝ) 0 := by
    simpa only [sub_self, Pi.sub_def] using ht.sub L.hasFDerivAt
  have hd : HasFDerivAt ψ (ContinuousLinearMap.id ℝ E) 0 := by
    simpa [ψ, Pi.add_def] using
      (hasFDerivAt_id (𝕜 := ℝ) (0 : E)).add (hz.smul_const N)
  have hc : ContDiffAt ℝ 3 ψ 0 := by
    have hf : ContDiffAt ℝ 3 (fun v : E ↦ F (p + v)) 0 := by
      have hf0 : ContDiffAt ℝ 3 F (p + (0 : E)) := by simpa only [add_zero] using hF
      exact hf0.comp 0 (contDiffAt_const.add contDiffAt_id)
    exact contDiffAt_id.add ((hf.sub L.contDiff.contDiffAt).smul_const N)
  let e := ContinuousLinearEquiv.refl ℝ E
  have hs := hc.hasStrictFDerivAt (show HasFDerivAt ψ (e : E →L[ℝ] E) 0 from hd)
    (by norm_num)
  let g := hs.localInverse ψ e 0
  have hg0 : g 0 = 0 := by simpa only [hψ0] using hs.localInverse_apply_image
  have hgc : ContDiffAt ℝ 3 g 0 := by
    simpa [g, hs, ContDiffAt.localInverse, hψ0] using
      hc.to_localInverse (f' := e) hd (by norm_num)
  have hgd : HasFDerivAt g (ContinuousLinearMap.id ℝ E) 0 := by
    simpa [g, e, hψ0] using hs.to_localInverse.hasFDerivAt
  refine ⟨ψ, g, hψ0, hg0, hgc, hgd, hd.continuousAt, ?_, ?_,
    hs.eventually_left_inverse⟩
  · intro v
    simp only [ψ, map_add, map_smul, L, hN, smul_eq_mul, mul_one]
    ring
  · simpa only [hψ0] using hs.eventually_right_inverse

/-- A regular real `C³` level set admits `C¹` paths to every sufficiently
nearby point. The paths stay in any prescribed open neighborhood. This
applies in particular with `E` the subspace of symmetric matrices. -/
public theorem regular_zero_set_paths (F : E → ℝ) (p N : E)
    (hF : ContDiffAt ℝ 3 F p) (hp : F p = 0) (hN : fderiv ℝ F p N = 1)
    (W : Set E) (hW : IsOpen W) (hpW : p ∈ W) :
    ∃ V : Set E, IsOpen V ∧ p ∈ V ∧ V ⊆ W ∧
      ∀ q ∈ V, F q = 0 → ∃ γ : ℝ → E, γ 0 = p ∧ γ 1 = q ∧
        ∀ t ∈ Icc 0 1, ContDiffAt ℝ 1 γ t ∧ γ t ∈ W ∧ F (γ t) = 0 := by
  obtain ⟨ψ, g, hψ0, hg0, hgc, _, hψc, hlevel, hright, hleft⟩ :=
    zero_chart_inverse F p N hF hp hN
  have hstay : ∀ᶠ v in 𝓝 0, p + g v ∈ W := by
    have hc : ContinuousAt (fun v ↦ p + g v) 0 := continuousAt_const.add hgc.continuousAt
    apply hc (hW.mem_nhds _)
    simpa [hg0] using hpW
  have hall : ∀ᶠ v in 𝓝 0,
      ContDiffAt ℝ 3 g v ∧ ψ (g v) = v ∧ p + g v ∈ W :=
    (hgc.eventually (by simp)).and (hright.and hstay)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hall
  have hsub : Tendsto (fun q : E ↦ q - p) (𝓝 p) (𝓝 0) := by
    simpa using (continuousAt_id (x := p)).sub_const p
  have hnear : ∀ᶠ q in 𝓝 p, q ∈ W ∧ g (ψ (q - p)) = q - p ∧
      ψ (q - p) ∈ Metric.ball 0 r := by
    have hψt : Tendsto ψ (𝓝 (0 : E)) (𝓝 (0 : E)) := by
      simpa only [hψ0] using hψc.tendsto
    filter_upwards [hW.mem_nhds hpW, hsub.eventually hleft,
      (hψt.comp hsub).eventually
        (Metric.ball_mem_nhds (0 : E) hr)] with q hq hl hb
    exact ⟨hq, hl, hb⟩
  obtain ⟨V, hV, hVo, hpV⟩ := mem_nhds_iff.mp hnear
  refine ⟨V, hVo, hpV, fun q hq ↦ (hV hq).1, ?_⟩
  intro q hq hq0
  let v := ψ (q - p)
  have hv : v ∈ Metric.ball 0 r := (hV hq).2.2
  have hlv : fderiv ℝ F p v = 0 := by simpa [v, hq0] using hlevel (q - p)
  let γ : ℝ → E := fun t ↦ p + g (t • v)
  refine ⟨γ, by simp [γ, hg0], ?_, ?_⟩
  · simp [γ, v, (hV hq).2.1]
  · intro t ht
    have htv : t • v ∈ Metric.ball 0 r := by
      rw [Metric.mem_ball, dist_zero_right] at hv ⊢
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg v) ht.2).trans_lt hv
    obtain ⟨hc, he, hw⟩ := hball htv
    refine ⟨contDiffAt_const.add ((hc.of_le (by norm_num)).comp t
      (contDiffAt_id.smul_const v)), hw, ?_⟩
    have hh := congrArg (fderiv ℝ F p) he
    rw [hlevel, map_smul, hlv, smul_zero] at hh
    exact hh

end ZeroSetChart

section GraphUniqueness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

@[reducible] local instance : AddCommGroup ℝ :=
  (inferInstance : NormedAddCommGroup ℝ).toAddCommGroup
@[reducible] local instance : Module ℝ ℝ :=
  (inferInstance : NormedSpace ℝ ℝ).toModule

set_option backward.isDefEq.respectTransparency false in
/-- Containment of two regular hypersurface graphs implies equality of their
germs. It is containment, together with implicit graph uniqueness, that
forces equality; equality of their derivatives alone would not suffice. -/
public theorem zero_set_germ_eq_of_inclusion
    (F Q : E × ℝ → ℝ) (hF : ContDiffAt ℝ 1 F 0) (hQ : ContDiffAt ℝ 1 Q 0)
    (hF0 : F 0 = 0) (hQ0 : Q 0 = 0)
    (hFt : (fderiv ℝ F 0 ∘L ContinuousLinearMap.inr ℝ E ℝ).IsInvertible)
    (hQt : (fderiv ℝ Q 0 ∘L ContinuousLinearMap.inr ℝ E ℝ).IsInvertible)
    (hinc : ∀ᶠ v in 𝓝 0, F v = 0 → Q v = 0) :
    ∀ᶠ v in 𝓝 0, F v = 0 ↔ Q v = 0 := by
  let f := hF.implicitFunction (by norm_num) hFt
  let g := hQ.implicitFunction (by norm_num) hQt
  have hf0 : f 0 = 0 := hF.implicitFunction_apply_self (by norm_num) hFt
  have hfc : ContinuousAt f 0 :=
    (hF.contDiffAt_implicitFunction (by norm_num) hFt).continuousAt
  have hlift : Tendsto (fun x ↦ (x, f x)) (𝓝 0) (𝓝 (0 : E × ℝ)) := by
    simpa only [hf0, id_eq, Prod.zero_eq_mk] using
      ((continuousAt_id (x := (0 : E))).prodMk hfc).tendsto
  have hfi : ∀ᶠ v in 𝓝 0, F v = 0 ↔ f v.1 = v.2 := by
    simpa only [hF0] using hF.eventually_apply_eq_iff_implicitFunction (by norm_num) hFt
  have hqi : ∀ᶠ v in 𝓝 0, Q v = 0 ↔ g v.1 = v.2 := by
    simpa only [hQ0] using hQ.eventually_apply_eq_iff_implicitFunction (by norm_num) hQt
  have hfg : ∀ᶠ x in 𝓝 0, g x = f x := by
    have hfz : ∀ᶠ x in 𝓝 0, F (x, f x) = 0 := by
      simpa only [hF0, f, Prod.fst_zero] using
        hF.eventually_apply_implicitFunction (by norm_num) hFt
    filter_upwards [hfz, hlift.eventually hinc, hlift.eventually hqi] with x hz hi hq
    exact hq.mp (hi hz)
  filter_upwards [hfi, hqi, (continuous_fst.tendsto (0 : E × ℝ)).eventually hfg]
    with v hf hq he
  rw [← he] at hf
  exact hf.trans hq.symm

end GraphUniqueness

end IntegrableSystems.HeavenlyLattice.FKNDegenerateGermBridge
