module

public import IntegrableSystems.HeavenlyLattice.FKNDegenerateGermBridge
import all IntegrableSystems.HeavenlyLattice.FKNDegenerateGermBridge
import all IntegrableSystems.HeavenlyLattice.FKNRiccatiIntegration
import all IntegrableSystems.HeavenlyLattice.FKNSymbolRiccati
import all IntegrableSystems.HeavenlyLattice.FKNProlongation
import all IntegrableSystems.HeavenlyLattice.FKNDegenerateGTMain
import all IntegrableSystems.HeavenlyLattice.FKNCayleyClassification
import Mathlib

/-!
# Real tangent variation for the degenerate FKN equation

All curves and derivatives are real. Complex tangent directions are obtained
by scalar extension of real symmetric tangent directions.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace IntegrableSystems.HeavenlyLattice.FKNDegenerateGermFinal

open Matrix Set Filter FKNDegenerateGermBridge FKNDegenerateGTMain
  FKNRiccatiIntegration FKNSymbolRiccati FKNGibbonsTsarev FKNProlongation FKNHessianReconstruction
open scoped Topology BigOperators Matrix.Norms.Elementwise

variable {d : ℕ}
local notation "M" => Matrix (Fin d) (Fin d) ℝ
local notation "MC" => Matrix (Fin d) (Fin d) ℂ

@[reducible] local instance : AddCommGroup M := (inferInstance : NormedAddCommGroup M).toAddCommGroup
@[reducible] local instance : AddCommMonoid M := (inferInstance : NormedAddCommGroup M).toAddCommMonoid
@[reducible] local instance : TopologicalSpace M := (inferInstance : NormedAddCommGroup M).toUniformSpace.toTopologicalSpace
@[reducible] local instance : Module ℝ M := (inferInstance : NormedSpace ℝ M).toModule

private def entry (i j : Fin d) : MC →ₗ[ℂ] ℂ where
  toFun A := A i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] private theorem entry_apply (i j : Fin d) (A : MC) : entry i j A = A i j := rfl

private def extend {Y : Type*} [AddCommGroup Y] [Module ℂ Y]
    [Module ℝ Y] [IsScalarTower ℝ ℂ Y] (L : M →ₗ[ℝ] Y) : MC →ₗ[ℂ] Y :=
  ∑ i, ∑ j, (entry i j).smulRight (L (Matrix.single i j 1))

private theorem extend_real {Y : Type*} [AddCommGroup Y] [Module ℂ Y]
    [Module ℝ Y] [IsScalarTower ℝ ℂ Y] (L : M →ₗ[ℝ] Y) (Z : M) : extend L (Z.map Complex.ofReal) = L Z := by
  classical
  have he : Z = ∑ i, ∑ j, Z i j • Matrix.single i j 1 := by
    simpa only [Matrix.smul_single, smul_eq_mul, mul_one] using Matrix.matrix_eq_sum_single Z
  conv_rhs => rw [he]
  simp only [extend, LinearMap.sum_apply, LinearMap.smulRight_apply, entry_apply,
    Matrix.map_apply, map_sum, map_smul]
  congr 1
  funext i
  congr 1
  funext j
  exact IsScalarTower.algebraMap_smul ℂ (Z i j) _

private def realMat : M →ₗ[ℝ] MC where
  toFun A := A.map Complex.ofReal
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp [Complex.real_smul]

@[simp] private theorem realMat_apply (A : M) : realMat A = A.map Complex.ofReal := rfl

private def complexDerivative (f : M → M) (u : M) : MC →ₗ[ℂ] MC :=
  extend (realMat.comp (fderiv ℝ f u).toLinearMap)

private def thirdHessian (F : M → ℝ) (u Z : M) : M →ₗ[ℝ] M →ₗ[ℝ] ℝ :=
  (ContinuousLinearMap.coeLM ℝ).comp (fderiv ℝ (fderiv ℝ (fderiv ℝ F)) u Z).toLinearMap

/-- The complex multilinear third jet in the argument order of the cleared
GT polynomial. Its third slot is the direction differentiating the Hessian. -/
@[expose] public def rawThirdJet (F : M → ℝ) (u : M) (A B Z : MC) : ℂ :=
  ∑ i, ∑ j, Z i j * complexifyHessian ((ContinuousLinearMap.coeLM ℝ).comp
      (fderiv ℝ (fderiv ℝ (fderiv ℝ F)) u (Matrix.single i j 1)).toLinearMap) A B

private theorem thirdHessian_linear (F : M → ℝ) (u : M) (A B : MC) :
    IsLinearMap ℝ (fun Z ↦ complexifyHessian (thirdHessian F u Z) A B) := by
  constructor
  · intro X Y
    simp [thirdHessian, complexifyHessian, LinearMap.sum_apply, Finset.sum_add_distrib, add_mul]
  · intro c X
    simp [thirdHessian, complexifyHessian, LinearMap.sum_apply, Finset.mul_sum,
      Complex.real_smul, mul_assoc]

private theorem rawThirdJet_real (F : M → ℝ) (u Z : M) (A B : MC) :
    rawThirdJet F u A B (Z.map Complex.ofReal) = complexifyHessian (thirdHessian F u Z) A B := by
  have he := extend_real (thirdHessian_linear F u A B).mk' Z
  simpa [rawThirdJet, extend, smul_eq_mul, thirdHessian] using he

/-- The real symmetric matrix subspace, with its induced norm and topology. -/
public abbrev Sym (d : ℕ) := FKNCoefficientRegularity.symmetricMatrices (K := ℝ) (n := d)

private theorem tangent_curve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : E → ℝ) (u N Z : E) (hF : ContDiffAt ℝ 3 F u)
    (hu : F u = 0) (hN : fderiv ℝ F u N = 1) (hZ : fderiv ℝ F u Z = 0) :
    ∃ γ : ℝ → E, γ 0 = u ∧ HasDerivAt γ Z 0 ∧ ∀ᶠ t in 𝓝 0, F (γ t) = 0 := by
  obtain ⟨ψ, g, _, hg0, _, hgd, _, hlevel, hright, _⟩ := zero_chart_inverse F u N hF hu hN
  have hl : HasDerivAt (fun t : ℝ ↦ t • Z) Z 0 := by simpa using (hasDerivAt_id (0 : ℝ)).smul_const Z
  have ht : Tendsto (fun t : ℝ ↦ t • Z) (𝓝 0) (𝓝 (0 : E)) := by simpa using hl.continuousAt.tendsto
  refine ⟨fun t ↦ u + g (t • Z), by simp [hg0], ?_, ?_⟩
  · simpa using (hgd.comp_hasDerivAt_of_eq 0 hl (by simp)).const_add u
  · filter_upwards [ht.eventually hright] with t ht
    have hh := congrArg (fderiv ℝ F u) ht
    rw [hlevel, map_smul, hZ, smul_zero] at hh
    exact hh

private theorem map_derivative {f : ℝ → M} {D : M} {t : ℝ} (h : HasDerivAt f D t) :
    HasDerivAt (fun s ↦ (f s).map Complex.ofReal) (D.map Complex.ofReal) t := by
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  exact ((hasDerivAt_pi.mp (hasDerivAt_pi.mp h i)) j).ofReal_comp

private theorem third_on_curve (F : M → ℝ) {γ : ℝ → M} {Z : M} {t : ℝ}
    (hF : ContDiffAt ℝ 3 F (γ t)) (hγ : HasDerivAt γ Z t) (A B : MC) :
    HasDerivAt (fun s ↦ complexifyHessian (rawHessian F (γ s)) A B)
      (complexifyHessian (thirdHessian F (γ t) Z) A B) t := by
  have hc : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ F)) (γ t) :=
    (hF.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)
  have hd := hc.differentiableAt_one.hasFDerivAt.comp_hasDerivAt t hγ
  simp only [FKNRiccatiIntegration.complexify_apply]
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.fun_sum
  intro j _
  simpa only [map_zero, add_zero, rawHessian, thirdHessian,
    LinearMap.comp_apply, ContinuousLinearMap.coeLM_apply, LinearMap.mk₂_apply] using!
    ((((hd.clm_apply (hasDerivAt_const t (Matrix.single i.1 i.2 1))).clm_apply
      (hasDerivAt_const t (Matrix.single j.1 j.2 1))).ofReal_comp.mul_const
        (A i.1 i.2)).mul_const (B j.1 j.2))

private theorem model_trace {K : Type*} [Field K] [CharZero K] (G S C Z Y : Matrix (Fin d) (Fin d) K) :
    model G C (-S) Z Y = (symbolDifferential G S C Z * Y).trace := by
  have hc : (G * Y * S * Z).trace = (S * Z * G * Y).trace := by
    simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (G * Y) (S * Z)
  simp only [model_apply, gaugeHessian, ricciHessian, symbolDifferential,
    Matrix.mul_neg, Matrix.neg_mul, Matrix.trace_add, Matrix.trace_neg,
    Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_sub,
    Matrix.trace_smul, smul_eq_mul]
  rw [hc]
  ring

private theorem differential_symm {K : Type*} [Field K] (G S C Z : Matrix (Fin d) (Fin d) K)
    (hG : G.IsSymm) (hS : S.IsSymm) (hC : C.IsSymm) (hZ : Z.IsSymm) :
    (symbolDifferential G S C Z).IsSymm := by
  simp only [Matrix.IsSymm, symbolDifferential, Matrix.transpose_add,
    Matrix.transpose_sub, Matrix.transpose_neg, Matrix.transpose_mul,
    Matrix.transpose_smul, hG.eq, hS.eq, hC.eq, hZ.eq, Matrix.mul_assoc, Matrix.neg_mul]
  abel

private theorem real_model (G S C : M) (hG : G.IsSymm) (hS : S.IsSymm) (H : M →ₗ[ℝ] M →ₗ[ℝ] ℝ)
    (he : ∀ x y : Fin d → ℂ, complexifyHessian H (rankOne x) (rankOne y) =
      hSC (G.map Complex.ofReal) (S.map Complex.ofReal) (C.map Complex.ofReal) x y)
    (X Y : M) (hX : X.IsSymm) (hY : Y.IsSymm) : H X Y = model G C (-S) X Y := by
  have hm : ∀ x y : Fin d → ℂ, complexifyHessian H (rankOne x) (rankOne y) =
      model (G.map Complex.ofReal) (C.map Complex.ofReal) ((-S).map Complex.ofReal) (rankOne x) (rankOne y) := by
    intro x y
    rw [model_rankOne _ _ _ (hG.map _) (hS.neg.map _)]
    have hn : -(-S).map Complex.ofReal = S.map Complex.ofReal := by ext i j; simp
    rw [hn]
    exact he x y
  have hs (a b c e : Fin d) : H (symPair a b) (symPair c e) =
      model G C (-S) (symPair a b) (symPair c e) := by
    apply Complex.ofReal_injective
    have hh := rankOne_determines_samples _ _ hm a b c e
    rw [← FKNRiccatiIntegration.symPair_complex a b,
      ← FKNRiccatiIntegration.symPair_complex c e, complexify_restrict, ← model_complex] at hh
    exact hh
  conv_lhs => rw [symmetric_expansion X hX, symmetric_expansion Y hY]
  conv_rhs => rw [symmetric_expansion X hX, symmetric_expansion Y hY]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, hs]

private theorem symbol_derivative (F : M → ℝ) (u S C : M)
    (hF : ContDiffAt ℝ 3 F u) (hS : S.IsSymm) (hC : C.IsSymm)
    (he : ∀ x y : Fin d → ℂ, complexifyHessian (rawHessian F u)
      (rankOne x) (rankOne y) = hSC ((rawSymbol F u).map Complex.ofReal)
        (S.map Complex.ofReal) (C.map Complex.ofReal) x y) (Z : M) (hZ : Z.IsSymm) :
    fderiv ℝ (rawSymbol F) u Z = symbolDifferential (rawSymbol F u) S C Z := by
  ext i j
  have hd := ((rawSymbol_contDiffAt F u hF).differentiableAt (by norm_num)).hasFDerivAt
  have hi := hasFDerivAt_pi'.mp (hasFDerivAt_pi'.mp hd i) j
  have hdf := (hF.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)
  have hj := hdf.hasFDerivAt.clm_apply (hasFDerivAt_const (symPair i j) u)
  have hij := congrArg (fun L : M →L[ℝ] ℝ ↦ L Z) (hi.unique hj)
  have hm := real_model (rawSymbol F u) S C (rawSymbol_isSymm F u) hS (rawHessian F u) he Z (symPair i j) hZ
      (by simp [symPair, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_single, add_comm])
  rw [model_trace, trace_mul_symPair _
    (differential_symm _ _ _ _ (rawSymbol_isSymm F u) hS hC hZ)] at hm
  have hi' : (fderiv ℝ (rawSymbol F) u Z) i j = rawHessian F u Z (symPair i j) := by simpa [rawHessian] using! hij
  exact hi'.trans hm

private theorem differential_map (G S C Z : M) : (symbolDifferential G S C Z).map Complex.ofReal =
      symbolDifferential (G.map Complex.ofReal) (S.map Complex.ofReal)
        (C.map Complex.ofReal) (Z.map Complex.ofReal) := by
  ext i j
  simp [symbolDifferential, Matrix.mul_apply, Matrix.trace, smul_eq_mul]

private def variationLinear (G S C : MC) (D sigma DC : MC →ₗ[ℂ] MC) (x y : Fin d → ℂ) : MC →ₗ[ℂ] ℂ where
  toFun Z := hSCVariation G S C (D Z) (sigma Z) (DC Z) x y
  map_add' X Y := by simp only [hSCVariation, map_add, dot_matrix_add]; ring
  map_smul' c X := by
    simp only [hSCVariation, map_smul, FKNGTCovariance.gDot_smul, smul_eq_mul, RingHom.id_apply]
    ring

private theorem symmetric_tangent_curve (F : M → ℝ) (u Z : M)
    (hF : ContDiffAt ℝ 3 F u) (hu : u.IsSymm) (hz : F u = 0)
    (hr : 5 ≤ (rawSymbol F u).rank) (hZ : Z.IsSymm) (ht : (rawSymbol F u * Z).trace = 0) :
    ∃ γ : ℝ → M, γ 0 = u ∧ HasDerivAt γ Z 0 ∧
      (∀ t, (γ t).IsSymm) ∧ ∀ᶠ t in 𝓝 0, F (γ t) = 0 := by
  let E := Sym d
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let ι := E.subtypeL
  let us : E := ⟨u, hu⟩
  obtain ⟨N, hNs, hN⟩ := exists_symmetric_normal_of_rank F u hr
  have hf := hF.comp us ι.contDiff.contDiffAt
  have hd := (hF.differentiableAt (by norm_num)).hasFDerivAt.comp us ι.hasFDerivAt
  have hn : fderiv ℝ (F ∘ ι) us ⟨N, hNs⟩ = 1 := by rw [hd.fderiv]; exact hN
  have ht' : fderiv ℝ (F ∘ ι) us ⟨Z, hZ⟩ = 0 := by rw [hd.fderiv]; exact (rawSymbol_trace F u Z hZ) ▸ ht
  obtain ⟨γ, hγ0, hγd, hγz⟩ := tangent_curve (F ∘ ι) us ⟨N, hNs⟩ ⟨Z, hZ⟩ hf hz hn ht'
  exact ⟨fun t ↦ ι (γ t), congrArg Subtype.val hγ0,
    ι.hasFDerivAt.comp_hasDerivAt 0 hγd, fun t ↦ (γ t).property, hγz⟩

/-- Raw third-jet variation on the real symmetric zero set implies both
Riccati equations. Real and imaginary parts supply every complex null square. -/
public theorem raw_C3_riccati_pde_on_zero_set (F : M → ℝ) (S C : M → M) (u : M)
    (hF : ContDiffAt ℝ 3 F u) (hu : u.IsSymm) (hz : F u = 0)
    (hr : 5 ≤ (rawSymbol F u).rank) (hS : ContDiffAt ℝ 1 S u) (hC : ContDiffAt ℝ 1 C u) (hs : (S u).IsSymm) (hc : (C u).IsSymm)
    (he : ∀ᶠ w in 𝓝 u, w.IsSymm → F w = 0 → ∀ x y : Fin d → ℂ,
      complexifyHessian (rawHessian F w) (rankOne x) (rankOne y) =
        hSC ((rawSymbol F w).map Complex.ofReal) ((S w).map Complex.ofReal) ((C w).map Complex.ofReal) x y)
    (hGT : ClearedGT ((rawSymbol F u).map Complex.ofReal)
      (complexifyHessian (rawHessian F u)) (rawThirdJet F u)) :
    ∀ Z : M, Z.IsSymm → (rawSymbol F u * Z).trace = 0 → fderiv ℝ S u Z = -S u * Z * S u ∧
      fderiv ℝ (rawSymbol F) u Z = -S u * Z * rawSymbol F u -
        rawSymbol F u * Z * S u + (C u * Z).trace • rawSymbol F u := by
  let G := rawSymbol F
  let Gc := (G u).map Complex.ofReal
  let Sc := (S u).map Complex.ofReal
  let Cc := (C u).map Complex.ofReal
  let DG := complexDerivative G u
  let DS := complexDerivative S u
  let DC := complexDerivative C u
  have hH := he.self_of_nhds hu hz
  have hdg (Z : MC) (hZ : Z.IsSymm) (ht : (Gc * Z).trace = 0) : DG Z = symbolDifferential Gc Sc Cc Z := by
    have hh := complex_tangent_vanishing (G u) (DG - differentialLinear Gc Sc Cc) (fun A hA _ ↦ by
        simp only [LinearMap.sub_apply, DG, complexDerivative, extend_real,
          LinearMap.comp_apply, ContinuousLinearMap.coe_coe, realMat_apply,
          differentialLinear_apply]
        rw [symbol_derivative F u (S u) (C u) hF hs hc hH A hA, differential_map]
        exact sub_self _) Z hZ ht
    simpa only [LinearMap.sub_apply, differentialLinear_apply, sub_eq_zero] using hh
  have hvar (x y : Fin d → ℂ) (Z : M) (hZ : Z.IsSymm) (ht : (G u * Z).trace = 0) :
      rawThirdJet F u (rankOne x) (rankOne y) (Z.map Complex.ofReal) =
        hSCVariation Gc Sc Cc (DG (Z.map Complex.ofReal))
          (DS (Z.map Complex.ofReal)) (DC (Z.map Complex.ofReal)) x y := by
    obtain ⟨γ, hγ0, hγd, hγs, hγz⟩ := symmetric_tangent_curve F u Z hF hu hz hr hZ ht
    have hγt : Tendsto γ (𝓝 0) (𝓝 u) := hγ0 ▸ hγd.continuousAt
    have hGd := map_derivative (((rawSymbol_contDiffAt F u hF).differentiableAt
      (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hγd hγ0.symm)
    have hSd := map_derivative (hS.differentiableAt_one.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγd hγ0.symm)
    have hCd := map_derivative (hC.differentiableAt_one.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγd hγ0.symm)
    have hi : ∀ᶠ t in 𝓝 0, complexifyHessian (rawHessian F (γ t))
        (rankOne x) (rankOne y) = hSC ((G (γ t)).map Complex.ofReal)
          ((S (γ t)).map Complex.ofReal) ((C (γ t)).map Complex.ofReal) x y := by
      filter_upwards [hγt.eventually he, hγz] with t ht hz
      exact ht (hγs t) hz x y
    have hh := (third_on_curve F (hγ0.symm ▸ hF) hγd (rankOne x) (rankOne y)).unique
      ((hSC_hasDerivAt hGd hSd hCd x y).congr_of_eventuallyEq hi)
    simpa only [Function.comp_apply, hγ0, rawThirdJet_real, DG, DS, DC,
      complexDerivative, extend_real, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
      realMat_apply, Gc, Sc, Cc, G] using hh
  -- Re(zzᵀ) and Im(zzᵀ) are symmetric real tangents; the bridge combines them.
  have hT (x y z : Fin d → ℂ) (hz : gDot Gc z z = 0) :
      rawThirdJet F u (rankOne x) (rankOne y) (rankOne z) =
        hSCVariation Gc Sc Cc (symbolDifferential Gc Sc Cc (rankOne z))
          (DS (rankOne z)) (DC (rankOne z)) x y := by
    let L := extend (thirdHessian_linear F u (rankOne x) (rankOne y)).mk' - variationLinear Gc Sc Cc DG DS DC x y
    have ht : (Gc * rankOne z).trace = 0 := by
      simpa only [← FKNGTCovariance.conormal_apply, FKNGTCovariance.conormal_rankOne] using hz
    have hzz : (rankOne z).IsSymm := by ext i j; simp [rankOne, mul_comm]
    have hh := complex_tangent_vanishing (G u) L (fun A hA ht ↦ by
      simpa [L, extend, smul_eq_mul, variationLinear, rawThirdJet, thirdHessian]
        using sub_eq_zero.mpr (hvar x y A hA ht)) (rankOne z) hzz ht
    have hv := sub_eq_zero.mp hh
    simpa [L, extend, smul_eq_mul, variationLinear, rawThirdJet, thirdHessian,
      hdg _ hzz ht] using hv
  have hpde := riccati_and_symbol_pde_of_rank_ge_three Gc Sc Cc
    ((rawSymbol_isSymm F u).map _) (hs.map _) (hc.map _)
    (by dsimp [Gc, G]; rw [complexification_rank]; omega) DS DG DC
    (complexifyHessian (rawHessian F u)) (rawThirdJet F u) hH
    (fun z hz ↦ hdg _ (by ext i j; simp [rankOne, mul_comm]) (by
      simpa only [← FKNGTCovariance.conormal_apply, FKNGTCovariance.conormal_rankOne] using hz))
    (fun x y z _ _ hz ↦ hT x y z hz) (fun x y z hx hy hz _ _ _ ↦ hGT x y z hx hy hz)
  intro Z hZ ht
  have htc : (Gc * Z.map Complex.ofReal).trace = 0 := by
    simpa [Gc, G, Matrix.trace, Matrix.mul_apply] using congrArg Complex.ofReal ht
  obtain ⟨h1, h2⟩ := hpde (Z.map Complex.ofReal) (hZ.map _) htc
  constructor
  · ext i j
    have hh := congrArg (fun A : MC ↦ A i j) h1
    simp only [DS, complexDerivative, extend_real, LinearMap.comp_apply,
      ContinuousLinearMap.coe_coe, realMat_apply, Sc] at hh
    exact Complex.ofReal_injective (by simpa [Matrix.mul_apply] using hh)
  · rw [symbol_derivative F u (S u) (C u) hF hs hc hH Z hZ,
      symbolDifferential_tangent _ _ _ _ ht]

/-- Locally reconstructed fields; the third jet is the actual raw third jet.
The reconstruction is required only on the symmetric zero set. -/
public structure C3GTFields (F : M → ℝ) (W : Set M) (S C : M → M) : Prop where
  isOpen : IsOpen W
  regularity : ∀ u ∈ W, ContDiffAt ℝ 3 F u ∧ ContDiffAt ℝ 1 S u ∧ ContDiffAt ℝ 1 C u
  symmetric_S : ∀ u, (S u).IsSymm
  symmetric_C : ∀ u, (C u).IsSymm
  rank_ge : ∀ u ∈ W, 5 ≤ (rawSymbol F u).rank
  reconstruction : ∀ u ∈ W, u.IsSymm → F u = 0 → ∀ x y : Fin d → ℂ,
    complexifyHessian (rawHessian F u) (rankOne x) (rankOne y) =
      hSC ((rawSymbol F u).map Complex.ofReal) ((S u).map Complex.ofReal) ((C u).map Complex.ofReal) x y
  cleared : ∀ u ∈ W, u.IsSymm → F u = 0 → ClearedGT
    ((rawSymbol F u).map Complex.ofReal) (complexifyHessian (rawHessian F u)) (rawThirdJet F u)

/-- A real `C¹` curve in the symmetric zero set supplies a Riccati path.
The gauge is extended continuously by projection onto the parameter interval. -/
public theorem riccatiPath_of_C3_gt (F : M → ℝ) (W : Set M) (S C : M → M)
    (D : C3GTFields F W S C) (p q : M) (hp : p.IsSymm) (γ : ℝ → Sym d)
    (h0 : (γ 0 : M) = p) (h1 : (γ 1 : M) = q)
    (hγ : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 γ t)
    (hmem : ∀ t ∈ Icc (0 : ℝ) 1, (γ t : M) ∈ W)
    (hzero : ∀ t ∈ Icc (0 : ℝ) 1, F (γ t) = 0)
    (hinv : ∀ u ∈ W, IsUnit (1 + S p * (u - p))) :
    ∃ P : RiccatiPath p q (rawSymbol F p) (S p), P.G 1 = rawSymbol F q := by
  let g : ℝ → M := fun t ↦ γ t
  let Z : ℝ → M := fun t ↦ ((deriv γ t : Sym d) : M)
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt g (Z t) t :=
    (Sym d).subtypeL.hasFDerivAt.comp_hasDerivAt t (hγ t ht).differentiableAt_one.hasDerivAt
  have hZc (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ContinuousAt Z t :=
    (Sym d).subtypeL.continuous.continuousAt.comp
      ((hγ t ht).derivWithin (m := 0) (by norm_num)).continuousAt
  have htan (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (rawSymbol F (g t) * Z t).trace = 0 := by
    rw [rawSymbol_trace F (g t) (Z t) (deriv γ t).property]
    have hh := ((D.regularity (g t) (hmem t ht)).1.differentiableAt
      (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hd t ht)
    have hz := (hasDerivWithinAt_const t (Icc (0 : ℝ) 1) (0 : ℝ)).congr_of_mem
      (fun s hs ↦ hzero s hs) ht
    exact (hh.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc_zero_one t ht)).symm.trans
      (hz.derivWithin (uniqueDiffOn_Icc_zero_one t ht))
  have hpde (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) := raw_C3_riccati_pde_on_zero_set F S C (g t) (D.regularity _ (hmem t ht)).1
      (γ t).property (hzero t ht) (D.rank_ge _ (hmem t ht))
      (D.regularity _ (hmem t ht)).2.1 (D.regularity _ (hmem t ht)).2.2 (D.symmetric_S _) (D.symmetric_C _)
      (by filter_upwards [D.isOpen.mem_nhds (hmem t ht)] with u hu
          exact D.reconstruction u hu)
      (D.cleared _ (hmem t ht) (γ t).property (hzero t ht)) (Z t) (deriv γ t).property (htan t ht)
  let a₀ : ℝ → ℝ := fun t ↦ (C (g t) * Z t).trace
  have hac : ContinuousOn a₀ (Icc 0 1) := by
    intro t ht
    have hc : ContinuousAt (fun s ↦ C (g s)) t :=
      (D.regularity (g t) (hmem t ht)).2.2.continuousAt.comp (hd t ht).continuousAt
    exact (continuous_id.matrix_trace.continuousAt.comp (hc.mul (hZc t ht))).continuousWithinAt
  let a : ℝ → ℝ := fun t ↦ a₀ (projIcc 0 1 zero_le_one t)
  have hae (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : a t = a₀ t := by dsimp [a]; rw [projIcc_of_mem zero_le_one ht]
  refine ⟨{
    V := fun t ↦ g t - p, Z := Z, S := fun t ↦ S (g t), G := fun t ↦ rawSymbol F (g t)
    a := a
    deriv_V := fun t ht ↦ (hd t ht).sub_const p
    deriv_S := fun t ht ↦ ?_
    deriv_G := fun t ht ↦ ?_
    continuous_Z := fun t ht ↦ (hZc t ht).continuousWithinAt
    continuous_a := hac.domRestrict.comp continuous_projIcc
    symmetric_S := fun t ↦ D.symmetric_S (g t)
    symmetric_Z := fun t ↦ (deriv γ t).property
    symmetric_V := fun t _ ↦ (γ t).property.sub hp
    initial_V := by simp [g, h0]
    initial_S := by simp [g, h0]
    initial_G := by simp [g, h0]
    endpoint := by simp [g, h1]
    invertible := fun t ht ↦ ?_
    tangent := htan }, by simp [g, h1]⟩
  · rw [← (hpde t ht).1]
    exact (D.regularity (g t) (hmem t ht)).2.1.differentiableAt_one.hasFDerivAt.comp_hasDerivAt t (hd t ht)
  · rw [hae t ht, ← (hpde t ht).2]
    exact ((rawSymbol_contDiffAt F _ (D.regularity _ (hmem t ht)).1).differentiableAt
      (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hd t ht)
  · simpa [g, h0] using ((Matrix.isUnit_iff_isUnit_det _).mp (hinv _ (hmem t ht))).ne_zero

private theorem local_fields (F : M → ℝ) (U : Set M) (p : M)
    (hU : IsOpen U) (hp : p ∈ U) (hF : ContDiffOn ℝ 3 F U) (hr : 5 ≤ (rawSymbol F p).rank)
    (hGT : ∀ u ∈ U, u.IsSymm → F u = 0 → ClearedGT
      ((rawSymbol F u).map Complex.ofReal) (complexifyHessian (rawHessian F u)) (rawThirdJet F u)) :
    ∃ W S C, p ∈ W ∧ W ⊆ U ∧ C3GTFields F W S C ∧ ∀ u ∈ W, IsUnit (1 + S p * (u - p)) := by
  let Ω : Set M := {u | u.IsSymm ∧ F u = 0}
  have hf := hF.contDiffAt (hU.mem_nhds hp)
  obtain ⟨c, hc, he⟩ := raw_C3_gt_coefficient_fields F p Ω (rawThirdJet F) hf hr
    (by filter_upwards [hU.mem_nhds hp] with u hu hΩ; exact hGT u hu hΩ.1 hΩ.2)
  let ι := (Sym d).subtypeL
  let S : M → M := fun u ↦ -ι (c u).2
  let C : M → M := fun u ↦ ι (c u).1
  have hs : ContDiffAt ℝ 1 S p := (ι.contDiff.contDiffAt.comp p hc.snd).neg
  have hcc : ContDiffAt ℝ 1 C p := ι.contDiff.contDiffAt.comp p hc.fst
  have hall : ∀ᶠ u in 𝓝 p, u ∈ U ∧ ContDiffAt ℝ 3 F u ∧
      ContDiffAt ℝ 1 S u ∧ ContDiffAt ℝ 1 C u ∧ (u ∈ Ω → ∀ x y : Fin d → ℂ,
        complexifyHessian (rawHessian F u) (rankOne x) (rankOne y) =
          hSC ((rawSymbol F u).map Complex.ofReal) ((S u).map Complex.ofReal) ((C u).map Complex.ofReal) x y) := by
    filter_upwards [hU.mem_nhds hp, hf.eventually (by simp), hs.eventually (by simp),
      hcc.eventually (by simp), he] with u hu hf hs hc he
    exact ⟨hu, hf, hs, hc, he⟩
  obtain ⟨W₀, hw₀, ho₀, hp₀⟩ := mem_nhds_iff.mp hall
  obtain ⟨W, ho, hpW, hsub, hri⟩ := exists_rank_shear_neighborhood (rawSymbol F)
    (fun u ↦ u - p) p (S p) W₀ ho₀ hp₀ (rawSymbol_contDiffAt F p hf).continuousAt
    (continuousAt_id.sub_const p) (sub_self p) hr
  refine ⟨W, S, C, hpW, fun u hu ↦ (hw₀ (hsub hu)).1, ?_, fun u hu ↦ (hri u hu).2⟩
  exact ⟨ho, fun u hu ↦ ⟨(hw₀ (hsub hu)).2.1, (hw₀ (hsub hu)).2.2.1,
    (hw₀ (hsub hu)).2.2.2.1⟩, fun u ↦ (c u).2.property.neg,
    fun u ↦ (c u).1.property, fun u hu ↦ (hri u hu).1, fun u hu hs hz ↦ (hw₀ (hsub hu)).2.2.2.2 ⟨hs, hz⟩,
    fun u hu ↦ hGT u (hw₀ (hsub hu)).1⟩

private theorem local_endpoints (F : M → ℝ) (U : Set M) (p : M)
    (hU : IsOpen U) (hp : p ∈ U) (hs : p.IsSymm) (hz : F p = 0)
    (hF : ContDiffOn ℝ 3 F U) (hr : 5 ≤ (rawSymbol F p).rank)
    (hGT : ∀ u ∈ U, u.IsSymm → F u = 0 → ClearedGT
      ((rawSymbol F u).map Complex.ofReal) (complexifyHessian (rawHessian F u)) (rawThirdJet F u)) :
    ∃ S₀ : M, S₀.IsSymm ∧ ∀ᶠ q : Sym d in 𝓝 (⟨p, hs⟩ : Sym d),
      IsUnit (1 + S₀ * ((q : M) - p)) ∧ (F q = 0 →
        (rawSymbol F p * (((q : M) - p) * (1 + S₀ * ((q : M) - p))⁻¹)).trace = 0 ∧
          (rawSymbol F q).rank = (rawSymbol F p).rank) := by
  obtain ⟨W, S, C, hpW, _, D, hinv⟩ := local_fields F U p hU hp hF hr hGT
  let : CompleteSpace (Sym d) := FiniteDimensional.completeSpace ℝ (Sym d)
  let ι := (Sym d).subtypeL
  let ps : Sym d := ⟨p, hs⟩
  obtain ⟨N, hNs, hN⟩ := exists_symmetric_normal_of_rank F p hr
  have hf := (hF.contDiffAt (hU.mem_nhds hp)).comp ps ι.contDiff.contDiffAt
  have hd := ((hF.contDiffAt (hU.mem_nhds hp)).differentiableAt (by norm_num)).hasFDerivAt.comp ps ι.hasFDerivAt
  have hn : fderiv ℝ (F ∘ ι) ps ⟨N, hNs⟩ = 1 := by rw [hd.fderiv]; exact hN
  obtain ⟨V, ho, hpV, hsubV, hpaths⟩ := regular_zero_set_paths (F ∘ ι) ps ⟨N, hNs⟩ hf hz hn
    (ι ⁻¹' W) (D.isOpen.preimage ι.continuous) hpW
  refine ⟨S p, D.symmetric_S p, ?_⟩
  filter_upwards [ho.mem_nhds hpV] with q hq
  have hqW : (q : M) ∈ W := hsubV hq
  refine ⟨hinv q hqW, fun hq0 ↦ ?_⟩
  obtain ⟨γ, h0, h1, hγ⟩ := hpaths q hq hq0
  obtain ⟨P, hP⟩ := riccatiPath_of_C3_gt F W S C D p q hs γ
    (congrArg Subtype.val h0) (congrArg Subtype.val h1) (fun t ht ↦ (hγ t ht).1)
    (fun t ht ↦ (hγ t ht).2.1) (fun t ht ↦ (hγ t ht).2.2) hinv
  exact ⟨P.linearizes, hP ▸ P.rank_eq⟩

private theorem shear_regular (G S p : M) :
    ContDiffAt ℝ 1 (fun u ↦ (G * ((u - p) * (1 + S * (u - p))⁻¹)).trace) p ∧
      ∀ Z : M, fderiv ℝ (fun u ↦ (G * ((u - p) * (1 + S * (u - p))⁻¹)).trace) p Z = (G * Z).trace := by
  let m := (LinearMap.mul ℝ M).toContinuousBilinearMap
  let tr := ((Matrix.traceLinearMap (Fin d) ℝ ℝ).comp (LinearMap.mulLeft ℝ G)).toContinuousLinearMap
  have hv : ContDiffAt ℝ 1 (fun u : M ↦ u - p) p := contDiffAt_id.sub contDiffAt_const
  have ha : ContDiffAt ℝ 1 (fun u : M ↦ 1 + S * (u - p)) p := contDiffAt_const.add ((m S).contDiff.contDiffAt.comp p hv)
  have hi : ContDiffAt ℝ 1 (fun u : M ↦ (1 + S * (u - p))⁻¹) p := by
    have hinv : ContDiffAt ℝ 1 (fun A : M ↦ A⁻¹) (1 + S * (p - p)) := by
      simpa using (FKNCayleyClassification.inv_smooth (1 : M) (by simp)).of_le (by simp)
    exact hinv.comp p ha
  have hprod := (m.contDiff.contDiffAt.comp p hv).clm_apply hi
  refine ⟨tr.contDiff.contDiffAt.comp p hprod, fun Z ↦ ?_⟩
  have hd := tr.hasFDerivAt.comp p (m.hasFDerivAt_of_bilinear
    (hasFDerivAt_id p |>.sub_const p) hi.differentiableAt_one.hasFDerivAt)
  have he := congrArg (fun L : M →L[ℝ] ℝ ↦ L Z) hd.fderiv
  conv_rhs at he => simp [m, tr]
  exact he

private theorem germ_eq_of_inclusion
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F Q : E → ℝ) (p N : E) (hF : ContDiffAt ℝ 1 F p) (hQ : ContDiffAt ℝ 1 Q p)
    (hF0 : F p = 0) (hQ0 : Q p = 0) (hFN : fderiv ℝ F p N = 1)
    (hQN : fderiv ℝ Q p N = 1) (hinc : ∀ᶠ q in 𝓝 p, F q = 0 → Q q = 0) :
    ∀ᶠ q in 𝓝 p, F q = 0 ↔ Q q = 0 := by
  let A : E × ℝ → E := fun v ↦ p + v.1 + v.2 • N
  let DA := ContinuousLinearMap.fst ℝ E ℝ + (ContinuousLinearMap.snd ℝ E ℝ).smulRight N
  have hA0 : A 0 = p := by simp [A]
  have hA : HasFDerivAt A DA 0 := by
    simpa [A, DA, Pi.add_apply] using! ((ContinuousLinearMap.fst ℝ E ℝ).hasFDerivAt.const_add p).add
      ((ContinuousLinearMap.snd ℝ E ℝ).hasFDerivAt.smul_const N)
  have hAc : ContDiffAt ℝ 1 A 0 := (contDiffAt_const.add contDiffAt_fst).add (contDiffAt_snd.smul_const N)
  have hR (R : E → ℝ) (hc : ContDiffAt ℝ 1 R p) (hn : fderiv ℝ R p N = 1) : ContDiffAt ℝ 1 (R ∘ A) 0 ∧
        (fderiv ℝ (R ∘ A) 0 ∘L ContinuousLinearMap.inr ℝ E ℝ).IsInvertible := by
    have hd := (hA0.symm ▸ hc).differentiableAt_one.hasFDerivAt.comp 0 hA
    refine ⟨(hA0.symm ▸ hc).comp 0 hAc, ?_⟩
    have he : (fderiv ℝ (R ∘ A) 0 ∘L ContinuousLinearMap.inr ℝ E ℝ) = ContinuousLinearMap.id ℝ ℝ := by
      rw [hd.fderiv]
      apply ContinuousLinearMap.ext
      intro t
      simp [DA, hA0, hn]
    exact ⟨ContinuousLinearEquiv.refl ℝ ℝ, he.symm⟩
  have he := zero_set_germ_eq_of_inclusion (F ∘ A) (Q ∘ A) (hR F hF hFN).1
    (hR Q hQ hQN).1 (by simpa [A] using hF0) (by simpa [A] using hQ0)
    (hR F hF hFN).2 (hR Q hQ hQN).2
    ((show Tendsto A (𝓝 0) (𝓝 p) from hA0 ▸ hA.continuousAt.tendsto).eventually hinc)
  have ht : Tendsto (fun q : E ↦ (q - p, (0 : ℝ))) (𝓝 p) (𝓝 (0 : E × ℝ)) := by
    have hb : ContinuousAt (fun q : E ↦ (q - p, (0 : ℝ))) p :=
      ContinuousAt.prodMk ((continuousAt_id (x := p)).sub_const p) continuousAt_const
    simpa using! hb.tendsto
  simpa [A, Function.comp_def] using ht.eventually he

private theorem ambient_neighborhood (p : M) (hs : p.IsSymm) (P : M → Prop)
    (he : ∀ᶠ q : Sym d in 𝓝 (⟨p, hs⟩ : Sym d), P q) :
    ∃ V : Set M, IsOpen V ∧ p ∈ V ∧ ∀ u ∈ V, u.IsSymm → P u := by
  obtain ⟨A, hA, hsub⟩ := (mem_nhds_subtype _ _ _).mp he
  obtain ⟨V, hV, ho, hp⟩ := mem_nhds_iff.mp hA
  exact ⟨V, ho, hp, fun u hu hs ↦ hsub (a := (⟨u, hs⟩ : Sym d)) (hV hu)⟩

/-- The unqualified raw `C³` degenerate-symbol FKN germ theorem on `Sym_d`.
The same constant symmetric shear gives equality of the zero-set germs. -/
public theorem fkn_degenerate_gt_linearizable_germ (F : M → ℝ) (U : Set M) (p : M)
    (hs : p.IsSymm) (hU : IsOpen U) (hp : p ∈ U) (hz : F p = 0)
    (hF : ContDiffOn ℝ 3 F U) (hr : 5 ≤ (rawSymbol F p).rank)
    (hGT : ∀ u ∈ U, u.IsSymm → F u = 0 → ClearedGT
      ((rawSymbol F u).map Complex.ofReal) (complexifyHessian (rawHessian F u)) (rawThirdJet F u)) :
    ∃ V : Set M, IsOpen V ∧ p ∈ V ∧ ∃ S₀ : M, S₀.IsSymm ∧ ∀ u ∈ V, u.IsSymm →
      IsUnit (1 + S₀ * (u - p)) ∧ (F u = 0 ↔
        (rawSymbol F p * ((u - p) * (1 + S₀ * (u - p))⁻¹)).trace = 0) := by
  obtain ⟨S₀, hS₀, he⟩ := local_endpoints F U p hU hp hs hz hF hr hGT
  let : CompleteSpace (Sym d) := FiniteDimensional.completeSpace ℝ (Sym d)
  let ι := (Sym d).subtypeL
  let ps : Sym d := ⟨p, hs⟩
  let Q : M → ℝ := fun u ↦ (rawSymbol F p * ((u - p) * (1 + S₀ * (u - p))⁻¹)).trace
  obtain ⟨N, hNs, hN⟩ := exists_symmetric_normal_of_rank F p hr
  have hf := (hF.contDiffAt (hU.mem_nhds hp)).of_le (show 1 ≤ 3 by norm_num)
  have hdf := hf.differentiableAt_one.hasFDerivAt.comp ps ι.hasFDerivAt
  have hdq := (shear_regular (rawSymbol F p) S₀ p).1.differentiableAt_one.hasFDerivAt.comp ps ι.hasFDerivAt
  have hfn : fderiv ℝ (F ∘ ι) ps ⟨N, hNs⟩ = 1 := by rw [hdf.fderiv]; exact hN
  have hqn : fderiv ℝ (Q ∘ ι) ps ⟨N, hNs⟩ = 1 := by
    rw [hdq.fderiv]
    exact ((shear_regular (rawSymbol F p) S₀ p).2 N).trans ((rawSymbol_trace F p N hNs).trans hN)
  have heq := germ_eq_of_inclusion (F ∘ ι) (Q ∘ ι) ps ⟨N, hNs⟩ (hf.comp ps ι.contDiff.contDiffAt)
    ((shear_regular (rawSymbol F p) S₀ p).1.comp ps ι.contDiff.contDiffAt)
    hz (by simp [Q, ps, ι]) hfn hqn (he.mono fun _ h ↦ fun hz ↦ (h.2 hz).1)
  obtain ⟨V, ho, hpV, hV⟩ := ambient_neighborhood p hs (fun u ↦ IsUnit (1 + S₀ * (u - p)) ∧ (F u = 0 ↔ Q u = 0))
    (he.and heq |>.mono fun _ h ↦ ⟨h.1.1, h.2⟩)
  exact ⟨V, ho, hpV, S₀, hS₀, hV⟩

/-- The raw symbol rank is locally constant along the symmetric zero set. -/
public theorem fkn_degenerate_rank_locally_constant_germ (F : M → ℝ) (U : Set M) (p : M)
    (hs : p.IsSymm) (hU : IsOpen U) (hp : p ∈ U) (hz : F p = 0)
    (hF : ContDiffOn ℝ 3 F U) (hr : 5 ≤ (rawSymbol F p).rank)
    (hGT : ∀ u ∈ U, u.IsSymm → F u = 0 → ClearedGT
      ((rawSymbol F u).map Complex.ofReal) (complexifyHessian (rawHessian F u)) (rawThirdJet F u)) :
    ∃ V : Set M, IsOpen V ∧ p ∈ V ∧ ∀ u ∈ V, u.IsSymm → F u = 0 → (rawSymbol F u).rank = (rawSymbol F p).rank := by
  obtain ⟨_, _, he⟩ := local_endpoints F U p hU hp hs hz hF hr hGT
  exact ambient_neighborhood p hs _ (he.mono fun _ h ↦ fun hz ↦ (h.2 hz).2)

end IntegrableSystems.HeavenlyLattice.FKNDegenerateGermFinal
