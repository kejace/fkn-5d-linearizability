module

public import Mathlib
public import IntegrableSystems.HeavenlyLattice.FKNProlongation
public import IntegrableSystems.HeavenlyLattice.FKNNullPairToTwoFlat
public import IntegrableSystems.HeavenlyLattice.FKNAnalyticBridge
public import IntegrableSystems.HeavenlyLattice.FKNGibbonsTsarev
public import IntegrableSystems.HeavenlyLattice.FKNGTCovariance
public import IntegrableSystems.HeavenlyLattice.FKNGTDerivation

public section

/-!
# Reconstruction of the Hessian from its two intrinsic invariants

This module proves the algebraic Hessian step of paper Lemma 3.1 (Astra M2/M3/L7).
The quartic and the Gauss tensor determine a symmetric bilinear Hessian on
symmetric matrices. Polynomial divisibility supplies the symmetric quadratic
factor; no chosen quadratic factor is part of the divisibility input.

Main results and exact scope:
* `quartic_gauss_injective`: zero quartic and zero Gauss tensor force vanishing
  on symmetric matrix arguments, in every dimension over a characteristic-zero
  field (M3, the tensor-recovery step of Lemma 3.1).
* `hessian_reconstruction`: divisibility by the symbol polynomial and a symmetric
  metric-product Gauss tensor give a gauge plus Ricci Hessian decomposition
  over any characteristic-zero field, without a dimension bound (M2/M3/L7).
* `hessian_decomposition_converse`: such a decomposition has both invariants.
  This uses symmetry of its three matrix parameters, in any dimension (M3).
* `hessian_decomposition_unique`: for an invertible symmetric symbol in dimension
  at least three, both symmetric parameters are unique (M3).
* `gtFormalTest_hessian_decomposition`: the complex formal GT test in dimension
  at least five supplies precisely this decomposition at every nondegenerate
  point of the supplied Taylor family (M2/L6/L7, the algebraic Hessian bridge).

These are pointwise algebraic statements. Identification with geometric
prolongations, analytic integration, and classification of germs remain outside
their scope. The constants with the existing definitions are
`B = (C + 2D)/3` and `S = 2(C-D)/3` when `Q = 2q q_C` and `Gauss(H) = G ⋏ D`.
-/

noncomputable section

namespace IntegrableSystems.HeavenlyLattice.FKNHessianReconstruction

open scoped BigOperators Pointwise
open Matrix
open FKNProlongation
open FKNNullPairToTwoFlat
open FKNAnalyticBridge (symbolPolynomial)

variable {K : Type*} [Field K] [CharZero K] {n : ℕ}

abbrev Mat (K : Type*) (n : ℕ) := Matrix (Fin n) (Fin n) K
abbrev Hess (K : Type*) [Field K] (n : ℕ) := Mat K n →ₗ[K] Mat K n →ₗ[K] K

/-- The usual symmetry of a Hessian, restricted to its relevant arguments. -/
@[expose] def SymmetricHessian (H : Hess K n) : Prop :=
  ∀ M N, M.IsSymm → N.IsSymm → H M N = H N M

private lemma pair_symm (a b : Fin n) : (symPair (K := K) a b).IsSymm := by
  rw [← symProduct_basis]
  exact symProduct_isSymm _ _

/-- Symmetric matrix units span all symmetric matrices, with ordered indices. -/
theorem symmetric_expansion (M : Mat K n) (hM : M.IsSymm) :
    M = ∑ a, ∑ b, M a b • symPair a b := by
  classical
  ext i j
  simp [symPair, Matrix.single_apply, Matrix.sum_apply, Finset.sum_add_distrib,
    Finset.sum_ite_irrel, hM.apply, ite_and]
  ring

omit [CharZero K] in
private lemma rankOne_agrees (x : Fin n → K) :
    rankOne x = FKNGibbonsTsarev.rankOne x := by
  ext i j
  simp [rankOne, FKNGibbonsTsarev.rankOne, Matrix.of_apply]

/-- A symmetric bilinear Hessian is determined by its quartic and Gauss tensor. -/
theorem quartic_gauss_injective (H : Hess K n) (hs : SymmetricHessian H)
    (hq : ∀ x, H (rankOne x) (rankOne x) = 0)
    (hg : gaussTensor (fun M N ↦ H M N) = 0) :
    ∀ M N, M.IsSymm → N.IsSymm → H M N = 0 := by
  have hz : gaussTensor (fun M N ↦ (0 : Hess K n) M N) = 0 := by
    funext a b c d
    simp [gaussTensor]
  have hc (x y : Fin n → K) :
      H (rankOne x) (rankOne y) = H (symProduct x y) (symProduct x y) := by
    have h := FKNAnalyticBridge.curvature_ext H 0 (hg.trans hz.symm)
      x y x y
    simp only [curvature, symProduct_self, symProduct_comm y x,
      LinearMap.zero_apply, sub_zero] at h
    exact sub_eq_zero.mp h
  have hr (x y : Fin n → K) : H (rankOne x) (rankOne y) = 0 := by
    have hp := hq (x + (1 : K) • y)
    have hm := hq (x + (-1 : K) • y)
    simp only [rankOne_line] at hp hm
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, one_pow, neg_one_sq, hq] at hp hm
    have h1 := hs (rankOne y) (rankOne x) (rankOne_isSymm _) (rankOne_isSymm _)
    linear_combination (hp + hm) / 12 - h1 / 6 + (2 / 3 : K) * hc x y
  have hp (x y z : Fin n → K) : H (symProduct x y) (rankOne z) = 0 := by
    have h := hr (x + (1 : K) • y) z
    rw [rankOne_line] at h
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, one_pow, hr] at h
    linear_combination h / 2
  have hpp (x y z w : Fin n → K) : H (symProduct x y) (symProduct z w) = 0 := by
    have h := hp x y (z + (1 : K) • w)
    rw [rankOne_line] at h
    simp only [map_add, map_smul, smul_eq_mul, one_pow, hp] at h
    linear_combination h / 2
  intro M N hM hN
  rw [symmetric_expansion M hM, symmetric_expansion N hN]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    ← symProduct_basis, hpp, smul_zero, Finset.sum_const_zero]

omit [CharZero K] in
private lemma symbol_add (A B : Mat K n) :
    symbolPolynomial (A + B) = symbolPolynomial A + symbolPolynomial B := by
  simp [symbolPolynomial, add_mul, Finset.sum_add_distrib]

omit [CharZero K] in
private lemma symbol_smul (t : K) (A : Mat K n) :
    symbolPolynomial (t • A) = t • symbolPolynomial A := by
  simp [symbolPolynomial, MvPolynomial.smul_eq_C_mul, Finset.mul_sum,
    mul_assoc]

private lemma symbol_pair (a b : Fin n) :
    symbolPolynomial (symPair (K := K) a b) = MvPolynomial.X a * MvPolynomial.X b := by
  apply MvPolynomial.funext
  intro x
  rw [FKNAnalyticBridge.eval_symbolPolynomial]
  simp only [map_mul, MvPolynomial.eval_X]
  rw [← FKNGTCovariance.conormal_rankOne]
  change (symPair a b * FKNGibbonsTsarev.rankOne x).trace = x a * x b
  rw [Matrix.trace_mul_comm]
  simp [symPair, Matrix.mul_add, Matrix.trace_mul_single, FKNGibbonsTsarev.rankOne]
  ring

/-- Every homogeneous quadratic polynomial is represented by a symmetric matrix. -/
theorem quadratic_matrix (p : MvPolynomial (Fin n) K) (hp : p.IsHomogeneous 2) :
    ∃ C : Mat K n, C.IsSymm ∧ p = symbolPolynomial C := by
  classical
  have hspan : p ∈ Submodule.span K
      (Set.range (MvPolynomial.X (R := K) : Fin n → _) * Set.range MvPolynomial.X) := by
    rw [← Submodule.span_mul_span, ← MvPolynomial.homogeneousSubmodule_one_eq_span_X,
      ← pow_two, MvPolynomial.homogeneousSubmodule_one_pow]
    exact hp
  clear hp
  induction hspan using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩ := hp
    exact ⟨symPair a b, pair_symm a b, (symbol_pair a b).symm⟩
  | zero => exact ⟨0, Matrix.isSymm_zero, by simp [symbolPolynomial]⟩
  | add p q _ _ hp hq =>
    obtain ⟨A, hA, rfl⟩ := hp
    obtain ⟨B, hB, rfl⟩ := hq
    exact ⟨A + B, hA.add hB, (symbol_add A B).symm⟩
  | smul t p _ hp =>
    obtain ⟨A, hA, rfl⟩ := hp
    exact ⟨t • A, hA.smul t, (symbol_smul t A).symm⟩

omit [CharZero K] in
private lemma symbol_homogeneous (G : Mat K n) : (symbolPolynomial G).IsHomogeneous 2 := by
  apply MvPolynomial.IsHomogeneous.sum
  intro a _
  apply MvPolynomial.IsHomogeneous.sum
  intro b _
  exact ((MvPolynomial.isHomogeneous_X K a).C_mul (G a b)).mul
    (MvPolynomial.isHomogeneous_X K b)

omit [CharZero K] in
private lemma quartic_homogeneous (H : Hess K n) : (hessianQuartic H).IsHomogeneous 4 := by
  unfold hessianQuartic quarticPolynomial tensorQuartic
  repeat' first | apply MvPolynomial.IsHomogeneous.sum; intro _ _
  exact (((MvPolynomial.isHomogeneous_X K _).C_mul _).mul
    (MvPolynomial.isHomogeneous_X K _)).mul (MvPolynomial.isHomogeneous_X K _) |>.mul
      (MvPolynomial.isHomogeneous_X K _)

/-- Extract the quadratic factor from the exact polynomial divisibility interface. -/
theorem quadratic_factor (G : Mat K n) (H : Hess K n)
    (hq : symbolPolynomial G ∣ hessianQuartic H) :
    ∃ C : Mat K n, C.IsSymm ∧
      ∀ x, H (rankOne x) (rankOne x) =
        2 * FKNGibbonsTsarev.gDot G x x * FKNGibbonsTsarev.gDot C x x := by
  obtain ⟨p, he⟩ := hq
  obtain ⟨A, hA, hAp⟩ := quadratic_matrix (MvPolynomial.homogeneousComponent 2 p)
    (MvPolynomial.homogeneousComponent_isHomogeneous 2 p)
  have hproj : MvPolynomial.homogeneousComponent 4 (symbolPolynomial G * p) =
      symbolPolynomial G * MvPolynomial.homogeneousComponent 2 p := by
    rw [mul_comm]
    exact (MvPolynomial.weightedHomogeneousComponent_mul_of_isWeightedHomogeneous_right
      (symbol_homogeneous G) (by decide : 2 ≤ 4)).trans (mul_comm _ _)
  have heq : hessianQuartic H = symbolPolynomial G * symbolPolynomial A := by
    rw [← MvPolynomial.homogeneousComponent_eq_self (quartic_homogeneous H), he, hproj, hAp]
  refine ⟨(1 / 2 : K) • A, hA.smul _, ?_⟩
  intro x
  have h := congrArg (MvPolynomial.eval x) heq
  simp only [eval_hessianQuartic, map_mul, FKNAnalyticBridge.eval_symbolPolynomial] at h
  rw [h, FKNGTCovariance.gDot_smul]
  ring

/-- Bilinear presentation of the Ricci Hessian using ordinary trace. -/
@[expose] def ricci (G S : Mat K n) : Hess K n :=
  LinearMap.mk₂ K (fun M N ↦ FKNGTCovariance.conormal G (FKNGTCovariance.shearC S M N))
    (by intros; simp [FKNGTCovariance.shearC, Matrix.add_mul, Matrix.mul_add]; ring)
    (by intros; simp [FKNGTCovariance.shearC]; ring)
    (by intros; simp [FKNGTCovariance.shearC, Matrix.add_mul, Matrix.mul_add]; ring)
    (by intros; simp [FKNGTCovariance.shearC]; ring)

/-- The two-parameter bilinear model, as a linear map in each matrix argument. -/
@[expose] def model (G B S : Mat K n) : Hess K n := FKNAnalyticBridge.gauge G B + ricci G S

omit [CharZero K] in
theorem ricci_apply (G S M N : Mat K n) : ricci G S M N = ricciHessian G S M N := by
  simp only [ricci, LinearMap.mk₂_apply, FKNGTCovariance.conormal_apply,
    FKNGTCovariance.shearC, ricciHessian, Matrix.mul_add, Matrix.mul_assoc]

omit [CharZero K] in
theorem model_apply (G B S M N : Mat K n) :
    model G B S M N = gaugeHessian G B M N + ricciHessian G S M N := by
  rw [model, LinearMap.add_apply, LinearMap.add_apply, ricci_apply]
  simp only [FKNAnalyticBridge.gauge, LinearMap.add_apply, LinearMap.smulRight_apply,
    LinearMap.smul_apply, smul_eq_mul, FKNGTCovariance.conormal_apply, gaugeHessian]
  ring

omit [CharZero K] in
theorem model_symmetric (G B S : Mat K n) : SymmetricHessian (model G B S) := by
  intro M N _ _
  simp only [model_apply, gaugeHessian, ricciHessian, Matrix.trace_add]
  ring

theorem model_quartic (G B S : Mat K n) (hG : G.IsSymm) (hS : S.IsSymm)
    (x : Fin n → K) : model G B S (rankOne x) (rankOne x) =
      2 * FKNGibbonsTsarev.gDot G x x * FKNGibbonsTsarev.gDot (B + S) x x := by
  have hr := FKNGTCovariance.conormal_shearC_rankOne S G hS hG x x
  have hb := FKNGTCovariance.conormal_rankOne B x
  have hg := FKNGTCovariance.conormal_rankOne G x
  rw [model, LinearMap.add_apply, LinearMap.add_apply, rankOne_agrees]
  change FKNAnalyticBridge.gauge G B _ _ +
    FKNGTCovariance.conormal G (FKNGTCovariance.shearC S _ _) = _
  rw [hr]
  simp only [FKNAnalyticBridge.gauge, LinearMap.add_apply, LinearMap.smulRight_apply,
    LinearMap.smul_apply, smul_eq_mul, hg, hb]
  simp only [FKNGibbonsTsarev.gDot, Matrix.add_apply, mul_add, add_mul,
    Finset.sum_add_distrib]
  ring

theorem model_gauss (G B S : Mat K n) (hG : G.IsSymm) (hB : B.IsSymm) (hS : S.IsSymm) :
    gaussTensor (fun M N ↦ model G B S M N) =
      kulkarniNomizu G (B - (1 / 2 : K) • S) := by
  funext a b c d
  have hb := congrArg (fun t ↦ t a b c d) (gauss_gauge G B hG hB)
  have hs := congrArg (fun t ↦ t a b c d) (gauss_ricci G S hG hS)
  simp only [gaussTensor, Pi.smul_apply, smul_eq_mul] at hb hs
  simp only [gaussTensor, model_apply, kulkarniNomizu, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul] at *
  linear_combination hb + hs

/-- Reconstruction with an explicitly supplied symmetric quadratic factor.
No invertibility or dimension bound is needed for this implication. -/
theorem hessian_reconstruction_of_factor (G C D : Mat K n) (H : Hess K n)
    (hG : G.IsSymm) (hC : C.IsSymm) (hD : D.IsSymm) (hs : SymmetricHessian H)
    (hq : ∀ x, H (rankOne x) (rankOne x) =
      2 * FKNGibbonsTsarev.gDot G x x * FKNGibbonsTsarev.gDot C x x)
    (hg : gaussTensor (fun M N ↦ H M N) = kulkarniNomizu G D) :
    ∃ B S : Mat K n, B.IsSymm ∧ S.IsSymm ∧
      ∀ M N, M.IsSymm → N.IsSymm →
        H M N = gaugeHessian G B M N + ricciHessian G S M N := by
  let B := (1 / 3 : K) • (C + (2 : K) • D)
  let S := (2 / 3 : K) • (C - D)
  have hB : B.IsSymm := (hC.add (hD.smul 2)).smul _
  have hS : S.IsSymm := (hC.sub hD).smul _
  have hsum : B + S = C := by ext a b; simp [B, S]; ring
  have hdiff : B - (1 / 2 : K) • S = D := by ext a b; simp [B, S]; ring
  let E := H - model G B S
  have hEs : SymmetricHessian E := by
    intro M N hM hN
    exact congrArg₂ (fun a b : K ↦ a - b) (hs M N hM hN)
      (model_symmetric G B S M N hM hN)
  have hEq (x : Fin n → K) : E (rankOne x) (rankOne x) = 0 := by
    change H _ _ - model G B S _ _ = 0
    rw [hq, model_quartic G B S hG hS, hsum, sub_self]
  have hEg : gaussTensor (fun M N ↦ E M N) = 0 := by
    have hm := model_gauss G B S hG hB hS
    rw [hdiff] at hm
    funext a b c d
    have h1 := congrArg (fun t ↦ t a b c d) hg
    have h2 := congrArg (fun t ↦ t a b c d) hm
    change (H _ _ - model G B S _ _) - (H _ _ - model G B S _ _) = 0
    simp only [gaussTensor] at h1 h2
    linear_combination h1 - h2
  refine ⟨B, S, hB, hS, ?_⟩
  intro M N hM hN
  have h := quartic_gauss_injective E hEs hEq hEg M N hM hN
  change H M N - model G B S M N = 0 at h
  rw [← model_apply]
  exact sub_eq_zero.mp h

/-- The bridge's exact divisibility and Gauss outputs suffice for reconstruction. -/
theorem hessian_reconstruction (G D : Mat K n) (H : Hess K n)
    (hG : G.IsSymm) (hD : D.IsSymm) (hs : SymmetricHessian H)
    (hq : symbolPolynomial G ∣ hessianQuartic H)
    (hg : gaussTensor (fun M N ↦ H M N) = kulkarniNomizu G D) :
    ∃ B S : Mat K n, B.IsSymm ∧ S.IsSymm ∧
      ∀ M N, M.IsSymm → N.IsSymm →
        H M N = gaugeHessian G B M N + ricciHessian G S M N := by
  obtain ⟨C, hC, he⟩ := quadratic_factor G H hq
  exact hessian_reconstruction_of_factor G C D H hG hC hD hs he hg

/-- A decomposition has the advertised quartic divisibility and exact Gauss parameter. -/
theorem hessian_decomposition_converse (G B S : Mat K n) (H : Hess K n)
    (hG : G.IsSymm) (hB : B.IsSymm) (hS : S.IsSymm)
    (he : ∀ M N, M.IsSymm → N.IsSymm →
      H M N = gaugeHessian G B M N + ricciHessian G S M N) :
    symbolPolynomial G ∣ hessianQuartic H ∧
      gaussTensor (fun M N ↦ H M N) = kulkarniNomizu G (B - (1 / 2 : K) • S) := by
  constructor
  · refine ⟨MvPolynomial.C 2 * symbolPolynomial (B + S), ?_⟩
    apply MvPolynomial.funext
    intro x
    rw [eval_hessianQuartic, he _ _ (rankOne_isSymm _) (rankOne_isSymm _),
      ← model_apply, model_quartic G B S hG hS]
    simp only [map_mul, MvPolynomial.eval_C, FKNAnalyticBridge.eval_symbolPolynomial]
    ring
  · rw [← model_gauss G B S hG hB hS]
    funext a b c d
    simp only [gaussTensor, he _ _ (pair_symm _ _) (pair_symm _ _), model_apply]

private lemma quadratic_zero (C : Mat K n) (hC : C.IsSymm)
    (hc : ∀ x, FKNGibbonsTsarev.gDot C x x = 0) : C = 0 := by
  have hd (a : Fin n) : C a a = 0 := by
    simpa [FKNGibbonsTsarev.gDot, Pi.single_apply, ite_mul, mul_ite] using
      hc (Pi.single a 1)
  ext a b
  have h := hc (Pi.single a 1 + Pi.single b 1)
  simp [FKNGibbonsTsarev.gDot, Pi.single_apply, Pi.add_apply, add_mul, mul_add,
    Finset.sum_add_distrib, ite_mul, mul_ite, hd] at h
  rw [hC.apply a b] at h
  change C a b = 0
  linear_combination h / 2

/-- Symmetric quadratic matrix presentations are injective in characteristic zero. -/
theorem symbol_injective (A B : Mat K n) (hA : A.IsSymm) (hB : B.IsSymm)
    (he : symbolPolynomial A = symbolPolynomial B) : A = B := by
  apply sub_eq_zero.mp
  apply quadratic_zero (A - B) (hA.sub hB)
  intro x
  have h := congrArg (MvPolynomial.eval x) he
  simp only [FKNAnalyticBridge.eval_symbolPolynomial] at h
  simp only [FKNGibbonsTsarev.gDot, Matrix.sub_apply, mul_sub, sub_mul,
    Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr h

private lemma kulkarni_injective (hn : 3 ≤ n) (G A B : Mat K n)
    (hG : G.IsSymm) (hd : G.det ≠ 0) (hA : A.IsSymm) (hB : B.IsSymm)
    (he : kulkarniNomizu G A = kulkarniNomizu G B) : A = B := by
  apply sub_eq_zero.mp
  apply (kulkarniNomizu_eq_zero_iff hn G G⁻¹ (A - B)
    (Matrix.mul_nonsing_inv G hd.isUnit) hG (hA.sub hB)).mp
  funext a b c d
  have h := congrArg (fun t ↦ t a b c d) he
  simp only [kulkarniNomizu, Matrix.sub_apply, Pi.zero_apply]
  simp only [kulkarniNomizu] at h
  linear_combination h

/-- For a nondegenerate symbol and `n ≥ 3`, both symmetric parameters are unique. -/
theorem hessian_decomposition_unique (hn : 3 ≤ n) (G : Mat K n) (H : Hess K n)
    (hG : G.IsSymm) (hd : G.det ≠ 0) (B₁ S₁ B₂ S₂ : Mat K n)
    (hB₁ : B₁.IsSymm) (hS₁ : S₁.IsSymm) (hB₂ : B₂.IsSymm) (hS₂ : S₂.IsSymm)
    (he₁ : ∀ M N, M.IsSymm → N.IsSymm →
      H M N = gaugeHessian G B₁ M N + ricciHessian G S₁ M N)
    (he₂ : ∀ M N, M.IsSymm → N.IsSymm →
      H M N = gaugeHessian G B₂ M N + ricciHessian G S₂ M N) :
    B₁ = B₂ ∧ S₁ = S₂ := by
  have : NeZero n := ⟨by omega⟩
  have hGnz : symbolPolynomial G ≠ 0 := by
    intro hz
    have hzero : G = 0 := symbol_injective G 0 hG Matrix.isSymm_zero
      (by simpa [symbolPolynomial] using hz)
    exact hd (by rw [hzero, Matrix.det_zero])
  have hp : symbolPolynomial G * symbolPolynomial (B₁ + S₁) =
      symbolPolynomial G * symbolPolynomial (B₂ + S₂) := by
    apply MvPolynomial.funext
    intro x
    simp only [map_mul, FKNAnalyticBridge.eval_symbolPolynomial]
    have h := (he₁ _ _ (rankOne_isSymm x) (rankOne_isSymm x)).symm.trans
      (he₂ _ _ (rankOne_isSymm x) (rankOne_isSymm x))
    rw [← model_apply, ← model_apply, model_quartic G B₁ S₁ hG hS₁,
      model_quartic G B₂ S₂ hG hS₂] at h
    linear_combination h / 2
  have hsum := symbol_injective _ _ (hB₁.add hS₁) (hB₂.add hS₂)
    (mul_left_cancel₀ hGnz hp)
  have hg₁ := (hessian_decomposition_converse G B₁ S₁ H hG hB₁ hS₁ he₁).2
  have hg₂ := (hessian_decomposition_converse G B₂ S₂ H hG hB₂ hS₂ he₂).2
  have hdiff := kulkarni_injective hn G _ _ hG hd
    (hB₁.sub (hS₁.smul _)) (hB₂.sub (hS₂.smul _)) (hg₁.symm.trans hg₂)
  constructor <;> ext a b
  all_goals
    have h1 := congrArg (fun M : Mat K n ↦ M a b) hsum
    have h2 := congrArg (fun M : Mat K n ↦ M a b) hdiff
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at h1 h2
  · linear_combination h1 / 3 + (2 / 3 : K) * h2
  · linear_combination (2 / 3 : K) * h1 - (2 / 3 : K) * h2

/-- The complex GT formal test supplies the Hessian input of the prolongation argument.
The conclusion is pointwise on symmetric matrices and asserts no analytic integration. -/
theorem gtFormalTest_hessian_decomposition (hn : 5 ≤ n) {Point : Type*}
    {data : Point → FKNGTDerivation.TaylorData ℂ n}
    (test : FKNAnalyticBridge.GTFormalTest data) (hd : ∀ p, (data p).G.det ≠ 0) :
    ∀ p, ∃ B S : Mat ℂ n, B.IsSymm ∧ S.IsSymm ∧
      ∀ M N, M.IsSymm → N.IsSymm → (data p).H M N =
        gaugeHessian (data p).G B M N + ricciHessian (data p).G S M N := by
  intro p
  obtain ⟨hq, D, hD, hg⟩ := FKNAnalyticBridge.gtFormalTest_twoFlat hn test hd p
  exact hessian_reconstruction _ D _ (data p).symbol_symm hD
    (fun M N _ _ ↦ (data p).hessian_symm M N) hq hg

end IntegrableSystems.HeavenlyLattice.FKNHessianReconstruction
