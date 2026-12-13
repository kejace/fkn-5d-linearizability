module

public import Mathlib
public import IntegrableSystems.HeavenlyLattice.FKNGibbonsTsarev
public import IntegrableSystems.HeavenlyLattice.FKNThirdJetObstruction
public import IntegrableSystems.HeavenlyLattice.FKNRealDescent
public import IntegrableSystems.HeavenlyLattice.FKNCayleySylvester
import all IntegrableSystems.HeavenlyLattice.FKNRealDescent
import all IntegrableSystems.HeavenlyLattice.FKNCayleySylvester

/-!
# Signature-uniform real-form obstructions

* `complexified_gt_nonvanishing` constructs a regular complex null triple for every
  real diagonal sign matrix in dimension at least four, and proves nonvanishing of
  the explicit cleared GT polynomial for every nonzero cubic parameter. This closes
  the definite-symbol vacuity in B2 and the algebraic part of L7, for both signs of
  the Cayley parameter. The triple is the identity-symbol triple multiplied in each
  coordinate by `1` or `i`, according to the sign of that coordinate.
* `conjForm_eq_signed_cayley` identifies the existing conjugate real polynomial
  exactly with `det J * P_{-1,J}`; the multiplier is nonzero.
  `conjugate_signature_eq_cayley` extends this identity to unordered sign patterns
  (the conjugate-model link in B2).
* `real_signature_third_jet_obstruction` gives, for every diagonal real sign matrix
  in dimension at least four, a symmetric, signed-trace-free real cubic whose
  signed Hessian curvature is not of Ricci type. It uses two equal-sign coordinates
  and the signed sectional balance, including for definite signatures (B2/L7).

These are algebraic statements at the specified model point. The cleared polynomial
is the one defined in `FKNGibbonsTsarev`; its derivation from a differential GT
system and its symplectic covariance are separate obligations. The real cubic is
compatible third-jet data, not an analytically realized solution. Coordinate
curvature identification, analytic jet realization, and transport to arbitrary
points of a real orbit remain separate geometric/analytic bridges.
-/

@[expose] public section

namespace IntegrableSystems.HeavenlyLattice.FKNRealFormsObstruction

open scoped BigOperators
open Matrix FKNGibbonsTsarev FKNThirdJetObstruction FKNRealDescent FKNCayleySylvester

variable {n : ℕ}

/-- A sign pattern, without an ordering convention on its positive coordinates. -/
def IsSignPattern (ε : Fin n → ℝ) : Prop := ∀ i, ε i = 1 ∨ ε i = -1

/-- The complexification of the diagonal real signature matrix. -/
def complexSignature (ε : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal (fun i ↦ (ε i : ℂ))

/-- A coordinate factor that changes a negative square into a positive square. -/
noncomputable def signRoot (s : ℝ) : ℂ := if s = 1 then 1 else Complex.I

/-- The explicit coordinate change from the identity form to the complex sign form. -/
noncomputable def complexLift (ε : Fin n → ℝ) (x : Fin n → ℂ) : Fin n → ℂ :=
  fun i ↦ signRoot (ε i) * x i

lemma sign_square (ε : Fin n → ℝ) (hε : IsSignPattern ε) (i : Fin n) :
    ε i ^ 2 = 1 := by
  rcases hε i with h | h <;> rw [h] <;> norm_num

lemma sign_ne_zero (ε : Fin n → ℝ) (hε : IsSignPattern ε) (i : Fin n) :
    ε i ≠ 0 := by
  rcases hε i with h | h <;> rw [h] <;> norm_num

lemma signRoot_normalizes {s : ℝ} (hs : s = 1 ∨ s = -1) :
    (s : ℂ) * signRoot s ^ 2 = 1 := by
  rcases hs with rfl | rfl <;> norm_num [signRoot, Complex.I_sq]

/-- The coordinate factors preserve all pairings, not just the chosen triple. -/
theorem complexLift_pairing (ε : Fin n → ℝ) (hε : IsSignPattern ε)
    (x y : Fin n → ℂ) :
    gDot (complexSignature ε) (complexLift ε x) (complexLift ε y) = gDot 1 x y := by
  rw [gDot_one]
  simp only [gDot, complexSignature, Matrix.diagonal_apply, mul_ite, mul_zero,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  apply Finset.sum_congr rfl
  intro i _
  change signRoot (ε i) * x i * (ε i : ℂ) * (signRoot (ε i) * y i) = x i * y i
  calc
    _ = ((ε i : ℂ) * signRoot (ε i) ^ 2) * (x i * y i) := by ring
    _ = _ := by rw [signRoot_normalizes (hε i), one_mul]

/-- An explicit signature-uniform triple with pairings `2,1,1`. -/
theorem complex_signature_null_triple (ε : Fin n → ℝ) (hε : IsSignPattern ε)
    (hn : 4 ≤ n) :
    let a : Fin n := ⟨0, by omega⟩
    let b : Fin n := ⟨1, by omega⟩
    let d : Fin n := ⟨2, by omega⟩
    let x := complexLift ε (Pi.single a 1 + Pi.single b Complex.I)
    let y := complexLift ε (Pi.single a 1 - Pi.single b Complex.I)
    let z := complexLift ε (Pi.single a 1 + Pi.single d Complex.I)
    gDot (complexSignature ε) x x = 0 ∧ gDot (complexSignature ε) y y = 0 ∧
      gDot (complexSignature ε) z z = 0 ∧ gDot (complexSignature ε) x y = 2 ∧
      gDot (complexSignature ε) x z = 1 ∧ gDot (complexSignature ε) y z = 1 := by
  dsimp only
  simp only [complexLift_pairing ε hε]
  exact explicit_null_triple_pairings hn Complex.I Complex.I_sq

/-- Nonzero Cayley parameters fail the complexified cleared GT test for every signature. -/
theorem complexified_gt_nonvanishing (ε : Fin n → ℝ) (hε : IsSignPattern ε)
    (hn : 4 ≤ n) (c : ℂ) (hc : c ≠ 0) :
    ∃ x y z : Fin n → ℂ,
      gDot (complexSignature ε) x x = 0 ∧ gDot (complexSignature ε) y y = 0 ∧
      gDot (complexSignature ε) z z = 0 ∧ gDot (complexSignature ε) x y ≠ 0 ∧
      gDot (complexSignature ε) x z ≠ 0 ∧ gDot (complexSignature ε) y z ≠ 0 ∧
      gtClearedPoly (complexSignature ε) 0
        (fun A B C ↦ c * e3Polar (complexSignature ε) A B C) x y z ≠ 0 := by
  obtain ⟨hx, hy, hz, hxy, hxz, hyz⟩ := complex_signature_null_triple ε hε hn
  refine ⟨_, _, _, hx, hy, hz, ?_, ?_, ?_, ?_⟩
  · rw [hxy]; norm_num
  · rw [hxz]; exact one_ne_zero
  · rw [hyz]; exact one_ne_zero
  · rw [adapted_chart_gt_residual (complexSignature ε) (Matrix.isSymm_diagonal _) c,
      hxy, hxz, hyz]
    convert mul_ne_zero (by norm_num : (-8 : ℂ) ≠ 0) hc using 1; ring

/-- Both the split and conjugate Cayley parameters have a complexified obstruction. -/
theorem both_cayley_signs_gt (ε : Fin n → ℝ) (hε : IsSignPattern ε) (hn : 4 ≤ n)
    (c : ℝ) (hc : c = 1 ∨ c = -1) :
    ∃ x y z : Fin n → ℂ,
      gDot (complexSignature ε) x x = 0 ∧ gDot (complexSignature ε) y y = 0 ∧
      gDot (complexSignature ε) z z = 0 ∧ gDot (complexSignature ε) x y ≠ 0 ∧
      gDot (complexSignature ε) x z ≠ 0 ∧ gDot (complexSignature ε) y z ≠ 0 ∧
      gtClearedPoly (complexSignature ε) 0
        (fun A B C ↦ (c : ℂ) * e3Polar (complexSignature ε) A B C) x y z ≠ 0 := by
  apply complexified_gt_nonvanishing ε hε hn
  rcases hc with rfl | rfl <;> norm_num

private lemma odd_reindex (a : ℕ → ℝ) (N : ℕ) :
    (∑ k ∈ Finset.range N, if k % 2 = 0 then 0 else (-1 : ℝ) ^ (k / 2) * a k) =
      ∑ r ∈ Finset.range (N / 2), (-1 : ℝ) ^ r * a (2 * r + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    by_cases h : N % 2 = 0
    · have hd : (N + 1) / 2 = N / 2 := by omega
      simp [h, hd, ih]
    · have hd : (N + 1) / 2 = N / 2 + 1 := by omega
      have he : 2 * (N / 2) + 1 = N := by omega
      simp [h, hd, Finset.sum_range_succ, he, ih]

/-- The conjugate real form is precisely the negative-parameter signed Cayley model. -/
theorem conjForm_eq_signed_cayley (n q : ℕ) (U : Matrix (Fin n) (Fin n) ℝ) :
    conjForm n q U = (sigMatrix n q).det * cayleyPoly n (-1) (sigMatrix n q * U) := by
  rw [conjForm_odd_cayley, odd_reindex]
  rfl

/-- The exact multiplier in the preceding identity is nonzero. -/
theorem conjForm_zero_iff_cayley (n q : ℕ) (U : Matrix (Fin n) (Fin n) ℝ) :
    conjForm n q U = 0 ↔ cayleyPoly n (-1) (sigMatrix n q * U) = 0 := by
  rw [conjForm_eq_signed_cayley, mul_eq_zero]
  simp [sigMatrix_det_ne_zero]

/-- Signed Hessian curvature, with the same omitted factor `1/4` as the existing witness. -/
def signedHessianCurv (ε : Fin n → ℝ) (T : Fin n → Fin n → Fin n → ℝ)
    (a b c d : Fin n) : ℝ :=
  ∑ p, ε p * (T a c p * T b d p - T a d p * T b c p)

/-- A cubic supported on two chosen coordinates, with entries `aaa=1`, `abb=-1`. -/
def signedCubic (a b : Fin n) (i j k : Fin n) : ℝ :=
  if i = a ∧ j = a ∧ k = a then 1
  else if (i = a ∧ j = b ∧ k = b) ∨ (i = b ∧ j = a ∧ k = b) ∨
    (i = b ∧ j = b ∧ k = a) then -1 else 0

lemma signedCubic_symm (a b i j k : Fin n) :
    signedCubic a b i j k = signedCubic a b j i k ∧
      signedCubic a b i j k = signedCubic a b i k j := by
  constructor <;> unfold signedCubic <;> split_ifs <;> grind

lemma signedCubic_outside (a b i j k : Fin n) (hi : i ≠ a) (hi' : i ≠ b) :
    signedCubic a b i j k = 0 := by
  simp [signedCubic, hi, hi']

private lemma sum_supported_pair (a b : Fin n) (hab : a ≠ b) (f : Fin n → ℝ)
    (hf : ∀ i, i ≠ a → i ≠ b → f i = 0) : ∑ i, f i = f a + f b := by
  calc
    _ = ∑ i ∈ ({a, b} : Finset (Fin n)), f i := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      exact hf i hi.1 hi.2
    _ = _ := by simp [hab]

lemma signedCubic_aa (a b p : Fin n) (hab : a ≠ b) :
    signedCubic a b a a p = if p = a then 1 else 0 := by
  simp [signedCubic, hab]

lemma signedCubic_bb (a b p : Fin n) (hab : a ≠ b) :
    signedCubic a b b b p = if p = a then -1 else 0 := by
  simp [signedCubic, hab.symm]

lemma signedCubic_ab (a b p : Fin n) (hab : a ≠ b) :
    signedCubic a b a b p = if p = b then -1 else 0 := by
  simp [signedCubic, hab, hab.symm]

/-- Equal signs make the displayed symmetric cubic signed-trace-free. -/
theorem signedCubic_traceFree (ε : Fin n → ℝ) (a b : Fin n) (hab : a ≠ b)
    (he : ε a = ε b) (k : Fin n) : ∑ i, ε i * signedCubic a b i i k = 0 := by
  rw [sum_supported_pair a b hab]
  · rw [signedCubic_aa a b k hab, signedCubic_bb a b k hab, he]
    split_ifs <;> ring
  · intro i hi hi'
    rw [signedCubic_outside a b i i k hi hi', mul_zero]

/-- The only active sectional plane has signed curvature `-ε a - ε b`. -/
theorem signedCubic_curv_ab (ε : Fin n → ℝ) (a b : Fin n) (hab : a ≠ b) :
    signedHessianCurv ε (signedCubic a b) a b a b = -ε a - ε b := by
  unfold signedHessianCurv
  rw [sum_supported_pair a b hab]
  · simp [signedCubic, hab, hab.symm]; ring
  · intro p hpa hpb
    rw [signedCubic_aa a b p hab, signedCubic_bb a b p hab,
      signedCubic_ab a b p hab, (signedCubic_symm a b b a p).1]
    simp [signedCubic_ab, hab, hpa, hpb]

lemma signedCubic_curv_outside (ε : Fin n → ℝ) (a b i j : Fin n)
    (hi : i ≠ a) (hi' : i ≠ b) :
    signedHessianCurv ε (signedCubic a b) i j i j = 0 := by
  apply Finset.sum_eq_zero
  intro p _
  simp [signedCubic_outside a b i i p hi hi', signedCubic_outside a b i j p hi hi']

/-- Weighted sectional components of a diagonal metric product are sums of two scalars. -/
theorem signed_ricci_sectional (ε : Fin n → ℝ) (hε : IsSignPattern ε)
    (S : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) (hij : i ≠ j) :
    ε i * ε j * kulkarniNomizu (Matrix.diagonal ε) S i j i j =
      ε i * S i i + ε j * S j j := by
  simp only [kulkarniNomizu, Matrix.diagonal_apply, hij, hij.symm, ite_false,
    ite_true, zero_mul, sub_zero]
  calc
    _ = ε i ^ 2 * ε j * S j j + ε i * ε j ^ 2 * S i i := by ring
    _ = _ := by rw [sign_square ε hε i, sign_square ε hε j]; ring

/-- Signed sectional balance holds for every Ricci-type tensor; symmetry is unnecessary. -/
theorem signed_ricci_balance (ε : Fin n → ℝ) (hε : IsSignPattern ε)
    (S : Matrix (Fin n) (Fin n) ℝ) (a b c d : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ε a * ε b * kulkarniNomizu (Matrix.diagonal ε) S a b a b +
      ε c * ε d * kulkarniNomizu (Matrix.diagonal ε) S c d c d =
      ε a * ε c * kulkarniNomizu (Matrix.diagonal ε) S a c a c +
      ε b * ε d * kulkarniNomizu (Matrix.diagonal ε) S b d b d := by
  rw [signed_ricci_sectional ε hε S a b hab, signed_ricci_sectional ε hε S c d hcd,
    signed_ricci_sectional ε hε S a c hac, signed_ricci_sectional ε hε S b d hbd]
  ring

/-- Four distinct coordinates can be chosen with the first two of equal sign.
Only the first three signs are needed for the pigeonhole step. -/
theorem exists_equal_sign_frame (ε : Fin n → ℝ) (hε : IsSignPattern ε) (hn : 4 ≤ n) :
    ∃ a b c d : Fin n, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      ε a = ε b := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let i₂ : Fin n := ⟨2, by omega⟩
  let i₃ : Fin n := ⟨3, by omega⟩
  by_cases h01 : ε i₀ = ε i₁
  · refine ⟨i₀, i₁, i₂, i₃, ?_, ?_, ?_, ?_, ?_, ?_, h01⟩ <;> simp [i₀, i₁, i₂, i₃]
  by_cases h02 : ε i₀ = ε i₂
  · refine ⟨i₀, i₂, i₁, i₃, ?_, ?_, ?_, ?_, ?_, ?_, h02⟩ <;> simp [i₀, i₁, i₂, i₃]
  have h12 : ε i₁ = ε i₂ := by
    rcases hε i₀ with h0 | h0 <;> rcases hε i₁ with h1 | h1 <;>
      rcases hε i₂ with h2 | h2 <;> grind
  refine ⟨i₁, i₂, i₀, i₃, ?_, ?_, ?_, ?_, ?_, ?_, h12⟩ <;> simp [i₀, i₁, i₂, i₃]

/-- The two-coordinate witness cannot be a diagonal-sign metric product.
The conclusion even excludes nonsymmetric choices of `S`. -/
theorem signedCubic_not_ricciType (ε : Fin n → ℝ) (hε : IsSignPattern ε)
    (a b c d : Fin n) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (he : ε a = ε b) :
    ¬ ∃ S : Matrix (Fin n) (Fin n) ℝ,
      signedHessianCurv ε (signedCubic a b) = kulkarniNomizu (Matrix.diagonal ε) S := by
  rintro ⟨S, hS⟩
  have hb := signed_ricci_balance ε hε S a b c d hab hac hbd hcd
  rw [← hS, signedCubic_curv_ab ε a b hab,
    signedCubic_curv_outside ε a b c d hac.symm hbc.symm] at hb
  have hca := signedCubic_curv_outside ε a b c a hac.symm hbc.symm
  have hdb := signedCubic_curv_outside ε a b d b had.symm hbd.symm
  have hswap (i j : Fin n) :
      signedHessianCurv ε (signedCubic a b) i j i j =
        signedHessianCurv ε (signedCubic a b) j i j i := by
    apply Finset.sum_congr rfl
    intro p _
    rw [(signedCubic_symm a b j i p).1]
    ring
  rw [hswap a c, hca, hswap b d, hdb, he] at hb
  have hs := sign_square ε hε b
  have hnz := sign_ne_zero ε hε b
  have hz : ε b = 0 := by nlinarith [hb]
  exact hnz hz

/-- Every real signature admits genuine compatible cubic data with non-Ricci curvature.
This is an algebraic real witness, with no real-null-vector hypothesis. -/
theorem real_signature_third_jet_obstruction (ε : Fin n → ℝ) (hε : IsSignPattern ε)
    (hn : 4 ≤ n) :
    ∃ T : Fin n → Fin n → Fin n → ℝ,
      (∀ i j k, T i j k = T j i k ∧ T i j k = T i k j) ∧
      (∀ k, ∑ i, ε i * T i i k = 0) ∧
      ¬ ∃ S : Matrix (Fin n) (Fin n) ℝ, S.IsSymm ∧
        signedHessianCurv ε T = kulkarniNomizu (Matrix.diagonal ε) S := by
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, he⟩ := exists_equal_sign_frame ε hε hn
  refine ⟨signedCubic a b, signedCubic_symm a b, signedCubic_traceFree ε a b hab he, ?_⟩
  rintro ⟨S, _, hS⟩
  exact signedCubic_not_ricciType ε hε a b c d hab hac had hbc hbd hcd he ⟨S, hS⟩

/-- The existing ordered signature matrices satisfy the arbitrary-pattern input. -/
lemma ordered_signature_signs (n q : ℕ) :
    IsSignPattern (fun i : Fin n ↦ if i.val < q then (-1 : ℝ) else 1) := by
  intro i
  dsimp only
  split_ifs <;> simp

/-- The definition of complexification agrees with entrywise scalar extension. -/
lemma complexSignature_eq_map (ε : Fin n → ℝ) :
    complexSignature ε = (Matrix.diagonal ε).map Complex.ofReal := by
  ext i j
  by_cases h : i = j <;> simp [complexSignature, h]

/-- A diagonal sign matrix is its own inverse. -/
lemma signature_square (ε : Fin n → ℝ) (hε : IsSignPattern ε) :
    Matrix.diagonal ε * Matrix.diagonal ε = 1 := by
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases h : i = j
  · subst j
    simpa [← sq] using sign_square ε hε i
  · simp [h]

/-- The real factor multiplying the signed Cayley model is nonzero. -/
lemma signature_det_ne_zero (ε : Fin n → ℝ) (hε : IsSignPattern ε) :
    (Matrix.diagonal ε).det ≠ 0 :=
  Matrix.det_ne_zero_of_left_inverse (signature_square ε hε)

/-- The conjugate determinant identity for an arbitrary, unordered diagonal sign matrix. -/
theorem conjugate_signature_eq_cayley (ε : Fin n → ℝ) (hε : IsSignPattern ε)
    (U : Matrix (Fin n) (Fin n) ℝ) :
    (((Matrix.diagonal ε).map Complex.ofReal + Complex.I • U.map Complex.ofReal).det).im =
      (Matrix.diagonal ε).det * cayleyPoly n (-1) (Matrix.diagonal ε * U) := by
  let J := Matrix.diagonal ε
  have hJ : J * J = 1 := signature_square ε hε
  have hjc : J.map Complex.ofReal * J.map Complex.ofReal = 1 := by
    change J.map Complex.ofRealHom * J.map Complex.ofRealHom = 1
    rw [← Matrix.map_mul, hJ]
    simp
  have hzero : sigMatrix n 0 = 1 := by
    ext i j
    simp [sigMatrix]
  have hid (V : Matrix (Fin n) (Fin n) ℝ) :
      ((1 + Complex.I • V.map Complex.ofReal).det).im = cayleyPoly n (-1) V := by
    simpa [conjForm, hzero] using conjForm_eq_signed_cayley n 0 V
  have hm : (J * U).map Complex.ofReal =
      J.map Complex.ofReal * U.map Complex.ofReal := Matrix.map_mul (f := Complex.ofRealHom)
  have hdet := Complex.ofRealHom.map_det J
  change (J.det : ℂ) = (J.map Complex.ofReal).det at hdet
  have hd : (J.map Complex.ofReal + Complex.I • U.map Complex.ofReal).det =
      (J.map Complex.ofReal).det * (1 + Complex.I • (J * U).map Complex.ofReal).det := by
    rw [← Matrix.det_mul]
    congr 1
    rw [hm]
    simp [Matrix.mul_add, ← Matrix.mul_assoc, hjc]
  change ((J.map Complex.ofReal + Complex.I • U.map Complex.ofReal).det).im =
    J.det * cayleyPoly n (-1) (J * U)
  rw [hd, ← hdet]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  rw [hid]

/-- Real compatible cubic witnesses also apply directly to the existing `sigMatrix` API. -/
theorem sigMatrix_third_jet_obstruction (n q : ℕ) (hn : 4 ≤ n) :
    ∃ T : Fin n → Fin n → Fin n → ℝ,
      (∀ i j k, T i j k = T j i k ∧ T i j k = T i k j) ∧
      (∀ k, ∑ i, (sigMatrix n q) i i * T i i k = 0) ∧
      ¬ ∃ S : Matrix (Fin n) (Fin n) ℝ, S.IsSymm ∧
        signedHessianCurv (fun i ↦ (sigMatrix n q) i i) T =
          kulkarniNomizu (sigMatrix n q) S := by
  simpa [sigMatrix] using
    real_signature_third_jet_obstruction _ (ordered_signature_signs n q) hn

end IntegrableSystems.HeavenlyLattice.FKNRealFormsObstruction
