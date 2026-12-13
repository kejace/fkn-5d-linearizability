module

public import Mathlib
public import IntegrableSystems.HeavenlyLattice.FKNExchangedPairForm
public import IntegrableSystems.HeavenlyLattice.FKNSplitRealPair

public section

/-!
# A real symplectic basis for the actual exchanged reference planes

All statements hold in every dimension, including zero. The only geometric input
is `conjugatePlane (firstReference g) = secondReference g` for an actual complex
symplectic presentation `g`. The Hermitian normalization is constructed in
`FKNExchangedPairForm`; no real basis or pairing nondegeneracy is assumed here.

Main results (the exchanged-basis step of Astra L5/M4):

* `basisMatrix_symplectic`: from the real/imaginary pairing identities, construct
  the real symplectic matrix `sqrt 2 • [X, Y diag ε]`, with a positive second block
  for Mathlib's convention `J = [0,-I; I,0]`.
* `basisMatrix_graph_plus` and `basisMatrix_graph_minus`: its complexification
  sends `[I; +i diag ε]` to `sqrt 2 • L` and `[I; -i diag ε]` to
  `sqrt 2 • conjugateFrame L`, respectively, where `X = Re L`, `Y = Im L`.
* `exists_exchanged_real_basis`: for `L = firstFrame g * S`, derive both actual
  frame identities, with invertible right multipliers `sqrt 2 • S` and
  `sqrt 2 • (exchangeCoordinates g * conjugateMatrix S)`.
* `exchanged_reference_ranges`: these identities identify the images of both
  standard graph planes with the actual ordered reference planes.
* `exists_exchanged_section_pullback`: on every complex frame the actual pulled-back
  section is `2⁻ⁿ (det B · positiveIncidence - det A · negativeIncidence)`, with
  both coefficients nonzero; `incidence_graph` gives `det(I ± i diag ε U)`.

This closes the construction of a real symplectic equivalence for the exchanged
pair in Astra L5/M4. Phase absorption and uniqueness/classification of signatures
are outside this module's scope.
-/

namespace IntegrableSystems.HeavenlyLattice.FKNExchangedRealBasis

open Matrix FKNGlobalDetPair FKNDetOrbitPair FKNDetPairGalois
  FKNExchangedPairForm FKNSplitRealPair

noncomputable section

variable {n : ℕ}

set_option backward.isDefEq.respectTransparency false

/-- The diagonal sign matrix on the real coordinates. -/
@[expose] def signMatrix (ε : Fin n → ℝ) : Mat ℝ n := diagonal ε

/-- The same diagonal after scalar extension. -/
@[expose] def complexSign (ε : Fin n → ℝ) : Mat ℂ n :=
  diagonal (fun i ↦ (ε i : ℂ))

/-- The positive standard graph of the exchanged pair. -/
@[expose] def positiveGraph (ε : Fin n → ℝ) : Frame ℂ n :=
  fromRows 1 (Complex.I • complexSign ε)

/-- The conjugate, negative standard graph. -/
@[expose] def negativeGraph (ε : Fin n → ℝ) : Frame ℂ n :=
  fromRows 1 (-Complex.I • complexSign ε)

/-- The proposed real basis, with its exact normalization and sign. -/
@[expose] def basisMatrix (L : Frame ℂ n) (ε : Fin n → ℝ) : Big ℝ n :=
  Real.sqrt 2 • fromCols (realFrame L) (imagFrame L * signMatrix ε)

/-- A diagonal of signs is its own inverse. -/
theorem signMatrix_square (ε : Fin n → ℝ) (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    signMatrix ε * signMatrix ε = 1 := by
  rw [signMatrix, Matrix.diagonal_mul_diagonal]
  have he : (fun i ↦ ε i * ε i) = fun _ ↦ (1 : ℝ) := by
    funext i
    rcases hε i with h | h <;> simp [h]
  rw [he, Matrix.diagonal_one]

/-- Scalar extension preserves the diagonal signs. -/
theorem complexMatrix_signMatrix (ε : Fin n → ℝ) :
    complexMatrix (signMatrix ε) = complexSign ε := by
  ext i j
  by_cases hij : i = j <;> simp [complexMatrix, signMatrix, complexSign, hij]

/-- The complex diagonal also squares to the identity. -/
theorem complexSign_square (ε : Fin n → ℝ) (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    complexSign ε * complexSign ε = 1 := by
  have hh := congrArg complexMatrix (signMatrix_square ε hε)
  simpa [complexMatrix_signMatrix] using hh

/-- Reversing a symplectic cross pairing negates its transpose. -/
theorem reverse_pairing (X Y : Frame ℝ n) :
    Y.transpose * J (Fin n) ℝ * X = -(X.transpose * J (Fin n) ℝ * Y).transpose := by
  simp [Matrix.transpose_mul, Matrix.J_transpose, Matrix.mul_assoc]

/-- The pairing identities produce an actual real symplectic basis.
The second block has a positive sign: `Xᵀ J Y = -diag ε / 2`. -/
theorem basisMatrix_symplectic (L : Frame ℂ n) (ε : Fin n → ℝ)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (hXX : (realFrame L).transpose * J (Fin n) ℝ * realFrame L = 0)
    (hYY : (imagFrame L).transpose * J (Fin n) ℝ * imagFrame L = 0)
    (hXY : (realFrame L).transpose * J (Fin n) ℝ * imagFrame L =
      (-1 / 2 : ℝ) • diagonal ε) :
    basisMatrix L ε ∈ symplecticGroup (Fin n) ℝ := by
  let X := realFrame L
  let Y := imagFrame L
  let E := signMatrix ε
  have hE : E * E = 1 := signMatrix_square ε hε
  have hXY' : X.transpose * J (Fin n) ℝ * (Y * E) = (-1 / 2 : ℝ) • 1 := by
    rw [← Matrix.mul_assoc, hXY, Matrix.smul_mul]
    exact congrArg (fun A : Mat ℝ n ↦ (-1 / 2 : ℝ) • A) hE
  have hYX : (Y * E).transpose * J (Fin n) ℝ * X = (1 / 2 : ℝ) • 1 := by
    rw [reverse_pairing, hXY', Matrix.transpose_smul, Matrix.transpose_one]
    ext i j
    simp only [Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hYY' : (Y * E).transpose * J (Fin n) ℝ * (Y * E) = 0 := by
    rw [Matrix.transpose_mul]
    calc
      E.transpose * Y.transpose * J (Fin n) ℝ * (Y * E) =
          E.transpose * (Y.transpose * J (Fin n) ℝ * Y) * E := by
            simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hYY]; simp
  have hG : (fromCols X (Y * E)).transpose * J (Fin n) ℝ * fromCols X (Y * E) =
      (1 / 2 : ℝ) • J (Fin n) ℝ := by
    rw [Matrix.transpose_fromCols, Matrix.fromRows_mul, Matrix.fromRows_mul_fromCols]
    rw [hXX, hXY', hYX, hYY']
    ext i j
    cases i <;> cases j <;> simp [Matrix.J, Matrix.smul_apply]; ring
  apply SymplecticGroup.mem_iff'.2
  change (Real.sqrt 2 • fromCols X (Y * E)).transpose * J (Fin n) ℝ *
    (Real.sqrt 2 • fromCols X (Y * E)) = _
  simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, hG, smul_smul]
  norm_num [← mul_assoc, Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

/-- A complex frame is recovered from its real and imaginary coordinate frames. -/
theorem real_add_I_imag (L : Frame ℂ n) :
    complexMatrix (realFrame L) + Complex.I • complexMatrix (imagFrame L) = L := by
  ext i j
  simpa [complexMatrix, realFrame, imagFrame, mul_comm] using Complex.re_add_im (L i j)

/-- Changing the sign of the imaginary part gives the conjugate actual frame. -/
theorem real_sub_I_imag (L : Frame ℂ n) :
    complexMatrix (realFrame L) - Complex.I • complexMatrix (imagFrame L) =
      conjugateFrame L := by
  ext i j
  apply Complex.ext <;>
    simp [complexMatrix, realFrame, imagFrame, conjugateFrame, conjugateMatrix,
      Complex.mul_re, Complex.mul_im]

/-- Explicit complexification of the constructed real basis. -/
theorem complexMatrix_basisMatrix (L : Frame ℂ n) (ε : Fin n → ℝ) :
    complexMatrix (basisMatrix L ε) = (Real.sqrt 2 : ℂ) •
      fromCols (complexMatrix (realFrame L))
        (complexMatrix (imagFrame L) * complexSign ε) := by
  have hm : complexMatrix (Real.sqrt 2 •
      fromCols (realFrame L) (imagFrame L * signMatrix ε)) =
      (Real.sqrt 2 : ℂ) • complexMatrix
        (fromCols (realFrame L) (imagFrame L * signMatrix ε)) := by
    ext i j
    simp [complexMatrix]
  rw [basisMatrix, hm]
  have hf := Matrix.fromCols_map (realFrame L) (imagFrame L * signMatrix ε)
    Complex.ofRealHom
  change _ = _ at hf
  change (Real.sqrt 2 : ℂ) • complexMatrix
    (fromCols (realFrame L) (imagFrame L * signMatrix ε)) = _
  rw [show complexMatrix (fromCols (realFrame L) (imagFrame L * signMatrix ε)) =
    fromCols (complexMatrix (realFrame L))
      (complexMatrix (imagFrame L * signMatrix ε)) from hf]
  rw [complexMatrix_mul, complexMatrix_signMatrix]

/-- The positive graph maps to the actual normalized first frame. -/
theorem basisMatrix_graph_plus (L : Frame ℂ n) (ε : Fin n → ℝ)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    complexMatrix (basisMatrix L ε) * positiveGraph ε = (Real.sqrt 2 : ℂ) • L := by
  rw [complexMatrix_basisMatrix, positiveGraph, Matrix.smul_mul,
    Matrix.fromCols_mul_fromRows, Matrix.mul_one, Matrix.mul_smul,
    Matrix.mul_assoc, complexSign_square ε hε, Matrix.mul_one, real_add_I_imag]

/-- The negative graph maps to the conjugate normalized frame, with the same scale. -/
theorem basisMatrix_graph_minus (L : Frame ℂ n) (ε : Fin n → ℝ)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    complexMatrix (basisMatrix L ε) * negativeGraph ε =
      (Real.sqrt 2 : ℂ) • conjugateFrame L := by
  rw [complexMatrix_basisMatrix, negativeGraph, Matrix.smul_mul,
    Matrix.fromCols_mul_fromRows, Matrix.mul_one, Matrix.mul_smul,
    Matrix.mul_assoc, complexSign_square ε hε, Matrix.mul_one]
  rw [neg_smul, ← sub_eq_add_neg, real_sub_I_imag]

/-- Nonzero scalar multiplication preserves invertibility of square complex matrices. -/
theorem isUnit_smul_matrix (c : ℂ) (hc : c ≠ 0) (S : Mat ℂ n) (hS : IsUnit S) :
    IsUnit (c • S) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_smul]
  exact ((isUnit_iff_ne_zero.mpr hc).pow _).mul
    ((Matrix.isUnit_iff_isUnit_det _).mp hS)

/-- Entrywise conjugation preserves invertibility. -/
theorem conjugateMatrix_isUnit (S : Mat ℂ n) (hS : IsUnit S) :
    IsUnit (conjugateMatrix S) := by
  rw [Matrix.isUnit_iff_isUnit_det] at hS ⊢
  rw [show (conjugateMatrix S).det = (starRingEnd ℂ) S.det from
    ((starRingEnd ℂ).map_det S).symm]
  exact hS.map (starRingEnd ℂ)

/-- Plane exchange alone yields the real symplectic basis and both exact frame
identities. The right multipliers are derived units, not hypotheses. -/
theorem exists_exchanged_real_basis (g : symplecticGroup (Fin n) ℂ)
    (hex : conjugatePlane (firstReference g) = secondReference g) :
    ∃ (s : symplecticGroup (Fin n) ℝ) (S : Mat ℂ n) (ε : Fin n → ℝ),
      IsUnit S ∧ (∀ i, ε i = 1 ∨ ε i = -1) ∧
      s.val = basisMatrix (firstFrame g * S) ε ∧
      IsUnit ((Real.sqrt 2 : ℂ) • S) ∧
      IsUnit ((Real.sqrt 2 : ℂ) • (exchangeCoordinates g * conjugateMatrix S)) ∧
      (complexSymplectic s).val * positiveGraph ε =
        firstFrame g * ((Real.sqrt 2 : ℂ) • S) ∧
      (complexSymplectic s).val * negativeGraph ε =
        secondFrame g * ((Real.sqrt 2 : ℂ) •
          (exchangeCoordinates g * conjugateMatrix S)) := by
  obtain ⟨S, ε, hS, hε, _, hXX, hYY, hXY⟩ :=
    exists_normalized_real_imag_pairings g hex
  let s : symplecticGroup (Fin n) ℝ :=
    ⟨basisMatrix (firstFrame g * S) ε, basisMatrix_symplectic _ ε hε hXX hYY hXY⟩
  have hc : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
  refine ⟨s, S, ε, hS, hε, rfl, isUnit_smul_matrix _ hc S hS,
    isUnit_smul_matrix _ hc _
      ((exchangeCoordinates_isUnit g hex).mul (conjugateMatrix_isUnit S hS)), ?_, ?_⟩
  · exact (basisMatrix_graph_plus (firstFrame g * S) ε hε).trans
      (Matrix.mul_smul _ _ _).symm
  · change complexMatrix (basisMatrix (firstFrame g * S) ε) * negativeGraph ε = _
    rw [basisMatrix_graph_minus _ ε hε]
    change (Real.sqrt 2 : ℂ) • conjugateMatrix (firstFrame g * S) = _
    rw [conjugateMatrix_mul]
    change (Real.sqrt 2 : ℂ) • (conjugateFrame (firstFrame g) * conjugateMatrix S) = _
    rw [conjugateFirst_factor g hex, Matrix.mul_assoc, Matrix.mul_smul]

/-- Both standard graphs are full-rank Lagrangian frames, for arbitrary real signs. -/
theorem standardGraphs_lagrangian (ε : Fin n → ℝ) :
    IsLagrangian (positiveGraph ε) ∧ IsLagrangian (negativeGraph ε) := by
  constructor <;> apply lagrangian_graph <;>
    exact (Matrix.isSymm_diagonal _).smul _

/-- The exact identities imply equality with the actual ordered reference planes. -/
theorem exchanged_reference_ranges (g : symplecticGroup (Fin n) ℂ)
    (hex : conjugatePlane (firstReference g) = secondReference g) :
    ∃ (s : symplecticGroup (Fin n) ℝ) (ε : Fin n → ℝ),
      (∀ i, ε i = 1 ∨ ε i = -1) ∧
      Set.range (frameVector ((complexSymplectic s).val * positiveGraph ε)) =
        (firstReference g : Set (Ambient n)) ∧
      Set.range (frameVector ((complexSymplectic s).val * negativeGraph ε)) =
        (secondReference g : Set (Ambient n)) := by
  obtain ⟨s, S, ε, _, hε, _, hA, hB, hp, hm⟩ := exists_exchanged_real_basis g hex
  refine ⟨s, ε, hε, ?_, ?_⟩
  · rw [hp, frame_range_mul _ _ hA, firstFrame_range]
  · rw [hm, frame_range_mul _ _ hB, secondFrame_range]

/-- The two determinant incidence forms in the constructed coordinates.
In positive dimension each vanishes on its corresponding standard graph. -/
@[expose] def positiveIncidence (ε : Fin n → ℝ) (F : Frame ℂ n) : ℂ :=
  (F.toRows₁ + Complex.I • (complexSign ε * F.toRows₂)).det

/-- The incidence determinant of the negative standard graph. -/
@[expose] def negativeIncidence (ε : Fin n → ℝ) (F : Frame ℂ n) : ℂ :=
  (F.toRows₁ - Complex.I • (complexSign ε * F.toRows₂)).det

/-- Exact decomposition into the two standard graph frames. The factors `1/2`
come from adding and subtracting the two graph coordinates. -/
theorem graph_decomposition (ε : Fin n → ℝ) (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (F : Frame ℂ n) :
    positiveGraph ε * ((1 / 2 : ℂ) •
      (F.toRows₁ - Complex.I • (complexSign ε * F.toRows₂))) +
    negativeGraph ε * ((1 / 2 : ℂ) •
      (F.toRows₁ + Complex.I • (complexSign ε * F.toRows₂))) = F := by
  conv_rhs => rw [← Matrix.fromRows_toRows F]
  rw [positiveGraph, negativeGraph, Matrix.fromRows_mul, Matrix.fromRows_mul]
  simp only [Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_add,
    Matrix.mul_sub, ← Matrix.mul_assoc (complexSign ε), complexSign_square ε hε,
    Matrix.one_mul, smul_smul]
  ext i j
  cases i <;>
    simp only [Matrix.add_apply, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
      Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  · ring
  · ring_nf
    norm_num [Complex.I_sq]

/-- Two graph-image identities determine the section on every column frame.
This is an algebraic reconstruction lemma; no Lagrangian or reality restriction
is imposed on the test frame. -/
theorem section_of_graph_images (M : Big ℂ n) (ε : Fin n → ℝ)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (A B : Mat ℂ n)
    (hp : M * positiveGraph ε = fromRows A 0)
    (hm : M * negativeGraph ε = fromRows 0 B) (F : Frame ℂ n) :
    sectionValue (M * F) = (1 / 2 : ℂ) ^ n *
      (B.det * positiveIncidence ε F - A.det * negativeIncidence ε F) := by
  let C : Mat ℂ n := (1 / 2 : ℂ) •
    (F.toRows₁ - Complex.I • (complexSign ε * F.toRows₂))
  let D : Mat ℂ n := (1 / 2 : ℂ) •
    (F.toRows₁ + Complex.I • (complexSign ε * F.toRows₂))
  have he := congrArg (fun G : Frame ℂ n ↦ M * G) (graph_decomposition ε hε F)
  rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hp, hm,
    Matrix.fromRows_mul, Matrix.fromRows_mul] at he
  have htop := congrArg Matrix.toRows₁ he
  have hbot := congrArg Matrix.toRows₂ he
  change A * C + 0 * D = (M * F).toRows₁ at htop
  change 0 * C + B * D = (M * F).toRows₂ at hbot
  simp only [Matrix.zero_mul, add_zero] at htop
  simp only [Matrix.zero_mul, zero_add] at hbot
  rw [sectionValue, ← htop, ← hbot, Matrix.det_mul, Matrix.det_mul]
  dsimp only [C, D]
  rw [Matrix.det_smul, Matrix.det_smul, Fintype.card_fin]
  dsimp only [positiveIncidence, negativeIncidence]
  ring

/-- The actual presentation sends its inverse first frame back to the first
coordinate columns, with any chosen right multiplier. -/
theorem firstFrame_relative (g : symplecticGroup (Fin n) ℂ) (A : Mat ℂ n) :
    g.val * (firstFrame g * A) = fromRows A 0 := by
  have hi : g.val * g⁻¹.val = 1 := congrArg Subtype.val (mul_inv_cancel g)
  rw [firstFrame, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hi, Matrix.one_mul,
    Matrix.fromRows_mul, Matrix.one_mul, Matrix.zero_mul]

/-- The inverse second frame returns to the second coordinate columns. -/
theorem secondFrame_relative (g : symplecticGroup (Fin n) ℂ) (B : Mat ℂ n) :
    g.val * (secondFrame g * B) = fromRows 0 B := by
  have hi : g.val * g⁻¹.val = 1 := congrArg Subtype.val (mul_inv_cancel g)
  rw [secondFrame, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hi, Matrix.one_mul,
    Matrix.fromRows_mul, Matrix.one_mul, Matrix.zero_mul]

/-- Plane exchange gives the exact determinant pullback, with both nonzero
coefficients and the same real symplectic basis for both reference planes.
Here `A = sqrt 2 • S` and
`B = sqrt 2 • (exchangeCoordinates g * conjugateMatrix S)` for the normalization
in `exists_exchanged_real_basis`. This is valid on all complex frames. -/
theorem exists_exchanged_section_pullback (g : symplecticGroup (Fin n) ℂ)
    (hex : conjugatePlane (firstReference g) = secondReference g) :
    ∃ (s : symplecticGroup (Fin n) ℝ) (ε : Fin n → ℝ) (A B : Mat ℂ n),
      (∀ i, ε i = 1 ∨ ε i = -1) ∧ IsUnit A ∧ IsUnit B ∧
      (complexSymplectic s).val * positiveGraph ε = firstFrame g * A ∧
      (complexSymplectic s).val * negativeGraph ε = secondFrame g * B ∧
      (1 / 2 : ℂ) ^ n * A.det ≠ 0 ∧ (1 / 2 : ℂ) ^ n * B.det ≠ 0 ∧
      ∀ F : Frame ℂ n,
        sectionValue ((g.val * (complexSymplectic s).val) * F) = (1 / 2 : ℂ) ^ n *
          (B.det * positiveIncidence ε F - A.det * negativeIncidence ε F) := by
  obtain ⟨s, S, ε, _, hε, _, hA, hB, hp, hm⟩ := exists_exchanged_real_basis g hex
  let A := (Real.sqrt 2 : ℂ) • S
  let B := (Real.sqrt 2 : ℂ) • (exchangeCoordinates g * conjugateMatrix S)
  refine ⟨s, ε, A, B, hε, hA, hB, hp, hm, ?_, ?_, ?_⟩
  · exact mul_ne_zero (pow_ne_zero _ (by norm_num))
      ((Matrix.isUnit_iff_isUnit_det _).mp hA).ne_zero
  · exact mul_ne_zero (pow_ne_zero _ (by norm_num))
      ((Matrix.isUnit_iff_isUnit_det _).mp hB).ne_zero
  · intro F
    apply section_of_graph_images _ ε hε A B
    · rw [Matrix.mul_assoc, hp, firstFrame_relative]
    · rw [Matrix.mul_assoc, hm, secondFrame_relative]

/-- On an affine graph, the two incidence determinants have the explicit forms
`det(I + i diag ε U)` and `det(I - i diag ε U)`, with the indicated order. -/
theorem incidence_graph (ε : Fin n → ℝ) (U : Mat ℂ n) :
    positiveIncidence ε (fromRows 1 U) = (1 + Complex.I • (complexSign ε * U)).det ∧
    negativeIncidence ε (fromRows 1 U) = (1 - Complex.I • (complexSign ε * U)).det := by
  exact ⟨rfl, rfl⟩

end

end IntegrableSystems.HeavenlyLattice.FKNExchangedRealBasis
