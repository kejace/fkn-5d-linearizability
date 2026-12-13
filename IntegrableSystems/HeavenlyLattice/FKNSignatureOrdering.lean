module

public import Mathlib
public import IntegrableSystems.HeavenlyLattice.FKNExchangedPhase
public import IntegrableSystems.HeavenlyLattice.FKNHermitianInertia
public import IntegrableSystems.HeavenlyLattice.FKNRealDescent
import all IntegrableSystems.HeavenlyLattice.FKNRealDescent

public section

/-!
# Ordering the signature of an exchanged real pair

This module addresses the signature-ordering step of Astra L5/M4. All dimensions,
including zero, are allowed. The only input on the diagonal is that its real
entries are `1` or `-1`.

* `minority_le_half` bounds the smaller inertia count by `n / 2`.
* `exists_ordering` constructs a permutation after an optional overall negation,
  taking the diagonal to `FKNRealDescent.sigMatrix n (minority ε)`.
* `exists_signed_ordering` exhibits a scalar `σ = ±1` and a permutation matrix
  `P` with `σ • (P diag(ε) Pᵀ) = sigMatrix n (minority ε)`.
* `blockPermutation_symplectic` proves that `diag(P,P)` is real symplectic.
* `exists_ordered_frame_equation` gives a single such block permutation, valid
  simultaneously for all real frames `F = [X;Y]`, taking the imaginary-incidence
  zero set to `Im det(sigMatrix n q · X' + i Y') = 0`. Neither projection needs
  to be invertible; full rank and the Lagrangian condition are also unnecessary.
* `exists_ordered_graph_equation` specializes this to
  `Im positiveIncidence ε [I;U] = 0 ↔ conjForm n q (P U Pᵀ) = 0` for every real
  matrix `U`; `orderedGraph_isSymm` preserves symmetry when `U` is symmetric.

Together these close the finite signature-ordering and frame-to-graph portions
of Astra L5/M4, rather than the whole global real-form classification.

`exchanged_ordered_normal_form` combines the ordering with the phase rotation
for a conjugation-invariant global complex zero set in dimension at least three.
-/

namespace IntegrableSystems.HeavenlyLattice.FKNSignatureOrdering

open Matrix FKNGlobalDetPair FKNDetOrbitPair FKNDetPairGalois
  FKNExchangedPairForm FKNSplitRealPair FKNExchangedRealBasis FKNHermitianInertia
  FKNRealDescent

noncomputable section

variable {n : ℕ}

set_option backward.isDefEq.respectTransparency false

/-- The unordered signature parameter. -/
@[expose] def minority (ε : Fin n → ℝ) : ℕ :=
  min (positiveCount ε) (negativeCount ε)

/-- Choose the representative having at most as many negative as positive signs. -/
@[expose] def orientedSigns (ε : Fin n → ℝ) : Fin n → ℝ :=
  if negativeCount ε ≤ positiveCount ε then ε else -ε

/-- The convention in `sigMatrix`: negative coordinates come first. -/
@[expose] def standardSigns (n q : ℕ) (i : Fin n) : ℝ :=
  if i.val < q then -1 else 1

/-- The smaller count is at most half the dimension. -/
theorem minority_le_half (ε : Fin n → ℝ) (hε : IsSign ε) :
    minority ε ≤ n / 2 := by
  have hs := counts_add ε hε
  have hp := min_le_left (positiveCount ε) (negativeCount ε)
  have hn := min_le_right (positiveCount ε) (negativeCount ε)
  unfold minority
  omega

/-- The oriented representative differs by at most an overall sign. -/
theorem orientedSigns_eq_or_neg (ε : Fin n → ℝ) :
    orientedSigns ε = ε ∨ orientedSigns ε = -ε := by
  unfold orientedSigns
  split_ifs <;> simp

/-- Orientation preserves the sign condition. -/
theorem orientedSigns_isSign (ε : Fin n → ℝ) (hε : IsSign ε) :
    IsSign (orientedSigns ε) := by
  rcases orientedSigns_eq_or_neg ε with h | h
  · rw [h]; exact hε
  · rw [h]; exact isSign_neg ε hε

/-- The negative count of the oriented representative is the smaller count. -/
theorem negativeCount_orientedSigns (ε : Fin n → ℝ) :
    negativeCount (orientedSigns ε) = minority ε := by
  unfold orientedSigns minority
  split_ifs with h
  · exact (min_eq_right h).symm
  · rw [negativeCount_neg, min_eq_left (le_of_not_ge h)]

/-- The standard signature has exactly `q` negative signs when `q ≤ n`. -/
theorem negativeCount_standardSigns (q : ℕ) (hq : q ≤ n) :
    negativeCount (standardSigns n q) = q := by
  classical
  unfold negativeCount
  have he : {i : Fin n // standardSigns n q i = -1} ≃ {i : Fin n // i.val < q} :=
    Equiv.subtypeEquivRight (fun i ↦ by
      by_cases hi : i.val < q <;> norm_num [standardSigns, hi])
  rw [Fintype.card_congr he]
  exact Fintype.card_fin_lt_of_le hq

/-- Every standard diagonal is a sign diagonal. -/
theorem standardSigns_isSign (q : ℕ) : IsSign (standardSigns n q) := by
  intro i
  unfold standardSigns
  split_ifs <;> simp

/-- Equal negative counts give a permutation of sign systems. This constructs
an equivalence separately on the negative coordinates and their complements. -/
theorem exists_sign_permutation (ε η : Fin n → ℝ) (hε : IsSign ε) (hη : IsSign η)
    (hc : negativeCount ε = negativeCount η) :
    ∃ p : Equiv.Perm (Fin n), ∀ i, ε (p i) = η i := by
  classical
  let s : Set (Fin n) := {i | η i = -1}
  let t : Set (Fin n) := {i | ε i = -1}
  have hst : Fintype.card s = Fintype.card t := hc.symm
  have hcompl : Fintype.card (sᶜ : Set (Fin n)) =
      Fintype.card (tᶜ : Set (Fin n)) := by
    change Fintype.card {i // ¬ i ∈ s} = Fintype.card {i // ¬ i ∈ t}
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, hst]
  let a : s ≃ t := Fintype.equivOfCardEq hst
  let b : (sᶜ : Set (Fin n)) ≃ (tᶜ : Set (Fin n)) := Fintype.equivOfCardEq hcompl
  let p : Equiv.Perm (Fin n) :=
    (Equiv.Set.sumCompl s).symm.trans ((a.sumCongr b).trans (Equiv.Set.sumCompl t))
  refine ⟨p, fun i ↦ ?_⟩
  by_cases hi : i ∈ s
  · have hp : p i ∈ t := by
      simpa only [p, Equiv.trans_apply, Equiv.Set.sumCompl_symm_apply_of_mem hi,
        Equiv.sumCongr_apply, Sum.map_inl, Equiv.Set.sumCompl_apply_inl]
        using (a ⟨i, hi⟩).property
    exact hp.trans hi.symm
  · have hp : p i ∉ t := by
      simpa only [p, Equiv.trans_apply, Equiv.Set.sumCompl_symm_apply_of_notMem hi,
        Equiv.sumCongr_apply, Sum.map_inr, Equiv.Set.sumCompl_apply_inr]
        using (show (b ⟨i, hi⟩).val ∉ t from (b ⟨i, hi⟩).property)
    change η i ≠ -1 at hi
    change ε (p i) ≠ -1 at hp
    exact ((hε (p i)).resolve_right hp).trans ((hη i).resolve_right hi).symm

/-- A genuine construction of the ordering permutation, with no ordering input. -/
theorem exists_ordering (ε : Fin n → ℝ) (hε : IsSign ε) :
    ∃ p : Equiv.Perm (Fin n),
      (∀ i, orientedSigns ε (p i) = standardSigns n (minority ε) i) ∧
      diagonal (fun i ↦ orientedSigns ε (p i)) = sigMatrix n (minority ε) := by
  have hq : minority ε ≤ n := (minority_le_half ε hε).trans (Nat.div_le_self n 2)
  obtain ⟨p, hp⟩ := exists_sign_permutation (orientedSigns ε)
    (standardSigns n (minority ε)) (orientedSigns_isSign ε hε)
    (standardSigns_isSign _) ((negativeCount_orientedSigns ε).trans
      (negativeCount_standardSigns _ hq).symm)
  refine ⟨p, hp, ?_⟩
  simpa [sigMatrix, standardSigns] using congrArg diagonal (funext hp)

/-- The row permutation matrix: multiplication sends row `i` to row `p i`. -/
@[expose] def permutationMatrix (p : Equiv.Perm (Fin n)) : Mat ℝ n :=
  (1 : Mat ℝ n).submatrix p id

/-- Apply the same permutation to position and momentum. -/
@[expose] def blockPermutation (p : Equiv.Perm (Fin n)) : Big ℝ n :=
  fromBlocks (permutationMatrix p) 0 0 (permutationMatrix p)

/-- The actual action of the permutation matrix on any column block. -/
theorem permutationMatrix_mul (p : Equiv.Perm (Fin n)) (X : Mat ℝ n) :
    permutationMatrix p * X = X.submatrix p id := by
  simpa [permutationMatrix] using Matrix.one_submatrix_mul p (Equiv.refl _) X

/-- Orthogonality of the constructed permutation matrix. -/
theorem permutationMatrix_transpose_mul (p : Equiv.Perm (Fin n)) :
    (permutationMatrix p).transpose * permutationMatrix p = 1 := by
  unfold permutationMatrix
  rw [Matrix.transpose_submatrix, Matrix.transpose_one,
    Matrix.submatrix_mul_equiv _ _ id p id]
  simp

/-- The permutation determinant is nonzero in every dimension. -/
theorem permutationMatrix_det_ne_zero (p : Equiv.Perm (Fin n)) :
    (permutationMatrix p).det ≠ 0 :=
  Matrix.det_ne_zero_of_left_inverse (permutationMatrix_transpose_mul p)

/-- The block permutation is real symplectic for Mathlib's convention for `J`. -/
theorem blockPermutation_symplectic (p : Equiv.Perm (Fin n)) :
    blockPermutation p ∈ symplecticGroup (Fin n) ℝ := by
  apply SymplecticGroup.mem_iff'.2
  simp [blockPermutation, Matrix.fromBlocks_transpose, Matrix.J,
    Matrix.fromBlocks_multiply, permutationMatrix_transpose_mul]

/-- The constructed matrix, packaged as an element of the real symplectic group. -/
@[expose] def orderingSymplectic (p : Equiv.Perm (Fin n)) :
    symplecticGroup (Fin n) ℝ :=
  ⟨blockPermutation p, blockPermutation_symplectic p⟩

/-- Both frame projections are permuted, with no invertibility restriction. -/
theorem blockPermutation_frame (p : Equiv.Perm (Fin n)) (F : Frame ℝ n) :
    blockPermutation p * F =
      fromRows (F.toRows₁.submatrix p id) (F.toRows₂.submatrix p id) := by
  have h := Matrix.fromBlocks_mul_fromRows F.toRows₁ F.toRows₂
    (permutationMatrix p) (0 : Mat ℝ n) (0 : Mat ℝ n) (permutationMatrix p)
  simpa only [Matrix.fromRows_toRows, Matrix.zero_mul, add_zero, zero_add,
    permutationMatrix_mul, blockPermutation] using h

/-- The ordered real determinant on a frame. It is defined without choosing a
chart or inverting either projection. -/
@[expose] def standardDeterminant (q : ℕ) (F : Frame ℝ n) : ℂ :=
  (complexMatrix (sigMatrix n q) * complexMatrix F.toRows₁ +
    Complex.I • complexMatrix F.toRows₂).det

/-- Scalar extension of the standard real sign matrix. -/
theorem complexSign_standardSigns (q : ℕ) :
    complexSign (standardSigns n q) = complexMatrix (sigMatrix n q) := by
  rw [← complexMatrix_signMatrix]
  congr 1

/-- Negating all signs conjugates the incidence determinant on real frames. -/
theorem positiveIncidence_neg_real (ε : Fin n → ℝ) (F : Frame ℝ n) :
    positiveIncidence (-ε) (complexMatrix F) =
      (starRingEnd ℂ) (positiveIncidence ε (complexMatrix F)) := by
  unfold positiveIncidence
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [complexSign, complexMatrix, Matrix.diagonal_mul, Matrix.map_apply]

/-- Overall sign reversal preserves the imaginary zero set on all real frames. -/
theorem positiveIncidence_neg_zero_iff (ε : Fin n → ℝ) (F : Frame ℝ n) :
    (positiveIncidence (-ε) (complexMatrix F)).im = 0 ↔
      (positiveIncidence ε (complexMatrix F)).im = 0 := by
  rw [positiveIncidence_neg_real]
  simp

/-- The chosen orientation has the same real imaginary-incidence zero set. -/
theorem orientedSigns_zero_iff (ε : Fin n → ℝ) (F : Frame ℝ n) :
    (positiveIncidence (orientedSigns ε) (complexMatrix F)).im = 0 ↔
      (positiveIncidence ε (complexMatrix F)).im = 0 := by
  rcases orientedSigns_eq_or_neg ε with h | h
  · rw [h]
  · rw [h]; exact positiveIncidence_neg_zero_iff ε F

/-- Permuting position and momentum multiplies the incidence determinant by
exactly the real permutation determinant. The identity holds even for singular
projections and for frames that are not Lagrangian or full rank. -/
theorem positiveIncidence_permutation (ε η : Fin n → ℝ) (p : Equiv.Perm (Fin n))
    (hp : ∀ i, ε (p i) = η i) (F : Frame ℝ n) :
    positiveIncidence η (complexMatrix (blockPermutation p * F)) =
      ((permutationMatrix p).det : ℂ) * positiveIncidence ε (complexMatrix F) := by
  rw [blockPermutation_frame]
  unfold positiveIncidence
  have hm : (complexMatrix
      (fromRows (F.toRows₁.submatrix p id) (F.toRows₂.submatrix p id))).toRows₁ +
      Complex.I • (complexSign η * (complexMatrix
        (fromRows (F.toRows₁.submatrix p id) (F.toRows₂.submatrix p id))).toRows₂) =
      ((complexMatrix F).toRows₁ +
        Complex.I • (complexSign ε * (complexMatrix F).toRows₂)).submatrix p id := by
    ext i j
    simp [complexMatrix, complexSign, Matrix.diagonal_mul, hp]
  rw [hm, Matrix.det_permute]
  have hd : ((permutationMatrix p).det : ℂ) = (Equiv.Perm.sign p : ℂ) := by
    simp [permutationMatrix, Matrix.det_permute]
  rw [hd]

/-- The real nonzero determinant factor can be cancelled in the imaginary part. -/
theorem positiveIncidence_permutation_zero_iff (ε η : Fin n → ℝ)
    (p : Equiv.Perm (Fin n)) (hp : ∀ i, ε (p i) = η i) (F : Frame ℝ n) :
    (positiveIncidence η (complexMatrix (blockPermutation p * F))).im = 0 ↔
      (positiveIncidence ε (complexMatrix F)).im = 0 := by
  rw [positiveIncidence_permutation ε η p hp F]
  simp [Complex.mul_im, permutationMatrix_det_ne_zero]

/-- Factoring out the signature matrix gives the ordered determinant on every
frame, with its exact nonzero real factor. -/
theorem standardDeterminant_factor (q : ℕ) (F : Frame ℝ n) :
    standardDeterminant q F = ((sigMatrix n q).det : ℂ) *
      positiveIncidence (standardSigns n q) (complexMatrix F) := by
  have hsq : complexMatrix (sigMatrix n q) * complexMatrix (sigMatrix n q) = 1 := by
    rw [← complexMatrix_mul, sigMatrix_sq_eq_one, complexMatrix_one]
  have hd : (complexMatrix (sigMatrix n q)).det = ((sigMatrix n q).det : ℂ) :=
    (Complex.ofRealHom.map_det _).symm
  unfold standardDeterminant positiveIncidence
  rw [← hd, ← Matrix.det_mul]
  rw [complexSign_standardSigns]
  congr 1
  change complexMatrix (sigMatrix n q) * complexMatrix F.toRows₁ +
    Complex.I • complexMatrix F.toRows₂ =
    complexMatrix (sigMatrix n q) * (complexMatrix F.toRows₁ +
      Complex.I • (complexMatrix (sigMatrix n q) * complexMatrix F.toRows₂))
  simp [Matrix.mul_add, ← Matrix.mul_assoc, hsq]

/-- The ordered frame equation and the standard incidence equation agree. -/
theorem standardDeterminant_zero_iff (q : ℕ) (F : Frame ℝ n) :
    (standardDeterminant q F).im = 0 ↔
      (positiveIncidence (standardSigns n q) (complexMatrix F)).im = 0 := by
  rw [standardDeterminant_factor]
  simp [Complex.mul_im, sigMatrix_det_ne_zero]

/-- Signature ordering on the whole real frame space, including the locus where
either or both projections are singular. The same real symplectic matrix works
for every frame. This is the signature-ordering part of Astra L5/M4. -/
theorem exists_ordered_frame_equation (ε : Fin n → ℝ) (hε : IsSign ε) :
    ∃ p : Equiv.Perm (Fin n),
      minority ε ≤ n / 2 ∧
      diagonal (fun i ↦ orientedSigns ε (p i)) = sigMatrix n (minority ε) ∧
      blockPermutation p ∈ symplecticGroup (Fin n) ℝ ∧
      ∀ F : Frame ℝ n,
        (positiveIncidence ε (complexMatrix F)).im = 0 ↔
          (standardDeterminant (minority ε) (blockPermutation p * F)).im = 0 := by
  obtain ⟨p, hp, hd⟩ := exists_ordering ε hε
  refine ⟨p, minority_le_half ε hε, hd, blockPermutation_symplectic p, fun F ↦ ?_⟩
  rw [standardDeterminant_zero_iff,
    positiveIncidence_permutation_zero_iff _ _ p hp, orientedSigns_zero_iff]

/-- Orthogonality also holds in the opposite order. -/
theorem permutationMatrix_mul_transpose (p : Equiv.Perm (Fin n)) :
    permutationMatrix p * (permutationMatrix p).transpose = 1 := by
  exact mul_eq_one_comm.mp (permutationMatrix_transpose_mul p)

/-- The row permutation orders the sign matrix by actual matrix congruence. -/
theorem ordering_congruence (ε : Fin n → ℝ) (p : Equiv.Perm (Fin n))
    (hp : ∀ i, orientedSigns ε (p i) = standardSigns n (minority ε) i) :
    permutationMatrix p * signMatrix (orientedSigns ε) * (permutationMatrix p).transpose =
      sigMatrix n (minority ε) := by
  rw [permutationMatrix_mul]
  have ht : (permutationMatrix p).transpose = (1 : Mat ℝ n).submatrix id p := by
    simp [permutationMatrix, Matrix.transpose_submatrix]
  rw [ht]
  calc
    (signMatrix (orientedSigns ε)).submatrix p id * (1 : Mat ℝ n).submatrix id p =
        ((signMatrix (orientedSigns ε)).submatrix p id).submatrix id p := by
      simpa only [Equiv.coe_refl, Equiv.refl_symm, Function.id_comp] using
        Matrix.mul_submatrix_one (Equiv.refl (Fin n)) p
          ((signMatrix (orientedSigns ε)).submatrix p id)
    _ = diagonal (fun i ↦ orientedSigns ε (p i)) := by
      simp [signMatrix, Matrix.submatrix_submatrix]
    _ = sigMatrix n (minority ε) := by
      simpa [sigMatrix, standardSigns] using congrArg diagonal (funext hp)

/-- The optional overall sign can be exhibited as an actual scalar `1` or `-1`,
with an actual permutation congruence, derived solely from the sign condition. -/
theorem exists_signed_ordering (ε : Fin n → ℝ) (hε : IsSign ε) :
    ∃ (σ : ℝ) (p : Equiv.Perm (Fin n)), (σ = 1 ∨ σ = -1) ∧
      σ • (permutationMatrix p * signMatrix ε * (permutationMatrix p).transpose) =
        sigMatrix n (minority ε) := by
  obtain ⟨p, hp, _⟩ := exists_ordering ε hε
  have hc := ordering_congruence ε p hp
  rcases orientedSigns_eq_or_neg ε with he | he
  · refine ⟨1, p, Or.inl rfl, ?_⟩
    simpa only [he, one_smul] using hc
  · refine ⟨-1, p, Or.inr rfl, ?_⟩
    have hn : signMatrix (-ε) = -signMatrix ε := by
      simp [signMatrix, Matrix.diagonal_neg]
    simpa only [he, hn, Matrix.mul_neg, Matrix.neg_mul, neg_one_smul] using hc

/-- The graph coordinate change induced by the real block permutation. -/
@[expose] def orderedGraph (p : Equiv.Perm (Fin n)) (U : Mat ℝ n) : Mat ℝ n :=
  permutationMatrix p * U * (permutationMatrix p).transpose

/-- Real symmetric graphs remain symmetric under the constructed change. -/
theorem orderedGraph_isSymm (p : Equiv.Perm (Fin n)) (U : Mat ℝ n) (hU : U.IsSymm) :
    (orderedGraph p U).IsSymm := by
  unfold orderedGraph
  change (permutationMatrix p * U * (permutationMatrix p).transpose).transpose = _
  simp [Matrix.transpose_mul, hU.eq, Matrix.mul_assoc]

/-- The transformed graph frame has a real invertible column normalization. -/
theorem blockPermutation_graph (p : Equiv.Perm (Fin n)) (U : Mat ℝ n) :
    (blockPermutation p * (fromRows 1 U : Frame ℝ n)) * (permutationMatrix p).transpose =
      (fromRows 1 (orderedGraph p U) : Frame ℝ n) := by
  simp [blockPermutation, Matrix.fromBlocks_mul_fromRows, Matrix.fromRows_mul,
    permutationMatrix_mul_transpose, orderedGraph]

/-- Evaluation of the standard frame determinant on explicit row blocks. -/
theorem standardDeterminant_fromRows (q : ℕ) (X Y : Mat ℝ n) :
    standardDeterminant q (fromRows X Y) =
      (complexMatrix (sigMatrix n q) * complexMatrix X + Complex.I • complexMatrix Y).det :=
  rfl

/-- A real column change contributes exactly its real determinant. -/
theorem standardDeterminant_mul (q : ℕ) (F : Frame ℝ n) (R : Mat ℝ n) :
    standardDeterminant q (F * R) = standardDeterminant q F * (R.det : ℂ) := by
  have he := congrArg (fun G : Frame ℝ n ↦ G * R) (Matrix.fromRows_toRows F)
  rw [Matrix.fromRows_mul] at he
  rw [← he, standardDeterminant_fromRows, complexMatrix_mul, complexMatrix_mul,
    ← Matrix.mul_assoc, ← Matrix.smul_mul, ← Matrix.add_mul, Matrix.det_mul]
  have hd : (complexMatrix R).det = (R.det : ℂ) := (Complex.ofRealHom.map_det R).symm
  rw [hd]
  rfl

/-- Invertible real column changes preserve the imaginary zero set. -/
theorem standardDeterminant_mul_zero_iff (q : ℕ) (F : Frame ℝ n)
    (R : Mat ℝ n) (hR : R.det ≠ 0) :
    (standardDeterminant q (F * R)).im = 0 ↔ (standardDeterminant q F).im = 0 := by
  rw [standardDeterminant_mul]
  simp [Complex.mul_im, hR]

/-- On real graphs the frame expression is exactly the existing conjugate form. -/
theorem standardDeterminant_graph (q : ℕ) (U : Mat ℝ n) :
    (standardDeterminant q (fromRows 1 U)).im = conjForm n q U := by
  rw [standardDeterminant_fromRows, complexMatrix_one, Matrix.mul_one]
  rfl

/-- The all-frame ordering specializes to the existing real graph polynomial,
with `U ↦ P U Pᵀ`. Symmetry is unnecessary for this polynomial identity. -/
theorem exists_ordered_graph_equation (ε : Fin n → ℝ) (hε : IsSign ε) :
    ∃ p : Equiv.Perm (Fin n), minority ε ≤ n / 2 ∧
      blockPermutation p ∈ symplecticGroup (Fin n) ℝ ∧
      ∀ U : Mat ℝ n,
        (positiveIncidence ε (complexMatrix (fromRows 1 U))).im = 0 ↔
          conjForm n (minority ε) (orderedGraph p U) = 0 := by
  obtain ⟨p, hq, _, hs, hF⟩ := exists_ordered_frame_equation ε hε
  refine ⟨p, hq, hs, fun U ↦ ?_⟩
  have hR : ((permutationMatrix p).transpose).det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact permutationMatrix_det_ne_zero p
  rw [hF, ← standardDeterminant_mul_zero_iff _ _ _ hR,
    blockPermutation_graph, standardDeterminant_graph]

/-- One real symplectic change gives the canonical equation on every real frame
and, in particular, on every symmetric graph. -/
theorem exchanged_ordered_normal_form (hn : 3 ≤ n) (g : symplecticGroup (Fin n) ℂ)
    (hzero : ∀ F : Frame ℂ n, IsLagrangian F →
      (sectionValue (g.val * conjugateFrame F) = 0 ↔ sectionValue (g.val * F) = 0))
    (hex : conjugatePlane (firstReference g) = secondReference g) :
    ∃ (s : symplecticGroup (Fin n) ℝ) (q : ℕ), q ≤ n / 2 ∧
      (∀ F : Frame ℝ n,
        sectionValue ((g.val * (complexSymplectic s).val) * complexMatrix F) = 0 ↔
          (standardDeterminant q F).im = 0) ∧
      ∀ U : Mat ℝ n,
        sectionValue ((g.val * (complexSymplectic s).val) * fromRows 1 (complexMatrix U)) = 0 ↔
          conjForm n q U = 0 := by
  obtain ⟨s, ε, hε, hs⟩ := FKNExchangedPhase.exchanged_real_section_zero_iff hn g hzero hex
  obtain ⟨p, hq, _, hp, he⟩ := exists_ordered_frame_equation ε hε
  let r : symplecticGroup (Fin n) ℝ := ⟨blockPermutation p, hp⟩
  refine ⟨s * r⁻¹, minority ε, hq, ?_⟩
  suffices h : ∀ F : Frame ℝ n,
      sectionValue ((g.val * (complexSymplectic (s * r⁻¹)).val) * complexMatrix F) = 0 ↔
        (standardDeterminant (minority ε) F).im = 0 by
    refine ⟨h, fun U ↦ ?_⟩
    simpa only [complexMatrix_fromRows, complexMatrix_one, standardDeterminant_graph] using
      h (fromRows 1 U)
  intro F
  have h := (hs (r⁻¹.val * F)).trans (he (r⁻¹.val * F))
  have hi : blockPermutation p * r⁻¹.val = 1 := congrArg Subtype.val (mul_inv_cancel r)
  rw [← Matrix.mul_assoc (blockPermutation p), hi, Matrix.one_mul, complexMatrix_mul] at h
  rw [complexSymplectic_mul]
  simpa only [Submonoid.coe_mul, complexSymplectic_val, Matrix.mul_assoc] using h

end

end IntegrableSystems.HeavenlyLattice.FKNSignatureOrdering
