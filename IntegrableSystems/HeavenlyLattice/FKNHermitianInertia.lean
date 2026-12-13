module

public import Mathlib
public import IntegrableSystems.HeavenlyLattice.FKNExchangedPairForm

public section

/-!
# Inertia of the exchanged-plane Hermitian form

This module proves the uniqueness part of the signature step in Astra L5/M4.
The convention is the imported Gram matrix `i Lᴴ J L`.

* `signature_congruence_unique` proves that two invertible complex changes of
  coordinates taking one matrix to real sign diagonals have identical positive
  and negative counts. The proof uses an injection of positive subspaces.
* `signature_negative_congruence` and `signature_negative_conjugate_congruence`
  show that the two counts swap under negative and negative-conjugate congruence.
* `normalized_frame_inertia_unique` applies uniqueness to actual normalized
  column frames using `hermitianGram_mul`.
* `conjugate_normalized_frame_inertia` applies the swap to the actual conjugate
  column frame, with arbitrary invertible changes on both frames.
* `exchanged_reference_inertia` proves ordering reversal for arbitrary normalized
  bases of the actual first and second reference planes when conjugation
  exchanges them. This discharges the signature-ordering part of Astra L5/M4.
* `exchanged_second_frame_normalization` constructs the second normalization
  explicitly from the first; `exists_normalized_reference_pair` derives the
  existence of both normalizations with opposite signs from plane exchange.

No real symplectic basis normalization, incidence-section phase normalization,
analytic bridge, or exhaustive real orbit classification is asserted here.
These results close only the signature-uniqueness and ordering-reversal parts
of the exchanged-pair argument in L5/M4, in every dimension, including zero.
-/

namespace IntegrableSystems.HeavenlyLattice.FKNHermitianInertia

open Matrix FKNGlobalDetPair FKNDetOrbitPair FKNDetPairGalois FKNExchangedPairForm

noncomputable section

variable {n : ℕ}

set_option backward.isDefEq.respectTransparency false

/-- A real diagonal whose entries are standard normalized Hermitian signs. -/
@[expose] def IsSign (ε : Fin n → ℝ) : Prop := ∀ i, ε i = 1 ∨ ε i = -1

/-- The complex matrix of the real sign diagonal. -/
@[expose] def signDiagonal (ε : Fin n → ℝ) : Mat ℂ n :=
  diagonal (fun i ↦ (ε i : ℂ))

/-- Number of positive entries, without an ordering convention. -/
@[expose] def positiveCount (ε : Fin n → ℝ) : ℕ :=
  Fintype.card {i // ε i = 1}

/-- Number of negative entries, without an ordering convention. -/
@[expose] def negativeCount (ε : Fin n → ℝ) : ℕ :=
  Fintype.card {i // ε i = -1}

/-- Negating the diagonal exchanges positive and negative entries. -/
theorem positiveCount_neg (ε : Fin n → ℝ) :
    positiveCount (-ε) = negativeCount ε := by
  simp only [positiveCount, negativeCount, Pi.neg_apply, neg_eq_iff_eq_neg]

/-- Negating the diagonal also exchanges negative and positive entries. -/
theorem negativeCount_neg (ε : Fin n → ℝ) :
    negativeCount (-ε) = positiveCount ε := by
  simp [positiveCount, negativeCount]

/-- The signs exhaust all coordinates. -/
theorem counts_add (ε : Fin n → ℝ) (hε : IsSign ε) :
    positiveCount ε + negativeCount ε = n := by
  classical
  have hm : negativeCount ε = Fintype.card {i : Fin n // ¬ ε i = 1} := by
    apply Fintype.card_congr
    apply Equiv.subtypeEquivRight
    intro i
    rcases hε i with hi | hi <;> norm_num [hi]
  rw [hm, Fintype.card_subtype_compl]
  have hle := Fintype.card_subtype_le (fun i : Fin n ↦ ε i = 1)
  simp only [Fintype.card_fin] at hle ⊢
  unfold positiveCount
  omega

/-- The real value of a complex matrix on a vector. -/
@[expose] def realValue (A : Mat ℂ n) (x : Fin n → ℂ) : ℝ :=
  (star x ⬝ᵥ (A *ᵥ x)).re

/-- Matrix congruence evaluates by substitution in the vector argument. -/
theorem realValue_congruence (A C : Mat ℂ n) (x : Fin n → ℂ) :
    realValue (C.conjTranspose * A * C) x = realValue A (C *ᵥ x) := by
  unfold realValue
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.star_mulVec]

/-- A real sign diagonal evaluates as a weighted sum of squared complex norms. -/
theorem realValue_signDiagonal (ε : Fin n → ℝ) (x : Fin n → ℂ) :
    realValue (signDiagonal ε) x = ∑ i, ε i * Complex.normSq (x i) := by
  simp only [realValue, signDiagonal, dotProduct, Matrix.mulVec_diagonal,
    Complex.re_sum, Pi.star_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp [Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
  ring

/-- On the positive coordinate subspace the form is the ordinary norm square. -/
theorem realValue_positive_support (ε : Fin n → ℝ) (x : Fin n → ℂ)
    (hx : x ∈ Pi.spanSubset ℂ {i | ε i = 1}) :
    realValue (signDiagonal ε) x = ∑ i, Complex.normSq (x i) := by
  rw [realValue_signDiagonal]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : ε i = 1
  · simp [hi]
  · rw [Pi.mem_spanSubset_iff.mp hx i hi]
    simp

/-- A vector supported on positive coordinates with nonpositive value is zero. -/
theorem positive_support_eq_zero (ε : Fin n → ℝ) (x : Fin n → ℂ)
    (hx : x ∈ Pi.spanSubset ℂ {i | ε i = 1})
    (hv : realValue (signDiagonal ε) x ≤ 0) : x = 0 := by
  rw [realValue_positive_support ε x hx] at hv
  have hs : ∑ i, Complex.normSq (x i) = 0 :=
    le_antisymm hv (Finset.sum_nonneg (fun i _ ↦ Complex.normSq_nonneg (x i)))
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i (_ : i ∈ Finset.univ) ↦ Complex.normSq_nonneg (x i))).mp hs
  funext i
  exact Complex.normSq_eq_zero.mp (hz i (Finset.mem_univ i))

/-- If all positive coordinates vanish, a sign form is nonpositive. -/
theorem realValue_nonpos (ε : Fin n → ℝ) (hε : IsSign ε) (x : Fin n → ℂ)
    (hx : ∀ i, ε i = 1 → x i = 0) : realValue (signDiagonal ε) x ≤ 0 := by
  rw [realValue_signDiagonal]
  apply Finset.sum_nonpos
  intro i _
  rcases hε i with hi | hi
  · simp [hx i hi]
  · rw [hi]
    have := Complex.normSq_nonneg (x i)
    linarith

/-- A congruence embeds the positive coordinate subspace into the target's
positive coordinates: a kernel vector would be both positive and nonpositive. -/
theorem positiveCount_le_of_congruence (ε η : Fin n → ℝ) (hη : IsSign η)
    (C : Mat ℂ n) (hc : C.conjTranspose * signDiagonal η * C = signDiagonal ε) :
    positiveCount ε ≤ positiveCount η := by
  classical
  let P := Pi.spanSubset ℂ {i | ε i = 1}
  let f : P →ₗ[ℂ] ({i // η i = 1} → ℂ) :=
    LinearMap.pi (fun i ↦ (LinearMap.proj i.val).comp (C.mulVecLin.comp P.subtype))
  have hf : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro x hx
    change f x = 0 at hx
    apply Subtype.ext
    apply positive_support_eq_zero ε x x.property
    rw [← hc, realValue_congruence]
    apply realValue_nonpos η hη
    intro i hi
    exact congrFun hx ⟨i, hi⟩
  have hd := LinearMap.finrank_le_finrank_of_injective hf
  have hdim : Module.finrank ℂ P = positiveCount ε := by
    rw [Pi.dim_spanSubset, Set.ncard_eq_toFinset_card']
    symm
    apply Fintype.card_of_subtype
    intro i
    simp
  rw [hdim, Module.finrank_pi] at hd
  exact hd

/-- Negating a normalized sign system preserves the sign condition. -/
theorem isSign_neg (ε : Fin n → ℝ) (hε : IsSign ε) : IsSign (-ε) := by
  intro i
  rcases hε i with hi | hi <;> simp [Pi.neg_apply, hi]

/-- Negation of signs is negation of the complex diagonal matrix. -/
theorem signDiagonal_neg (ε : Fin n → ℝ) : signDiagonal (-ε) = -signDiagonal ε := by
  simp [signDiagonal, Matrix.diagonal_neg]

/-- The inertia of two normalized sign diagonals related by complex congruence
is identical. No invertibility input is needed: the sign diagonals force it. -/
theorem signDiagonal_congruence_inertia (ε η : Fin n → ℝ)
    (hε : IsSign ε) (hη : IsSign η) (C : Mat ℂ n)
    (hc : C.conjTranspose * signDiagonal η * C = signDiagonal ε) :
    positiveCount ε = positiveCount η ∧ negativeCount ε = negativeCount η := by
  have hp := positiveCount_le_of_congruence ε η hη C hc
  have hn := positiveCount_le_of_congruence (-ε) (-η) (isSign_neg η hη) C (by
    simp only [signDiagonal_neg, Matrix.mul_neg, Matrix.neg_mul, hc])
  rw [positiveCount_neg, positiveCount_neg] at hn
  have he := counts_add ε hε
  have ht := counts_add η hη
  omega

/-- Two invertible normalizations of one complex matrix have the same inertia.
In particular this holds for every nonsingular Hermitian matrix. -/
theorem signature_congruence_unique (A S T : Mat ℂ n) (ε η : Fin n → ℝ)
    (hS : IsUnit S) (hT : IsUnit T) (hε : IsSign ε) (hη : IsSign η)
    (hs : S.conjTranspose * A * S = signDiagonal ε)
    (ht : T.conjTranspose * A * T = signDiagonal η) :
    positiveCount ε = positiveCount η ∧ negativeCount ε = negativeCount η := by
  obtain ⟨s, rfl⟩ := hS
  obtain ⟨t, rfl⟩ := hT
  let C : Mat ℂ n := (↑t⁻¹ : Mat ℂ n) * ↑s
  have htc : (↑t : Mat ℂ n) * C = ↑s := by
    simp [C, ← Matrix.mul_assoc]
  apply signDiagonal_congruence_inertia ε η hε hη C
  rw [← ht]
  calc
    C.conjTranspose * ((↑t : Mat ℂ n).conjTranspose * A * ↑t) * C =
        ((↑t : Mat ℂ n) * C).conjTranspose * A * ((↑t : Mat ℂ n) * C) := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = signDiagonal ε := by rw [htc]; exact hs

/-- Inertia is unchanged by any invertible complex congruence between matrices,
when their normalizing frames have real sign diagonals. -/
theorem signature_congruence (A B C S T : Mat ℂ n) (ε η : Fin n → ℝ)
    (hC : IsUnit C) (hS : IsUnit S) (hT : IsUnit T)
    (hε : IsSign ε) (hη : IsSign η)
    (hB : B = C.conjTranspose * A * C)
    (hs : S.conjTranspose * A * S = signDiagonal ε)
    (ht : T.conjTranspose * B * T = signDiagonal η) :
    positiveCount ε = positiveCount η ∧ negativeCount ε = negativeCount η := by
  apply signature_congruence_unique A S (C * T) ε η hS (hC.mul hT) hε hη hs
  rw [hB] at ht
  simpa only [Matrix.conjTranspose_mul, Matrix.mul_assoc] using ht

/-- Negative congruence interchanges the positive and negative counts. -/
theorem signature_negative_congruence (A B C S T : Mat ℂ n) (ε η : Fin n → ℝ)
    (hC : IsUnit C) (hS : IsUnit S) (hT : IsUnit T)
    (hε : IsSign ε) (hη : IsSign η)
    (hB : B = -(C.conjTranspose * A * C))
    (hs : S.conjTranspose * A * S = signDiagonal ε)
    (ht : T.conjTranspose * B * T = signDiagonal η) :
    positiveCount ε = negativeCount η ∧ negativeCount ε = positiveCount η := by
  have hn : (C * T).conjTranspose * A * (C * T) = signDiagonal (-η) := by
    rw [signDiagonal_neg]
    apply neg_eq_iff_eq_neg.mp
    rw [hB] at ht
    simpa only [Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_neg,
      Matrix.neg_mul] using ht
  have he := signature_congruence_unique A S (C * T) ε (-η)
    hS (hC.mul hT) hε (isSign_neg η hη) hs hn
  simpa only [positiveCount_neg, negativeCount_neg] using he

/-- Conjugation commutes with conjugate transpose, also for rectangular matrices. -/
theorem conjugateMatrix_conjTranspose {ι κ : Type*} (A : Matrix ι κ ℂ) :
    conjugateMatrix A.conjTranspose = (conjugateMatrix A).conjTranspose := by
  ext i j
  simp [conjugateMatrix, Matrix.conjTranspose_apply]

/-- The real diagonal is fixed by coefficient conjugation. -/
theorem conjugateMatrix_signDiagonal (ε : Fin n → ℝ) :
    conjugateMatrix (signDiagonal ε) = signDiagonal ε := by
  ext i j
  by_cases hij : i = j <;> simp [signDiagonal, conjugateMatrix, hij]

/-- Coefficient conjugation preserves invertibility. -/
theorem conjugateMatrix_isUnit (S : Mat ℂ n) (hS : IsUnit S) :
    IsUnit (conjugateMatrix S) := by
  exact hS.map (starRingEnd ℂ).mapMatrix

/-- Conjugating a normalization leaves its real sign diagonal unchanged. -/
theorem conjugate_signature_normalization (A S : Mat ℂ n) (ε : Fin n → ℝ)
    (hs : S.conjTranspose * A * S = signDiagonal ε) :
    (conjugateMatrix S).conjTranspose * conjugateMatrix A * conjugateMatrix S =
      signDiagonal ε := by
  have hh := congrArg conjugateMatrix hs
  simpa only [conjugateMatrix_mul, conjugateMatrix_conjTranspose,
    conjugateMatrix_signDiagonal] using hh

/-- Negative-conjugate congruence interchanges the two inertia counts. -/
theorem signature_negative_conjugate_congruence (A B C S T : Mat ℂ n)
    (ε η : Fin n → ℝ) (hC : IsUnit C) (hS : IsUnit S) (hT : IsUnit T)
    (hε : IsSign ε) (hη : IsSign η)
    (hB : B = -(C.conjTranspose * conjugateMatrix A * C))
    (hs : S.conjTranspose * A * S = signDiagonal ε)
    (ht : T.conjTranspose * B * T = signDiagonal η) :
    positiveCount ε = negativeCount η ∧ negativeCount ε = positiveCount η := by
  exact signature_negative_congruence (conjugateMatrix A) B C (conjugateMatrix S) T
    ε η hC (conjugateMatrix_isUnit S hS) hT hε hη hB
    (conjugate_signature_normalization A S ε hs) ht

/-- Normalized frames obtained from a single actual rectangular frame have
identical sign counts, by the column-change formula for the Gram matrix. -/
theorem normalized_frame_inertia_unique (L : Frame ℂ n) (S T : Mat ℂ n)
    (ε η : Fin n → ℝ) (hS : IsUnit S) (hT : IsUnit T)
    (hε : IsSign ε) (hη : IsSign η)
    (hs : hermitianGram (L * S) = signDiagonal ε)
    (ht : hermitianGram (L * T) = signDiagonal η) :
    positiveCount ε = positiveCount η ∧ negativeCount ε = negativeCount η := by
  rw [hermitianGram_mul] at hs ht
  exact signature_congruence_unique (hermitianGram L) S T ε η hS hT hε hη hs ht

/-- Conjugating the actual frame negates and conjugates its Hermitian Gram form.
The minus sign comes from conjugating the factor `i`, since `J` is real. -/
theorem hermitianGram_conjugateFrame (L : Frame ℂ n) :
    hermitianGram (conjugateFrame L) = -conjugateMatrix (hermitianGram L) := by
  have hJ : conjugateMatrix (J (Fin n) ℂ) = J (Fin n) ℂ := by
    simp [conjugateMatrix, Matrix.map_J]
  have hh : conjugateMatrix (hermitianGram L) =
      -hermitianGram (conjugateFrame L) := by
    unfold hermitianGram
    have hm (M : Mat ℂ n) : conjugateMatrix (Complex.I • M) =
        -Complex.I • conjugateMatrix M := by
      ext i j
      simp [conjugateMatrix]
    rw [hm, conjugateMatrix_mul, conjugateMatrix_mul,
      conjugateMatrix_conjTranspose, hJ]
    simp only [conjugateFrame, neg_smul]
  rw [hh, neg_neg]

/-- Arbitrary normalized bases of an actual plane and its conjugate have
opposite inertia; no real basis normalization or phase choice is involved. -/
theorem conjugate_normalized_frame_inertia (L : Frame ℂ n) (S T : Mat ℂ n)
    (ε η : Fin n → ℝ) (hS : IsUnit S) (hT : IsUnit T)
    (hε : IsSign ε) (hη : IsSign η)
    (hs : hermitianGram (L * S) = signDiagonal ε)
    (ht : hermitianGram (conjugateFrame L * T) = signDiagonal η) :
    positiveCount ε = negativeCount η ∧ negativeCount ε = positiveCount η := by
  rw [hermitianGram_mul] at hs ht
  apply signature_negative_conjugate_congruence (hermitianGram L)
    (hermitianGram (conjugateFrame L)) 1 S T ε η isUnit_one hS hT hε hη
    (by simpa only [Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one] using
      hermitianGram_conjugateFrame L) hs ht

/-- Specialization to the fixed actual first reference frame of a symplectic
presentation; its two invertible normalized bases have identical inertia. -/
theorem firstReference_inertia_unique (g : symplecticGroup (Fin n) ℂ)
    (S T : Mat ℂ n) (ε η : Fin n → ℝ) (hS : IsUnit S) (hT : IsUnit T)
    (hε : IsSign ε) (hη : IsSign η)
    (hs : hermitianGram (firstFrame g * S) = signDiagonal ε)
    (ht : hermitianGram (firstFrame g * T) = signDiagonal η) :
    positiveCount ε = positiveCount η ∧ negativeCount ε = negativeCount η :=
  normalized_frame_inertia_unique (firstFrame g) S T ε η hS hT hε hη hs ht

/-- Ordering reversal for the two actual reference planes of an exchanged pair.
Both normalizations are changes of the imported inverse column blocks. -/
theorem exchanged_reference_inertia (g : symplecticGroup (Fin n) ℂ)
    (hex : conjugatePlane (firstReference g) = secondReference g)
    (S T : Mat ℂ n) (ε η : Fin n → ℝ) (hS : IsUnit S) (hT : IsUnit T)
    (hε : IsSign ε) (hη : IsSign η)
    (hs : hermitianGram (firstFrame g * S) = signDiagonal ε)
    (ht : hermitianGram (secondFrame g * T) = signDiagonal η) :
    positiveCount ε = negativeCount η ∧ negativeCount ε = positiveCount η := by
  obtain ⟨x, hx⟩ := exchangeCoordinates_isUnit g hex
  let U : Mat ℂ n := (↑x⁻¹ : Mat ℂ n) * T
  have hU : IsUnit U := (Units.isUnit x⁻¹).mul hT
  have hframe : conjugateFrame (firstFrame g) * U = secondFrame g * T := by
    rw [conjugateFirst_factor g hex, ← hx]
    simp [U, Matrix.mul_assoc, ← Matrix.mul_assoc (↑x : Mat ℂ n)]
  apply conjugate_normalized_frame_inertia (firstFrame g) S U ε η hS hU hε hη hs
  rw [hframe]
  exact ht

/-- An explicit normalization of the second actual frame from a normalization
of the first: conjugate the column change and use the derived exchange matrix. -/
theorem exchanged_second_frame_normalization (g : symplecticGroup (Fin n) ℂ)
    (hex : conjugatePlane (firstReference g) = secondReference g)
    (S : Mat ℂ n) (ε : Fin n → ℝ) (hS : IsUnit S)
    (hs : hermitianGram (firstFrame g * S) = signDiagonal ε) :
    IsUnit (exchangeCoordinates g * conjugateMatrix S) ∧
      hermitianGram (secondFrame g * (exchangeCoordinates g * conjugateMatrix S)) =
        signDiagonal (-ε) := by
  refine ⟨(exchangeCoordinates_isUnit g hex).mul (conjugateMatrix_isUnit S hS), ?_⟩
  have hframe : conjugateFrame (firstFrame g * S) =
      secondFrame g * (exchangeCoordinates g * conjugateMatrix S) := by
    change conjugateMatrix (firstFrame g * S) = _
    rw [conjugateMatrix_mul]
    change conjugateFrame (firstFrame g) * conjugateMatrix S = _
    rw [conjugateFirst_factor g hex, Matrix.mul_assoc]
  rw [← hframe, hermitianGram_conjugateFrame, hs, conjugateMatrix_signDiagonal,
    signDiagonal_neg]

/-- Every actual exchanged pair has normalized frames with opposite sign
systems. The normalizing matrices and the signs are conclusions, not inputs. -/
theorem exists_normalized_reference_pair (g : symplecticGroup (Fin n) ℂ)
    (hex : conjugatePlane (firstReference g) = secondReference g) :
    ∃ (S T : Mat ℂ n) (ε : Fin n → ℝ), IsUnit S ∧ IsUnit T ∧ IsSign ε ∧
      hermitianGram (firstFrame g * S) = signDiagonal ε ∧
      hermitianGram (secondFrame g * T) = signDiagonal (-ε) := by
  obtain ⟨S, ε, hS, hε, hs⟩ := exists_normalized_exchanged_frame g hex
  obtain ⟨hT, ht⟩ := exchanged_second_frame_normalization g hex S ε hS hs
  exact ⟨S, exchangeCoordinates g * conjugateMatrix S, ε, hS, hT, hε, hs, ht⟩

end

end IntegrableSystems.HeavenlyLattice.FKNHermitianInertia
