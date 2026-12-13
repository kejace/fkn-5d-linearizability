module

public import Mathlib
public import IntegrableSystems.HeavenlyLattice.FKNHermitianInertia
public import IntegrableSystems.HeavenlyLattice.FKNSplitRealPair

public section

/-!
# Inertia transported by real symplectic equivalences

All zero-set hypotheses in this module quantify over **all complex full-rank
Lagrangian frames**, including frames outside the finite graph chart. The
transport convention is pullback: the section of `g` evaluated on `r F` has
the same zeros as the section of `h` evaluated on `F`.

Main results and their exact scope (the signature-invariance part of Astra
L5/M4):

* `hermitianGram_real_symplectic` proves preservation of `i Lᴴ J L` by the
  complexification of any real symplectic map, for every rectangular frame.
* `frames_same_range_right_unit` derives an invertible right column change
  from equality of frame ranges and full rank. Congruence is a conclusion.
* `reference_pair_of_real_zero_transport` identifies the unordered actual
  reference pair of `g * complexSymplectic r` with that of `h`, for `n ≥ 3`,
  by `FKNDetZeroSetPair.zero_sets_determine_reference_pair`.
* `signature_counts_of_real_zero_transport` proves that arbitrary invertible
  sign normalizations of the first frames of two presentations have equal
  counts up to swap. It needs exchange for `h`; exchange for `g` is unnecessary
  once its normalization is given. There is no ordered matching assumption.
* `min_counts_of_real_zero_transport` proves invariance of the smaller count.
* `exchanged_zero_transport_has_normalizations` constructs the normalizations
  for two exchanged presentations and proves their counts agree up to swap.

There is no remaining gap in these statements. Equality of real zero sets
alone, local germs, converse orbit classification, and incidence-section phase
normalization are outside their scope. In particular no extension from real
points to the global complex zero set is asserted.
-/

namespace IntegrableSystems.HeavenlyLattice.FKNInertiaTransport

open Matrix FKNGlobalDetPair FKNDetOrbitPair FKNDetPairGalois
  FKNExchangedPairForm FKNHermitianInertia FKNSplitRealPair

noncomputable section

variable {n : ℕ}

set_option backward.isDefEq.respectTransparency false

/-- A real matrix has complex adjoint equal to the complexified transpose. -/
theorem complexMatrix_conjTranspose {ι κ : Type*} (A : Matrix ι κ ℝ) :
    (complexMatrix A).conjTranspose = complexMatrix A.transpose := by
  ext i j
  simp [complexMatrix, Matrix.conjTranspose_apply]

/-- Real symplectic maps preserve the actual Hermitian Gram matrix, without
any rank, isotropy, or normalization input on the frame. -/
theorem hermitianGram_real_symplectic (r : symplecticGroup (Fin n) ℝ)
    (L : Frame ℂ n) :
    hermitianGram ((complexSymplectic r).val * L) = hermitianGram L := by
  have hr : (complexSymplectic r).val.conjTranspose * J (Fin n) ℂ *
      (complexSymplectic r).val = J (Fin n) ℂ := by
    rw [complexSymplectic_val, complexMatrix_conjTranspose,
      ← complexMatrix_J, ← complexMatrix_mul, ← complexMatrix_mul,
      SymplecticGroup.mem_iff'.mp r.property]
  simp only [hermitianGram, Matrix.conjTranspose_mul]
  congr 1
  calc
    L.conjTranspose * (complexSymplectic r).val.conjTranspose * J (Fin n) ℂ *
        ((complexSymplectic r).val * L) =
        L.conjTranspose * ((complexSymplectic r).val.conjTranspose * J (Fin n) ℂ *
          (complexSymplectic r).val) * L := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hr]

/-- A full-rank frame spanning the same subspace as another frame is obtained
from it by an invertible right column change. No congruence is assumed. -/
theorem frames_same_range_right_unit (L M : Frame ℂ n)
    (hM : Function.Injective M.mulVec)
    (hrange : Set.range (frameVector L) = Set.range (frameVector M)) :
    ∃ C : Mat ℂ n, IsUnit C ∧ M = L * C := by
  classical
  have hcol (j : Fin n) : ∃ x, frameVector L x =
      frameVector M (Pi.single j 1) := by
    rw [← Set.mem_range, hrange]
    exact Set.mem_range_self _
  choose c hc using hcol
  let C : Mat ℂ n := fun i j ↦ c j i
  have he : M = L * C := by
    ext i j
    have hh := splitCoordinates.injective (hc j)
    have hC : C *ᵥ Pi.single j 1 = c j := by
      ext k
      simp [C]
    change L *ᵥ c j = M *ᵥ Pi.single j 1 at hh
    rw [← hC, Matrix.mulVec_mulVec] at hh
    simpa only [Matrix.mulVec_single_one, Matrix.col_apply] using (congrFun hh i).symm
  refine ⟨C, Matrix.mulVec_injective_iff_isUnit.mp ?_, he⟩
  intro x y hxy
  apply hM
  rw [he]
  simp only [← Matrix.mulVec_mulVec, hxy]

/-- Two full-rank frames spanning the same plane have the same normalized
inertia. The coordinate congruence is derived from their actual ranges. -/
theorem same_range_normalized_inertia (L M : Frame ℂ n)
    (hM : Function.Injective M.mulVec)
    (hrange : Set.range (frameVector L) = Set.range (frameVector M))
    (S T : Mat ℂ n) (ε η : Fin n → ℝ)
    (hS : IsUnit S) (hT : IsUnit T) (hε : IsSign ε) (hη : IsSign η)
    (hs : hermitianGram (L * S) = signDiagonal ε)
    (ht : hermitianGram (M * T) = signDiagonal η) :
    positiveCount ε = positiveCount η ∧ negativeCount ε = negativeCount η := by
  obtain ⟨C, hC, he⟩ := frames_same_range_right_unit L M hM hrange
  rw [he, Matrix.mul_assoc] at ht
  exact normalized_frame_inertia_unique L S (C * T) ε η hS (hC.mul hT) hε hη hs ht

/-- Pullback by a real symplectic map transports the first inverse frame by
the inverse real map. -/
theorem firstFrame_mul_real (g : symplecticGroup (Fin n) ℂ)
    (r : symplecticGroup (Fin n) ℝ) :
    firstFrame (g * complexSymplectic r) =
      (complexSymplectic r⁻¹).val * firstFrame g := by
  simp only [firstFrame, _root_.mul_inv_rev, Submonoid.coe_mul, complexSymplectic_inv,
    Matrix.mul_assoc]

/-- The first-frame Gram matrix is unchanged under real pullback. -/
theorem firstFrame_gram_mul_real (g : symplecticGroup (Fin n) ℂ)
    (r : symplecticGroup (Fin n) ℝ) :
    hermitianGram (firstFrame (g * complexSymplectic r)) =
      hermitianGram (firstFrame g) := by
  rw [firstFrame_mul_real, hermitianGram_real_symplectic]

/-- Global complex zero transport determines the actual unordered reference
pair, with no pair-transport assumption. -/
theorem reference_pair_of_real_zero_transport (hn : 3 ≤ n)
    (g h : symplecticGroup (Fin n) ℂ) (r : symplecticGroup (Fin n) ℝ)
    (hzero : ∀ F : Frame ℂ n, IsLagrangian F →
      (sectionValue (g.val * ((complexSymplectic r).val * F)) = 0 ↔
        sectionValue (h.val * F) = 0)) :
    pairImage (g * complexSymplectic r)⁻¹ = pairImage h⁻¹ := by
  apply FKNDetZeroSetPair.zero_sets_determine_reference_pair hn
  intro F hF
  simpa only [Submonoid.coe_mul, Matrix.mul_assoc] using hzero F hF

/-- The first transported plane must match one of the two target planes;
the alternative is derived from the global complex zero set. -/
theorem reference_matching_of_real_zero_transport (hn : 3 ≤ n)
    (g h : symplecticGroup (Fin n) ℂ) (r : symplecticGroup (Fin n) ℝ)
    (hzero : ∀ F : Frame ℂ n, IsLagrangian F →
      (sectionValue (g.val * ((complexSymplectic r).val * F)) = 0 ↔
        sectionValue (h.val * F) = 0)) :
    (firstReference (g * complexSymplectic r) = firstReference h ∧
      secondReference (g * complexSymplectic r) = secondReference h) ∨
    (firstReference (g * complexSymplectic r) = secondReference h ∧
      secondReference (g * complexSymplectic r) = firstReference h) := by
  have hp := reference_pair_of_real_zero_transport hn g h r hzero
  change {firstReference (g * complexSymplectic r),
    secondReference (g * complexSymplectic r)} = {firstReference h, secondReference h} at hp
  exact Set.pair_eq_pair_iff.mp hp

/-- Real pullback preserves a normalization, including its actual signs. -/
theorem firstFrame_normalization_mul_real (g : symplecticGroup (Fin n) ℂ)
    (r : symplecticGroup (Fin n) ℝ) (S : Mat ℂ n) (ε : Fin n → ℝ)
    (hs : hermitianGram (firstFrame g * S) = signDiagonal ε) :
    hermitianGram (firstFrame (g * complexSymplectic r) * S) = signDiagonal ε := by
  rw [hermitianGram_mul, firstFrame_gram_mul_real, ← hermitianGram_mul]
  exact hs

/-- The second inverse column block is also a full-rank Lagrangian frame. -/
theorem secondFrame_lagrangian (g : symplecticGroup (Fin n) ℂ) :
    IsLagrangian (secondFrame g) :=
  lagrangian_symplectic g⁻¹ _ lagrangian_second

/-- Global complex zero transport by a real symplectic map preserves the two
signature counts up to swap. Only exchange for the target is needed when both
normalizations are supplied; the source's exchange follows in applications.
Neither ordered plane matching nor frame congruence is an input. -/
theorem signature_counts_of_real_zero_transport (hn : 3 ≤ n)
    (g h : symplecticGroup (Fin n) ℂ) (r : symplecticGroup (Fin n) ℝ)
    (hex : conjugatePlane (firstReference h) = secondReference h)
    (hzero : ∀ F : Frame ℂ n, IsLagrangian F →
      (sectionValue (g.val * ((complexSymplectic r).val * F)) = 0 ↔
        sectionValue (h.val * F) = 0))
    (S T : Mat ℂ n) (ε η : Fin n → ℝ)
    (hS : IsUnit S) (hT : IsUnit T) (hε : IsSign ε) (hη : IsSign η)
    (hs : hermitianGram (firstFrame g * S) = signDiagonal ε)
    (ht : hermitianGram (firstFrame h * T) = signDiagonal η) :
    (positiveCount ε = positiveCount η ∧ negativeCount ε = negativeCount η) ∨
      (positiveCount ε = negativeCount η ∧ negativeCount ε = positiveCount η) := by
  have hs' := firstFrame_normalization_mul_real g r S ε hs
  rcases reference_matching_of_real_zero_transport hn g h r hzero with hp | hp
  · left
    apply same_range_normalized_inertia (firstFrame (g * complexSymplectic r))
      (firstFrame h) (firstFrame_lagrangian h).1 _ S T ε η hS hT hε hη hs' ht
    rw [firstFrame_range, firstFrame_range, hp.1]
  · right
    obtain ⟨hU, hu⟩ := exchanged_second_frame_normalization h hex T η hT ht
    have he := same_range_normalized_inertia (firstFrame (g * complexSymplectic r))
      (secondFrame h) (secondFrame_lagrangian h).1
      (by rw [firstFrame_range, secondFrame_range, hp.1])
      S (exchangeCoordinates h * conjugateMatrix T) ε (-η)
      hS hU hε (isSign_neg η hη) hs' hu
    simpa only [positiveCount_neg, negativeCount_neg] using he

/-- The smaller count is independent of the ordering of the pair and of a
real symplectic equivalence of the global complex zero sets. -/
theorem min_counts_of_real_zero_transport (hn : 3 ≤ n)
    (g h : symplecticGroup (Fin n) ℂ) (r : symplecticGroup (Fin n) ℝ)
    (hex : conjugatePlane (firstReference h) = secondReference h)
    (hzero : ∀ F : Frame ℂ n, IsLagrangian F →
      (sectionValue (g.val * ((complexSymplectic r).val * F)) = 0 ↔
        sectionValue (h.val * F) = 0))
    (S T : Mat ℂ n) (ε η : Fin n → ℝ)
    (hS : IsUnit S) (hT : IsUnit T) (hε : IsSign ε) (hη : IsSign η)
    (hs : hermitianGram (firstFrame g * S) = signDiagonal ε)
    (ht : hermitianGram (firstFrame h * T) = signDiagonal η) :
    min (positiveCount ε) (negativeCount ε) =
      min (positiveCount η) (negativeCount η) := by
  rcases signature_counts_of_real_zero_transport hn g h r hex hzero
    S T ε η hS hT hε hη hs ht with he | he
  · rw [he.1, he.2]
  · rw [he.1, he.2, min_comm]

/-- For two actual exchanged presentations, normalizations and their unordered
signature agreement are conclusions of global complex zero transport. -/
theorem exchanged_zero_transport_has_normalizations (hn : 3 ≤ n)
    (g h : symplecticGroup (Fin n) ℂ) (r : symplecticGroup (Fin n) ℝ)
    (hexg : conjugatePlane (firstReference g) = secondReference g)
    (hexh : conjugatePlane (firstReference h) = secondReference h)
    (hzero : ∀ F : Frame ℂ n, IsLagrangian F →
      (sectionValue (g.val * ((complexSymplectic r).val * F)) = 0 ↔
        sectionValue (h.val * F) = 0)) :
    ∃ (S T : Mat ℂ n) (ε η : Fin n → ℝ),
      IsUnit S ∧ IsUnit T ∧ IsSign ε ∧ IsSign η ∧
      hermitianGram (firstFrame g * S) = signDiagonal ε ∧
      hermitianGram (firstFrame h * T) = signDiagonal η ∧
      ((positiveCount ε = positiveCount η ∧ negativeCount ε = negativeCount η) ∨
        (positiveCount ε = negativeCount η ∧ negativeCount ε = positiveCount η)) ∧
      min (positiveCount ε) (negativeCount ε) =
        min (positiveCount η) (negativeCount η) := by
  obtain ⟨S, ε, hS, hε, hs⟩ := exists_normalized_exchanged_frame g hexg
  obtain ⟨T, η, hT, hη, ht⟩ := exists_normalized_exchanged_frame h hexh
  exact ⟨S, T, ε, η, hS, hT, hε, hη, hs, ht,
    signature_counts_of_real_zero_transport hn g h r hexh hzero
      S T ε η hS hT hε hη hs ht,
    min_counts_of_real_zero_transport hn g h r hexh hzero
      S T ε η hS hT hε hη hs ht⟩

end

end IntegrableSystems.HeavenlyLattice.FKNInertiaTransport
