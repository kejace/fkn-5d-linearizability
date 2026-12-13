module

public import Mathlib
public import IntegrableSystems.HeavenlyLattice.FKNDetPairGalois

public section

/-!
# Real symplectic coordinates for a split reference pair

This module addresses the split-pair part of Astra L5/M4. The inputs are a complex
symplectic presentation and individual conjugation invariance of its two actual
reference submodules. No real normalization or pairing invertibility is assumed.

The construction selects a nonsingular real matrix from the pencil
`Re(g⁻¹) + t Im(g⁻¹)`. Its determinant is nonzero at the complex parameter `i`.
Conjugation invariance keeps each column in its original reference plane.
The cross pairing is then normalized on the second block.

Main theorems and exact scope:

* `exists_realPencil_det_ne_zero`: every nonsingular complex `2n × 2n` matrix
  has a nonsingular member of its real pencil, for every `n`.
* `exists_real_symplectic_diagonal`: individual conjugation invariance of the
  pullback reference planes gives a real symplectic basis `s` with `g s` ordered
  block diagonal, for every `n` (the real-basis step in Astra L5/M4).
* `split_reference_pair_real_presentation`: a real symplectic presentation has
  exactly the original ordered pullback reference submodules, for every `n`.
* `split_reference_pair_carried_to_coordinates`: one real symplectic map carries
  both actual reference planes to their ordered coordinate planes, for every `n`
  (the split-pair descent step in Astra L5/M4).
* `split_real_section_normal_form`: if `n > 0` and a nonzero complex rescaling
  makes the section real on conjugate Lagrangian frames, there are nonzero real
  `c,t` and a real symplectic basis change `s` such that
  `a section(g s graph(U)) = c (det U - t)` for every real matrix `U`.
* `split_real_section_zero_iff`: with those same inputs the transformed section
  vanishes exactly when `det U = t`, with `t` real and nonzero. These last two
  results close the split section-normalization step in Astra L5/M4.

No gap remains in these split-pair statements. The exchanged-plane case,
classification of split constants up to sign and parity, and deriving section
reality from equality of zero sets are outside this module's scope.
-/

namespace IntegrableSystems.HeavenlyLattice.FKNSplitRealPair

open Matrix Polynomial FKNGlobalDetPair FKNDetOrbitPair FKNDetPairGalois

noncomputable section

variable {n : ℕ}

/-- Complexification of a real matrix. -/
@[expose] def complexMatrix {ι κ : Type*} (M : Matrix ι κ ℝ) : Matrix ι κ ℂ :=
  M.map Complex.ofRealHom

@[simp] theorem complexMatrix_mul {ι κ τ : Type*} [Fintype κ]
    (M : Matrix ι κ ℝ) (N : Matrix κ τ ℝ) :
    complexMatrix (M * N) = complexMatrix M * complexMatrix N := Matrix.map_mul

@[simp] theorem complexMatrix_transpose {ι κ : Type*} (M : Matrix ι κ ℝ) :
    complexMatrix M.transpose = (complexMatrix M).transpose := rfl

@[simp] theorem complexMatrix_J :
    complexMatrix (J (Fin n) ℝ) = J (Fin n) ℂ := Matrix.map_J _ _

theorem complexMatrix_injective {ι κ : Type*} :
    Function.Injective (complexMatrix : Matrix ι κ ℝ → Matrix ι κ ℂ) := by
  intro M N h
  ext i j
  exact Complex.ofReal_injective (congrFun (congrFun h i) j)

/-- A real pencil containing a given complex matrix at parameter `i`. -/
@[expose] def realPencil (M : Big ℂ n) (t : ℝ) : Big ℝ n :=
  Matrix.of fun i j ↦ (M i j).re + t * (M i j).im

/-- Polynomial determinant of the same pencil over the complex numbers. -/
@[expose] def pencilPolynomial (M : Big ℂ n) : ℂ[X] :=
  Matrix.det (Matrix.of fun i j ↦
    C ((M i j).re : ℂ) + X * C ((M i j).im : ℂ) : Big ℂ[X] n)

theorem pencilPolynomial_eval_real (M : Big ℂ n) (t : ℝ) :
    (pencilPolynomial M).eval (t : ℂ) = (complexMatrix (realPencil M t)).det := by
  change (Polynomial.evalRingHom _) _ = _
  rw [pencilPolynomial, RingHom.map_det]
  congr 1
  ext i j
  change (C ((M i j).re : ℂ) + X * C ((M i j).im : ℂ)).eval (t : ℂ) =
    (((M i j).re + t * (M i j).im : ℝ) : ℂ)
  simp only [eval_add, eval_C, eval_mul, eval_X, Complex.ofReal_add, Complex.ofReal_mul]

theorem pencilPolynomial_eval_I (M : Big ℂ n) :
    (pencilPolynomial M).eval Complex.I = M.det := by
  change (Polynomial.evalRingHom _) _ = _
  rw [pencilPolynomial, RingHom.map_det]
  congr 1
  ext i j
  change (C ((M i j).re : ℂ) + X * C ((M i j).im : ℂ)).eval Complex.I = M i j
  simp only [eval_add, eval_C, eval_mul, eval_X]
  rw [mul_comm]
  exact Complex.re_add_im _

/-- Interpolation chooses a nonsingular real pencil member, without requiring
any chosen real basis or nondegeneracy of a real-part matrix. -/
theorem exists_realPencil_det_ne_zero (M : Big ℂ n) (hM : M.det ≠ 0) :
    ∃ t : ℝ, (realPencil M t).det ≠ 0 := by
  by_contra! h
  have hp : pencilPolynomial M = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.infinite_range_of_injective Complex.ofReal_injective).mono
    rintro z ⟨t, rfl⟩
    change (pencilPolynomial M).eval (t : ℂ) = 0
    rw [pencilPolynomial_eval_real]
    simpa [complexMatrix, ← RingHom.mapMatrix_apply, ← RingHom.map_det] using
      congrArg Complex.ofReal (h t)
  exact hM (by rw [← pencilPolynomial_eval_I, hp, Polynomial.eval_zero])

/-- A column in product coordinates. -/
@[expose] def column (M : Big ℂ n) (j : Fin n ⊕ Fin n) : Ambient n :=
  (fun i ↦ M (Sum.inl i) j, fun i ↦ M (Sum.inr i) j)

/-- The first coordinate column is in the transported first plane. -/
theorem column_first_mem (g : symplecticGroup (Fin n) ℂ) (j : Fin n) :
    column g.val (Sum.inl j) ∈ firstPlane.map (planeAction g).toLinearMap := by
  refine ⟨(Pi.single j 1, 0), by simp, ?_⟩
  change planeAction g (Pi.single j 1, 0) = column g.val (Sum.inl j)
  ext i <;>
    simp [planeAction, splitCoordinates, ambientEquiv, column, Matrix.mulVec,
      dotProduct, Fintype.sum_sum_type, Pi.single_apply]

/-- The second coordinate column is in the transported second plane. -/
theorem column_second_mem (g : symplecticGroup (Fin n) ℂ) (j : Fin n) :
    column g.val (Sum.inr j) ∈ secondPlane.map (planeAction g).toLinearMap := by
  refine ⟨(0, Pi.single j 1), by simp, ?_⟩
  change planeAction g (0, Pi.single j 1) = column g.val (Sum.inr j)
  ext i <;>
    simp [planeAction, splitCoordinates, ambientEquiv, column, Matrix.mulVec,
      dotProduct, Fintype.sum_sum_type, Pi.single_apply]

/-- Real pencil columns are real linear combinations of the two descended parts. -/
theorem column_realPencil (M : Big ℂ n) (t : ℝ) (j : Fin n ⊕ Fin n) :
    column (complexMatrix (realPencil M t)) j =
      realPartVector (column M j) + (t : ℂ) • imaginaryPartVector (column M j) := by
  ext i <;> simp [column, complexMatrix, realPencil, realPartVector, imaginaryPartVector]

/-- Every first-block pencil column remains in the first reference plane. -/
theorem realPencil_first_mem (g : symplecticGroup (Fin n) ℂ)
    (hP : conjugatePlane (firstPlane.map (planeAction g).toLinearMap) =
      firstPlane.map (planeAction g).toLinearMap) (t : ℝ) (j : Fin n) :
    column (complexMatrix (realPencil g.val t)) (Sum.inl j) ∈
      firstPlane.map (planeAction g).toLinearMap := by
  obtain ⟨hr, hi⟩ := real_imaginary_parts_mem _ hP (column_first_mem g j)
  rw [column_realPencil]
  exact Submodule.add_mem _ hr.1 (Submodule.smul_mem _ _ hi.1)

/-- Every second-block pencil column remains in the second reference plane. -/
theorem realPencil_second_mem (g : symplecticGroup (Fin n) ℂ)
    (hQ : conjugatePlane (secondPlane.map (planeAction g).toLinearMap) =
      secondPlane.map (planeAction g).toLinearMap) (t : ℝ) (j : Fin n) :
    column (complexMatrix (realPencil g.val t)) (Sum.inr j) ∈
      secondPlane.map (planeAction g).toLinearMap := by
  obtain ⟨hr, hi⟩ := real_imaginary_parts_mem _ hQ (column_second_mem g j)
  rw [column_realPencil]
  exact Submodule.add_mem _ hr.1 (Submodule.smul_mem _ _ hi.1)

/-- Matrix multiplication is the ambient action on each column. -/
theorem column_mul (g : symplecticGroup (Fin n) ℂ) (M : Big ℂ n)
    (j : Fin n ⊕ Fin n) :
    column (g.val * M) j = planeAction g (column M j) := by
  ext i <;> simp [column, planeAction, splitCoordinates, ambientEquiv,
    Matrix.mul_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

/-- Column membership in the transported pair makes the relative matrix block diagonal. -/
theorem relative_block_diagonal (g : symplecticGroup (Fin n) ℂ) (M : Big ℂ n)
    (hP : ∀ j, column M (Sum.inl j) ∈ firstPlane.map (planeAction g).toLinearMap)
    (hQ : ∀ j, column M (Sum.inr j) ∈ secondPlane.map (planeAction g).toLinearMap) :
    ∃ A B : Mat ℂ n, g⁻¹.val * M = fromBlocks A 0 0 B := by
  have hh (j : Fin n ⊕ Fin n) :
      planeAction g (column (g⁻¹.val * M) j) = column M j := by
    rw [← column_mul, ← Matrix.mul_assoc]
    have hi : g.val * g⁻¹.val = 1 := congrArg Subtype.val (mul_inv_cancel g)
    rw [hi, Matrix.one_mul]
  have h₁ : (g⁻¹.val * M).toBlocks₂₁ = 0 := by
    ext i j
    obtain ⟨v, hv, he⟩ := hP j
    have he' : planeAction g v = planeAction g (column (g⁻¹.val * M) (Sum.inl j)) :=
      he.trans (hh _).symm
    have hz := (mem_firstPlane v).1 hv
    rw [(planeAction g).injective he'] at hz
    exact congrFun hz i
  have h₂ : (g⁻¹.val * M).toBlocks₁₂ = 0 := by
    ext i j
    obtain ⟨v, hv, he⟩ := hQ j
    have he' : planeAction g v = planeAction g (column (g⁻¹.val * M) (Sum.inr j)) :=
      he.trans (hh _).symm
    have hz := (mem_secondPlane v).1 hv
    rw [(planeAction g).injective he'] at hz
    exact congrFun hz i
  exact ⟨_, _, by rw [← Matrix.fromBlocks_toBlocks (g⁻¹.val * M), h₁, h₂]⟩

/-- The real Gram matrix for the standard alternating form. -/
@[expose] def gram (M : Big ℝ n) : Big ℝ n := M.transpose * J (Fin n) ℝ * M

/-- The sign convention makes the target cross pairing the identity. -/
@[expose] def crossPairing (M : Big ℝ n) : Mat ℝ n := -(gram M).toBlocks₁₂

/-- An invertible matrix with off-diagonal alternating Gram matrix has a
nondegenerate cross pairing; this is a conclusion, not an extra input. -/
theorem crossPairing_isUnit (M : Big ℝ n) (hM : M.det ≠ 0)
    (hG : gram M = fromBlocks 0 (-(crossPairing M)) (crossPairing M).transpose 0) :
    IsUnit (crossPairing M).det := by
  have hu : IsUnit (gram M).det := by
    unfold gram
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact ((isUnit_iff_ne_zero.2 hM).mul (Matrix.isUnit_det_J _ _)).mul
      (isUnit_iff_ne_zero.2 hM)
  have he : (-J (Fin n) ℝ) * gram M =
      fromBlocks (crossPairing M).transpose 0 0 (crossPairing M) := by
    rw [hG, Matrix.J, Matrix.fromBlocks_neg, Matrix.fromBlocks_multiply]
    simp
  have hd : IsUnit ((crossPairing M).det * (crossPairing M).det) := by
    have hj : IsUnit (-J (Fin n) ℝ).det := by
      rw [Matrix.det_neg]
      exact (isUnit_neg_one.pow _).mul (Matrix.isUnit_det_J _ _)
    have hh := hj.mul hu
    rw [← Matrix.det_mul, he, Matrix.det_fromBlocks_zero₂₁, Matrix.det_transpose] at hh
    exact hh
  exact isUnit_of_mul_isUnit_left hd

/-- Normalize only the second block by the inverse cross pairing. -/
@[expose] def normalizedMatrix (M : Big ℝ n) : Big ℝ n :=
  M * fromBlocks 1 0 0 (crossPairing M)⁻¹

/-- Pairing normalization gives an actual real symplectic matrix. -/
theorem normalizedMatrix_symplectic (M : Big ℝ n) (hM : M.det ≠ 0)
    (hG : gram M = fromBlocks 0 (-(crossPairing M)) (crossPairing M).transpose 0) :
    normalizedMatrix M ∈ symplecticGroup (Fin n) ℝ := by
  have hu := crossPairing_isUnit M hM hG
  apply SymplecticGroup.mem_iff'.2
  unfold normalizedMatrix
  rw [Matrix.transpose_mul]
  have he : (fromBlocks 1 0 0 (crossPairing M)⁻¹).transpose * M.transpose *
      J (Fin n) ℝ * (M * fromBlocks 1 0 0 (crossPairing M)⁻¹) =
      (fromBlocks 1 0 0 (crossPairing M)⁻¹).transpose * gram M *
        fromBlocks 1 0 0 (crossPairing M)⁻¹ := by
    simp only [gram, Matrix.mul_assoc]
  rw [he, hG, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  have ht : ((crossPairing M)⁻¹).transpose * (crossPairing M).transpose = 1 := by
    rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hu, Matrix.transpose_one]
  simp [Matrix.J, ht, Matrix.mul_nonsing_inv _ hu]

@[simp] theorem complexMatrix_zero {ι κ : Type*} :
    complexMatrix (0 : Matrix ι κ ℝ) = 0 := by
  ext i j
  simp [complexMatrix]

@[simp] theorem complexMatrix_one : complexMatrix (1 : Mat ℝ n) = 1 := by
  ext i j
  simp [complexMatrix, Matrix.one_apply]

@[simp] theorem complexMatrix_neg {ι κ : Type*} (M : Matrix ι κ ℝ) :
    complexMatrix (-M) = -complexMatrix M := by
  ext i j
  simp [complexMatrix]

@[simp] theorem complexMatrix_fromBlocks (A B C D : Mat ℝ n) :
    complexMatrix (fromBlocks A B C D) =
      fromBlocks (complexMatrix A) (complexMatrix B) (complexMatrix C) (complexMatrix D) := by
  ext i j
  cases i <;> cases j <;> rfl

/-- Isotropy of the two original coordinate planes forces the real Gram shape. -/
theorem gram_of_relative_diagonal (g : symplecticGroup (Fin n) ℂ) (M : Big ℝ n)
    (A B : Mat ℂ n) (hD : g⁻¹.val * complexMatrix M = fromBlocks A 0 0 B) :
    gram M = fromBlocks 0 (-(crossPairing M)) (crossPairing M).transpose 0 := by
  let D : Big ℂ n := fromBlocks A 0 0 B
  have hi : g.val * g⁻¹.val = 1 := congrArg Subtype.val (mul_inv_cancel g)
  have hN : complexMatrix M = g.val * D := by
    change complexMatrix M = g.val * fromBlocks A 0 0 B
    rw [← hD, ← Matrix.mul_assoc, hi, Matrix.one_mul]
  have he : complexMatrix (gram M) = D.transpose * J (Fin n) ℂ * D := by
    rw [gram, complexMatrix_mul, complexMatrix_mul, complexMatrix_transpose,
      complexMatrix_J, hN, Matrix.transpose_mul]
    calc
      D.transpose * g.val.transpose * J (Fin n) ℂ * (g.val * D) =
          D.transpose * (g.val.transpose * J (Fin n) ℂ * g.val) * D := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [SymplecticGroup.mem_iff'.mp g.property]
  have he' : complexMatrix (gram M) =
      fromBlocks 0 (-(A.transpose * B)) (B.transpose * A) 0 := by
    simpa [D, Matrix.fromBlocks_transpose, Matrix.J, Matrix.fromBlocks_multiply] using he
  have hC : complexMatrix (crossPairing M) = A.transpose * B := by
    have hh := congrArg (fun S : Big ℂ n ↦ -S.toBlocks₁₂) he'
    simp only [Matrix.toBlocks_fromBlocks₁₂, neg_neg] at hh
    have hm : (complexMatrix (gram M)).toBlocks₁₂ =
        complexMatrix (gram M).toBlocks₁₂ := rfl
    rw [hm] at hh
    simpa only [crossPairing, complexMatrix_neg] using hh
  apply complexMatrix_injective
  rw [complexMatrix_fromBlocks, complexMatrix_zero, complexMatrix_neg,
    complexMatrix_transpose, hC]
  simpa [Matrix.transpose_mul] using he'

/-- Scalar extension of an actual real symplectic map. -/
@[expose] def complexSymplectic (s : symplecticGroup (Fin n) ℝ) :
    symplecticGroup (Fin n) ℂ :=
  ⟨complexMatrix s.val, SymplecticGroup.map_mem s.property Complex.ofRealHom⟩

@[simp] theorem complexSymplectic_val (s : symplecticGroup (Fin n) ℝ) :
    (complexSymplectic s).val = complexMatrix s.val := rfl

theorem complexSymplectic_mul (s t : symplecticGroup (Fin n) ℝ) :
    complexSymplectic (s * t) = complexSymplectic s * complexSymplectic t := by
  apply Subtype.ext
  exact complexMatrix_mul s.val t.val

@[simp] theorem complexSymplectic_one :
    complexSymplectic (1 : symplecticGroup (Fin n) ℝ) = 1 := by
  apply Subtype.ext
  ext i j
  simp [complexMatrix, Matrix.one_apply]

@[simp] theorem complexSymplectic_inv (s : symplecticGroup (Fin n) ℝ) :
    complexSymplectic s⁻¹ = (complexSymplectic s)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← complexSymplectic_mul, inv_mul_cancel, complexSymplectic_one]

/-- A real symplectic basis adapted to the two individually fixed reference planes.
The relative matrix is ordered block diagonal. This holds for every `n`. -/
theorem exists_real_symplectic_diagonal (g : symplecticGroup (Fin n) ℂ)
    (hP : conjugatePlane (firstPlane.map (planeAction g⁻¹).toLinearMap) =
      firstPlane.map (planeAction g⁻¹).toLinearMap)
    (hQ : conjugatePlane (secondPlane.map (planeAction g⁻¹).toLinearMap) =
      secondPlane.map (planeAction g⁻¹).toLinearMap) :
    ∃ s : symplecticGroup (Fin n) ℝ, ∃ A B : Mat ℂ n,
      g.val * (complexSymplectic s).val = fromBlocks A 0 0 B := by
  obtain ⟨t, ht⟩ := exists_realPencil_det_ne_zero g⁻¹.val
    (SymplecticGroup.symplectic_det g⁻¹.property).ne_zero
  let M := realPencil g⁻¹.val t
  obtain ⟨A, B, hD⟩ := relative_block_diagonal g⁻¹ (complexMatrix M)
    (realPencil_first_mem g⁻¹ hP t) (realPencil_second_mem g⁻¹ hQ t)
  have hG := gram_of_relative_diagonal g⁻¹ M A B hD
  have hD' : g.val * complexMatrix M = fromBlocks A 0 0 B := by simpa using hD
  let s : symplecticGroup (Fin n) ℝ := ⟨normalizedMatrix M,
    normalizedMatrix_symplectic M ht hG⟩
  refine ⟨s, A, B * complexMatrix (crossPairing M)⁻¹, ?_⟩
  change g.val * complexMatrix (normalizedMatrix M) = _
  rw [normalizedMatrix, complexMatrix_mul, ← Matrix.mul_assoc, hD']
  simp [Matrix.fromBlocks_multiply]

/-- A block diagonal symplectic map preserves the ordered coordinate planes. -/
theorem diagonal_preserves_planes (r : symplecticGroup (Fin n) ℂ) (A B : Mat ℂ n)
    (hr : r.val = fromBlocks A 0 0 B) :
    firstPlane.map (planeAction r).toLinearMap = firstPlane ∧
      secondPlane.map (planeAction r).toLinearMap = secondPlane := by
  constructor
  · apply Submodule.eq_of_le_of_finrank_eq
    · rintro z ⟨v, hv, rfl⟩
      apply (mem_firstPlane _).2
      have hv0 := (mem_firstPlane v).1 hv
      ext i
      obtain ⟨x, y⟩ := v
      simp_all [planeAction, splitCoordinates, ambientEquiv, Matrix.mulVec,
        dotProduct, Fintype.sum_sum_type]
    · exact (planeAction r).finrank_map_eq _
  · apply Submodule.eq_of_le_of_finrank_eq
    · rintro z ⟨v, hv, rfl⟩
      apply (mem_secondPlane _).2
      have hv0 := (mem_secondPlane v).1 hv
      ext i
      obtain ⟨x, y⟩ := v
      simp_all [planeAction, splitCoordinates, ambientEquiv, Matrix.mulVec,
        dotProduct, Fintype.sum_sum_type]
    · exact (planeAction r).finrank_map_eq _

/-- Exact real symplectic presentation of the original ordered reference pair
(Astra L5/M4, split case). There is no assumption about a real normalization. -/
theorem split_reference_pair_real_presentation (g : symplecticGroup (Fin n) ℂ)
    (hP : conjugatePlane (firstPlane.map (planeAction g⁻¹).toLinearMap) =
      firstPlane.map (planeAction g⁻¹).toLinearMap)
    (hQ : conjugatePlane (secondPlane.map (planeAction g⁻¹).toLinearMap) =
      secondPlane.map (planeAction g⁻¹).toLinearMap) :
    ∃ r : symplecticGroup (Fin n) ℝ,
      firstPlane.map (planeAction (complexSymplectic r)⁻¹).toLinearMap =
        firstPlane.map (planeAction g⁻¹).toLinearMap ∧
      secondPlane.map (planeAction (complexSymplectic r)⁻¹).toLinearMap =
        secondPlane.map (planeAction g⁻¹).toLinearMap := by
  obtain ⟨s, A, B, hD⟩ := exists_real_symplectic_diagonal g hP hQ
  let d := g * complexSymplectic s
  have hd : d.val = fromBlocks A 0 0 B := hD
  obtain ⟨hp, hq⟩ := diagonal_preserves_planes d A B hd
  have he : complexSymplectic s = g⁻¹ * d := by simp [d]
  refine ⟨s⁻¹, ?_, ?_⟩
  · simp only [complexSymplectic_inv, inv_inv]
    rw [he, map_planeAction_mul, hp]
  · simp only [complexSymplectic_inv, inv_inv]
    rw [he, map_planeAction_mul, hq]

@[simp] theorem planeAction_one_apply (z : Ambient n) :
    planeAction (1 : symplecticGroup (Fin n) ℂ) z = z := by
  change splitCoordinates ((1 : Big ℂ n) *ᵥ splitCoordinates.symm z) = z
  rw [Matrix.one_mulVec, LinearEquiv.apply_symm_apply]

@[simp] theorem map_planeAction_one (W : Submodule ℂ (Ambient n)) :
    W.map (planeAction (1 : symplecticGroup (Fin n) ℂ)).toLinearMap = W := by
  have he : (planeAction (1 : symplecticGroup (Fin n) ℂ)).toLinearMap = LinearMap.id := by
    apply LinearMap.ext
    intro z
    exact planeAction_one_apply z
  rw [he, Submodule.map_id]

/-- The real presentation actually carries both original planes to the ordered
coordinate planes, as equalities of complex submodules (Astra L5/M4). -/
theorem split_reference_pair_carried_to_coordinates (g : symplecticGroup (Fin n) ℂ)
    (hP : conjugatePlane (firstPlane.map (planeAction g⁻¹).toLinearMap) =
      firstPlane.map (planeAction g⁻¹).toLinearMap)
    (hQ : conjugatePlane (secondPlane.map (planeAction g⁻¹).toLinearMap) =
      secondPlane.map (planeAction g⁻¹).toLinearMap) :
    ∃ r : symplecticGroup (Fin n) ℝ,
      (firstPlane.map (planeAction g⁻¹).toLinearMap).map
        (planeAction (complexSymplectic r)).toLinearMap = firstPlane ∧
      (secondPlane.map (planeAction g⁻¹).toLinearMap).map
        (planeAction (complexSymplectic r)).toLinearMap = secondPlane := by
  obtain ⟨r, hp, hq⟩ := split_reference_pair_real_presentation g hP hQ
  refine ⟨r, ?_, ?_⟩
  · rw [← hp, ← map_planeAction_mul, mul_inv_cancel, map_planeAction_one]
  · rw [← hq, ← map_planeAction_mul, mul_inv_cancel, map_planeAction_one]

@[simp] theorem complexMatrix_fromRows (X Y : Mat ℝ n) :
    complexMatrix (fromRows X Y) = fromRows (complexMatrix X) (complexMatrix Y) := by
  ext i j
  cases i <;> rfl

@[simp] theorem conjugateFrame_complexMatrix (F : Frame ℝ n) :
    conjugateFrame (complexMatrix F) = complexMatrix F := by
  ext i j
  simp [conjugateFrame, conjugateMatrix, complexMatrix]

/-- Diagonal relative coordinates give the two actual determinant coefficients,
for every column frame, without a symmetry or rank restriction. -/
theorem section_diagonal (A B : Mat ℂ n) (F : Frame ℂ n) :
    sectionValue (fromBlocks A 0 0 B * F) =
      B.det * F.toRows₂.det - A.det * F.toRows₁.det := by
  rw [← Matrix.fromRows_toRows F, Matrix.fromBlocks_mul_fromRows]
  simp [sectionValue, Matrix.det_mul]

/-- The second coordinate Lagrangian is also available outside the graph chart. -/
theorem lagrangian_second : IsLagrangian (fromRows 0 (1 : Mat ℂ n)) := by
  constructor
  · intro x y hxy
    have hh := congrArg (fun v : (Fin n ⊕ Fin n) → ℂ ↦ v ∘ Sum.inr) hxy
    simpa [Matrix.fromRows_mulVec] using hh
  · simp [Matrix.transpose_fromRows, Matrix.J, Matrix.fromCols_mul_fromBlocks,
      Matrix.fromCols_mul_fromRows]

/-- Section reality forces an actual real value at every real Lagrangian frame. -/
theorem rescaled_section_real_value (g : symplecticGroup (Fin n) ℂ) (a : ℂ)
    (hreal : ∀ F : Frame ℂ n, IsLagrangian F →
      a * sectionValue (g.val * conjugateFrame F) =
        starRingEnd ℂ (a * sectionValue (g.val * F)))
    (F : Frame ℝ n) (hF : IsLagrangian (complexMatrix F)) :
    ∃ c : ℝ, a * sectionValue (g.val * complexMatrix F) = (c : ℂ) := by
  apply Complex.conj_eq_iff_real.mp
  have hh := hreal (complexMatrix F) hF
  rw [conjugateFrame_complexMatrix] at hh
  exact hh.symm

/-- In positive dimension, section reality and individually fixed reference planes
produce a real symplectic change and a real nonzero split determinant constant.
The section identity holds for all real matrices, hence for symmetric graph charts
in particular. No real coefficient or normalization is assumed (Astra L5/M4). -/
theorem split_real_section_normal_form (hn : 0 < n) (g : symplecticGroup (Fin n) ℂ)
    (hP : conjugatePlane (firstPlane.map (planeAction g⁻¹).toLinearMap) =
      firstPlane.map (planeAction g⁻¹).toLinearMap)
    (hQ : conjugatePlane (secondPlane.map (planeAction g⁻¹).toLinearMap) =
      secondPlane.map (planeAction g⁻¹).toLinearMap)
    (a : ℂ) (ha : a ≠ 0)
    (hreal : ∀ F : Frame ℂ n, IsLagrangian F →
      a * sectionValue (g.val * conjugateFrame F) =
        starRingEnd ℂ (a * sectionValue (g.val * F))) :
    ∃ s : symplecticGroup (Fin n) ℝ, ∃ c t : ℝ, c ≠ 0 ∧ t ≠ 0 ∧
      ∀ U : Mat ℝ n,
        a * sectionValue ((g.val * (complexSymplectic s).val : Big ℂ n) *
          (fromRows (1 : Mat ℂ n) (complexMatrix U) : Frame ℂ n) : Frame ℂ n) =
            (c : ℂ) * ((U.det : ℂ) - (t : ℂ)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨s, A, B, hD⟩ := exists_real_symplectic_diagonal g hP hQ
  have hu : IsUnit (A.det * B.det) := by
    have hh := SymplecticGroup.symplectic_det (g * complexSymplectic s).property
    change IsUnit (g.val * (complexSymplectic s).val).det at hh
    rwa [hD, Matrix.det_fromBlocks_zero₂₁] at hh
  have hA := (isUnit_of_mul_isUnit_left hu).ne_zero
  have hB := (isUnit_of_mul_isUnit_right hu).ne_zero
  let F₀ : Frame ℝ n := fromRows 1 0
  let F₁ : Frame ℝ n := fromRows 0 1
  have h₀ : IsLagrangian (complexMatrix (s.val * F₀)) := by
    rw [complexMatrix_mul]
    apply lagrangian_symplectic (complexSymplectic s)
    simpa [F₀] using lagrangian_graph (0 : Mat ℂ n) Matrix.isSymm_zero
  have h₁ : IsLagrangian (complexMatrix (s.val * F₁)) := by
    rw [complexMatrix_mul]
    apply lagrangian_symplectic (complexSymplectic s)
    simpa [F₁] using (lagrangian_second : IsLagrangian (fromRows 0 (1 : Mat ℂ n)))
  obtain ⟨b, hb⟩ := rescaled_section_real_value g a hreal (s.val * F₀) h₀
  obtain ⟨c, hc⟩ := rescaled_section_real_value g a hreal (s.val * F₁) h₁
  have hβ : a * A.det = ((-b : ℝ) : ℂ) := by
    rw [complexMatrix_mul] at hb
    change a * sectionValue (g.val * ((complexSymplectic s).val * complexMatrix F₀)) =
      (b : ℂ) at hb
    rw [← Matrix.mul_assoc, hD, section_diagonal] at hb
    have hh : -(a * A.det) = (b : ℂ) := by simpa [F₀] using hb
    simpa only [neg_neg, Complex.ofReal_neg] using congrArg Neg.neg hh
  have hα : a * B.det = (c : ℂ) := by
    rw [complexMatrix_mul] at hc
    change a * sectionValue (g.val * ((complexSymplectic s).val * complexMatrix F₁)) =
      (c : ℂ) at hc
    rw [← Matrix.mul_assoc, hD, section_diagonal] at hc
    simpa [F₁] using hc
  have hc0 : c ≠ 0 := by
    intro hz
    apply mul_ne_zero ha hB
    rw [hα, hz, Complex.ofReal_zero]
  have hb0 : -b ≠ 0 := by
    intro hz
    apply mul_ne_zero ha hA
    rw [hβ, hz, Complex.ofReal_zero]
  refine ⟨s, c, -b / c, hc0, div_ne_zero hb0 hc0, ?_⟩
  intro U
  rw [hD]
  rw [section_diagonal A B (fromRows (1 : Mat ℂ n) (complexMatrix U))]
  simp only [Matrix.toRows₁_fromRows, Matrix.toRows₂_fromRows, Matrix.det_one, mul_one]
  have hdet : (complexMatrix U).det = (U.det : ℂ) :=
    (Complex.ofRealHom.map_det U).symm
  rw [hdet]
  calc
    a * (B.det * (U.det : ℂ) - A.det) =
        (c : ℂ) * (U.det : ℂ) - ((-b : ℝ) : ℂ) := by
      rw [← hα, ← hβ]
      ring
    _ = (c : ℂ) * ((U.det : ℂ) - ((-b / c : ℝ) : ℂ)) := by
      rw [Complex.ofReal_div]
      field_simp [hc0]

/-- The split real equation itself, with a derived nonzero real determinant level.
This applies to every real matrix and therefore to every real symmetric graph
(Astra L5/M4, split case only). -/
theorem split_real_section_zero_iff (hn : 0 < n) (g : symplecticGroup (Fin n) ℂ)
    (hP : conjugatePlane (firstPlane.map (planeAction g⁻¹).toLinearMap) =
      firstPlane.map (planeAction g⁻¹).toLinearMap)
    (hQ : conjugatePlane (secondPlane.map (planeAction g⁻¹).toLinearMap) =
      secondPlane.map (planeAction g⁻¹).toLinearMap)
    (a : ℂ) (ha : a ≠ 0)
    (hreal : ∀ F : Frame ℂ n, IsLagrangian F →
      a * sectionValue (g.val * conjugateFrame F) =
        starRingEnd ℂ (a * sectionValue (g.val * F))) :
    ∃ s : symplecticGroup (Fin n) ℝ, ∃ t : ℝ, t ≠ 0 ∧
      ∀ U : Mat ℝ n,
        sectionValue ((g.val * (complexSymplectic s).val : Big ℂ n) *
          (fromRows (1 : Mat ℂ n) (complexMatrix U) : Frame ℂ n) : Frame ℂ n) = 0 ↔
            U.det = t := by
  obtain ⟨s, c, t, hc, ht, h⟩ := split_real_section_normal_form hn g hP hQ a ha hreal
  refine ⟨s, t, ht, ?_⟩
  intro U
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  constructor
  · intro hz
    have hh := h U
    rw [hz, mul_zero] at hh
    exact Complex.ofReal_injective
      (sub_eq_zero.mp ((mul_eq_zero.mp hh.symm).resolve_left hc'))
  · intro he
    have hh := h U
    rw [he, sub_self, mul_zero] at hh
    exact (mul_eq_zero.mp hh).resolve_left ha

end
end IntegrableSystems.HeavenlyLattice.FKNSplitRealPair
