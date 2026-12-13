module

public import Mathlib
public import IntegrableSystems.HeavenlyLattice.FKNDetZeroSetPair

public section

/-!
# The Hermitian form of an exchanged determinant reference pair

The planes are the actual submodules in
`reference_planes_fixed_or_exchanged_of_zero_set_conjugation`. We use the
first and second column blocks of the inverse symplectic presentation.

Main results, addressing the exchanged-pair part of Astra L5/M4:

* `inverseFrames_pairing` gives the isotropic and dual pairing identities for
  these actual column frames, in every dimension.
* `conjugateFirst_factor` derives a change of frame from conjugation exchanging
  the actual planes. No pairing nondegeneracy is an input.
* `exchangedGram_isHermitian` proves that `i Lᴴ J L` is Hermitian.
* `exchangedGram_isUnit` derives its invertibility from the exchanged-plane
  equality, injectivity of the frame, and symplectic duality.

* `exists_signature_congruence` constructs a complex congruence of any
  nonsingular Hermitian matrix to a real diagonal with entries `±1`.
* `exists_normalized_exchanged_frame` applies this construction to the actual
  first inverse column block; `normalized_frame_range` and
  `normalized_frame_lagrangian` preserve its actual plane and full rank.
* `real_imag_pairings` and `exists_normalized_real_imag_pairings` derive
  isotropy of both real coordinate frames and their cross pairing
  `-diag ε / 2`, without a classification hypothesis.
* `fixed_or_exchanged_with_form` connects the form to conjugation invariance
  of the global zero set, for `n ≥ 3`.

These results close the Hermitian nondegeneracy, signature normalization, and
real/imaginary pairing steps of the exchanged-plane argument in Astra L5/M4.
The full real orbit classification remains outside the scope: extending to an
actual real symplectic equivalence, proving signature uniqueness up to ordering,
and normalizing the incidence-section phase are not proved here.
The Gram convention here is conjugate-linear in the first argument, with
`J = [0,-I; I,0]`; factors and signs must be adjusted when comparing conventions.
-/

namespace IntegrableSystems.HeavenlyLattice.FKNExchangedPairForm

open Matrix FKNGlobalDetPair FKNDetOrbitPair FKNDetPairGalois

noncomputable section

variable {n : ℕ}

-- Rectangular complex matrices also have a `CStarMatrix` presentation in
-- Mathlib. Allow definitional unfolding when matching their multiplication.
set_option backward.isDefEq.respectTransparency false

/-- First column block of the inverse presentation. -/
@[expose] def firstFrame (g : symplecticGroup (Fin n) ℂ) : Frame ℂ n :=
  g⁻¹.val * fromRows 1 0

/-- Second column block of the inverse presentation. -/
@[expose] def secondFrame (g : symplecticGroup (Fin n) ℂ) : Frame ℂ n :=
  g⁻¹.val * fromRows 0 1

/-- The first transported reference submodule. -/
@[expose] def firstReference (g : symplecticGroup (Fin n) ℂ) :
    Submodule ℂ (Ambient n) := firstPlane.map (planeAction g⁻¹).toLinearMap

/-- The second transported reference submodule. -/
@[expose] def secondReference (g : symplecticGroup (Fin n) ℂ) :
    Submodule ℂ (Ambient n) := secondPlane.map (planeAction g⁻¹).toLinearMap

/-- A column frame evaluated in product coordinates. -/
@[expose] def frameVector (F : Frame ℂ n) (x : Fin n → ℂ) : Ambient n :=
  splitCoordinates (F *ᵥ x)

/-- Evaluation of the first block is transport of the first coordinate vector. -/
theorem firstFrame_vector (g : symplecticGroup (Fin n) ℂ) (x : Fin n → ℂ) :
    frameVector (firstFrame g) x = planeAction g⁻¹ (x, 0) := by
  change splitCoordinates ((g⁻¹.val * fromRows 1 0) *ᵥ x) =
    splitCoordinates (g⁻¹.val *ᵥ splitCoordinates.symm (x, 0))
  simp only [← Matrix.mulVec_mulVec, Matrix.fromRows_mulVec,
    Matrix.one_mulVec, Matrix.zero_mulVec]
  rfl

/-- Evaluation of the second block is transport of the second coordinate vector. -/
theorem secondFrame_vector (g : symplecticGroup (Fin n) ℂ) (x : Fin n → ℂ) :
    frameVector (secondFrame g) x = planeAction g⁻¹ (0, x) := by
  change splitCoordinates ((g⁻¹.val * fromRows 0 1) *ᵥ x) =
    splitCoordinates (g⁻¹.val *ᵥ splitCoordinates.symm (0, x))
  simp only [← Matrix.mulVec_mulVec, Matrix.fromRows_mulVec,
    Matrix.one_mulVec, Matrix.zero_mulVec]
  rfl

/-- Its image is the actual first transported reference plane. -/
theorem firstFrame_range (g : symplecticGroup (Fin n) ℂ) :
    Set.range (frameVector (firstFrame g)) = (firstReference g : Set (Ambient n)) := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨(x, 0), by simp, (firstFrame_vector g x).symm⟩
  · rintro ⟨⟨x, y⟩, hxy, rfl⟩
    have hy : y = 0 := (mem_firstPlane (x, y)).1 hxy
    subst y
    exact ⟨x, firstFrame_vector g x⟩

/-- The second block spans precisely the other transported reference plane. -/
theorem secondFrame_range (g : symplecticGroup (Fin n) ℂ) :
    Set.range (frameVector (secondFrame g)) = (secondReference g : Set (Ambient n)) := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨(0, x), by simp, (secondFrame_vector g x).symm⟩
  · rintro ⟨⟨x, y⟩, hxy, rfl⟩
    have hx : x = 0 := (mem_secondPlane (x, y)).1 hxy
    subst x
    exact ⟨y, secondFrame_vector g y⟩

/-- The actual inverse blocks are isotropic and symplectically dual.
The lower-left cross pairing is `+1` for Mathlib's convention for `J`. -/
theorem inverseFrames_pairing (g : symplecticGroup (Fin n) ℂ) :
    (firstFrame g).transpose * J (Fin n) ℂ * firstFrame g = 0 ∧
    (secondFrame g).transpose * J (Fin n) ℂ * secondFrame g = 0 ∧
    (secondFrame g).transpose * J (Fin n) ℂ * firstFrame g = 1 := by
  have hg := SymplecticGroup.mem_iff'.mp g⁻¹.property
  have hh (A B : Frame ℂ n) :
      (g⁻¹.val * A).transpose * J (Fin n) ℂ * (g⁻¹.val * B) =
        A.transpose * J (Fin n) ℂ * B := by
    rw [Matrix.transpose_mul]
    calc
      A.transpose * g⁻¹.val.transpose * J (Fin n) ℂ * (g⁻¹.val * B) =
          A.transpose * (g⁻¹.val.transpose * J (Fin n) ℂ * g⁻¹.val) * B := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hg]
  simp only [firstFrame, secondFrame, hh]
  simp [Matrix.J, Matrix.transpose_fromRows, Matrix.fromCols_mul_fromBlocks,
    Matrix.fromCols_mul_fromRows]

/-- The first columns are an injective isotropic frame. -/
theorem firstFrame_lagrangian (g : symplecticGroup (Fin n) ℂ) :
    IsLagrangian (firstFrame g) :=
  lagrangian_symplectic g⁻¹ _ (lagrangian_graph 0 Matrix.isSymm_zero)

/-- Conjugation of frame evaluation agrees with conjugation of vectors. -/
theorem conjugate_frameVector (F : Frame ℂ n) (x : Fin n → ℂ) :
    frameVector (conjugateFrame F) (fun i ↦ starRingEnd ℂ (x i)) =
      conjugateVector (frameVector F x) := by
  ext i <;>
    simp [frameVector, splitCoordinates, conjugateFrame, conjugateMatrix,
      conjugateVector, Matrix.mulVec, dotProduct, map_sum, map_mul]

/-- Every column of the conjugate first frame belongs to the second actual plane. -/
theorem conjugateFirst_mem (g : symplecticGroup (Fin n) ℂ)
    (hex : conjugatePlane (firstReference g) = secondReference g)
    (x : Fin n → ℂ) :
    frameVector (conjugateFrame (firstFrame g)) x ∈ secondReference g := by
  rw [← hex]
  change conjugateVector (frameVector (conjugateFrame (firstFrame g)) x) ∈
    firstReference g
  have he := conjugate_frameVector (conjugateFrame (firstFrame g)) x
  rw [conjugateFrame_involutive] at he
  rw [← he]
  exact (firstFrame_range g).subset (Set.mem_range_self _)

/-- Coordinates of the conjugate first frame in the second frame. -/
@[expose] def exchangeCoordinates (g : symplecticGroup (Fin n) ℂ) : Mat ℂ n :=
  (g.val * conjugateFrame (firstFrame g)).toRows₂

/-- Exchanging the actual planes forces the first relative block to vanish. -/
theorem conjugateFirst_relative (g : symplecticGroup (Fin n) ℂ)
    (hex : conjugatePlane (firstReference g) = secondReference g) :
    g.val * conjugateFrame (firstFrame g) = fromRows 0 (exchangeCoordinates g) := by
  have hz : (g.val * conjugateFrame (firstFrame g)).toRows₁ = 0 := by
    ext i j
    have hm := conjugateFirst_mem g hex (Pi.single j 1)
    obtain ⟨v, hv, he⟩ := hm
    have hv₀ : v.1 = 0 := (mem_secondPlane v).1 hv
    change planeAction g⁻¹ v =
      frameVector (conjugateFrame (firstFrame g)) (Pi.single j 1) at he
    have he' := congrArg (planeAction g) he
    have hi := planeAction_mul g g⁻¹ v
    have hid : planeAction (1 : symplecticGroup (Fin n) ℂ) v = v := by
      simp [planeAction, ambientEquiv]
    rw [← hi, mul_inv_cancel, hid] at he'
    have hzero := congrArg (fun z : Ambient n ↦ z.1 i) he'
    rw [hv₀] at hzero
    simpa [frameVector, planeAction, splitCoordinates, ambientEquiv,
      Matrix.mulVec_mulVec, Matrix.mulVec_single_one, Matrix.mul_apply, Matrix.mulVec, dotProduct] using hzero.symm
  rw [← Matrix.fromRows_toRows (g.val * conjugateFrame (firstFrame g)), hz]
  rfl

/-- Factorization through the actual second frame, derived from plane exchange. -/
theorem conjugateFirst_factor (g : symplecticGroup (Fin n) ℂ)
    (hex : conjugatePlane (firstReference g) = secondReference g) :
    conjugateFrame (firstFrame g) = secondFrame g * exchangeCoordinates g := by
  have hi : g⁻¹.val * g.val = 1 := congrArg Subtype.val (inv_mul_cancel g)
  have hh := congrArg (fun M : Frame ℂ n ↦ g⁻¹.val * M) (conjugateFirst_relative g hex)
  rw [← Matrix.mul_assoc, hi, Matrix.one_mul] at hh
  rw [hh, secondFrame, Matrix.mul_assoc, Matrix.fromRows_mul]
  simp

/-- The coordinate matrix is nonsingular because the conjugate frame is injective. -/
theorem exchangeCoordinates_isUnit (g : symplecticGroup (Fin n) ℂ)
    (hex : conjugatePlane (firstReference g) = secondReference g) :
    IsUnit (exchangeCoordinates g) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y hxy
  have hF := (conjugateFrame_lagrangian _ (firstFrame_lagrangian g)).1
  apply hF
  rw [conjugateFirst_factor g hex]
  simp only [← Matrix.mulVec_mulVec, hxy]

/-- The complex Hermitian Gram matrix of a rectangular frame. -/
@[expose] def hermitianGram (L : Frame ℂ n) : Mat ℂ n :=
  Complex.I • (L.conjTranspose * J (Fin n) ℂ * L)

/-- The Gram matrix associated to the inverse presentation's first block. -/
@[expose] def exchangedGram (g : symplecticGroup (Fin n) ℂ) : Mat ℂ n :=
  hermitianGram (firstFrame g)

/-- The standard alternating matrix is skew Hermitian over the complex numbers. -/
theorem J_conjTranspose : (J (Fin n) ℂ).conjTranspose = -J (Fin n) ℂ := by
  simp [Matrix.J, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_neg]

/-- Multiplication by `i` turns the skew Hermitian Gram matrix into a Hermitian one.
This needs no isotropy or nondegeneracy assumption on the rectangular frame. -/
theorem hermitianGram_isHermitian (L : Frame ℂ n) : (hermitianGram L).IsHermitian := by
  change (hermitianGram L).conjTranspose = hermitianGram L
  simp [hermitianGram, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
    J_conjTranspose, Matrix.mul_assoc]

/-- Hermiticity holds before imposing the exchanged-plane hypothesis. -/
theorem exchangedGram_isHermitian (g : symplecticGroup (Fin n) ℂ) :
    (exchangedGram g).IsHermitian := hermitianGram_isHermitian _

/-- Symplectic duality identifies the cross Gram matrix with the transpose of
an actual, derived change of coordinates. -/
theorem exchangedGram_eq (g : symplecticGroup (Fin n) ℂ)
    (hex : conjugatePlane (firstReference g) = secondReference g) :
    exchangedGram g = Complex.I • (exchangeCoordinates g).transpose := by
  have hc : (firstFrame g).conjTranspose =
      (conjugateFrame (firstFrame g)).transpose := rfl
  rw [exchangedGram, hermitianGram, hc, conjugateFirst_factor g hex,
    Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc,
    ← Matrix.mul_assoc (secondFrame g).transpose,
    (inverseFrames_pairing g).2.2, Matrix.mul_one]

/-- Invertibility is derived from plane exchange and symplecticity. -/
theorem exchangedGram_isUnit (g : symplecticGroup (Fin n) ℂ)
    (hex : conjugatePlane (firstReference g) = secondReference g) :
    IsUnit (exchangedGram g) := by
  rw [exchangedGram_eq g hex]
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_smul, Matrix.det_transpose]
  exact ((isUnit_iff_ne_zero.mpr Complex.I_ne_zero).pow _).mul
    ((Matrix.isUnit_iff_isUnit_det _).mp (exchangeCoordinates_isUnit g hex))

/-- Positive real rescaling used to normalize a nonzero Hermitian eigenvalue. -/
@[expose] def spectralScale (t : ℝ) : ℝ := (Real.sqrt |t|)⁻¹

/-- The rescaling is nonsingular for every nonzero eigenvalue. -/
theorem spectralScale_ne_zero (t : ℝ) (ht : t ≠ 0) : spectralScale t ≠ 0 := by
  exact inv_ne_zero (ne_of_gt (Real.sqrt_pos.mpr (abs_pos.mpr ht)))

/-- A real eigenvalue is rescaled to its actual sign. -/
theorem spectralScale_normalize (t : ℝ) (ht : t ≠ 0) :
    spectralScale t * t * spectralScale t = if 0 < t then 1 else -1 := by
  have hs : Real.sqrt |t| ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (abs_pos.mpr ht))
  calc
    spectralScale t * t * spectralScale t = t / (Real.sqrt |t|) ^ 2 := by
      unfold spectralScale
      field_simp
    _ = t / |t| := by rw [Real.sq_sqrt (abs_nonneg t)]
    _ = _ := by
      split_ifs with h
      · simp [abs_of_pos h, ht]
      · have hn : t < 0 := lt_of_le_of_ne (le_of_not_gt h) ht
        simp [abs_of_neg hn, ht]

/-- Every nonsingular complex Hermitian matrix has a complex congruence to a
real diagonal matrix whose entries are exactly `+1` or `-1`.
Both the congruence and the signs are constructed by spectral decomposition. -/
theorem exists_signature_congruence (A : Mat ℂ n) (hA : A.IsHermitian)
    (hu : IsUnit A) :
    ∃ (S : Mat ℂ n) (ε : Fin n → ℝ), IsUnit S ∧
      (∀ i, ε i = 1 ∨ ε i = -1) ∧
      S.conjTranspose * A * S = diagonal (fun i ↦ (ε i : ℂ)) := by
  let ev := hA.eigenvalues
  let U : Mat ℂ n := hA.eigenvectorUnitary
  let d : Fin n → ℂ := fun i ↦ (spectralScale (ev i) : ℂ)
  have hev (i : Fin n) : ev i ≠ 0 := by
    intro hi
    have hz : A.det = 0 := by
      rw [hA.det_eq_prod_eigenvalues]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by change (ev i : ℂ) = 0; rw [hi]; rfl)
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero hz
  have hd (i : Fin n) : d i ≠ 0 := by
    change (spectralScale (ev i) : ℂ) ≠ 0
    exact_mod_cast spectralScale_ne_zero (ev i) (hev i)
  have hD : IsUnit (diagonal d) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ ↦ hd i)
  have hU : IsUnit U := Unitary.isUnit_coe
  have hdiag : U.conjTranspose * A * U = diagonal (fun i ↦ (ev i : ℂ)) := by
    simpa only [Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def, RCLike.ofReal_eq_complex_ofReal, U, ev] using
      hA.conjStarAlgAut_star_eigenvectorUnitary
  refine ⟨U * diagonal d, fun i ↦ if 0 < ev i then 1 else -1,
    hU.mul hD, fun i ↦ ?_, ?_⟩
  · dsimp only
    split_ifs <;> simp
  · calc
      (U * diagonal d).conjTranspose * A * (U * diagonal d) =
          (diagonal d).conjTranspose * (U.conjTranspose * A * U) * diagonal d := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = diagonal (fun i ↦ ((if 0 < ev i then 1 else -1 : ℝ) : ℂ)) := by
        rw [hdiag, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
          Matrix.diagonal_mul_diagonal]
        congr 1
        funext i
        have he := congrArg Complex.ofReal (spectralScale_normalize (ev i) (hev i))
        simpa [d] using he

/-- Changing the column basis changes the Hermitian Gram matrix by congruence. -/
theorem hermitianGram_mul (L : Frame ℂ n) (S : Mat ℂ n) :
    hermitianGram (L * S) = S.conjTranspose * hermitianGram L * S := by
  simp only [hermitianGram, Matrix.conjTranspose_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_assoc]

/-- The exchanged pair admits an actual normalized column frame, obtained by
an invertible change of the first inverse column block. -/
theorem exists_normalized_exchanged_frame (g : symplecticGroup (Fin n) ℂ)
    (hex : conjugatePlane (firstReference g) = secondReference g) :
    ∃ (S : Mat ℂ n) (ε : Fin n → ℝ), IsUnit S ∧
      (∀ i, ε i = 1 ∨ ε i = -1) ∧
      hermitianGram (firstFrame g * S) = diagonal (fun i ↦ (ε i : ℂ)) := by
  obtain ⟨S, ε, hS, hε, he⟩ := exists_signature_congruence (exchangedGram g)
    (exchangedGram_isHermitian g) (exchangedGram_isUnit g hex)
  exact ⟨S, ε, hS, hε, by rw [hermitianGram_mul]; exact he⟩

/-- Entrywise complexification of a real matrix. -/
@[expose] def complexify {ι κ : Type*} (A : Matrix ι κ ℝ) : Matrix ι κ ℂ :=
  A.map Complex.ofRealHom

/-- Taking real and imaginary parts gives real column frames. -/
@[expose] def realFrame (L : Frame ℂ n) : Frame ℝ n := L.map Complex.re

/-- Imaginary coordinates of the complex column frame. -/
@[expose] def imagFrame (L : Frame ℂ n) : Frame ℝ n := L.map Complex.im

/-- Complexification is injective, including for rectangular frames. -/
theorem complexify_injective {ι κ : Type*} :
    Function.Injective (complexify : Matrix ι κ ℝ → Matrix ι κ ℂ) := by
  intro A B h
  ext i j
  exact Complex.ofReal_injective (congrFun (congrFun h i) j)

/-- The real part is the conjugation projector. -/
theorem realFrame_eq (L : Frame ℂ n) :
    complexify (realFrame L) = (1 / 2 : ℂ) • (L + conjugateFrame L) := by
  ext i j
  simp [complexify, realFrame, conjugateFrame, conjugateMatrix,
    Complex.re_eq_add_conj, div_eq_mul_inv, mul_comm]

/-- The imaginary part is the complementary conjugation projector. -/
theorem imagFrame_eq (L : Frame ℂ n) :
    complexify (imagFrame L) = (-Complex.I / 2) • (L - conjugateFrame L) := by
  ext i j
  apply Complex.ext <;>
    simp [complexify, imagFrame, conjugateFrame, conjugateMatrix, Complex.mul_re,
      Complex.mul_im]
  ring

/-- Complexification preserves the standard real symplectic pairing. -/
theorem complexify_pairing (A B : Frame ℝ n) :
    complexify (A.transpose * J (Fin n) ℝ * B) =
      (complexify A).transpose * J (Fin n) ℂ * complexify B := by
  simp only [complexify, Matrix.map_mul, Matrix.transpose_map, Matrix.map_J]

/-- Isotropy and a real diagonal Hermitian Gram matrix determine all the
symplectic pairings of the real and imaginary coordinate frames.
For the convention `i Lᴴ J L = diag ε`, the cross pairing is `-diag ε / 2`. -/
theorem real_imag_pairings (L : Frame ℂ n) (ε : Fin n → ℝ)
    (hiso : L.transpose * J (Fin n) ℂ * L = 0)
    (hgram : hermitianGram L = diagonal (fun i ↦ (ε i : ℂ))) :
    (realFrame L).transpose * J (Fin n) ℝ * realFrame L = 0 ∧
    (imagFrame L).transpose * J (Fin n) ℝ * imagFrame L = 0 ∧
    (realFrame L).transpose * J (Fin n) ℝ * imagFrame L =
      (-1 / 2 : ℝ) • diagonal ε := by
  let C := conjugateFrame L
  let D : Mat ℂ n := diagonal (fun i ↦ (ε i : ℂ))
  have hCC : C.transpose * J (Fin n) ℂ * C = 0 := by
    have hh := congrArg conjugateMatrix hiso
    simpa [C, conjugateMatrix, conjugateFrame, Matrix.map_mul,
      Matrix.transpose_map, Matrix.map_J] using hh
  have hCL : C.transpose * J (Fin n) ℂ * L = -Complex.I • D := by
    have hh := congrArg (fun M : Mat ℂ n ↦ -Complex.I • M) hgram
    have hc : L.conjTranspose = C.transpose := rfl
    simpa [hermitianGram, smul_smul, hc, D] using hh
  have hLC : L.transpose * J (Fin n) ℂ * C = Complex.I • D := by
    have hh := congrArg Matrix.transpose hCL
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.J_transpose,
      Matrix.mul_neg, Matrix.neg_mul, Matrix.transpose_smul, D,
      Matrix.diagonal_transpose] at hh
    exact neg_injective (by simpa [Matrix.mul_assoc] using hh)
  have hXX : (complexify (realFrame L)).transpose * J (Fin n) ℂ *
      complexify (realFrame L) = 0 := by
    rw [realFrame_eq]
    simp [Matrix.transpose_smul, Matrix.transpose_add, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, hiso, hCC, hCL, hLC, C]
  have hYY : (complexify (imagFrame L)).transpose * J (Fin n) ℂ *
      complexify (imagFrame L) = 0 := by
    rw [imagFrame_eq]
    change ((-Complex.I / 2) • (L - C)).transpose * J (Fin n) ℂ *
      ((-Complex.I / 2) • (L - C)) = 0
    simp [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, hiso, hCC, hCL, hLC]
  have hXY : (complexify (realFrame L)).transpose * J (Fin n) ℂ *
      complexify (imagFrame L) = (-1 / 2 : ℂ) • D := by
    rw [realFrame_eq, imagFrame_eq]
    simp only [Matrix.transpose_smul, Matrix.transpose_add, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.add_mul, Matrix.mul_sub, hiso, hCC, hCL, hLC, C]
    match_scalars
    ring_nf
    norm_num [Complex.I_sq]
  refine ⟨complexify_injective ?_, complexify_injective ?_, complexify_injective ?_⟩
  · rw [complexify_pairing]
    convert hXX using 1
    ext i j
    simp [complexify]
  · rw [complexify_pairing]
    convert hYY using 1
    ext i j
    simp [complexify]
  · rw [complexify_pairing, hXY]
    ext i j
    by_cases hij : i = j <;> simp [complexify, D, hij]

/-- Every column change preserves isotropy of the inverse first block. -/
theorem normalized_frame_isotropic (g : symplecticGroup (Fin n) ℂ) (S : Mat ℂ n) :
    (firstFrame g * S).transpose * J (Fin n) ℂ * (firstFrame g * S) = 0 := by
  rw [Matrix.transpose_mul]
  calc
    S.transpose * (firstFrame g).transpose * J (Fin n) ℂ * (firstFrame g * S) =
        S.transpose * ((firstFrame g).transpose * J (Fin n) ℂ * firstFrame g) * S := by
      simp only [Matrix.mul_assoc]
    _ = 0 := by rw [(inverseFrames_pairing g).1]; simp

/-- The constructed normalized exchanged frame has the stated real pairing
relations. The signs and the change of frame are existential conclusions. -/
theorem exists_normalized_real_imag_pairings (g : symplecticGroup (Fin n) ℂ)
    (hex : conjugatePlane (firstReference g) = secondReference g) :
    ∃ (S : Mat ℂ n) (ε : Fin n → ℝ), IsUnit S ∧
      (∀ i, ε i = 1 ∨ ε i = -1) ∧
      hermitianGram (firstFrame g * S) = diagonal (fun i ↦ (ε i : ℂ)) ∧
      (realFrame (firstFrame g * S)).transpose * J (Fin n) ℝ *
        realFrame (firstFrame g * S) = 0 ∧
      (imagFrame (firstFrame g * S)).transpose * J (Fin n) ℝ *
        imagFrame (firstFrame g * S) = 0 ∧
      (realFrame (firstFrame g * S)).transpose * J (Fin n) ℝ *
        imagFrame (firstFrame g * S) = (-1 / 2 : ℝ) • diagonal ε := by
  obtain ⟨S, ε, hS, hε, hgram⟩ := exists_normalized_exchanged_frame g hex
  exact ⟨S, ε, hS, hε, hgram,
    real_imag_pairings _ ε (normalized_frame_isotropic g S) hgram⟩

/-- An invertible column change preserves the actual submodule spanned by a frame. -/
theorem frame_range_mul (L : Frame ℂ n) (S : Mat ℂ n) (hS : IsUnit S) :
    Set.range (frameVector (L * S)) = Set.range (frameVector L) := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨S *ᵥ x, ?_⟩
    simp only [frameVector, Matrix.mulVec_mulVec]
  · rintro ⟨y, rfl⟩
    obtain ⟨x, hx⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr hS) y
    refine ⟨x, ?_⟩
    simp only [frameVector, ← Matrix.mulVec_mulVec, hx]

/-- The normalized frame spans the original reference submodule, rather than
an abstract Hermitian vector space unrelated to the presentation. -/
theorem normalized_frame_range (g : symplecticGroup (Fin n) ℂ)
    (S : Mat ℂ n) (hS : IsUnit S) :
    Set.range (frameVector (firstFrame g * S)) =
      (firstReference g : Set (Ambient n)) := by
  rw [frame_range_mul _ S hS, firstFrame_range]

/-- Column changes by units preserve the full-rank Lagrangian frame condition. -/
theorem normalized_frame_lagrangian (g : symplecticGroup (Fin n) ℂ)
    (S : Mat ℂ n) (hS : IsUnit S) : IsLagrangian (firstFrame g * S) := by
  refine ⟨?_, normalized_frame_isotropic g S⟩
  intro x y hxy
  apply Matrix.mulVec_injective_iff_isUnit.mpr hS
  apply (firstFrame_lagrangian g).1
  simpa only [Matrix.mulVec_mulVec] using hxy

/-- The zero-set conjugation theorem leads either to a fixed real pair, or to
an exchanged actual pair with a nonsingular Hermitian Gram matrix. -/
theorem fixed_or_exchanged_with_form (hn : 3 ≤ n)
    (g : symplecticGroup (Fin n) ℂ)
    (hzero : ∀ F : Frame ℂ n, IsLagrangian F →
      (sectionValue (g.val * conjugateFrame F) = 0 ↔ sectionValue (g.val * F) = 0)) :
    (conjugatePlane (firstReference g) = firstReference g ∧
      conjugatePlane (secondReference g) = secondReference g) ∨
    (conjugatePlane (firstReference g) = secondReference g ∧
      conjugatePlane (secondReference g) = firstReference g ∧
      (exchangedGram g).IsHermitian ∧ IsUnit (exchangedGram g)) := by
  rcases FKNDetZeroSetPair.reference_planes_fixed_or_exchanged_of_zero_set_conjugation
    hn g hzero with hfixed | hex
  · exact Or.inl hfixed
  · exact Or.inr ⟨hex.1, hex.2, exchangedGram_isHermitian g,
      exchangedGram_isUnit g hex.1⟩

end

end IntegrableSystems.HeavenlyLattice.FKNExchangedPairForm
