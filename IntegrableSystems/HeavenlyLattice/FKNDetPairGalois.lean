module

public import Mathlib
public import IntegrableSystems.HeavenlyLattice.FKNGlobalDetPair

public section

/-!
# Conjugation descent of the determinant reference pair

Conjugation acts entrywise on symplectic matrices, Lagrangian frames, vectors,
and actual complex submodules. The reality input is one nonzero scalar making
conjugate section evaluations proportional on every conjugate Lagrangian frame.

Main results (Astra L5/M4, determinant-pair part only):

* `conjugateSymplectic_inv`, `conjugateFrame_lagrangian`, and
  `sectionValue_conjugateFrame` expose the conjugation operations for later
  assembly of section and zero-set arguments.
* `conjugatePlane_pairImage` identifies conjugation of the actual reference
  submodules with the pair of the entrywise conjugate symplectic matrix.
* `reference_pair_conjugation_stable` derives Galois stability from section
  reality, using `presentation_pair_unique`, for every `n ≥ 3`.
* `reference_planes_fixed_or_exchanged` gives the two ordered possibilities.
* `real_imaginary_parts_mem` and `fixed_plane_complex_span_realVectors` prove
  that any conjugation-fixed complex subspace is the complex span of its
  real vectors, by taking real and imaginary parts (elementary descent in L5/M4).

The hypothesis concerns actual sections on all Lagrangian frames. Deriving
section proportionality from equality of zero sets, and classification by real
symplectic normal forms, remain outside this module's scope.
-/

namespace IntegrableSystems.HeavenlyLattice.FKNDetPairGalois

open Matrix FKNGlobalDetPair FKNDetOrbitPair

noncomputable section

variable {n : ℕ}

abbrev Ambient (n : ℕ) := (Fin n → ℂ) × (Fin n → ℂ)

/-- Entrywise complex conjugation of a rectangular matrix. -/
@[expose] def conjugateMatrix {ι κ : Type*} (M : Matrix ι κ ℂ) : Matrix ι κ ℂ :=
  M.map (starRingEnd ℂ)

@[simp] theorem conjugateMatrix_involutive {ι κ : Type*} (M : Matrix ι κ ℂ) :
    conjugateMatrix (conjugateMatrix M) = M := by
  ext i j
  simp [conjugateMatrix]

/-- Entrywise conjugation is multiplicative, including rectangular products. -/
theorem conjugateMatrix_mul {ι κ τ : Type*} [Fintype κ]
    (M : Matrix ι κ ℂ) (N : Matrix κ τ ℂ) :
    conjugateMatrix (M * N) = conjugateMatrix M * conjugateMatrix N := by
  exact Matrix.map_mul

/-- Entrywise conjugation of a symplectic map is again symplectic. -/
@[expose] def conjugateSymplectic (g : symplecticGroup (Fin n) ℂ) :
    symplecticGroup (Fin n) ℂ :=
  ⟨conjugateMatrix g.val, SymplecticGroup.map_mem g.property (starRingEnd ℂ)⟩

@[simp] theorem conjugateSymplectic_val (g : symplecticGroup (Fin n) ℂ) :
    (conjugateSymplectic g).val = conjugateMatrix g.val := rfl

@[simp] theorem conjugateSymplectic_involutive (g : symplecticGroup (Fin n) ℂ) :
    conjugateSymplectic (conjugateSymplectic g) = g := by
  apply Subtype.ext
  exact conjugateMatrix_involutive g.val

/-- Conjugation commutes with composition of symplectic maps. -/
theorem conjugateSymplectic_mul (g h : symplecticGroup (Fin n) ℂ) :
    conjugateSymplectic (g * h) = conjugateSymplectic g * conjugateSymplectic h := by
  apply Subtype.ext
  exact conjugateMatrix_mul g.val h.val

@[simp] theorem conjugateSymplectic_one :
    conjugateSymplectic (1 : symplecticGroup (Fin n) ℂ) = 1 := by
  apply Subtype.ext
  ext i j
  simp [conjugateMatrix, Matrix.one_apply]

/-- Conjugation commutes with inversion, so also with pullback reference pairs. -/
theorem conjugateSymplectic_inv (g : symplecticGroup (Fin n) ℂ) :
    conjugateSymplectic g⁻¹ = (conjugateSymplectic g)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← conjugateSymplectic_mul, inv_mul_cancel, conjugateSymplectic_one]

/-- Entrywise conjugation of a column frame. -/
@[expose] def conjugateFrame (F : Frame ℂ n) : Frame ℂ n := conjugateMatrix F

@[simp] theorem conjugateFrame_involutive (F : Frame ℂ n) :
    conjugateFrame (conjugateFrame F) = F := conjugateMatrix_involutive F

/-- Conjugation intertwines the actual action on frames. -/
theorem conjugateFrame_action (g : symplecticGroup (Fin n) ℂ) (F : Frame ℂ n) :
    conjugateFrame (g.val * F) = (conjugateSymplectic g).val * conjugateFrame F :=
  conjugateMatrix_mul g.val F

/-- The determinant section has real coefficients on all column frames. -/
theorem sectionValue_conjugateFrame (F : Frame ℂ n) :
    sectionValue (conjugateFrame F) = starRingEnd ℂ (sectionValue F) := by
  change (F.toRows₂.map (starRingEnd ℂ)).det -
    (F.toRows₁.map (starRingEnd ℂ)).det = _
  simp only [← RingHom.mapMatrix_apply, ← RingHom.map_det]
  exact (map_sub (starRingEnd ℂ) _ _).symm

theorem conjugateFrame_lagrangian (F : Frame ℂ n) (hF : IsLagrangian F) :
    IsLagrangian (conjugateFrame F) := by
  constructor
  · intro x y hxy
    have hh := congrArg (fun v ↦ fun i ↦ starRingEnd ℂ (v i)) hxy
    have he : (fun i ↦ starRingEnd ℂ (x i)) = (fun i ↦ starRingEnd ℂ (y i)) :=
      hF.1 (by
        ext i
        simpa [conjugateFrame, conjugateMatrix, Matrix.mulVec, dotProduct,
          map_sum, map_mul] using congrFun hh i)
    simpa using congrArg (fun v ↦ fun i ↦ starRingEnd ℂ (v i)) he
  · have hh := congrArg conjugateMatrix hF.2
    simpa [conjugateFrame, conjugateMatrix, Matrix.map_mul, Matrix.transpose_map,
      Matrix.J, Matrix.fromBlocks_map, Matrix.map_neg] using hh

/-- Conjugating the coefficients of a pullback is evaluation at the conjugate map. -/
theorem conjugate_pullback_section (g : symplecticGroup (Fin n) ℂ) (F : Frame ℂ n) :
    starRingEnd ℂ (sectionValue (g.val * conjugateFrame F)) =
      sectionValue ((conjugateSymplectic g).val * F) := by
  rw [← sectionValue_conjugateFrame, conjugateFrame_action, conjugateFrame_involutive]

/-- Coordinatewise conjugation in the standard/dual product coordinates. -/
@[expose] def conjugateVector (z : Ambient n) : Ambient n :=
  ((fun i ↦ starRingEnd ℂ (z.1 i)), fun i ↦ starRingEnd ℂ (z.2 i))

@[simp] theorem conjugateVector_involutive (z : Ambient n) :
    conjugateVector (conjugateVector z) = z := by
  ext i <;> simp [conjugateVector]

@[simp] theorem conjugateVector_zero : conjugateVector (0 : Ambient n) = 0 := by
  ext i <;> simp [conjugateVector]

theorem conjugateVector_add (z w : Ambient n) :
    conjugateVector (z + w) = conjugateVector z + conjugateVector w := by
  ext i <;> simp [conjugateVector]

/-- The conjugation action is semilinear for the actual scalar conjugation. -/
theorem conjugateVector_smul (a : ℂ) (z : Ambient n) :
    conjugateVector (a • z) = starRingEnd ℂ a • conjugateVector z := by
  ext i <;> simp [conjugateVector]

/-- The conjugate subspace, defined by conjugation of its actual vectors. -/
@[expose] def conjugatePlane (W : Submodule ℂ (Ambient n)) : Submodule ℂ (Ambient n) where
  carrier := {z | conjugateVector z ∈ W}
  zero_mem' := by simp
  add_mem' := by
    intro z w hz hw
    change conjugateVector (z + w) ∈ W
    rw [conjugateVector_add]
    exact W.add_mem hz hw
  smul_mem' := by
    intro a z hz
    change conjugateVector (a • z) ∈ W
    rw [conjugateVector_smul]
    exact W.smul_mem (starRingEnd ℂ a) hz

@[simp] theorem mem_conjugatePlane (W : Submodule ℂ (Ambient n)) (z : Ambient n) :
    z ∈ conjugatePlane W ↔ conjugateVector z ∈ W := Iff.rfl

@[simp] theorem conjugatePlane_involutive (W : Submodule ℂ (Ambient n)) :
    conjugatePlane (conjugatePlane W) = W := by
  ext z
  simp

/-- Subspace conjugation agrees with the set image under vector conjugation. -/
theorem conjugatePlane_coe (W : Submodule ℂ (Ambient n)) :
    (conjugatePlane W : Set (Ambient n)) = conjugateVector '' (W : Set (Ambient n)) := by
  ext z
  constructor
  · intro hz
    exact ⟨conjugateVector z, hz, conjugateVector_involutive z⟩
  · rintro ⟨w, hw, rfl⟩
    simpa using hw

/-- The conjugate symplectic map acts on the conjugate ambient vectors. -/
theorem conjugateVector_planeAction (g : symplecticGroup (Fin n) ℂ) (z : Ambient n) :
    conjugateVector (planeAction g z) =
      planeAction (conjugateSymplectic g) (conjugateVector z) := by
  have h₁ (w : Ambient n) (i : Fin n) :
      (LinearEquiv.sumArrowLequivProdArrow (Fin n) (Fin n) ℂ ℂ).symm w
        (Sum.inl i) = w.1 i := rfl
  have h₂ (w : Ambient n) (i : Fin n) :
      (LinearEquiv.sumArrowLequivProdArrow (Fin n) (Fin n) ℂ ℂ).symm w
        (Sum.inr i) = w.2 i := rfl
  ext i <;>
    simp [planeAction, splitCoordinates, ambientEquiv, conjugateVector,
      conjugateSymplectic, conjugateMatrix, Matrix.mulVec, dotProduct,
      map_sum, map_mul, Fintype.sum_sum_type, h₁, h₂]

/-- Conjugation of transported submodules is transport by the conjugate map. -/
theorem conjugatePlane_map (g : symplecticGroup (Fin n) ℂ)
    (W : Submodule ℂ (Ambient n)) :
    conjugatePlane (W.map (planeAction g).toLinearMap) =
      (conjugatePlane W).map (planeAction (conjugateSymplectic g)).toLinearMap := by
  ext z
  change (conjugateVector z ∈ W.map (planeAction g).toLinearMap) ↔ _
  constructor
  · rintro ⟨w, hw, he⟩
    refine ⟨conjugateVector w, by simpa using hw, ?_⟩
    change planeAction g w = conjugateVector z at he
    have hh := congrArg conjugateVector he
    rw [conjugateVector_planeAction, conjugateVector_involutive] at hh
    exact hh
  · rintro ⟨w, hw, he⟩
    refine ⟨conjugateVector w, hw, ?_⟩
    change planeAction (conjugateSymplectic g) w = z at he
    change planeAction g (conjugateVector w) = conjugateVector z
    rw [← he, conjugateVector_planeAction, conjugateSymplectic_involutive]

@[simp] theorem conjugatePlane_firstPlane :
    conjugatePlane (firstPlane : Submodule ℂ (Ambient n)) = firstPlane := by
  ext z
  simp [conjugateVector, funext_iff]

@[simp] theorem conjugatePlane_secondPlane :
    conjugatePlane (secondPlane : Submodule ℂ (Ambient n)) = secondPlane := by
  ext z
  simp [conjugateVector, funext_iff]

/-- Conjugation on the actual unordered pair of transported submodules. -/
theorem conjugatePlane_pairImage (g : symplecticGroup (Fin n) ℂ) :
    conjugatePlane '' pairImage g = pairImage (conjugateSymplectic g) := by
  simp only [pairImage, Set.image_pair, conjugatePlane_map,
    conjugatePlane_firstPlane, conjugatePlane_secondPlane]

/-- Projective reality on conjugate frames implies proportionality of the two
actual pullback presentations. The scalar is independent of the frame. -/
theorem reality_implies_proportional (g : symplecticGroup (Fin n) ℂ)
    (a : ℂ) (ha : a ≠ 0)
    (hreal : ∀ F : Frame ℂ n, IsLagrangian F →
      a * sectionValue (g.val * conjugateFrame F) =
        starRingEnd ℂ (a * sectionValue (g.val * F))) :
    ∀ F : Frame ℂ n, IsLagrangian F →
      sectionValue (g.val * F) =
        (starRingEnd ℂ a / a) * sectionValue ((conjugateSymplectic g).val * F) := by
  intro F hF
  have hh := hreal (conjugateFrame F) (conjugateFrame_lagrangian F hF)
  rw [conjugateFrame_involutive, map_mul, conjugate_pullback_section] at hh
  apply (mul_left_cancel₀ ha)
  calc
    a * sectionValue (g.val * F) =
        starRingEnd ℂ a * sectionValue ((conjugateSymplectic g).val * F) := hh
    _ = a * ((starRingEnd ℂ a / a) *
        sectionValue ((conjugateSymplectic g).val * F)) := by field_simp

/-- For `n ≥ 3`, a pullback determinant section with a real nonzero rescaling
has a conjugation-stable unordered reference pair (Astra L5/M4). -/
theorem reference_pair_conjugation_stable (hn : 3 ≤ n)
    (g : symplecticGroup (Fin n) ℂ) (a : ℂ) (ha : a ≠ 0)
    (hreal : ∀ F : Frame ℂ n, IsLagrangian F →
      a * sectionValue (g.val * conjugateFrame F) =
        starRingEnd ℂ (a * sectionValue (g.val * F))) :
    conjugatePlane '' pairImage g⁻¹ = pairImage g⁻¹ := by
  have hc : starRingEnd ℂ a / a ≠ 0 :=
    div_ne_zero (by simpa using ha) ha
  have hp := presentation_pair_unique hn g (conjugateSymplectic g)
    (starRingEnd ℂ a / a) hc (reality_implies_proportional g a ha hreal)
  rw [conjugatePlane_pairImage, conjugateSymplectic_inv, hp]

/-- The two intrinsic planes are either individually fixed by conjugation or
exchanged. These are equalities of actual complex submodules (Astra L5/M4). -/
theorem reference_planes_fixed_or_exchanged (hn : 3 ≤ n)
    (g : symplecticGroup (Fin n) ℂ) (a : ℂ) (ha : a ≠ 0)
    (hreal : ∀ F : Frame ℂ n, IsLagrangian F →
      a * sectionValue (g.val * conjugateFrame F) =
        starRingEnd ℂ (a * sectionValue (g.val * F))) :
    let P := firstPlane.map (planeAction g⁻¹).toLinearMap
    let Q := secondPlane.map (planeAction g⁻¹).toLinearMap
    (conjugatePlane P = P ∧ conjugatePlane Q = Q) ∨
      (conjugatePlane P = Q ∧ conjugatePlane Q = P) := by
  have hp := reference_pair_conjugation_stable hn g a ha hreal
  rw [pairImage, Set.image_pair, Set.pair_eq_pair_iff] at hp
  exact hp

/-- The real vectors in a complex subspace, as a real submodule of the ambient
space with restricted scalars. -/
@[expose] def realVectors (W : Submodule ℂ (Ambient n)) : Submodule ℝ (Ambient n) where
  carrier := {z | z ∈ W ∧ conjugateVector z = z}
  zero_mem' := by simp
  add_mem' := by
    rintro z w ⟨hz, hzr⟩ ⟨hw, hwr⟩
    exact ⟨W.add_mem hz hw, by rw [conjugateVector_add, hzr, hwr]⟩
  smul_mem' := by
    rintro a z ⟨hz, hzr⟩
    constructor
    · exact W.smul_mem (a : ℂ) hz
    · change conjugateVector ((a : ℂ) • z) = (a : ℂ) • z
      rw [conjugateVector_smul, hzr]
      simp

@[simp] theorem mem_realVectors (W : Submodule ℂ (Ambient n)) (z : Ambient n) :
    z ∈ realVectors W ↔ z ∈ W ∧ conjugateVector z = z := Iff.rfl

/-- Real parts, embedded back into the complex ambient space. -/
@[expose] def realPartVector (z : Ambient n) : Ambient n :=
  ((fun i ↦ ((z.1 i).re : ℂ)), fun i ↦ ((z.2 i).re : ℂ))

/-- Imaginary parts, embedded back as real vectors in the complex ambient space. -/
@[expose] def imaginaryPartVector (z : Ambient n) : Ambient n :=
  ((fun i ↦ ((z.1 i).im : ℂ)), fun i ↦ ((z.2 i).im : ℂ))

/-- The standard real-part projector expressed using conjugation. -/
theorem realPartVector_eq (z : Ambient n) :
    realPartVector z = (2 : ℂ)⁻¹ • (z + conjugateVector z) := by
  ext i <;>
    simp [realPartVector, conjugateVector, Complex.re_eq_add_conj,
      div_eq_mul_inv, mul_comm, mul_add]

/-- The standard imaginary-part projector expressed using conjugation. -/
theorem imaginaryPartVector_eq (z : Ambient n) :
    imaginaryPartVector z = (2 * Complex.I)⁻¹ • (z - conjugateVector z) := by
  ext i <;>
    simp [imaginaryPartVector, conjugateVector, Complex.im_eq_sub_conj,
      div_eq_mul_inv, mul_comm]

@[simp] theorem conjugateVector_realPart (z : Ambient n) :
    conjugateVector (realPartVector z) = realPartVector z := by
  ext i <;> simp [conjugateVector, realPartVector]

@[simp] theorem conjugateVector_imaginaryPart (z : Ambient n) :
    conjugateVector (imaginaryPartVector z) = imaginaryPartVector z := by
  ext i <;> simp [conjugateVector, imaginaryPartVector]

/-- Every ambient vector is its real part plus `i` times its imaginary part. -/
theorem realPart_add_I_imaginaryPart (z : Ambient n) :
    realPartVector z + Complex.I • imaginaryPartVector z = z := by
  ext i <;> simpa [realPartVector, imaginaryPartVector, mul_comm] using
    Complex.re_add_im _

/-- Conjugation invariance puts the conjugate of each vector back in the plane. -/
theorem conjugateVector_mem_of_fixed (W : Submodule ℂ (Ambient n))
    (hW : conjugatePlane W = W) {z : Ambient n} (hz : z ∈ W) :
    conjugateVector z ∈ W := by
  change z ∈ conjugatePlane W
  rwa [hW]

/-- The real and imaginary parts of a vector in a fixed plane are real vectors
of that same plane. No dimension or Lagrangian assumption is needed. -/
theorem real_imaginary_parts_mem (W : Submodule ℂ (Ambient n))
    (hW : conjugatePlane W = W) {z : Ambient n} (hz : z ∈ W) :
    realPartVector z ∈ realVectors W ∧ imaginaryPartVector z ∈ realVectors W := by
  have hc := conjugateVector_mem_of_fixed W hW hz
  constructor
  · exact ⟨by rw [realPartVector_eq]; exact W.smul_mem _ (W.add_mem hz hc),
      conjugateVector_realPart z⟩
  · exact ⟨by rw [imaginaryPartVector_eq]; exact W.smul_mem _ (W.sub_mem hz hc),
      conjugateVector_imaginaryPart z⟩

/-- A conjugation-fixed complex plane is exactly the complex span of its real
vectors. This proves the elementary complexification descent in Astra L5/M4. -/
theorem fixed_plane_complex_span_realVectors (W : Submodule ℂ (Ambient n))
    (hW : conjugatePlane W = W) :
    Submodule.span ℂ (realVectors W : Set (Ambient n)) = W := by
  apply le_antisymm
  · exact Submodule.span_le.2 (fun _ hz ↦ hz.1)
  · intro z hz
    obtain ⟨hr, hi⟩ := real_imaginary_parts_mem W hW hz
    rw [← realPart_add_I_imaginaryPart z]
    exact Submodule.add_mem _ (Submodule.subset_span hr)
      (Submodule.smul_mem _ _ (Submodule.subset_span hi))

end

end IntegrableSystems.HeavenlyLattice.FKNDetPairGalois
