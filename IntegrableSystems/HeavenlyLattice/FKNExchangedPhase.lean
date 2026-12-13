module

public import Mathlib
public import IntegrableSystems.HeavenlyLattice.FKNExchangedRealBasis
public import IntegrableSystems.HeavenlyLattice.FKNDetZeroSetPair

public section

/-!
# Phase absorption for the exchanged real determinant orbit

The geometric inputs are a complex symplectic determinant presentation, dimension
at least three, conjugation invariance of its global complex Lagrangian zero set,
and exchange of its actual reference planes.

* `exists_conjugate_incidence_coefficients` derives a nonzero rescaling and an
  actual real symplectic basis with conjugate incidence coefficients, by evaluating
  the equivariant rescaled section at both standard complex graphs (Astra L5/M4).
* `phaseRotation_symplectic` constructs real symplectic rotations of the individual
  coordinate pairs from signs and unit phases. `positive_rows_rotation` gives
  the row action on `X + i E Y`; `positiveIncidence_rotation` and
  `negativeIncidence_rotation_real` give the conjugate determinant characters.
  These close the explicit stabilizer-character calculation in Astra L5/M4.
* `exists_imaginary_phase` constructs a unit phase `z` with `c z = ‖c‖ i` for
  every nonzero complex coefficient, closing the phase-surjectivity step of M4.
* `exchanged_real_section_normal_form` derives a real symplectic change, nonzero
  complex rescaling `a`, and nonzero real `b` such that the rescaled section is
  `b Im positiveIncidence` on ALL real frames (Astra L5/M4, exchanged case).
* `exchanged_real_section_zero_iff` gives equality of the real equations on all
  real frames, including singular projections. `exchanged_real_graph_equation`
  specializes the same result to `Im det(I + i E U) = 0` for every real matrix
  `U`, hence for every symmetric graph (Astra L5/M4, exchanged case).

No gap remains in this phase-absorption result under the stated global inputs.
Signature reordering and uniqueness of unordered signatures belong to a separate
lane. No analytic continuation or PDE classification is asserted here.
-/

namespace IntegrableSystems.HeavenlyLattice.FKNExchangedPhase

open Matrix FKNGlobalDetPair FKNDetPairGalois FKNExchangedPairForm
  FKNSplitRealPair FKNExchangedRealBasis FKNDetZeroSetPair

noncomputable section

variable {n : ℕ}

set_option backward.isDefEq.respectTransparency false

/-- Conjugation exchanges the two standard graph frames. -/
theorem conjugate_positiveGraph (ε : Fin n → ℝ) :
    conjugateFrame (positiveGraph ε) = negativeGraph ε := by
  ext i j
  cases i with
  | inl i => simp [conjugateFrame, conjugateMatrix, positiveGraph, negativeGraph,
      Matrix.one_apply]
  | inr i =>
    by_cases hij : i = j <;>
      simp [conjugateFrame, conjugateMatrix, positiveGraph, negativeGraph,
        complexSign, hij]

/-- The reverse graph exchange follows by involutivity. -/
theorem conjugate_negativeGraph (ε : Fin n → ℝ) :
    conjugateFrame (negativeGraph ε) = positiveGraph ε := by
  rw [← conjugate_positiveGraph, conjugateFrame_involutive]

/-- Conjugation exchanges the two incidence determinants on arbitrary frames. -/
theorem negativeIncidence_conjugate (ε : Fin n → ℝ) (F : Frame ℂ n) :
    negativeIncidence ε (conjugateFrame F) =
      starRingEnd ℂ (positiveIncidence ε F) := by
  rw [positiveIncidence, RingHom.map_det]
  apply congrArg Matrix.det
  ext i j
  simp [conjugateFrame, conjugateMatrix, complexSign,
    Matrix.diagonal_mul, map_add, map_mul, sub_eq_add_neg]

/-- On every real column frame the negative incidence is the conjugate positive one. -/
theorem negativeIncidence_real (ε : Fin n → ℝ) (F : Frame ℝ n) :
    negativeIncidence ε (complexMatrix F) =
      starRingEnd ℂ (positiveIncidence ε (complexMatrix F)) := by
  rw [← negativeIncidence_conjugate, conjugateFrame_complexMatrix]

/-- The incidence evaluations separate the two coefficients. -/
theorem incidence_standardGraphs (hn : 0 < n) (ε : Fin n → ℝ)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    positiveIncidence ε (positiveGraph ε) = 0 ∧
    negativeIncidence ε (positiveGraph ε) = (2 : ℂ) ^ n ∧
    positiveIncidence ε (negativeGraph ε) = (2 : ℂ) ^ n ∧
    negativeIncidence ε (negativeGraph ε) = 0 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hp : Complex.I • (complexSign ε * (Complex.I • complexSign ε)) =
      -(1 : Mat ℂ n) := by
    rw [Matrix.mul_smul, complexSign_square ε hε, smul_smul]
    simp [Complex.I_mul_I]
  have hm : Complex.I • (complexSign ε * (-Complex.I • complexSign ε)) =
      (1 : Mat ℂ n) := by
    rw [Matrix.mul_smul, complexSign_square ε hε, smul_smul]
    simp [Complex.I_mul_I]
  have htwo : (1 : Mat ℂ n) + 1 = (2 : ℂ) • (1 : Mat ℂ n) := by
    simpa using (two_smul ℂ (1 : Mat ℂ n)).symm
  simp only [positiveIncidence, negativeIncidence, positiveGraph, negativeGraph,
    Matrix.toRows₁_fromRows, Matrix.toRows₂_fromRows, hp, hm]
  simp [sub_neg_eq_add, htwo]

/-- Reality of a section with two incidence coefficients forces their conjugacy.
Both evaluations are made on actual full-rank complex Lagrangian frames. -/
theorem coefficients_conjugate (hn : 0 < n) (ε : Fin n → ℝ)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (p q : ℂ)
    (f : Frame ℂ n → ℂ)
    (hf : ∀ F, f F = p * positiveIncidence ε F + q * negativeIncidence ε F)
    (hr : ∀ F, IsLagrangian F → f (conjugateFrame F) = starRingEnd ℂ (f F)) :
    q = starRingEnd ℂ p ∧ p = starRingEnd ℂ q := by
  obtain ⟨hpp, hmp, hpm, hmm⟩ := incidence_standardGraphs hn ε hε
  have hp := hr (positiveGraph ε) (standardGraphs_lagrangian ε).1
  have hm := hr (negativeGraph ε) (standardGraphs_lagrangian ε).2
  rw [conjugate_positiveGraph, hf, hf, hpm, hmm, hpp, hmp] at hp
  rw [conjugate_negativeGraph, hf, hf, hpp, hmp, hpm, hmm] at hm
  simp only [mul_zero, zero_add, add_zero, map_mul, map_pow, map_ofNat] at hp hm
  have htwo : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  exact ⟨mul_right_cancel₀ htwo hm, mul_right_cancel₀ htwo hp⟩

/-- Global zero-set reality and actual plane exchange give conjugate, nonzero
incidence coefficients in a real symplectic basis. The identity holds on every
complex column frame, without a rank or isotropy restriction on that frame. -/
theorem exists_conjugate_incidence_coefficients (hn : 3 ≤ n)
    (g : symplecticGroup (Fin n) ℂ)
    (hzero : ∀ F : Frame ℂ n, IsLagrangian F →
      (sectionValue (g.val * conjugateFrame F) = 0 ↔ sectionValue (g.val * F) = 0))
    (hex : conjugatePlane (firstReference g) = secondReference g) :
    ∃ (s : symplecticGroup (Fin n) ℝ) (ε : Fin n → ℝ) (a c : ℂ),
      (∀ i, ε i = 1 ∨ ε i = -1) ∧ a ≠ 0 ∧ c ≠ 0 ∧
      ∀ F : Frame ℂ n,
        a * sectionValue ((g.val * (complexSymplectic s).val) * F) =
          c * positiveIncidence ε F + starRingEnd ℂ c * negativeIncidence ε F := by
  obtain ⟨s, ε, A, B, hε, _, _, _, _, _, hB, hs⟩ :=
    exists_exchanged_section_pullback g hex
  obtain ⟨a, ha, hr⟩ := exists_real_rescaling_of_zero_set_conjugation hn g hzero
  let p := a * ((1 / 2 : ℂ) ^ n * B.det)
  let q := -(a * ((1 / 2 : ℂ) ^ n * A.det))
  let f := fun F : Frame ℂ n ↦
    a * sectionValue ((g.val * (complexSymplectic s).val) * F)
  have hf (F : Frame ℂ n) :
      f F = p * positiveIncidence ε F + q * negativeIncidence ε F := by
    change a * sectionValue ((g.val * (complexSymplectic s).val) * F) = _
    rw [hs]
    dsimp only [p, q]
    ring
  have hre (F : Frame ℂ n) (hF : IsLagrangian F) :
      f (conjugateFrame F) = starRingEnd ℂ (f F) := by
    have he := hr ((complexSymplectic s).val * F)
      (lagrangian_symplectic (complexSymplectic s) F hF)
    have hc : conjugateFrame ((complexSymplectic s).val * F) =
        (complexSymplectic s).val * conjugateFrame F := by
      change conjugateFrame (complexMatrix s.val * F) = _
      change conjugateMatrix (complexMatrix s.val * F) = _
      rw [conjugateMatrix_mul]
      have hsreal : conjugateMatrix (complexMatrix s.val) = complexMatrix s.val := by
        ext i j
        simp [conjugateMatrix, complexMatrix]
      rw [hsreal]
      rfl
    simpa only [hc, ← Matrix.mul_assoc] using he
  have hq := (coefficients_conjugate (by omega) ε hε p q f hf hre).1
  exact ⟨s, ε, a, p, hε, ha, mul_ne_zero ha hB,
    fun F ↦ (hf F).trans (by rw [hq])⟩

/-- Real coordinate-pair rotations, with the signs of the exchanged basis. -/
@[expose] def phaseRotation (ε : Fin n → ℝ) (w : Fin n → ℂ) : Big ℝ n :=
  fromBlocks (diagonal (fun i ↦ (w i).re))
    (diagonal (fun i ↦ -ε i * (w i).im))
    (diagonal (fun i ↦ ε i * (w i).im))
    (diagonal (fun i ↦ (w i).re))

/-- Unit phases on coordinate pairs give an actual real symplectic matrix. -/
theorem phaseRotation_symplectic (ε : Fin n → ℝ) (w : Fin n → ℂ)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (hw : ∀ i, Complex.normSq (w i) = 1) :
    phaseRotation ε w ∈ symplecticGroup (Fin n) ℝ := by
  unfold phaseRotation
  apply SymplecticGroup.fromBlocks_mem_iff.mpr
  simp only [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
  refine ⟨?_, ?_, ?_⟩
  · congr 1
    funext i
    ring
  · congr 1
    funext i
    ring
  · rw [Matrix.diagonal_sub, ← Matrix.diagonal_one]
    congr 1
    funext i
    have hi := hw i
    rw [Complex.normSq_apply] at hi
    rcases hε i with he | he <;> simp only [he] <;> nlinarith

/-- On every complex frame, each positive incidence row acquires its chosen phase.
This is the concrete character calculation for the real rotation. -/
theorem positive_rows_rotation (ε : Fin n → ℝ) (w : Fin n → ℂ)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (F : Frame ℂ n) :
    (complexMatrix (phaseRotation ε w) * F).toRows₁ +
      Complex.I • (complexSign ε * (complexMatrix (phaseRotation ε w) * F).toRows₂) =
      diagonal w * (F.toRows₁ + Complex.I • (complexSign ε * F.toRows₂)) := by
  conv_lhs => rw [← Matrix.fromRows_toRows F]
  rw [phaseRotation, complexMatrix_fromBlocks, Matrix.fromBlocks_mul_fromRows]
  simp only [Matrix.toRows₁_fromRows, Matrix.toRows₂_fromRows]
  have hd (v : Fin n → ℝ) : complexMatrix (diagonal v) =
      diagonal (fun i ↦ (v i : ℂ)) := by
    ext i j
    by_cases hij : i = j <;> simp [complexMatrix, hij]
  simp only [hd]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.diagonal_mul, complexSign, Complex.ofReal_neg, Complex.ofReal_mul]
  have he : (ε i : ℂ) * (ε i : ℂ) = 1 := by
    rcases hε i with h | h <;> simp [h]
  have hz := Complex.re_add_im (w i)
  simp only [Matrix.toRows₁, Matrix.toRows₂, Matrix.of_apply]
  linear_combination (F (Sum.inl i) j * Complex.I * (w i).im) * he +
    (F (Sum.inl i) j + Complex.I * (ε i : ℂ) * F (Sum.inr i) j) * hz -
    ((ε i : ℂ) * (w i).im * F (Sum.inr i) j) * Complex.I_mul_I

/-- The positive determinant is multiplied by the product of the row phases. -/
theorem positiveIncidence_rotation (ε : Fin n → ℝ) (w : Fin n → ℂ)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (F : Frame ℂ n) :
    positiveIncidence ε (complexMatrix (phaseRotation ε w) * F) =
      (∏ i, w i) * positiveIncidence ε F := by
  rw [positiveIncidence, positive_rows_rotation ε w hε F, Matrix.det_mul,
    Matrix.det_diagonal]
  rfl

/-- A nonzero coefficient admits a unit phase making it strictly positive imaginary. -/
theorem exists_imaginary_phase (c : ℂ) (hc : c ≠ 0) :
    ∃ z : ℂ, Complex.normSq z = 1 ∧ c * z = (‖c‖ : ℂ) * Complex.I := by
  have hn : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
  refine ⟨Complex.I * starRingEnd ℂ c / (‖c‖ : ℂ), ?_, ?_⟩
  · rw [Complex.normSq_div, Complex.normSq_mul, Complex.normSq_conj,
      Complex.normSq_I, one_mul, Complex.normSq_ofReal,
      Complex.normSq_eq_norm_sq, pow_two]
    exact div_self (mul_ne_zero hn hn)
  · have hn' : (‖c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn
    rw [← mul_div_assoc]
    apply (div_eq_iff hn').mpr
    calc
      c * (Complex.I * starRingEnd ℂ c) = Complex.I * (c * starRingEnd ℂ c) := by ring
      _ = _ := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring

/-- Put a single prescribed phase on one coordinate pair. -/
@[expose] def onePhase (k : Fin n) (z : ℂ) : Fin n → ℂ :=
  fun i ↦ if i = k then z else 1

/-- Its product character is exactly the prescribed phase. -/
theorem onePhase_prod (k : Fin n) (z : ℂ) : (∏ i, onePhase k z i) = z := by
  simp [onePhase]

/-- All coordinate phases are units if the one prescribed phase has norm one. -/
theorem onePhase_normSq (k : Fin n) (z : ℂ) (hz : Complex.normSq z = 1) :
    ∀ i, Complex.normSq (onePhase k z i) = 1 := by
  intro i
  by_cases h : i = k <;> simp [onePhase, h, hz]

/-- The negative determinant acquires the conjugate character on real frames. -/
theorem negativeIncidence_rotation_real (ε : Fin n → ℝ) (w : Fin n → ℂ)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (F : Frame ℝ n) :
    negativeIncidence ε (complexMatrix (phaseRotation ε w) * complexMatrix F) =
      starRingEnd ℂ (∏ i, w i) *
        starRingEnd ℂ (positiveIncidence ε (complexMatrix F)) := by
  calc
    _ = starRingEnd ℂ (positiveIncidence ε
        (complexMatrix (phaseRotation ε w) * complexMatrix F)) := by
      simpa only [complexMatrix_mul] using
        negativeIncidence_real ε (phaseRotation ε w * F)
    _ = _ := by rw [positiveIncidence_rotation ε w hε, map_mul]

/-- A purely imaginary pair of conjugate coefficients extracts the imaginary part. -/
theorem imaginary_coefficient_identity (b : ℝ) (v : ℂ) :
    ((b : ℂ) * Complex.I) * v +
      starRingEnd ℂ ((b : ℂ) * Complex.I) * starRingEnd ℂ v =
        ((-2 * b : ℝ) : ℂ) * (v.im : ℂ) := by
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  ring

/-- The actual real symplectic normal form, with a nonzero scalar identity on
all real frames. A single coordinate-pair rotation removes the coefficient phase.
The rescaling and both real and complex nonzero coefficients are conclusions
of global zero-set reality and plane exchange (Astra L5/M4). -/
theorem exchanged_real_section_normal_form (hn : 3 ≤ n)
    (g : symplecticGroup (Fin n) ℂ)
    (hzero : ∀ F : Frame ℂ n, IsLagrangian F →
      (sectionValue (g.val * conjugateFrame F) = 0 ↔ sectionValue (g.val * F) = 0))
    (hex : conjugatePlane (firstReference g) = secondReference g) :
    ∃ (s : symplecticGroup (Fin n) ℝ) (ε : Fin n → ℝ) (a : ℂ) (b : ℝ),
      (∀ i, ε i = 1 ∨ ε i = -1) ∧ a ≠ 0 ∧ b ≠ 0 ∧
      ∀ F : Frame ℝ n,
        a * sectionValue ((g.val * (complexSymplectic s).val) * complexMatrix F) =
          (b : ℂ) * ((positiveIncidence ε (complexMatrix F)).im : ℂ) := by
  obtain ⟨s, ε, a, c, hε, ha, hc, hf⟩ :=
    exists_conjugate_incidence_coefficients hn g hzero hex
  obtain ⟨z, hz, hcz⟩ := exists_imaginary_phase c hc
  let k : Fin n := ⟨0, by omega⟩
  let w := onePhase k z
  let r : symplecticGroup (Fin n) ℝ :=
    ⟨phaseRotation ε w, phaseRotation_symplectic ε w hε (onePhase_normSq k z hz)⟩
  refine ⟨s * r, ε, a, -2 * ‖c‖, hε, ha,
    mul_ne_zero (by norm_num) (norm_ne_zero_iff.mpr hc), ?_⟩
  intro F
  have hp : positiveIncidence ε (complexMatrix r.val * complexMatrix F) =
      z * positiveIncidence ε (complexMatrix F) := by
    exact (positiveIncidence_rotation ε w hε (complexMatrix F)).trans
      (by rw [show (∏ i, w i) = z from onePhase_prod k z])
  have hm : negativeIncidence ε (complexMatrix r.val * complexMatrix F) =
      starRingEnd ℂ z * starRingEnd ℂ (positiveIncidence ε (complexMatrix F)) := by
    exact (negativeIncidence_rotation_real ε w hε F).trans
      (by rw [show (∏ i, w i) = z from onePhase_prod k z])
  have H := hf (complexMatrix (r.val * F))
  rw [complexMatrix_mul, hp, hm] at H
  calc
    _ = c * (z * positiveIncidence ε (complexMatrix F)) +
        starRingEnd ℂ c *
          (starRingEnd ℂ z * starRingEnd ℂ (positiveIncidence ε (complexMatrix F))) := by
      rw [complexSymplectic_mul]
      change a * sectionValue ((g.val * (complexMatrix s.val * complexMatrix r.val)) *
        complexMatrix F) = _
      simpa only [complexSymplectic_val, Matrix.mul_assoc] using H
    _ = (c * z) * positiveIncidence ε (complexMatrix F) +
        starRingEnd ℂ (c * z) * starRingEnd ℂ (positiveIncidence ε (complexMatrix F)) := by
      rw [map_mul]
      ring
    _ = _ := by
      rw [hcz]
      exact imaginary_coefficient_identity ‖c‖ (positiveIncidence ε (complexMatrix F))

/-- Equality of the original real equation with the imaginary-incidence equation
on every real frame, including frames outside every chosen affine graph chart.
In particular this is an actual real symplectic equivalence on real Lagrangians. -/
theorem exchanged_real_section_zero_iff (hn : 3 ≤ n)
    (g : symplecticGroup (Fin n) ℂ)
    (hzero : ∀ F : Frame ℂ n, IsLagrangian F →
      (sectionValue (g.val * conjugateFrame F) = 0 ↔ sectionValue (g.val * F) = 0))
    (hex : conjugatePlane (firstReference g) = secondReference g) :
    ∃ (s : symplecticGroup (Fin n) ℝ) (ε : Fin n → ℝ),
      (∀ i, ε i = 1 ∨ ε i = -1) ∧ ∀ F : Frame ℝ n,
        (sectionValue ((g.val * (complexSymplectic s).val) * complexMatrix F) = 0 ↔
          (positiveIncidence ε (complexMatrix F)).im = 0) := by
  obtain ⟨s, ε, a, b, hε, ha, hb, hf⟩ :=
    exchanged_real_section_normal_form hn g hzero hex
  refine ⟨s, ε, hε, ?_⟩
  intro F
  calc
    _ ↔ a * sectionValue ((g.val * (complexSymplectic s).val) * complexMatrix F) = 0 :=
      by simp [ha]
    _ ↔ (b : ℂ) * ((positiveIncidence ε (complexMatrix F)).im : ℂ) = 0 := by rw [hf]
    _ ↔ _ := by simp [hb]

/-- The same real symplectic change has graph equation `Im det(I + i E U) = 0`.
The identity is valid for every real matrix `U`, hence in particular for all real
symmetric graph matrices. The sign ordering is unrestricted. -/
theorem exchanged_real_graph_equation (hn : 3 ≤ n)
    (g : symplecticGroup (Fin n) ℂ)
    (hzero : ∀ F : Frame ℂ n, IsLagrangian F →
      (sectionValue (g.val * conjugateFrame F) = 0 ↔ sectionValue (g.val * F) = 0))
    (hex : conjugatePlane (firstReference g) = secondReference g) :
    ∃ (s : symplecticGroup (Fin n) ℝ) (ε : Fin n → ℝ),
      (∀ i, ε i = 1 ∨ ε i = -1) ∧ ∀ U : Mat ℝ n,
        (sectionValue ((g.val * (complexSymplectic s).val) *
          fromRows 1 (complexMatrix U)) = 0 ↔
            (1 + Complex.I • (complexSign ε * complexMatrix U)).det.im = 0) := by
  obtain ⟨s, ε, hε, hf⟩ := exchanged_real_section_zero_iff hn g hzero hex
  refine ⟨s, ε, hε, ?_⟩
  intro U
  simpa only [complexMatrix_fromRows, complexMatrix_one, positiveIncidence,
    Matrix.toRows₁_fromRows, Matrix.toRows₂_fromRows] using hf (fromRows 1 U)

end

end IntegrableSystems.HeavenlyLattice.FKNExchangedPhase
