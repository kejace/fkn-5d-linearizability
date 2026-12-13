module

public import Mathlib
public import IntegrableSystems.HeavenlyLattice.FKNExchangedPhase

public section

/-!
# Complexification of the exchanged real section normal form

* `section_incidence_interpolation` extends a proportionality between a section
  pullback and the difference of its two incidence determinants from ALL real
  frames to ALL complex frames. The ambient matrix and coefficients are arbitrary;
  no rank, isotropy, or symplecticity assumption is needed (Astra L5/M4).
* `real_imaginary_section_interpolation` rewrites an imaginary-part identity on
  real frames using `negativeIncidence_real` and applies that interpolation.
* `exchanged_complex_section_normal_form` upgrades the real phase normal form to
  a nonzero proportionality with `positiveIncidence - negativeIncidence` on every
  complex frame, including singular projections (Astra L5/M4, exchanged case).
* `exists_incidence_difference_presentation` constructs a genuine complex
  symplectic presentation of the model, identifying both reference graph ranges.
* `incidence_difference_reference_pair` and `exchanged_complex_normal_form_with_pair`
  identify the actual unordered reference pair for the same real symplectic
  change, using intrinsic-pair uniqueness (Astra L5/M4).
* `exchanged_complex_section_zero_iff` and `exchanged_real_zero_transport` give
  complex zero-set equality and its actual real symplectic transport, respectively.

Interpolation uses the polynomial frame `Re F + t Im F`, proves equality from
all real parameters, and specializes at `t = i`. No analytic continuation,
signature reordering, or PDE classification is asserted.
The exchanged algebraic complexification and reference-pair identification have
no remaining gap under the stated global geometric inputs (Astra L5/M4).
-/

namespace IntegrableSystems.HeavenlyLattice.FKNExchangedComplexSection

open Matrix Polynomial FKNGlobalDetPair FKNDetPairGalois FKNExchangedPairForm
  FKNSplitRealPair FKNExchangedRealBasis FKNExchangedPhase

noncomputable section

variable {n : ℕ}

set_option backward.isDefEq.respectTransparency false

/-- A real frame on the line through the real and imaginary parts of a complex frame. -/
@[expose] def realFrameLine (F : Frame ℂ n) (t : ℝ) : Frame ℝ n :=
  Matrix.of fun i j ↦ (F i j).re + t * (F i j).im

/-- The same line as a polynomial frame, with complex coefficients. -/
@[expose] def framePolynomial (F : Frame ℂ n) : Frame ℂ[X] n :=
  Matrix.of fun i j ↦ C ((F i j).re : ℂ) + X * C ((F i j).im : ℂ)

/-- At every real parameter the polynomial frame is the scalar extension of a real frame. -/
theorem framePolynomial_eval_real (F : Frame ℂ n) (t : ℝ) :
    (framePolynomial F).map (Polynomial.evalRingHom (t : ℂ)) =
      complexMatrix (realFrameLine F t) := by
  ext i j
  simp [framePolynomial, realFrameLine, complexMatrix]
  ring

/-- Specialization at the imaginary unit recovers the original complex frame. -/
theorem framePolynomial_eval_I (F : Frame ℂ n) :
    (framePolynomial F).map (Polynomial.evalRingHom Complex.I) = F := by
  ext i j
  change (C ((F i j).re : ℂ) + X * C ((F i j).im : ℂ)).eval Complex.I = _
  simp only [eval_add, eval_C, eval_mul, eval_X]
  rw [mul_comm]
  exact Complex.re_add_im _

/-- A complex polynomial vanishing at every real parameter is identically zero. -/
theorem polynomial_zero_of_real_evaluations (p : ℂ[X])
    (hp : ∀ t : ℝ, p.eval (t : ℂ) = 0) : p = 0 := by
  apply Polynomial.eq_zero_of_infinite_isRoot
  apply (Set.infinite_range_of_injective Complex.ofReal_injective).mono
  rintro z ⟨t, rfl⟩
  exact hp t

/-- Two complex polynomials agreeing on every real parameter agree everywhere. -/
theorem polynomial_eq_of_real_evaluations (p q : ℂ[X])
    (hpq : ∀ t : ℝ, p.eval (t : ℂ) = q.eval (t : ℂ)) : p = q := by
  apply sub_eq_zero.mp
  apply polynomial_zero_of_real_evaluations
  intro t
  simp only [eval_sub, hpq t, sub_self]

/-- Incidence determinant with arbitrary ring coefficients, suitable for interpolation. -/
@[expose] def incidenceDet {R : Type*} [CommRing R]
    (E : Mat R n) (z : R) (F : Frame R n) : R :=
  (F.toRows₁ + z • (E * F.toRows₂)).det

/-- Incidence formation commutes with every coefficient homomorphism. -/
theorem incidenceDet_map {R T : Type*} [CommRing R] [CommRing T]
    (φ : R →+* T) (E : Mat R n) (z : R) (F : Frame R n) :
    φ (incidenceDet E z F) = incidenceDet (E.map φ) (φ z) (F.map φ) := by
  unfold incidenceDet
  rw [φ.map_det]
  congr 1
  ext i j
  simp [Matrix.mul_apply, map_sum, map_mul, map_add]

/-- The positive complex incidence is the corresponding ring incidence. -/
theorem positiveIncidence_eq_incidenceDet (ε : Fin n → ℝ) (F : Frame ℂ n) :
    positiveIncidence ε F = incidenceDet (complexSign ε) Complex.I F := rfl

/-- The negative complex incidence is obtained by negating the scalar parameter. -/
theorem negativeIncidence_eq_incidenceDet (ε : Fin n → ℝ) (F : Frame ℂ n) :
    negativeIncidence ε F = incidenceDet (complexSign ε) (-Complex.I) F := by
  simp only [incidenceDet, negativeIncidence, neg_smul, sub_eq_add_neg]

/-- Evaluation of a constant polynomial matrix recovers the matrix. -/
theorem constantMatrix_eval {ι κ : Type*} (M : Matrix ι κ ℂ) (z : ℂ) :
    (M.map C).map (Polynomial.evalRingHom z) = M := by
  ext i j
  exact Polynomial.eval_C

/-- The polynomial section pullback along an arbitrary polynomial frame. -/
@[expose] def sectionPolynomial (M : Big ℂ n) (P : Frame ℂ[X] n) : ℂ[X] :=
  sectionValue (M.map C * P)

/-- Evaluation of the polynomial pullback is the actual section pullback. -/
theorem sectionPolynomial_eval (M : Big ℂ n) (P : Frame ℂ[X] n) (z : ℂ) :
    (sectionPolynomial M P).eval z =
      sectionValue (M * P.map (Polynomial.evalRingHom z)) := by
  change (Polynomial.evalRingHom z) _ = _
  rw [sectionPolynomial, ← FKNFrameDensity.sectionValue_map, Matrix.map_mul,
    constantMatrix_eval]

/-- The polynomial difference of the positive and negative incidence determinants. -/
@[expose] def incidencePolynomial (ε : Fin n → ℝ) (P : Frame ℂ[X] n) : ℂ[X] :=
  incidenceDet ((complexSign ε).map C) (C Complex.I) P -
    incidenceDet ((complexSign ε).map C) (C (-Complex.I)) P

/-- Polynomial incidence evaluation agrees with the two original complex incidences. -/
theorem incidencePolynomial_eval (ε : Fin n → ℝ) (P : Frame ℂ[X] n) (z : ℂ) :
    (incidencePolynomial ε P).eval z =
      positiveIncidence ε (P.map (Polynomial.evalRingHom z)) -
        negativeIncidence ε (P.map (Polynomial.evalRingHom z)) := by
  change (Polynomial.evalRingHom z) _ = _
  rw [incidencePolynomial, map_sub, incidenceDet_map, incidenceDet_map,
    constantMatrix_eval]
  simp only [Polynomial.coe_evalRingHom, eval_C,
    positiveIncidence_eq_incidenceDet, negativeIncidence_eq_incidenceDet]

/-- Generic polynomial interpolation for section pullback versus incidence difference.
The identity on every real frame is an input equality to be extended, and neither
symplecticity nor any geometric restriction on the test frames is required. -/
theorem section_incidence_interpolation (M : Big ℂ n) (ε : Fin n → ℝ) (a c : ℂ)
    (hreal : ∀ F : Frame ℝ n,
      a * sectionValue (M * complexMatrix F) =
        c * (positiveIncidence ε (complexMatrix F) -
          negativeIncidence ε (complexMatrix F))) :
    ∀ F : Frame ℂ n, a * sectionValue (M * F) =
      c * (positiveIncidence ε F - negativeIncidence ε F) := by
  intro F
  let P := framePolynomial F
  have hp : C a * sectionPolynomial M P = C c * incidencePolynomial ε P := by
    apply polynomial_eq_of_real_evaluations
    intro t
    simp only [eval_mul, eval_C, sectionPolynomial_eval, incidencePolynomial_eval]
    rw [show P = framePolynomial F from rfl, framePolynomial_eval_real]
    exact hreal (realFrameLine F t)
  have he := congrArg (Polynomial.eval Complex.I) hp
  simp only [eval_mul, eval_C, sectionPolynomial_eval, incidencePolynomial_eval] at he
  rwa [show P = framePolynomial F from rfl, framePolynomial_eval_I] at he

/-- The difference between a number and its conjugate is twice its imaginary part. -/
theorem sub_conjugate_eq (v : ℂ) :
    v - starRingEnd ℂ v = (2 * Complex.I) * (v.im : ℂ) := by
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  ring

/-- Conversion of the real imaginary-part normalization to a complex difference. -/
theorem imaginary_part_as_difference (b : ℝ) (v : ℂ) :
    (b : ℂ) * (v.im : ℂ) =
      ((b : ℂ) / (2 * Complex.I)) * (v - starRingEnd ℂ v) := by
  rw [sub_conjugate_eq]
  have h : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  field_simp

/-- An imaginary-part section identity on all real frames determines the entire
complex polynomial section. The coefficient is exactly `b / (2 i)`. -/
theorem real_imaginary_section_interpolation (M : Big ℂ n) (ε : Fin n → ℝ)
    (a : ℂ) (b : ℝ)
    (hreal : ∀ F : Frame ℝ n,
      a * sectionValue (M * complexMatrix F) =
        (b : ℂ) * ((positiveIncidence ε (complexMatrix F)).im : ℂ)) :
    ∀ F : Frame ℂ n, a * sectionValue (M * F) =
      ((b : ℂ) / (2 * Complex.I)) *
        (positiveIncidence ε F - negativeIncidence ε F) := by
  apply section_incidence_interpolation
  intro F
  rw [hreal, negativeIncidence_real, imaginary_part_as_difference]

/-- The exchanged real normal form holds as a proportionality on ALL complex
frames. Global conjugation invariance and exchange are the only orbit inputs. -/
theorem exchanged_complex_section_normal_form (hn : 3 ≤ n)
    (g : symplecticGroup (Fin n) ℂ)
    (hzero : ∀ F : Frame ℂ n, IsLagrangian F →
      (sectionValue (g.val * conjugateFrame F) = 0 ↔ sectionValue (g.val * F) = 0))
    (hex : conjugatePlane (firstReference g) = secondReference g) :
    ∃ (s : symplecticGroup (Fin n) ℝ) (ε : Fin n → ℝ) (a c : ℂ),
      (∀ i, ε i = 1 ∨ ε i = -1) ∧ a ≠ 0 ∧ c ≠ 0 ∧
      ∀ F : Frame ℂ n,
        a * sectionValue ((g.val * (complexSymplectic s).val) * F) =
          c * (positiveIncidence ε F - negativeIncidence ε F) := by
  obtain ⟨s, ε, a, b, hε, ha, hb, hf⟩ :=
    exchanged_real_section_normal_form hn g hzero hex
  refine ⟨s, ε, a, (b : ℂ) / (2 * Complex.I), hε, ha,
    div_ne_zero (Complex.ofReal_ne_zero.mpr hb)
      (mul_ne_zero (by norm_num) Complex.I_ne_zero), ?_⟩
  exact real_imaginary_section_interpolation _ ε a b hf

/-- The same real symplectic change identifies complex zero sets, on all frames. -/
theorem exchanged_complex_section_zero_iff (hn : 3 ≤ n)
    (g : symplecticGroup (Fin n) ℂ)
    (hzero : ∀ F : Frame ℂ n, IsLagrangian F →
      (sectionValue (g.val * conjugateFrame F) = 0 ↔ sectionValue (g.val * F) = 0))
    (hex : conjugatePlane (firstReference g) = secondReference g) :
    ∃ (s : symplecticGroup (Fin n) ℝ) (ε : Fin n → ℝ),
      (∀ i, ε i = 1 ∨ ε i = -1) ∧ ∀ F : Frame ℂ n,
        (sectionValue ((g.val * (complexSymplectic s).val) * F) = 0 ↔
          positiveIncidence ε F = negativeIncidence ε F) := by
  obtain ⟨s, ε, a, c, hε, ha, hc, hf⟩ :=
    exchanged_complex_section_normal_form hn g hzero hex
  refine ⟨s, ε, hε, fun F ↦ ?_⟩
  calc
    _ ↔ a * sectionValue ((g.val * (complexSymplectic s).val) * F) = 0 := by simp [ha]
    _ ↔ c * (positiveIncidence ε F - negativeIncidence ε F) = 0 := by rw [hf]
    _ ↔ _ := by simp [hc, sub_eq_zero]

/-- On real frames the complex model is precisely the real imaginary-part equation. -/
theorem incidence_difference_real_zero_iff (ε : Fin n → ℝ) (F : Frame ℝ n) :
    positiveIncidence ε (complexMatrix F) = negativeIncidence ε (complexMatrix F) ↔
      (positiveIncidence ε (complexMatrix F)).im = 0 := by
  rw [negativeIncidence_real, ← sub_eq_zero, sub_conjugate_eq]
  simp [Complex.I_ne_zero]

/-- Actual real symplectic zero transport to the complex model, with its real
imaginary-part interpretation. Both equivalences use the same real change. -/
theorem exchanged_real_zero_transport (hn : 3 ≤ n)
    (g : symplecticGroup (Fin n) ℂ)
    (hzero : ∀ F : Frame ℂ n, IsLagrangian F →
      (sectionValue (g.val * conjugateFrame F) = 0 ↔ sectionValue (g.val * F) = 0))
    (hex : conjugatePlane (firstReference g) = secondReference g) :
    ∃ (s : symplecticGroup (Fin n) ℝ) (ε : Fin n → ℝ),
      (∀ i, ε i = 1 ∨ ε i = -1) ∧ ∀ F : Frame ℝ n,
        (sectionValue (g.val * complexMatrix (s.val * F)) = 0 ↔
          positiveIncidence ε (complexMatrix F) = negativeIncidence ε (complexMatrix F)) ∧
        (sectionValue (g.val * complexMatrix (s.val * F)) = 0 ↔
          (positiveIncidence ε (complexMatrix F)).im = 0) := by
  obtain ⟨s, ε, hε, hf⟩ := exchanged_complex_section_zero_iff hn g hzero hex
  refine ⟨s, ε, hε, fun F ↦ ?_⟩
  have he : sectionValue (g.val * complexMatrix (s.val * F)) = 0 ↔
      positiveIncidence ε (complexMatrix F) = negativeIncidence ε (complexMatrix F) := by
    simpa only [complexMatrix_mul, complexSymplectic_val, Matrix.mul_assoc] using
      hf (complexMatrix F)
  exact ⟨he, he.trans (incidence_difference_real_zero_iff ε F)⟩

/-- A complex block congruence, used only to normalize the model's two coefficients. -/
@[expose] def complexBlockCongruence (D : Mat ℂ n) (hD : IsUnit D.det) :
    symplecticGroup (Fin n) ℂ :=
  ⟨fromBlocks D 0 0 D⁻¹.transpose, by
    apply SymplecticGroup.mem_iff'.2
    rw [Matrix.fromBlocks_transpose, Matrix.J, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply]
    simp [← Matrix.transpose_mul, Matrix.nonsing_inv_mul D hD]⟩

/-- A complex Cayley matrix sending the positive graph to the second coordinate
plane and the negative graph to the first coordinate plane. -/
@[expose] def incidenceCayley (ε : Fin n → ℝ) : Big ℂ n :=
  fromBlocks 1 (Complex.I • complexSign ε)
    ((Complex.I / 2) • complexSign ε) ((1 / 2 : ℂ) • 1)

/-- The Cayley matrix is genuinely symplectic for every diagonal of signs. -/
theorem incidenceCayley_symplectic (ε : Fin n → ℝ)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    incidenceCayley ε ∈ symplecticGroup (Fin n) ℂ := by
  apply SymplecticGroup.fromBlocks_mem_iff.mpr
  have ht : (complexSign ε).transpose = complexSign ε := Matrix.diagonal_transpose _
  have he := complexSign_square ε hε
  simp only [Matrix.transpose_one, Matrix.transpose_smul, ht,
    Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, he, smul_smul]
  refine ⟨?_, ?_, ?_⟩
  · trivial
  · simp [mul_comm]
  · ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have hi := Complex.I_mul_I
    linear_combination -(1 / 2 : ℂ) * (1 : Mat ℂ n) i j * hi

/-- Exact images of the two standard graph frames under the Cayley matrix. -/
theorem incidenceCayley_graphs (ε : Fin n → ℝ)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    incidenceCayley ε * positiveGraph ε = fromRows 0 (Complex.I • complexSign ε) ∧
    incidenceCayley ε * negativeGraph ε = fromRows ((2 : ℂ) • 1) 0 := by
  have he := complexSign_square ε hε
  simp only [incidenceCayley, positiveGraph, negativeGraph,
    Matrix.fromBlocks_mul_fromRows, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, he, smul_smul]
  constructor <;> ext i j <;> cases i <;>
    simp only [Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
      Matrix.add_apply, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul]
  all_goals ring_nf
  all_goals norm_num [Complex.I_sq]
  ring

/-- The lower Cayley row block factors through the negative incidence matrix. -/
theorem incidenceCayley_lower (ε : Fin n → ℝ)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (F : Frame ℂ n) :
    (incidenceCayley ε * F).toRows₂ =
      (Complex.I / 2) • (complexSign ε *
        (F.toRows₁ - Complex.I • (complexSign ε * F.toRows₂))) := by
  conv_lhs => rw [← Matrix.fromRows_toRows F]
  rw [incidenceCayley, Matrix.fromBlocks_mul_fromRows, Matrix.toRows₂_fromRows]
  rw [Matrix.mul_sub, Matrix.mul_smul, ← Matrix.mul_assoc (complexSign ε),
    complexSign_square ε hε, Matrix.one_mul]
  simp only [Matrix.smul_mul, Matrix.one_mul, smul_sub, smul_smul]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  linear_combination (1 / 2 : ℂ) * F.toRows₂ i j * Complex.I_mul_I

/-- The upper Cayley row block is exactly the positive incidence matrix. -/
theorem incidenceCayley_upper (ε : Fin n → ℝ) (F : Frame ℂ n) :
    (incidenceCayley ε * F).toRows₁ =
      F.toRows₁ + Complex.I • (complexSign ε * F.toRows₂) := by
  conv_lhs => rw [← Matrix.fromRows_toRows F]
  simp only [incidenceCayley, Matrix.fromBlocks_mul_fromRows,
    Matrix.toRows₁_fromRows, Matrix.one_mul, Matrix.smul_mul]

/-- Exact section character after a complex block congruence and Cayley transform. -/
theorem section_blockCongruence_cayley (ε : Fin n → ℝ)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (D : Mat ℂ n) (hD : IsUnit D.det)
    (F : Frame ℂ n) :
    sectionValue ((complexBlockCongruence D hD).val * (incidenceCayley ε * F)) =
      D.det⁻¹ * ((Complex.I / 2) ^ n * (complexSign ε).det) *
        negativeIncidence ε F - D.det * positiveIncidence ε F := by
  rw [← Matrix.fromRows_toRows (incidenceCayley ε * F)]
  simp only [complexBlockCongruence, Matrix.fromBlocks_mul_fromRows,
    Matrix.zero_mul, zero_add, add_zero, sectionValue, Matrix.toRows₂_fromRows,
    Matrix.toRows₁_fromRows, Matrix.det_mul, Matrix.det_transpose,
    Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
  rw [incidenceCayley_lower ε hε F, incidenceCayley_upper, Matrix.det_smul,
    Matrix.det_mul, Fintype.card_fin]
  simp only [positiveIncidence, negativeIncidence]
  ring

/-- Graph-image identities with invertible frame changes identify both actual
reference planes, with the order reversed for this Cayley convention. -/
theorem reference_ranges_of_graph_images (g : symplecticGroup (Fin n) ℂ)
    (ε : Fin n → ℝ) (A B : Mat ℂ n) (hA : IsUnit A) (hB : IsUnit B)
    (hp : g.val * positiveGraph ε = fromRows 0 B)
    (hm : g.val * negativeGraph ε = fromRows A 0) :
    (firstReference g : Set (Ambient n)) = Set.range (frameVector (negativeGraph ε)) ∧
    (secondReference g : Set (Ambient n)) = Set.range (frameVector (positiveGraph ε)) := by
  have hi : g⁻¹.val * g.val = 1 := congrArg Subtype.val (inv_mul_cancel g)
  have hn : negativeGraph ε = firstFrame g * A := by
    have hh := congrArg (fun H : Frame ℂ n ↦ g⁻¹.val * H) hm
    rw [← Matrix.mul_assoc, hi, Matrix.one_mul] at hh
    simpa only [firstFrame, Matrix.mul_assoc, Matrix.fromRows_mul,
      Matrix.one_mul, Matrix.zero_mul] using hh
  have hp' : positiveGraph ε = secondFrame g * B := by
    have hh := congrArg (fun H : Frame ℂ n ↦ g⁻¹.val * H) hp
    rw [← Matrix.mul_assoc, hi, Matrix.one_mul] at hh
    simpa only [secondFrame, Matrix.mul_assoc, Matrix.fromRows_mul,
      Matrix.one_mul, Matrix.zero_mul] using hh
  constructor
  · rw [hn, frame_range_mul _ _ hA, firstFrame_range]
  · rw [hp', frame_range_mul _ _ hB, secondFrame_range]

/-- The incidence difference itself admits a genuine complex symplectic
presentation whose unordered reference planes are exactly the two graph ranges.
The needed square root and both nonzero coefficients are constructed. -/
theorem exists_incidence_difference_presentation (hn : 0 < n) (ε : Fin n → ℝ)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    ∃ (h : symplecticGroup (Fin n) ℂ) (c : ℂ), c ≠ 0 ∧
      (∀ F : Frame ℂ n, sectionValue (h.val * F) =
        c * (positiveIncidence ε F - negativeIncidence ε F)) ∧
      (firstReference h : Set (Ambient n)) = Set.range (frameVector (negativeGraph ε)) ∧
      (secondReference h : Set (Ambient n)) = Set.range (frameVector (positiveGraph ε)) := by
  have he : IsUnit (complexSign ε) := by
    apply isUnit_iff_exists_inv.mpr
    exact ⟨complexSign ε, complexSign_square ε hε⟩
  let k : ℂ := (Complex.I / 2) ^ n * (complexSign ε).det
  have hk : k ≠ 0 := mul_ne_zero (pow_ne_zero _
    (div_ne_zero Complex.I_ne_zero (by norm_num)))
      ((Matrix.isUnit_iff_isUnit_det _).mp he).ne_zero
  obtain ⟨q, hq⟩ := IsAlgClosed.exists_pow_nat_eq k (show 0 < 2 by omega)
  have hq0 : q ≠ 0 := by
    intro hh
    apply hk
    simpa [hh] using hq.symm
  let j : Fin n := ⟨0, hn⟩
  let D : Mat ℂ n := diagonal (fun i ↦ if i = j then q else 1)
  have hd : D.det = q := by simp [D, Matrix.det_diagonal]
  have hD : IsUnit D.det := isUnit_iff_ne_zero.mpr (hd ▸ hq0)
  let h : symplecticGroup (Fin n) ℂ := complexBlockCongruence D hD *
    ⟨incidenceCayley ε, incidenceCayley_symplectic ε hε⟩
  refine ⟨h, -q, neg_ne_zero.mpr hq0, ?_, ?_⟩
  · intro F
    change sectionValue ((complexBlockCongruence D hD).val * incidenceCayley ε * F) = _
    rw [Matrix.mul_assoc, section_blockCongruence_cayley ε hε D hD F, hd]
    change q⁻¹ * k * negativeIncidence ε F - q * positiveIncidence ε F = _
    rw [← hq]
    field_simp
    ring
  · have hA : IsUnit ((2 : ℂ) • D) :=
      isUnit_smul_matrix _ (by norm_num) D ((Matrix.isUnit_iff_isUnit_det _).mpr hD)
    have hB : IsUnit (D⁻¹.transpose * (Complex.I • complexSign ε)) := by
      apply IsUnit.mul
      · rw [Matrix.isUnit_transpose, Matrix.isUnit_nonsing_inv_iff]
        exact (Matrix.isUnit_iff_isUnit_det _).mpr hD
      · exact isUnit_smul_matrix _ Complex.I_ne_zero _ he
    apply reference_ranges_of_graph_images h ε ((2 : ℂ) • D)
      (D⁻¹.transpose * (Complex.I • complexSign ε)) hA hB
    · change (complexBlockCongruence D hD).val * incidenceCayley ε * positiveGraph ε = _
      rw [Matrix.mul_assoc, (incidenceCayley_graphs ε hε).1]
      simp [complexBlockCongruence, Matrix.fromBlocks_mul_fromRows]
    · change (complexBlockCongruence D hD).val * incidenceCayley ε * negativeGraph ε = _
      rw [Matrix.mul_assoc, (incidenceCayley_graphs ε hε).2]
      simp [complexBlockCongruence, Matrix.fromBlocks_mul_fromRows]

/-- Every symplectic presentation proportional to the incidence difference has
precisely the unordered pair of the positive and negative graph ranges. The
identification follows from the existing intrinsic-pair uniqueness theorem. -/
theorem incidence_difference_reference_pair (hn : 3 ≤ n)
    (g : symplecticGroup (Fin n) ℂ) (ε : Fin n → ℝ)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (a c : ℂ) (ha : a ≠ 0) (hc : c ≠ 0)
    (hf : ∀ F : Frame ℂ n, a * sectionValue (g.val * F) =
      c * (positiveIncidence ε F - negativeIncidence ε F)) :
    ({(firstReference g : Set (Ambient n)), (secondReference g : Set (Ambient n))} :
      Set (Set (Ambient n))) =
      {Set.range (frameVector (positiveGraph ε)),
        Set.range (frameVector (negativeGraph ε))} := by
  obtain ⟨h, d, hd, hh, hP, hQ⟩ :=
    exists_incidence_difference_presentation (by omega) ε hε
  have hs (F : Frame ℂ n) : sectionValue (g.val * F) =
      (c / (a * d)) * sectionValue (h.val * F) := by
    apply mul_left_cancel₀ ha
    rw [hf, hh]
    field_simp
  have hp := presentation_pair_unique hn g h (c / (a * d))
    (div_ne_zero hc (mul_ne_zero ha hd)) (fun F _ ↦ hs F)
  have he := congrArg (fun S : Set (Submodule ℂ (Ambient n)) ↦
    (fun W : Submodule ℂ (Ambient n) ↦ (W : Set (Ambient n))) '' S) hp
  simp only [pairImage, Set.image_pair] at he
  change ({(firstReference g : Set (Ambient n)), (secondReference g : Set (Ambient n))} :
    Set (Set (Ambient n))) =
    {(firstReference h : Set (Ambient n)), (secondReference h : Set (Ambient n))} at he
  rw [hP, hQ] at he
  exact he.trans (Set.pair_comm _ _)

/-- The complex proportionality and actual unordered reference-pair identification
hold for the SAME real symplectic change supplied by phase absorption. -/
theorem exchanged_complex_normal_form_with_pair (hn : 3 ≤ n)
    (g : symplecticGroup (Fin n) ℂ)
    (hzero : ∀ F : Frame ℂ n, IsLagrangian F →
      (sectionValue (g.val * conjugateFrame F) = 0 ↔ sectionValue (g.val * F) = 0))
    (hex : conjugatePlane (firstReference g) = secondReference g) :
    ∃ (s : symplecticGroup (Fin n) ℝ) (ε : Fin n → ℝ) (a c : ℂ),
      (∀ i, ε i = 1 ∨ ε i = -1) ∧ a ≠ 0 ∧ c ≠ 0 ∧
      (∀ F : Frame ℂ n,
        a * sectionValue ((g.val * (complexSymplectic s).val) * F) =
          c * (positiveIncidence ε F - negativeIncidence ε F)) ∧
      ({(firstReference (g * complexSymplectic s) : Set (Ambient n)),
        (secondReference (g * complexSymplectic s) : Set (Ambient n))} :
          Set (Set (Ambient n))) =
        {Set.range (frameVector (positiveGraph ε)),
          Set.range (frameVector (negativeGraph ε))} := by
  obtain ⟨s, ε, a, c, hε, ha, hc, hf⟩ :=
    exchanged_complex_section_normal_form hn g hzero hex
  exact ⟨s, ε, a, c, hε, ha, hc, hf,
    incidence_difference_reference_pair hn (g * complexSymplectic s) ε hε a c ha hc hf⟩

end

end IntegrableSystems.HeavenlyLattice.FKNExchangedComplexSection
