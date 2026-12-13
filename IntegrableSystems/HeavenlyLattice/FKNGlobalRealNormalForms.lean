module

public import Mathlib
public import IntegrableSystems.HeavenlyLattice.FKNExchangedComplexSection
public import IntegrableSystems.HeavenlyLattice.FKNSignatureOrdering
public import IntegrableSystems.HeavenlyLattice.FKNSplitLevelNormalization

public section

/-!
# Global real normal forms of the complex determinant orbit

The only geometric input is a complex symplectic presentation whose global
complex zero set on Lagrangian frames is invariant under conjugation, in
 dimension at least three. No type of reference pair is assumed.

* `split_complex_frame_identity` extends the normalized real split identity
  to every complex Lagrangian frame, including singular projections. It uses
  polynomial interpolation on symmetric graphs followed by shear density.
* `ordered_imaginary_identity` orders an arbitrary sign diagonal, with a
  nonzero real proportionality constant on every real frame.
* `exchanged_ordered_complex_identity` extends the ordered exchanged section
  identity to every complex frame, without a rank or isotropy restriction.
* `global_real_normal_forms` derives a single real symplectic change and a
  global complex section proportionality, either to a level `1` or `-1`
  (only `1` in odd dimension), or to the incidence difference for
  `standardSigns n q`, where `q ≤ n / 2`.
* `global_real_normal_forms_with_graphs` gives both the global complex zero
  set and the real symmetric graph equation for the SAME map. The graph
  equations are `det U = e` and `conjForm n q U = 0`, respectively.

These statements close the algebraic existence and global frame transport
parts of Astra L5/M4, and the split sign normalization portion of L1.
They do not assert uniqueness of the real orbits or an analytic PDE bridge.
There is no remaining gap in the stated algebraic existence theorem.
-/

namespace IntegrableSystems.HeavenlyLattice.FKNGlobalRealNormalForms

open Matrix Polynomial FKNGlobalDetPair FKNDetOrbitPair FKNDetPairGalois
  FKNSplitRealPair FKNFrameDensity FKNSplitLevelNormalization
  FKNExchangedPairForm FKNExchangedRealBasis FKNExchangedPhase FKNExchangedComplexSection
  FKNSignatureOrdering

noncomputable section

variable {n : ℕ}

set_option backward.isDefEq.respectTransparency false

/-- Real pencil through the real and imaginary parts of a symmetric matrix. -/
@[expose] def symmetricLine (U : Mat ℂ n) (t : ℝ) : Mat ℝ n :=
  Matrix.of fun i j ↦ (U i j).re + t * (U i j).im

/-- The same pencil with a polynomial parameter. -/
@[expose] def symmetricPolynomial (U : Mat ℂ n) : Mat ℂ[X] n :=
  Matrix.of fun i j ↦ C ((U i j).re : ℂ) + X * C ((U i j).im : ℂ)

/-- Symmetry is preserved on the real pencil. -/
theorem symmetricLine_isSymm (U : Mat ℂ n) (hU : U.IsSymm) (t : ℝ) :
    (symmetricLine U t).IsSymm := by
  change (symmetricLine U t).transpose = symmetricLine U t
  ext i j
  change (U j i).re + t * (U j i).im = (U i j).re + t * (U i j).im
  rw [hU.apply j i]

/-- Real evaluation gives the complexification of the real pencil. -/
theorem symmetricPolynomial_eval_real (U : Mat ℂ n) (t : ℝ) :
    (symmetricPolynomial U).map (Polynomial.evalRingHom (t : ℂ)) =
      complexMatrix (symmetricLine U t) := by
  ext i j
  simp [symmetricPolynomial, symmetricLine, complexMatrix]
  ring

/-- Evaluation at the imaginary unit gives the original matrix. -/
theorem symmetricPolynomial_eval_I (U : Mat ℂ n) :
    (symmetricPolynomial U).map (Polynomial.evalRingHom Complex.I) = U := by
  ext i j
  change (C ((U i j).re : ℂ) + X * C ((U i j).im : ℂ)).eval Complex.I = _
  simp only [eval_add, eval_C, eval_mul, eval_X]
  rw [mul_comm]
  exact Complex.re_add_im _

/-- A real symmetric graph identity determines the complex symmetric graph
identity, with its original scalar coefficients. -/
theorem split_graph_interpolation (M : Big ℂ n) (a c : ℂ) (e : ℝ)
    (hreal : ∀ U : Mat ℝ n, U.IsSymm →
      a * sectionValue (M * complexMatrix (fromRows 1 U)) =
        c * ((levelSection e (fromRows 1 U) : ℝ) : ℂ)) :
    ∀ U : Mat ℂ n, U.IsSymm →
      a * sectionValue (M * fromRows 1 U) = c * levelSection (e : ℂ) (fromRows 1 U) := by
  intro U hU
  let P : Frame ℂ[X] n := fromRows 1 (symmetricPolynomial U)
  have hev (z : ℂ) : P.map (Polynomial.evalRingHom z) =
      fromRows 1 ((symmetricPolynomial U).map (Polynomial.evalRingHom z)) := by
    ext i j
    cases i <;> simp [P, Matrix.map_apply, Matrix.one_apply, apply_ite]
  have hp : C a * sectionPolynomial M P = C c * levelSection (C (e : ℂ)) P := by
    apply polynomial_eq_of_real_evaluations
    intro t
    simp only [eval_mul, eval_C, sectionPolynomial_eval]
    have hl : (levelSection (C (e : ℂ)) P).eval (t : ℂ) =
        levelSection (e : ℂ) (P.map (Polynomial.evalRingHom (t : ℂ))) := by
      simpa only [Polynomial.coe_evalRingHom, eval_C] using
        (levelSection_map (Polynomial.evalRingHom (t : ℂ)) (C (e : ℂ)) P).symm
    rw [hl, hev, symmetricPolynomial_eval_real]
    have hh := hreal (symmetricLine U t) (symmetricLine_isSymm U hU t)
    have hm := levelSection_map Complex.ofRealHom e (fromRows 1 (symmetricLine U t))
    change levelSection (e : ℂ) (complexMatrix (fromRows 1 (symmetricLine U t))) =
      ((levelSection e (fromRows 1 (symmetricLine U t)) : ℝ) : ℂ) at hm
    rw [← hm] at hh
    simpa only [complexMatrix_fromRows, complexMatrix_one] using hh
  have hi := congrArg (Polynomial.eval Complex.I) hp
  simp only [eval_mul, eval_C, sectionPolynomial_eval] at hi
  have hl : (levelSection (C (e : ℂ)) P).eval Complex.I =
      levelSection (e : ℂ) (P.map (Polynomial.evalRingHom Complex.I)) :=
    by simpa only [Polynomial.coe_evalRingHom, eval_C] using
      (levelSection_map (Polynomial.evalRingHom Complex.I) (C (e : ℂ)) P).symm
  rw [hl, hev, symmetricPolynomial_eval_I] at hi
  exact hi

/-- The homogeneous level is polynomial on every upper shear line. -/
theorem level_polynomialOnShears (e : ℂ) :
    PolynomialOnShears (fun F : Frame ℂ n ↦ levelSection e F) := by
  intro F S _
  refine ⟨levelSection (C e) (shearPolynomial F S), fun t ↦ ?_⟩
  change (Polynomial.evalRingHom t) (levelSection _ _) = _
  rw [← levelSection_map, shearPolynomial_eval]
  simp

/-- Complex graph interpolation followed by density preserves the exact
split section identity on all complex Lagrangian frames. -/
theorem split_identity_complexification (M : Big ℂ n) (a c : ℂ) (e : ℝ)
    (hreal : ∀ F : Frame ℝ n, IsLagrangian F →
      a * sectionValue (M * complexMatrix F) = c * ((levelSection e F : ℝ) : ℂ)) :
    ∀ F : Frame ℂ n, IsLagrangian F →
      a * sectionValue (M * F) = c * levelSection (e : ℂ) F := by
  apply eq_on_frames_of_graphs
    (fun F ↦ a * sectionValue (M * F))
    (fun F ↦ c * levelSection (e : ℂ) F) (fun A ↦ A.det)
    (polynomialOnShears_const_mul (pullback_section_polynomialOnShears M) a)
    (polynomialOnShears_const_mul (level_polynomialOnShears (e : ℂ)) c)
  · intro F A _
    rw [← Matrix.mul_assoc, sectionValue_reframe]
    ring
  · intro F A _
    rw [levelSection_reframe]
    ring
  · apply split_graph_interpolation
    intro U hU
    exact hreal _ (lagrangian_graph U hU)

/-- A single real change gives the split normal form globally over the complex
Lagrangian Grassmannian. The sign and coefficients are derived from reality. -/
theorem split_complex_frame_identity (hn : 3 ≤ n) (g : symplecticGroup (Fin n) ℂ)
    (hzero : ∀ F : Frame ℂ n, IsLagrangian F →
      (sectionValue (g.val * conjugateFrame F) = 0 ↔ sectionValue (g.val * F) = 0))
    (hP : conjugatePlane (firstReference g) = firstReference g)
    (hQ : conjugatePlane (secondReference g) = secondReference g) :
    ∃ (s : symplecticGroup (Fin n) ℝ) (a c : ℂ) (e : ℝ),
      a ≠ 0 ∧ c ≠ 0 ∧ (e = 1 ∨ e = -1) ∧ (Odd n → e = 1) ∧
      ∀ F : Frame ℂ n, IsLagrangian F →
        a * sectionValue ((g.val * (complexSymplectic s).val) * F) =
          c * levelSection (e : ℂ) F := by
  obtain ⟨s, a, c, e, ha, hc, he, ho, hs⟩ :=
    split_normalized_frame_identity hn g hzero hP hQ
  exact ⟨s, a, (c : ℂ), e, ha, Complex.ofReal_ne_zero.mpr hc, he, ho,
    split_identity_complexification _ a (c : ℂ) e hs⟩

/-- Choosing the minority orientation changes the imaginary incidence by a
single real sign, simultaneously on all real frames. -/
theorem orientation_imaginary_identity (ε : Fin n → ℝ) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ F : Frame ℝ n,
      (positiveIncidence ε (complexMatrix F)).im =
        σ * (positiveIncidence (orientedSigns ε) (complexMatrix F)).im := by
  rcases orientedSigns_eq_or_neg ε with he | he
  · exact ⟨1, Or.inl rfl, fun F ↦ by rw [he, one_mul]⟩
  · refine ⟨-1, Or.inr rfl, fun F ↦ ?_⟩
    rw [he, positiveIncidence_neg_real]
    simp

/-- A single real symplectic permutation orders an arbitrary sign diagonal.
The exact nonzero coefficient is retained, so this is a section identity. -/
theorem ordered_imaginary_identity (ε : Fin n → ℝ)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    ∃ (r : symplecticGroup (Fin n) ℝ) (q : ℕ) (k : ℝ),
      q ≤ n / 2 ∧ k ≠ 0 ∧ ∀ F : Frame ℝ n,
        (positiveIncidence ε (complexMatrix (r.val * F))).im =
          k * (positiveIncidence (standardSigns n q) (complexMatrix F)).im := by
  obtain ⟨p, hp, _⟩ := exists_ordering ε hε
  obtain ⟨σ, hσ, hσF⟩ := orientation_imaginary_identity ε
  let r := orderingSymplectic p
  let d := (permutationMatrix p).det
  have hd : d ≠ 0 := permutationMatrix_det_ne_zero p
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  refine ⟨r⁻¹, minority ε, σ * d⁻¹, minority_le_half ε hε,
    mul_ne_zero hσ0 (inv_ne_zero hd), fun F ↦ ?_⟩
  have hi : blockPermutation p * r⁻¹.val = 1 :=
    congrArg Subtype.val (mul_inv_cancel r)
  have hh := positiveIncidence_permutation (orientedSigns ε)
    (standardSigns n (minority ε)) p hp (r⁻¹.val * F)
  rw [← Matrix.mul_assoc, hi, Matrix.one_mul] at hh
  have him : (positiveIncidence (standardSigns n (minority ε)) (complexMatrix F)).im =
      d * (positiveIncidence (orientedSigns ε) (complexMatrix (r⁻¹.val * F))).im := by
    simpa only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero] using congrArg Complex.im hh
  rw [hσF, him]
  field_simp

/-- Ordered exchanged normal form as an exact identity on all complex frames.
The real permutation and the phase normalization are composed before polynomial
interpolation; no density hypothesis on real Lagrangian frames is needed. -/
theorem exchanged_ordered_complex_identity (hn : 3 ≤ n)
    (g : symplecticGroup (Fin n) ℂ)
    (hzero : ∀ F : Frame ℂ n, IsLagrangian F →
      (sectionValue (g.val * conjugateFrame F) = 0 ↔ sectionValue (g.val * F) = 0))
    (hex : conjugatePlane (firstReference g) = secondReference g) :
    ∃ (s : symplecticGroup (Fin n) ℝ) (a c : ℂ) (q : ℕ),
      a ≠ 0 ∧ c ≠ 0 ∧ q ≤ n / 2 ∧ ∀ F : Frame ℂ n,
        a * sectionValue ((g.val * (complexSymplectic s).val) * F) =
          c * (positiveIncidence (standardSigns n q) F -
            negativeIncidence (standardSigns n q) F) := by
  obtain ⟨s, ε, a, b, hε, ha, hb, hs⟩ :=
    exchanged_real_section_normal_form hn g hzero hex
  obtain ⟨r, q, k, hq, hk, hr⟩ := ordered_imaginary_identity ε hε
  refine ⟨s * r, a, ((b * k : ℝ) : ℂ) / (2 * Complex.I), q, ha,
    div_ne_zero (Complex.ofReal_ne_zero.mpr (mul_ne_zero hb hk))
      (mul_ne_zero (by norm_num) Complex.I_ne_zero), hq, ?_⟩
  apply real_imaginary_section_interpolation _ (standardSigns n q) a (b * k)
  intro F
  have hh := hs (r.val * F)
  rw [hr, Complex.ofReal_mul] at hh
  rw [complexSymplectic_mul]
  simpa only [Submonoid.coe_mul, complexSymplectic_val, complexMatrix_mul,
    Matrix.mul_assoc, Complex.ofReal_mul, mul_assoc] using hh

/-- Global existence for every conjugation-invariant complex determinant zero
set in dimension at least three. The reference-pair alternative is derived,
not supplied. The SAME real symplectic map works on every complex Lagrangian
frame; all coefficients and the model parameter are fixed globally. -/
theorem global_real_normal_forms (hn : 3 ≤ n)
    (g : symplecticGroup (Fin n) ℂ)
    (hzero : ∀ F : Frame ℂ n, IsLagrangian F →
      (sectionValue (g.val * conjugateFrame F) = 0 ↔ sectionValue (g.val * F) = 0)) :
    ∃ (s : symplecticGroup (Fin n) ℝ) (a c : ℂ), a ≠ 0 ∧ c ≠ 0 ∧
      ((∃ e : ℝ, (e = 1 ∨ e = -1) ∧ (Odd n → e = 1) ∧
        ∀ F : Frame ℂ n, IsLagrangian F →
          a * sectionValue ((g.val * (complexSymplectic s).val) * F) =
            c * levelSection (e : ℂ) F) ∨
       (∃ q : ℕ, q ≤ n / 2 ∧ ∀ F : Frame ℂ n,
          a * sectionValue ((g.val * (complexSymplectic s).val) * F) =
            c * (positiveIncidence (standardSigns n q) F -
              negativeIncidence (standardSigns n q) F))) := by
  rcases fixed_or_exchanged_with_form hn g hzero with ⟨hP, hQ⟩ | ⟨hex, _⟩
  · obtain ⟨s, a, c, e, ha, hc, he, ho, hf⟩ :=
      split_complex_frame_identity hn g hzero hP hQ
    exact ⟨s, a, c, ha, hc, Or.inl ⟨e, he, ho, hf⟩⟩
  · obtain ⟨s, a, c, q, ha, hc, hq, hf⟩ :=
      exchanged_ordered_complex_identity hn g hzero hex
    exact ⟨s, a, c, ha, hc, Or.inr ⟨q, hq, hf⟩⟩

/-- Nonzero section factors preserve the zero equation. -/
theorem zero_iff_of_nonzero_scalars {a c z w : ℂ}
    (ha : a ≠ 0) (hc : c ≠ 0) (h : a * z = c * w) : z = 0 ↔ w = 0 := by
  calc
    z = 0 ↔ a * z = 0 := by simp [ha]
    _ ↔ c * w = 0 := by rw [h]
    _ ↔ w = 0 := by simp [hc]

/-- The complexification of a real symmetric graph is a Lagrangian frame. -/
theorem complex_graph_lagrangian (U : Mat ℝ n) (hU : U.IsSymm) :
    IsLagrangian (complexMatrix (fromRows 1 U)) := by
  rw [complexMatrix_fromRows, complexMatrix_one]
  apply lagrangian_graph
  change (complexMatrix U).transpose = complexMatrix U
  rw [← complexMatrix_transpose, hU.eq]

/-- The complex homogeneous level equation on a real graph is exactly the
real determinant equation, without a nonsingularity condition on the graph. -/
theorem real_level_graph_zero_iff (e : ℝ) (U : Mat ℝ n) :
    levelSection (e : ℂ) (complexMatrix (fromRows 1 U)) = 0 ↔ U.det = e := by
  have hm := levelSection_map Complex.ofRealHom e (fromRows 1 U)
  change levelSection (e : ℂ) (complexMatrix (fromRows 1 U)) =
    ((levelSection e (fromRows 1 U) : ℝ) : ℂ) at hm
  rw [hm, levelSection_graph, Complex.ofReal_eq_zero, sub_eq_zero]

/-- On real graphs, the ordered complex incidence difference vanishes exactly
when the existing real polynomial `conjForm` vanishes. -/
theorem real_incidence_graph_zero_iff (q : ℕ) (U : Mat ℝ n) :
    positiveIncidence (standardSigns n q) (complexMatrix (fromRows 1 U)) -
      negativeIncidence (standardSigns n q) (complexMatrix (fromRows 1 U)) = 0 ↔
        FKNRealDescent.conjForm n q U = 0 := by
  rw [sub_eq_zero, incidence_difference_real_zero_iff,
    ← standardDeterminant_zero_iff, standardDeterminant_graph]

/-- Global complex zero-set normal form and actual real graph transport by
one and the same real symplectic map. The real graph is acted on before scalar
extension; no fractional graph action or invertibility premise is involved.
No pair type, section rescaling, or signature is assumed. -/
theorem global_real_normal_forms_with_graphs (hn : 3 ≤ n)
    (g : symplecticGroup (Fin n) ℂ)
    (hzero : ∀ F : Frame ℂ n, IsLagrangian F →
      (sectionValue (g.val * conjugateFrame F) = 0 ↔ sectionValue (g.val * F) = 0)) :
    ∃ s : symplecticGroup (Fin n) ℝ,
      ((∃ e : ℝ, (e = 1 ∨ e = -1) ∧ (Odd n → e = 1) ∧
        (∀ F : Frame ℂ n, IsLagrangian F →
          (sectionValue ((g.val * (complexSymplectic s).val) * F) = 0 ↔
            levelSection (e : ℂ) F = 0)) ∧
        ∀ U : Mat ℝ n, U.IsSymm →
          (sectionValue (g.val * complexMatrix (s.val * (fromRows 1 U : Frame ℝ n))) = 0 ↔
            U.det = e)) ∨
       (∃ q : ℕ, q ≤ n / 2 ∧
        (∀ F : Frame ℂ n, IsLagrangian F →
          (sectionValue ((g.val * (complexSymplectic s).val) * F) = 0 ↔
            positiveIncidence (standardSigns n q) F -
              negativeIncidence (standardSigns n q) F = 0)) ∧
        ∀ U : Mat ℝ n, U.IsSymm →
          (sectionValue (g.val * complexMatrix (s.val * (fromRows 1 U : Frame ℝ n))) = 0 ↔
            FKNRealDescent.conjForm n q U = 0))) := by
  obtain ⟨s, a, c, ha, hc, hform⟩ := global_real_normal_forms hn g hzero
  rcases hform with ⟨e, he, ho, hf⟩ | ⟨q, hq, hf⟩
  · have hz (F : Frame ℂ n) (hF : IsLagrangian F) :
        sectionValue ((g.val * (complexSymplectic s).val) * F) = 0 ↔
          levelSection (e : ℂ) F = 0 :=
      zero_iff_of_nonzero_scalars ha hc (hf F hF)
    refine ⟨s, Or.inl ⟨e, he, ho, hz, fun U hU ↦ ?_⟩⟩
    have hh := (hz _ (complex_graph_lagrangian U hU)).trans
      (real_level_graph_zero_iff e U)
    simpa only [complexMatrix_mul, complexSymplectic_val, Matrix.mul_assoc] using hh
  · have hz (F : Frame ℂ n) :
        sectionValue ((g.val * (complexSymplectic s).val) * F) = 0 ↔
          positiveIncidence (standardSigns n q) F -
            negativeIncidence (standardSigns n q) F = 0 :=
      zero_iff_of_nonzero_scalars ha hc (hf F)
    refine ⟨s, Or.inr ⟨q, hq, fun F _ ↦ hz F, fun U _ ↦ ?_⟩⟩
    have hh := (hz (complexMatrix (fromRows 1 U))).trans
      (real_incidence_graph_zero_iff q U)
    simpa only [complexMatrix_mul, complexSymplectic_val, Matrix.mul_assoc] using hh

end

end IntegrableSystems.HeavenlyLattice.FKNGlobalRealNormalForms
