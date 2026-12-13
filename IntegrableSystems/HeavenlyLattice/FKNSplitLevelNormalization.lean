module

public import Mathlib
public import IntegrableSystems.HeavenlyLattice.FKNSplitRealPair
public import IntegrableSystems.HeavenlyLattice.FKNDetZeroSetPair

public section

/-!
# Normalization of a split real determinant level

The input is a complex symplectic determinant presentation with conjugation-invariant
**global** zero locus on Lagrangian frames and two individually conjugation-fixed
reference planes. The dimension hypothesis is `n ≥ 3`.

Main results and exact scope (Astra L1/L5/M4, split case):

* `split_real_frame_normal_form` derives a nonzero real level from zero-set reality,
  and extends the graph identity to all real Lagrangian frames by polynomial shear
  density and determinant homogeneity. Singular projections are included.
* `levelSection_blockScale` and `levelSection_swap` give homogeneous identities for
  the real symplectic changes `diag(A,A⁻ᵀ)` and `J`. They require no inverse of a
  graph matrix.
* `normalize_nonzero_level` normalizes any nonzero real level to `1` or `-1`,
  using a real square root to prescribe `det A`. For odd dimension the swap removes
  the negative sign.
* `split_normalized_frame_identity` and `split_normalized_frame_zero_iff` give a
  single real symplectic change and one fixed sign on the full real frame locus.
* `split_odd_normalization` gives `det U = 1`; `split_even_normalization` gives
  `det U = e` for a single `e ∈ {1,-1}` on every real symmetric graph.
* `pair_preserving_block_shape` derives the full diagonal/antidiagonal alternative
  from preservation of the actual unordered pair. `even_signs_distinct` proves
  the two even signs inequivalent under every such real symplectic map.
  These normalization and distinction results close the split orbit part of
  Astra L1/L5/M4; they do not claim the full real-form classification.

The final normalization statements concern the entire real frame zero set, and
hence every real symmetric graph, including singular graph matrices. They do not
assert an analytic local-to-global continuation theorem or classify the exchanged
reference-plane case. No gap remains in the split normalization or in the
even-sign distinction for pair-preserving maps proved here.
-/

namespace IntegrableSystems.HeavenlyLattice.FKNSplitLevelNormalization

open Matrix Polynomial FKNGlobalDetPair FKNDetOrbitPair FKNDetPairGalois
  FKNSplitRealPair FKNDetZeroSetPair FKNFrameDensity

noncomputable section

variable {n : ℕ}

/-- The homogeneous level section, defined independently of any normalization. -/
@[expose] def levelSection {R : Type*} [CommRing R] (t : R) (F : Frame R n) : R :=
  F.toRows₂.det - t * F.toRows₁.det

/-- This identity includes singular changes of column basis. -/
theorem levelSection_reframe {R : Type*} [CommRing R]
    (t : R) (F : Frame R n) (A : Mat R n) :
    levelSection t (F * A) = A.det * levelSection t F := by
  rw [← Matrix.fromRows_toRows F, Matrix.fromRows_mul]
  simp only [levelSection, Matrix.toRows₂_fromRows, Matrix.toRows₁_fromRows,
    Matrix.det_mul]
  ring

/-- The level section commutes with extension of scalars. -/
theorem levelSection_map {R T : Type*} [CommRing R] [CommRing T]
    (φ : R →+* T) (t : R) (F : Frame R n) :
    levelSection (φ t) (F.map φ) = φ (levelSection t F) := by
  change (F.toRows₂.map φ).det - φ t * (F.toRows₁.map φ).det = _
  simp only [← RingHom.mapMatrix_apply, ← φ.map_det]
  simp only [levelSection, map_sub, map_mul]

/-- On a graph the homogeneous section is exactly the determinant equation. -/
theorem levelSection_graph {R : Type*} [CommRing R] (t : R) (U : Mat R n) :
    levelSection t (fromRows 1 U) = U.det - t := by
  simp [levelSection]

/-- Upper shearing commutes with real scalar extension. -/
theorem complexMatrix_shear (F : Frame ℝ n) (S : Mat ℝ n) (t : ℝ) :
    complexMatrix (shearFrame F S t) =
      shearFrame (complexMatrix F) (complexMatrix S) (t : ℂ) := by
  ext i j
  cases i with
  | inl i =>
    change (((F.toRows₁ i j + t * (S * F.toRows₂) i j : ℝ) : ℂ)) = _
    rw [Complex.ofReal_add, Complex.ofReal_mul]
    change _ + (t : ℂ) * (complexMatrix (S * F.toRows₂)) i j =
      _ + (t : ℂ) * (complexMatrix S * complexMatrix F.toRows₂) i j
    rw [complexMatrix_mul]
    rfl
  | inr i => rfl

/-- Graph equality extends to every real Lagrangian frame. The codomain is
complex, while the interpolation parameters and reframing matrices remain real. -/
theorem real_graph_identity_to_frames (M : Big ℂ n) (a c : ℂ) (t : ℝ)
    (hgraph : ∀ U : Mat ℝ n, U.IsSymm →
      a * sectionValue (M * (complexMatrix (fromRows 1 U) : Frame ℂ n) : Frame ℂ n) = c * (U.det - t))
    (F : Frame ℝ n) (hF : IsLagrangian F) :
    a * sectionValue (M * complexMatrix F) = c * ((levelSection t F : ℝ) : ℂ) := by
  obtain ⟨S, hS, _, hdet⟩ := exists_shear_generically_in_graphChart F hF
  obtain ⟨p, hp⟩ := pullback_section_polynomialOnShears M
    (complexMatrix F) (complexMatrix S) (by
      change (complexMatrix S).transpose = complexMatrix S
      rw [← complexMatrix_transpose, hS])
  let q : ℂ[X] := C a * p - C c *
    (levelSection (C (t : ℂ)) (shearPolynomial (complexMatrix F) (complexMatrix S)))
  have hq (r : ℝ) : q.eval (r : ℂ) =
      a * sectionValue (M * complexMatrix (shearFrame F S r)) -
        c * ((levelSection t (shearFrame F S r) : ℝ) : ℂ) := by
    simp only [q, eval_sub, eval_mul, eval_C, hp, ← complexMatrix_shear]
    congr 1
    congr 1
    change (Polynomial.evalRingHom (r : ℂ)) (levelSection (C (t : ℂ)) _) = _
    rw [← levelSection_map (Polynomial.evalRingHom (r : ℂ))]
    have heval : (Polynomial.evalRingHom (r : ℂ)) (C (t : ℂ)) = (t : ℂ) := by
      simp
    rw [heval, shearPolynomial_eval, ← complexMatrix_shear]
    exact levelSection_map Complex.ofRealHom t _
  have hzero : q = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    have hinf := (Polynomial.finite_setOfPred_isRoot hdet).infinite_compl
    apply (hinf.image Complex.ofReal_injective.injOn).mono
    rintro z ⟨r, hr, rfl⟩
    change q.eval (r : ℂ) = 0
    rw [hq]
    have hd : (shearFrame F S r).toRows₁.det ≠ 0 := by
      rw [← shear_top_det_eval]
      exact hr
    obtain ⟨U, hU, he⟩ := graph_reframe (shearFrame F S r)
      (shearFrame_isLagrangian F hF S hS r) hd
    rw [← he, complexMatrix_mul, ← Matrix.mul_assoc, sectionValue_reframe,
      levelSection_reframe]
    have hh := hgraph U hU
    rw [levelSection_graph, Complex.ofReal_mul, Complex.ofReal_sub]
    have hdmap : (complexMatrix (shearFrame F S r).toRows₁).det =
        ((shearFrame F S r).toRows₁.det : ℂ) :=
      (Complex.ofRealHom.map_det _).symm
    rw [hdmap]
    rw [mul_left_comm a _ _, hh]
    ring
  have hh := hq 0
  rw [hzero, eval_zero, shearFrame_zero] at hh
  exact sub_eq_zero.mp hh.symm

/-- Zero-set reality and fixed reference planes give the real level on every
real Lagrangian frame. Neither a rescaling nor a determinant level is an input. -/
theorem split_real_frame_normal_form (hn : 3 ≤ n) (g : symplecticGroup (Fin n) ℂ)
    (hzero : ∀ F : Frame ℂ n, IsLagrangian F →
      (sectionValue (g.val * conjugateFrame F) = 0 ↔ sectionValue (g.val * F) = 0))
    (hP : conjugatePlane (firstPlane.map (planeAction g⁻¹).toLinearMap) =
      firstPlane.map (planeAction g⁻¹).toLinearMap)
    (hQ : conjugatePlane (secondPlane.map (planeAction g⁻¹).toLinearMap) =
      secondPlane.map (planeAction g⁻¹).toLinearMap) :
    ∃ s : symplecticGroup (Fin n) ℝ, ∃ a : ℂ, ∃ c t : ℝ,
      a ≠ 0 ∧ c ≠ 0 ∧ t ≠ 0 ∧ ∀ F : Frame ℝ n, IsLagrangian F →
        a * sectionValue ((g.val * (complexSymplectic s).val) * complexMatrix F) =
          (c : ℂ) * ((levelSection t F : ℝ) : ℂ) := by
  obtain ⟨a, ha, hreal⟩ := exists_real_rescaling_of_zero_set_conjugation hn g hzero
  obtain ⟨s, c, t, hc, ht, hgraph⟩ :=
    split_real_section_normal_form (by omega) g hP hQ a ha hreal
  refine ⟨s, a, c, t, ha, hc, ht, ?_⟩
  intro F hF
  apply real_graph_identity_to_frames (g.val * (complexSymplectic s).val) a (c : ℂ) t ?_ F hF
  intro U _
  simpa only [complexMatrix_fromRows, complexMatrix_one] using hgraph U

/-- Standard block diagonal symplectic matrix with an arbitrary nonsingular block. -/
@[expose] def blockScale (A : Mat ℝ n) (hA : IsUnit A.det) :
    symplecticGroup (Fin n) ℝ :=
  ⟨fromBlocks A 0 0 A⁻¹.transpose, by
    apply SymplecticGroup.mem_iff'.2
    rw [Matrix.fromBlocks_transpose, Matrix.J, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply]
    simp [← Matrix.transpose_mul, Matrix.nonsing_inv_mul A hA]⟩

/-- Positive squares are the only level multipliers from an ordered block change.
This identity holds on arbitrary frames, including singular projections. -/
theorem levelSection_blockScale (A : Mat ℝ n) (hA : IsUnit A.det)
    (t : ℝ) (F : Frame ℝ n) :
    levelSection t ((blockScale A hA).val * F) =
      A.det⁻¹ * levelSection (t * A.det ^ 2) F := by
  rw [← Matrix.fromRows_toRows F]
  simp only [blockScale, Matrix.fromBlocks_mul_fromRows,
    Matrix.zero_mul, zero_add, add_zero, levelSection, Matrix.toRows₂_fromRows,
    Matrix.toRows₁_fromRows, Matrix.det_mul, Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
  field_simp [hA.ne_zero]

/-- The symplectic swap acts globally on frames; no graph inverse occurs. -/
theorem levelSection_swap (t : ℝ) (F : Frame ℝ n) :
    levelSection t ((SymplecticGroup.symJ (Fin n) ℝ).val * F) =
      F.toRows₁.det - t * (-1 : ℝ) ^ n * F.toRows₂.det := by
  have hm : (SymplecticGroup.symJ (Fin n) ℝ).val * F =
      fromRows (-F.toRows₂) F.toRows₁ := by
    change J (Fin n) ℝ * F = _
    calc
      J (Fin n) ℝ * F = J (Fin n) ℝ * fromRows F.toRows₁ F.toRows₂ := by
        rw [Matrix.fromRows_toRows]
      _ = _ := by
        rw [Matrix.J, Matrix.fromBlocks_mul_fromRows]
        simp
  rw [hm]
  simp [levelSection, Matrix.det_neg, mul_assoc]


/-- A concrete nonsingular block with any prescribed nonzero determinant. -/
theorem exists_matrix_det (hn : 0 < n) (d : ℝ) (hd : d ≠ 0) :
    ∃ A : Mat ℝ n, A.det = d ∧ IsUnit A.det := by
  let j : Fin n := ⟨0, hn⟩
  refine ⟨diagonal (fun i ↦ if i = j then d else 1), ?_, ?_⟩
  · simp [Matrix.det_diagonal]
  · simpa [Matrix.det_diagonal] using isUnit_iff_ne_zero.mpr hd

/-- A nonzero real level can be scaled to its sign with a real determinant. -/
theorem exists_level_square (t : ℝ) (ht : t ≠ 0) :
    ∃ d : ℝ, d ≠ 0 ∧ t * d ^ 2 = if 0 < t then 1 else -1 := by
  refine ⟨Real.sqrt (|t|⁻¹), ?_, ?_⟩
  · exact ne_of_gt (Real.sqrt_pos.2 (inv_pos.2 (abs_pos.2 ht)))
  · rw [Real.sq_sqrt (le_of_lt (inv_pos.2 (abs_pos.2 ht)))]
    split_ifs with hp
    · rw [abs_of_pos hp, mul_inv_cancel₀ ht]
    · rw [abs_of_neg (lt_of_le_of_ne (le_of_not_gt hp) ht)]
      field_simp

/-- Every nonzero real level has a global real symplectic normalization.
Odd-dimensional negative levels are removed by the symplectic swap. -/
theorem normalize_nonzero_level (hn : 0 < n) (t : ℝ) (ht : t ≠ 0) :
    ∃ r : symplecticGroup (Fin n) ℝ, ∃ k e : ℝ,
      k ≠ 0 ∧ (e = 1 ∨ e = -1) ∧ (Odd n → e = 1) ∧
      ∀ F : Frame ℝ n, levelSection t (r.val * F) = k * levelSection e F := by
  obtain ⟨d, hd, he⟩ := exists_level_square t ht
  obtain ⟨A, hA, hu⟩ := exists_matrix_det hn d hd
  have hscale (F : Frame ℝ n) :
      levelSection t ((blockScale A hu).val * F) =
        d⁻¹ * levelSection (if 0 < t then 1 else -1) F := by
    rw [levelSection_blockScale, hA, he]
  by_cases hp : 0 < t
  · refine ⟨blockScale A hu, d⁻¹, 1, inv_ne_zero hd, Or.inl rfl, fun _ ↦ rfl, ?_⟩
    simpa only [ite_eq_left hp] using hscale
  · by_cases ho : Odd n
    · refine ⟨blockScale A hu * SymplecticGroup.symJ (Fin n) ℝ,
        -d⁻¹, 1, neg_ne_zero.mpr (inv_ne_zero hd), Or.inl rfl, fun _ ↦ rfl, ?_⟩
      intro F
      change levelSection t ((blockScale A hu).val *
        (SymplecticGroup.symJ (Fin n) ℝ).val * F) = _
      rw [Matrix.mul_assoc, hscale, ite_eq_right hp, levelSection_swap, ho.neg_one_pow]
      simp only [levelSection]
      ring
    · refine ⟨blockScale A hu, d⁻¹, -1, inv_ne_zero hd, Or.inr rfl, ?_, ?_⟩
      · intro h
        exact (ho h).elim
      · simpa only [ite_eq_right hp] using hscale

/-- Global split normalization of the actual section, with a single nonzero
complex rescaling and a single nonzero real coefficient on all real frames. -/
theorem split_normalized_frame_identity (hn : 3 ≤ n)
    (g : symplecticGroup (Fin n) ℂ)
    (hzero : ∀ F : Frame ℂ n, IsLagrangian F →
      (sectionValue (g.val * conjugateFrame F) = 0 ↔ sectionValue (g.val * F) = 0))
    (hP : conjugatePlane (firstPlane.map (planeAction g⁻¹).toLinearMap) =
      firstPlane.map (planeAction g⁻¹).toLinearMap)
    (hQ : conjugatePlane (secondPlane.map (planeAction g⁻¹).toLinearMap) =
      secondPlane.map (planeAction g⁻¹).toLinearMap) :
    ∃ s : symplecticGroup (Fin n) ℝ, ∃ a : ℂ, ∃ c e : ℝ,
      a ≠ 0 ∧ c ≠ 0 ∧ (e = 1 ∨ e = -1) ∧ (Odd n → e = 1) ∧
      ∀ F : Frame ℝ n, IsLagrangian F →
        a * sectionValue ((g.val * (complexSymplectic s).val) * complexMatrix F) =
          (c : ℂ) * ((levelSection e F : ℝ) : ℂ) := by
  obtain ⟨s, a, c, t, ha, hc, ht, hs⟩ :=
    split_real_frame_normal_form hn g hzero hP hQ
  obtain ⟨r, k, e, hk, he, ho, hr⟩ := normalize_nonzero_level (n := n) (by omega) t ht
  refine ⟨s * r, a, c * k, e, ha, mul_ne_zero hc hk, he, ho, ?_⟩
  intro F hF
  have hh := hs (r.val * F) (lagrangian_symplectic r F hF)
  rw [hr F, Complex.ofReal_mul] at hh
  rw [complexSymplectic_mul]
  change a * sectionValue ((g.val * ((complexSymplectic s).val *
    (complexSymplectic r).val)) * complexMatrix F) = _
  rw [complexMatrix_mul] at hh
  change a * sectionValue ((g.val * (complexSymplectic s).val) *
    ((complexSymplectic r).val * complexMatrix F)) = _ at hh
  simpa only [Matrix.mul_assoc, Complex.ofReal_mul, mul_assoc] using hh

/-- The normalization holds on the complete real Lagrangian-frame zero set. -/
theorem split_normalized_frame_zero_iff (hn : 3 ≤ n)
    (g : symplecticGroup (Fin n) ℂ)
    (hzero : ∀ F : Frame ℂ n, IsLagrangian F →
      (sectionValue (g.val * conjugateFrame F) = 0 ↔ sectionValue (g.val * F) = 0))
    (hP : conjugatePlane (firstPlane.map (planeAction g⁻¹).toLinearMap) =
      firstPlane.map (planeAction g⁻¹).toLinearMap)
    (hQ : conjugatePlane (secondPlane.map (planeAction g⁻¹).toLinearMap) =
      secondPlane.map (planeAction g⁻¹).toLinearMap) :
    ∃ s : symplecticGroup (Fin n) ℝ, ∃ e : ℝ,
      (e = 1 ∨ e = -1) ∧ (Odd n → e = 1) ∧
      ∀ F : Frame ℝ n, IsLagrangian F →
        (sectionValue ((g.val * (complexSymplectic s).val) * complexMatrix F) = 0 ↔
          levelSection e F = 0) := by
  obtain ⟨s, a, c, e, ha, hc, he, ho, hs⟩ :=
    split_normalized_frame_identity hn g hzero hP hQ
  refine ⟨s, e, he, ho, ?_⟩
  intro F hF
  have hh := hs F hF
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  constructor
  · intro hz
    rw [hz, mul_zero] at hh
    exact Complex.ofReal_injective ((mul_eq_zero.mp hh.symm).resolve_left hc')
  · intro hz
    rw [hz, Complex.ofReal_zero, mul_zero] at hh
    exact (mul_eq_zero.mp hh).resolve_left ha

/-- A single real symplectic change gives the normalized determinant graph
for every real symmetric matrix. Singular matrices are included explicitly by
the absence of any determinant-nonzero premise. -/
theorem split_normalized_graph_zero_iff (hn : 3 ≤ n)
    (g : symplecticGroup (Fin n) ℂ)
    (hzero : ∀ F : Frame ℂ n, IsLagrangian F →
      (sectionValue (g.val * conjugateFrame F) = 0 ↔ sectionValue (g.val * F) = 0))
    (hP : conjugatePlane (firstPlane.map (planeAction g⁻¹).toLinearMap) =
      firstPlane.map (planeAction g⁻¹).toLinearMap)
    (hQ : conjugatePlane (secondPlane.map (planeAction g⁻¹).toLinearMap) =
      secondPlane.map (planeAction g⁻¹).toLinearMap) :
    ∃ s : symplecticGroup (Fin n) ℝ, ∃ e : ℝ,
      (e = 1 ∨ e = -1) ∧ (Odd n → e = 1) ∧
      ∀ U : Mat ℝ n, U.IsSymm →
        (sectionValue ((g.val * (complexSymplectic s).val) *
          (fromRows 1 (complexMatrix U) : Frame ℂ n) : Frame ℂ n) = 0 ↔ U.det = e) := by
  obtain ⟨s, e, he, ho, hs⟩ := split_normalized_frame_zero_iff hn g hzero hP hQ
  refine ⟨s, e, he, ho, ?_⟩
  intro U hU
  simpa only [complexMatrix_fromRows, complexMatrix_one, levelSection_graph,
    sub_eq_zero] using hs (fromRows 1 U) (lagrangian_graph U hU)

/-- In odd dimension there is only the positive normalized split level. -/
theorem split_odd_normalization (hn : 3 ≤ n) (ho : Odd n)
    (g : symplecticGroup (Fin n) ℂ)
    (hzero : ∀ F : Frame ℂ n, IsLagrangian F →
      (sectionValue (g.val * conjugateFrame F) = 0 ↔ sectionValue (g.val * F) = 0))
    (hP : conjugatePlane (firstPlane.map (planeAction g⁻¹).toLinearMap) =
      firstPlane.map (planeAction g⁻¹).toLinearMap)
    (hQ : conjugatePlane (secondPlane.map (planeAction g⁻¹).toLinearMap) =
      secondPlane.map (planeAction g⁻¹).toLinearMap) :
    ∃ s : symplecticGroup (Fin n) ℝ, ∀ U : Mat ℝ n, U.IsSymm →
      (sectionValue ((g.val * (complexSymplectic s).val) *
        (fromRows 1 (complexMatrix U) : Frame ℂ n) : Frame ℂ n) = 0 ↔ U.det = 1) := by
  obtain ⟨s, e, _, he, hs⟩ := split_normalized_graph_zero_iff hn g hzero hP hQ
  exact ⟨s, by simpa only [he ho] using hs⟩

/-- In even dimension the normalized split level is one of the two signs.
The sign is fixed for the entire zero set, not chosen separately at each point. -/
theorem split_even_normalization (hn : 3 ≤ n) (_heven : Even n)
    (g : symplecticGroup (Fin n) ℂ)
    (hzero : ∀ F : Frame ℂ n, IsLagrangian F →
      (sectionValue (g.val * conjugateFrame F) = 0 ↔ sectionValue (g.val * F) = 0))
    (hP : conjugatePlane (firstPlane.map (planeAction g⁻¹).toLinearMap) =
      firstPlane.map (planeAction g⁻¹).toLinearMap)
    (hQ : conjugatePlane (secondPlane.map (planeAction g⁻¹).toLinearMap) =
      secondPlane.map (planeAction g⁻¹).toLinearMap) :
    ∃ s : symplecticGroup (Fin n) ℝ, ∃ e : ℝ, (e = 1 ∨ e = -1) ∧
      ∀ U : Mat ℝ n, U.IsSymm →
        (sectionValue ((g.val * (complexSymplectic s).val) *
          (fromRows 1 (complexMatrix U) : Frame ℂ n) : Frame ℂ n) = 0 ↔ U.det = e) := by
  obtain ⟨s, e, he, _, hs⟩ := split_normalized_graph_zero_iff hn g hzero hP hQ
  exact ⟨s, e, he, hs⟩

/-- Preservation of the actual unordered coordinate pair forces block diagonal
or block antidiagonal shape, without any assumed matrix normal form. -/
theorem pair_preserving_block_shape (r : symplecticGroup (Fin n) ℝ)
    (hp : pairImage r = {firstPlane, secondPlane}) :
    (r.val.toBlocks₁₂ = 0 ∧ r.val.toBlocks₂₁ = 0) ∨
      (r.val.toBlocks₁₁ = 0 ∧ r.val.toBlocks₂₂ = 0) := by
  rw [pairImage, Set.pair_eq_pair_iff] at hp
  rcases hp with ⟨hP, hQ⟩ | ⟨hP, hQ⟩
  · left
    constructor
    · ext i j
      have hv : planeAction r (0, Pi.single j 1) ∈
          secondPlane.map (planeAction r).toLinearMap := ⟨_, by simp, rfl⟩
      rw [hQ, mem_secondPlane] at hv
      simpa [planeAction, splitCoordinates, ambientEquiv, Matrix.mulVec,
        dotProduct, Fintype.sum_sum_type, Pi.single_apply,
        Matrix.toBlocks₁₂] using congrFun hv i
    · ext i j
      have hv : planeAction r (Pi.single j 1, 0) ∈
          firstPlane.map (planeAction r).toLinearMap := ⟨_, by simp, rfl⟩
      rw [hP, mem_firstPlane] at hv
      simpa [planeAction, splitCoordinates, ambientEquiv, Matrix.mulVec,
        dotProduct, Fintype.sum_sum_type, Pi.single_apply,
        Matrix.toBlocks₂₁] using congrFun hv i
  · right
    constructor
    · ext i j
      have hv : planeAction r (Pi.single j 1, 0) ∈
          firstPlane.map (planeAction r).toLinearMap := ⟨_, by simp, rfl⟩
      rw [hP, mem_secondPlane] at hv
      simpa [planeAction, splitCoordinates, ambientEquiv, Matrix.mulVec,
        dotProduct, Fintype.sum_sum_type, Pi.single_apply,
        Matrix.toBlocks₁₁] using congrFun hv i
    · ext i j
      have hv : planeAction r (0, Pi.single j 1) ∈
          secondPlane.map (planeAction r).toLinearMap := ⟨_, by simp, rfl⟩
      rw [hQ, mem_firstPlane] at hv
      simpa [planeAction, splitCoordinates, ambientEquiv, Matrix.mulVec,
        dotProduct, Fintype.sum_sum_type, Pi.single_apply,
        Matrix.toBlocks₂₂] using congrFun hv i

/-- In even dimension, the image of the identity graph under any real
pair-preserving symplectic map has projection determinant product one. -/
theorem even_pair_image_det_product (he : Even n) (r : symplecticGroup (Fin n) ℝ)
    (hp : pairImage r = {firstPlane, secondPlane}) :
    ((r.val * (fromRows (1 : Mat ℝ n) (1 : Mat ℝ n) : Frame ℝ n) : Frame ℝ n).toRows₁.det) *
      ((r.val * (fromRows (1 : Mat ℝ n) (1 : Mat ℝ n) : Frame ℝ n) : Frame ℝ n).toRows₂.det) = 1 := by
  obtain ⟨A, B, C, D, hm⟩ : ∃ A B C D : Mat ℝ n,
      r.val = fromBlocks A B C D :=
    ⟨_, _, _, _, (Matrix.fromBlocks_toBlocks r.val).symm⟩
  have hw := congrArg (fun M : Big ℝ n ↦ M.toBlocks₁₂)
    (SymplecticGroup.mem_iff'.mp r.property)
  rcases pair_preserving_block_shape r hp with ⟨hB, hC⟩ | ⟨hA, hD⟩
  · have hB' : B = 0 := by simpa only [hm, Matrix.toBlocks_fromBlocks₁₂] using hB
    have hC' : C = 0 := by simpa only [hm, Matrix.toBlocks_fromBlocks₂₁] using hC
    have hcross : A.transpose * D = 1 := by
      simpa [hm, hB', hC', Matrix.fromBlocks_transpose, Matrix.J,
        Matrix.fromBlocks_multiply] using congrArg Neg.neg hw
    have hd := congrArg Matrix.det hcross
    simpa [hm, hB', hC', Matrix.fromBlocks_mul_fromRows, Matrix.det_mul,
      Matrix.det_transpose] using hd
  · have hA' : A = 0 := by simpa only [hm, Matrix.toBlocks_fromBlocks₁₁] using hA
    have hD' : D = 0 := by simpa only [hm, Matrix.toBlocks_fromBlocks₂₂] using hD
    have hcross : C.transpose * B = -1 := by
      simpa [hm, hA', hD', Matrix.fromBlocks_transpose, Matrix.J,
        Matrix.fromBlocks_multiply] using hw
    have hd := congrArg Matrix.det hcross
    simp only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_neg,
      Matrix.det_one, Fintype.card_fin, he.neg_one_pow, mul_one] at hd
    simpa [hm, hA', hD', Matrix.fromBlocks_mul_fromRows, mul_comm] using hd

/-- The two normalized even-dimensional split signs are distinct under every
real symplectic map preserving the global unordered reference pair. In fact,
the single Lagrangian identity graph already obstructs such an equivalence. -/
theorem even_signs_distinct (he : Even n) (r : symplecticGroup (Fin n) ℝ)
    (hp : pairImage r = {firstPlane, secondPlane}) :
    ¬ (∀ F : Frame ℝ n, IsLagrangian F →
      (levelSection 1 F = 0 ↔ levelSection (-1) (r.val * F : Frame ℝ n) = 0)) := by
  intro hz
  have hI := (hz ((fromRows (1 : Mat ℝ n) (1 : Mat ℝ n) : Frame ℝ n)) (lagrangian_graph 1 Matrix.isSymm_one)).mp
    (by simp [levelSection])
  have hd := even_pair_image_det_product he r hp
  simp only [levelSection, neg_one_mul, sub_neg_eq_add] at hI
  let W : Frame ℝ n := r.val * (fromRows (1 : Mat ℝ n) (1 : Mat ℝ n) : Frame ℝ n)
  change W.toRows₂.det + W.toRows₁.det = 0 at hI
  change W.toRows₁.det * W.toRows₂.det = 1 at hd
  have hb : W.toRows₂.det = -W.toRows₁.det := by linarith only [hI]
  rw [hb] at hd
  nlinarith [sq_nonneg W.toRows₁.det]

end

end IntegrableSystems.HeavenlyLattice.FKNSplitLevelNormalization
