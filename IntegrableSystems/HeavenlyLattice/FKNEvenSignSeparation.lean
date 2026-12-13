module

public import Mathlib
public import IntegrableSystems.HeavenlyLattice.FKNSplitLevelNormalization

public section

/-!
# Unconditional separation of the even split determinant signs

The dimension is at least three. The only orbit-equivalence input is equality
of the actual real zero sets; pair preservation and proportionality are derived.

Main results and exact scope (Astra L1/L5/M4, even split case):

* `real_graph_proportionality` derives one nonzero real scalar from equality of
  the positive graph zero set and the pullback of the negative section. It uses
  determinant graph rigidity for an arbitrary ambient matrix.
* `complexify_graph_identity` extends a real symmetric-graph identity to every
  complex symmetric graph, by the polynomial line `Re U + t Im U` and `t = i`.
* `sign_change_forces_block_shape` derives diagonal or antidiagonal block shape
  for the original real symplectic map, using complex intrinsic-pair uniqueness.
* `even_signs_distinct_on_graphs` rules out even a zero-set equivalence on all
  real symmetric graphs under an arbitrary real symplectic map.
* `even_signs_distinct` rules out equivalence of the complete real Lagrangian
  frame zero sets, without any assumption on the reference pair.

This closes the pair-preservation premise left in the imported even-sign
separation theorem. It makes no analytic continuation or nonsplit real-form
classification claim. There is no remaining gap in the even split separation.
-/

namespace IntegrableSystems.HeavenlyLattice.FKNEvenSignSeparation

open Matrix Polynomial FKNGlobalDetPair FKNDetOrbitPair FKNDetPairGalois
  FKNSplitRealPair FKNSplitLevelNormalization FKNFrameDensity FKNDetGraphRigidity

noncomputable section

variable {n : ℕ}

-- Match the definitionally equal rectangular Matrix and CStarMatrix instances.
set_option backward.isDefEq.respectTransparency false

/-- The standard graph frame, with its top row block fixed to the identity. -/
@[expose] def graphFrame {R : Type*} [Zero R] [One R] (U : Mat R n) : Frame R n :=
  fromRows 1 U

/-- Graph formation commutes with scalar extension. -/
theorem graphFrame_map {R T : Type*} [NonAssocSemiring R] [NonAssocSemiring T]
    (φ : R →+* T) (U : Mat R n) : (graphFrame U).map φ = graphFrame (U.map φ) := by
  simp [graphFrame, Matrix.fromRows_map]

/-- Reversing the top determinant changes the standard section to level minus one.
The ambient block change need not be symplectic. -/
theorem sectionValue_top_reflection (A : Mat ℝ n) (hA : A.det = -1)
    (F : Frame ℝ n) :
    sectionValue ((fromBlocks A 0 0 (1 : Mat ℝ n) : Big ℝ n) * F) = levelSection (-1) F := by
  rw [← Matrix.fromRows_toRows F, Matrix.fromBlocks_mul_fromRows]
  simp [sectionValue, levelSection, Matrix.det_mul, hA]

/-- Real zero-set equality forces a single nonzero proportionality scalar.
No preservation of the coordinate planes is assumed. -/
theorem real_graph_proportionality (hn : 0 < n) (r : symplecticGroup (Fin n) ℝ)
    (hz : ∀ U : Mat ℝ n, U.IsSymm →
      (levelSection 1 (graphFrame U) = 0 ↔
        levelSection (-1) (r.val * graphFrame U) = 0)) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ U : Mat ℝ n, U.IsSymm →
      levelSection (-1) (r.val * graphFrame U) = c * (U.det - 1) := by
  classical
  obtain ⟨A, hA, _⟩ := exists_matrix_det hn (-1) (by norm_num)
  let M : Big ℝ n := (fromBlocks A 0 0 (1 : Mat ℝ n) : Big ℝ n) * r.val
  have hM (U : Mat ℝ n) :
      graphSection M U = levelSection (-1) (r.val * graphFrame U) := by
    unfold graphSection M
    rw [Matrix.mul_assoc, sectionValue_top_reflection A hA]
    rfl
  have hv (U : Mat ℝ n) (hU : U.IsSymm) (hd : U.det = 1) :
      graphSection M U = 0 := by
    rw [hM]
    apply (hz U hU).mp
    simp [graphFrame, levelSection_graph, hd]
  have h0 : graphSection M 0 ≠ 0 := by
    intro hh
    have hh' := (hz 0 Matrix.isSymm_zero).mpr ((hM 0).symm.trans hh)
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    simp [graphFrame, levelSection_graph] at hh'
  refine ⟨-graphSection M 0, neg_ne_zero.mpr h0, ?_⟩
  intro U hU
  rw [← hM]
  exact graphSection_eq_of_vanishing hn M hv U hU

/-- Polynomial matrix on the complex line through the real and imaginary parts. -/
@[expose] def graphLine (U : Mat ℂ n) : Mat ℂ[X] n :=
  Matrix.of fun i j ↦ C ((U i j).re : ℂ) + X * C ((U i j).im : ℂ)

/-- Every real parameter gives the complexification of a real matrix. -/
theorem graphLine_eval_real (U : Mat ℂ n) (t : ℝ) :
    (graphLine U).map (Polynomial.evalRingHom (t : ℂ)) =
      complexMatrix (Matrix.of fun i j ↦ (U i j).re + t * (U i j).im) := by
  ext i j
  simp [graphLine, complexMatrix, Complex.ofReal_add, Complex.ofReal_mul]
  ring

/-- Evaluation at the imaginary unit recovers the original complex matrix. -/
theorem graphLine_eval_I (U : Mat ℂ n) :
    (graphLine U).map (Polynomial.evalRingHom Complex.I) = U := by
  ext i j
  change (C ((U i j).re : ℂ) + X * C ((U i j).im : ℂ)).eval Complex.I = _
  simp only [eval_add, eval_C, eval_mul, eval_X]
  rw [mul_comm]
  exact Complex.re_add_im _

/-- The real members of a symmetric complex matrix's line are symmetric. -/
theorem real_graphLine_isSymm (U : Mat ℂ n) (hU : U.IsSymm) (t : ℝ) :
    (Matrix.of fun i j ↦ (U i j).re + t * (U i j).im).IsSymm := by
  change (Matrix.of _).transpose = _
  ext i j
  have hh : U j i = U i j := congrFun (congrFun hU i) j
  simp only [Matrix.transpose_apply, Matrix.of_apply, hh]

/-- A real symmetric-graph identity extends to complex symmetric graphs.
Polynomial interpolation derives the complex identity from the real one. -/
theorem complexify_graph_identity (M : Big ℝ n) (c : ℝ)
    (hreal : ∀ U : Mat ℝ n, U.IsSymm →
      levelSection (-1) (M * graphFrame U) = c * (U.det - 1))
    (U : Mat ℂ n) (hU : U.IsSymm) :
    levelSection (-1) (complexMatrix M * graphFrame U) = (c : ℂ) * (U.det - 1) := by
  let P := graphLine U
  let q : ℂ[X] := levelSection (-1) ((complexMatrix M).map C * graphFrame P) -
    C (c : ℂ) * (P.det - 1)
  have heval (z : ℂ) : q.eval z =
      levelSection (-1) (complexMatrix M * graphFrame
        (P.map (Polynomial.evalRingHom z))) -
          (c : ℂ) * ((P.map (Polynomial.evalRingHom z)).det - 1) := by
    let φ := Polynomial.evalRingHom z
    have hm : ((complexMatrix M).map C).map φ = complexMatrix M := by ext; simp [φ]
    change φ q = _
    dsimp only [q]
    rw [map_sub, map_mul, map_sub, map_one, φ.map_det,
      ← levelSection_map, Matrix.map_mul, graphFrame_map, hm]
    simp [φ]
  have hq : q = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.infinite_range_of_injective Complex.ofReal_injective).mono
    rintro z ⟨t, rfl⟩
    change q.eval (t : ℂ) = 0
    rw [heval, show P = graphLine U from rfl, graphLine_eval_real]
    let V : Mat ℝ n := Matrix.of fun i j ↦ (U i j).re + t * (U i j).im
    have hs := hreal V (real_graphLine_isSymm U hU t)
    have hh := congrArg Complex.ofReal hs
    rw [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one] at hh
    have hframe : graphFrame (complexMatrix V) = complexMatrix (graphFrame V) :=
      (graphFrame_map Complex.ofRealHom V).symm
    change levelSection (-1) (complexMatrix M * graphFrame (complexMatrix V)) - _ = 0
    rw [hframe, ← complexMatrix_mul]
    have hl : levelSection (-1) (complexMatrix (M * graphFrame V)) =
        ((levelSection (-1) (M * graphFrame V) : ℝ) : ℂ) := by
      simpa only [complexMatrix, map_neg, map_one, Complex.ofRealHom_eq_coe] using
        levelSection_map Complex.ofRealHom (-1) (M * graphFrame V)
    have hd : (complexMatrix V).det = (V.det : ℂ) :=
      (Complex.ofRealHom.map_det V).symm
    change levelSection (-1) (complexMatrix (M * graphFrame V)) -
      (c : ℂ) * ((complexMatrix V).det - 1) = 0
    rw [hl, hd, hh, sub_self]
  have hh := heval Complex.I
  rw [hq, eval_zero, show P = graphLine U from rfl, graphLine_eval_I] at hh
  exact sub_eq_zero.mp hh.symm

/-- Complex symplectic block scaling, with the usual contragredient lower block. -/
@[expose] def complexBlockScale (D : Mat ℂ n) (hD : IsUnit D.det) :
    symplecticGroup (Fin n) ℂ :=
  ⟨fromBlocks D 0 0 D⁻¹.transpose, by
    apply SymplecticGroup.mem_iff'.2
    rw [Matrix.fromBlocks_transpose, Matrix.J, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply]
    simp [← Matrix.transpose_mul, Matrix.nonsing_inv_mul D hD]⟩

/-- A block with determinant `i` converts the negative level into the standard
section with scalar `-i`, on every frame including singular projections. -/
theorem sectionValue_complexBlockScale (D : Mat ℂ n) (hD : IsUnit D.det)
    (hd : D.det = Complex.I) (F : Frame ℂ n) :
    sectionValue ((complexBlockScale D hD).val * F) =
      -Complex.I * levelSection (-1) F := by
  rw [← Matrix.fromRows_toRows F]
  simp only [complexBlockScale, Matrix.fromBlocks_mul_fromRows, Matrix.zero_mul,
    zero_add, add_zero, sectionValue, levelSection, Matrix.toRows₂_fromRows,
    Matrix.toRows₁_fromRows, Matrix.det_mul, Matrix.det_transpose,
    Matrix.det_nonsing_inv, Ring.inverse_eq_inv, hd, Complex.inv_I]
  ring

/-- An ordered diagonal change can be cancelled from unordered pair preservation. -/
theorem cancel_diagonal_pair (s g : symplecticGroup (Fin n) ℂ) (A B : Mat ℂ n)
    (hs : s.val = fromBlocks A 0 0 B)
    (hp : pairImage (s * g) = {firstPlane, secondPlane}) :
    pairImage g = {firstPlane, secondPlane} := by
  obtain ⟨hP, hQ⟩ := diagonal_preserves_planes s A B hs
  let f := fun W : Submodule ℂ (Ambient n) ↦ W.map (planeAction s).toLinearMap
  have hf : Function.Injective f :=
    Submodule.map_injective_of_injective (planeAction s).injective
  apply Set.image_injective.mpr hf
  simpa only [f, pairImage, Set.image_pair, ← map_planeAction_mul, hP, hQ] using hp

/-- An equivalence of the two real graph zero sets forces preservation of the
complex coordinate pair. The complex scale and section scalar are constructed. -/
theorem sign_change_preserves_complex_pair (hn : 3 ≤ n)
    (r : symplecticGroup (Fin n) ℝ)
    (hz : ∀ U : Mat ℝ n, U.IsSymm →
      (levelSection 1 (graphFrame U) = 0 ↔
        levelSection (-1) (r.val * graphFrame U) = 0)) :
    pairImage (complexSymplectic r) = {firstPlane, secondPlane} := by
  classical
  obtain ⟨c, hc, hreal⟩ := real_graph_proportionality (by omega) r hz
  let j : Fin n := ⟨0, by omega⟩
  let D : Mat ℂ n := diagonal (fun k ↦ if k = j then Complex.I else 1)
  have hd : D.det = Complex.I := by simp [D, Matrix.det_diagonal]
  have hu : IsUnit D.det := isUnit_iff_ne_zero.mpr (hd ▸ Complex.I_ne_zero)
  let s := complexBlockScale D hu
  let g := s * complexSymplectic r
  have hgraphs (U : Mat ℂ n) (hU : U.IsSymm) :
      sectionValue (g.val * graphFrame U) =
        (-Complex.I * (c : ℂ)) * sectionValue (graphFrame U) := by
    change sectionValue (s.val * (complexSymplectic r).val * graphFrame U) = _
    rw [Matrix.mul_assoc, sectionValue_complexBlockScale D hu hd,
      complexSymplectic_val, complexify_graph_identity r.val c hreal U hU]
    simp only [graphFrame, sectionValue, Matrix.toRows₂_fromRows,
      Matrix.toRows₁_fromRows, Matrix.det_one]
    ring
  have hg : PreservesSection g := by
    refine ⟨-Complex.I * (c : ℂ), mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr hc), ?_⟩
    have hh := pullback_sections_proportional g 1 (-Complex.I * (c : ℂ))
      (fun U hU ↦ by
        simpa only [graphFrame, OneMemClass.coe_one, Matrix.one_mul] using hgraphs U hU)
    simpa only [OneMemClass.coe_one, Matrix.one_mul] using hh
  exact cancel_diagonal_pair s (complexSymplectic r) D D⁻¹.transpose rfl
    (pairImage_preserved hn g hg)

/-- The unordered complex coordinate pair determines diagonal or antidiagonal
block shape. This uses actual transported planes, not a matrix-shape premise. -/
theorem complex_pair_block_shape (g : symplecticGroup (Fin n) ℂ)
    (hp : pairImage g = {firstPlane, secondPlane}) :
    (g.val.toBlocks₁₂ = 0 ∧ g.val.toBlocks₂₁ = 0) ∨
      (g.val.toBlocks₁₁ = 0 ∧ g.val.toBlocks₂₂ = 0) := by
  rw [pairImage, Set.pair_eq_pair_iff] at hp
  rcases hp with ⟨hP, hQ⟩ | ⟨hP, hQ⟩
  · left
    constructor
    · ext i j
      have hv := column_second_mem g j
      rw [hQ, mem_secondPlane] at hv
      exact congrFun hv i
    · ext i j
      have hv := column_first_mem g j
      rw [hP, mem_firstPlane] at hv
      exact congrFun hv i
  · right
    constructor
    · ext i j
      have hv := column_first_mem g j
      rw [hP, mem_secondPlane] at hv
      exact congrFun hv i
    · ext i j
      have hv := column_second_mem g j
      rw [hQ, mem_firstPlane] at hv
      exact congrFun hv i

/-- A real graph zero-set equivalence forces the original real matrix's block
shape, by intrinsic-pair uniqueness over the complex numbers and scalar descent. -/
theorem sign_change_forces_block_shape (hn : 3 ≤ n)
    (r : symplecticGroup (Fin n) ℝ)
    (hz : ∀ U : Mat ℝ n, U.IsSymm →
      (levelSection 1 (graphFrame U) = 0 ↔
        levelSection (-1) (r.val * graphFrame U) = 0)) :
    (r.val.toBlocks₁₂ = 0 ∧ r.val.toBlocks₂₁ = 0) ∨
      (r.val.toBlocks₁₁ = 0 ∧ r.val.toBlocks₂₂ = 0) := by
  have descend (B : Mat ℝ n) (hB : complexMatrix B = 0) : B = 0 :=
    complexMatrix_injective (hB.trans complexMatrix_zero.symm)
  rcases complex_pair_block_shape (complexSymplectic r)
      (sign_change_preserves_complex_pair hn r hz) with ⟨hB, hC⟩ | ⟨hA, hD⟩
  · exact Or.inl ⟨descend _ hB, descend _ hC⟩
  · exact Or.inr ⟨descend _ hA, descend _ hD⟩

/-- Conversely, either block shape preserves the actual unordered real pair. -/
theorem real_pair_of_block_shape (r : symplecticGroup (Fin n) ℝ)
    (hs : (r.val.toBlocks₁₂ = 0 ∧ r.val.toBlocks₂₁ = 0) ∨
      (r.val.toBlocks₁₁ = 0 ∧ r.val.toBlocks₂₂ = 0)) :
    pairImage r = {firstPlane, secondPlane} := by
  obtain ⟨A, B, C, D, hm⟩ : ∃ A B C D : Mat ℝ n,
      r.val = fromBlocks A B C D :=
    ⟨_, _, _, _, (Matrix.fromBlocks_toBlocks r.val).symm⟩
  rcases hs with ⟨hB, hC⟩ | ⟨hA, hD⟩
  · have hB' : B = 0 := by simpa only [hm, Matrix.toBlocks_fromBlocks₁₂] using hB
    have hC' : C = 0 := by simpa only [hm, Matrix.toBlocks_fromBlocks₂₁] using hC
    have hP : firstPlane.map (planeAction r).toLinearMap = firstPlane := by
      apply Submodule.eq_of_le_of_finrank_eq
      · rintro z ⟨⟨x, y⟩, hv, rfl⟩
        have hy := (mem_firstPlane (x, y)).mp hv
        apply (mem_firstPlane _).mpr
        ext i
        simp_all [planeAction, splitCoordinates, ambientEquiv, Matrix.mulVec,
          dotProduct, Fintype.sum_sum_type]
      · exact (planeAction r).finrank_map_eq _
    have hQ : secondPlane.map (planeAction r).toLinearMap = secondPlane := by
      apply Submodule.eq_of_le_of_finrank_eq
      · rintro z ⟨⟨x, y⟩, hv, rfl⟩
        have hx := (mem_secondPlane (x, y)).mp hv
        apply (mem_secondPlane _).mpr
        ext i
        simp_all [planeAction, splitCoordinates, ambientEquiv, Matrix.mulVec,
          dotProduct, Fintype.sum_sum_type]
      · exact (planeAction r).finrank_map_eq _
    simp only [pairImage, hP, hQ]
  · have hA' : A = 0 := by simpa only [hm, Matrix.toBlocks_fromBlocks₁₁] using hA
    have hD' : D = 0 := by simpa only [hm, Matrix.toBlocks_fromBlocks₂₂] using hD
    have hP : firstPlane.map (planeAction r).toLinearMap = secondPlane := by
      apply Submodule.eq_of_le_of_finrank_eq
      · rintro z ⟨⟨x, y⟩, hv, rfl⟩
        have hy := (mem_firstPlane (x, y)).mp hv
        apply (mem_secondPlane _).mpr
        ext i
        simp_all [planeAction, splitCoordinates, ambientEquiv, Matrix.mulVec,
          dotProduct, Fintype.sum_sum_type]
      · rw [(planeAction r).finrank_map_eq, finrank_firstPlane, finrank_secondPlane]
    have hQ : secondPlane.map (planeAction r).toLinearMap = firstPlane := by
      apply Submodule.eq_of_le_of_finrank_eq
      · rintro z ⟨⟨x, y⟩, hv, rfl⟩
        have hx := (mem_secondPlane (x, y)).mp hv
        apply (mem_firstPlane _).mpr
        ext i
        simp_all [planeAction, splitCoordinates, ambientEquiv, Matrix.mulVec,
          dotProduct, Fintype.sum_sum_type]
      · rw [(planeAction r).finrank_map_eq, finrank_firstPlane, finrank_secondPlane]
    simp only [pairImage, hP, hQ, Set.pair_comm]

/-- Real pair preservation is a consequence of graph zero-set equivalence. -/
theorem sign_change_preserves_real_pair (hn : 3 ≤ n)
    (r : symplecticGroup (Fin n) ℝ)
    (hz : ∀ U : Mat ℝ n, U.IsSymm →
      (levelSection 1 (graphFrame U) = 0 ↔
        levelSection (-1) (r.val * graphFrame U) = 0)) :
    pairImage r = {firstPlane, secondPlane} :=
  real_pair_of_block_shape r (sign_change_forces_block_shape hn r hz)

/-- For even dimension at least three, no real symplectic map identifies the
positive determinant graph zero set with the negative section's pullback. -/
theorem even_signs_distinct_on_graphs (hn : 3 ≤ n) (he : Even n)
    (r : symplecticGroup (Fin n) ℝ) :
    ¬ (∀ U : Mat ℝ n, U.IsSymm →
      (levelSection 1 (graphFrame U) = 0 ↔
        levelSection (-1) (r.val * graphFrame U) = 0)) := by
  intro hz
  have hp := sign_change_preserves_real_pair hn r hz
  have hI := (hz 1 Matrix.isSymm_one).mp (by simp [graphFrame, levelSection])
  have hd := even_pair_image_det_product he r hp
  let W : Frame ℝ n := r.val * graphFrame (1 : Mat ℝ n)
  simp only [levelSection, neg_one_mul, sub_neg_eq_add] at hI
  change W.toRows₂.det + W.toRows₁.det = 0 at hI
  change W.toRows₁.det * W.toRows₂.det = 1 at hd
  have hb : W.toRows₂.det = -W.toRows₁.det := by linarith only [hI]
  rw [hb] at hd
  nlinarith [sq_nonneg W.toRows₁.det]

/-- The even split signs are globally inequivalent under every real symplectic
map. Pair preservation, real proportionality and complex equality are derived. -/
theorem even_signs_distinct (hn : 3 ≤ n) (he : Even n)
    (r : symplecticGroup (Fin n) ℝ) :
    ¬ (∀ F : Frame ℝ n, IsLagrangian F →
      (levelSection 1 F = 0 ↔ levelSection (-1) (r.val * F) = 0)) := by
  intro hz
  apply even_signs_distinct_on_graphs hn he r
  intro U hU
  exact hz (graphFrame U) (lagrangian_graph U hU)

end

end IntegrableSystems.HeavenlyLattice.FKNEvenSignSeparation
