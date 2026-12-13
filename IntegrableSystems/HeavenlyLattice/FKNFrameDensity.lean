module

public import Mathlib
public import IntegrableSystems.HeavenlyLattice.FKNGlobalDetPair
public import IntegrableSystems.HeavenlyLattice.FKNLagrangianChartsGlobal

public section

/-!
# Density of symmetric graph frames

All fields in the density statements are infinite; the determinant-pair
corollaries use characteristic zero. No algebraic closure is needed.

Main theorems and exact audit scope:

* `exists_shear_generically_in_graphChart`: every full-rank Lagrangian frame
  admits an upper symmetric shear whose top determinant is a nonzero polynomial.
  The shear is obtained from the imported inverse-chart covering theorem with
  the two projections exchanged (the frame-density part of Astra L5/M4).
* `vanishes_on_frames_of_graphs`: a scalar function with a reframe-stable zero
  locus and polynomial restrictions to upper symmetric shears vanishes on every
  Lagrangian frame if it vanishes on all symmetric graph frames (L5/M4).
* `eq_on_frames_of_graphs`: two functions with the same reframe character and
  polynomial shear restrictions agree globally if they agree on graphs (L5/M4).
* `framePolynomial_vanishes_of_graphs`: the vanishing density theorem for an
  arbitrary multivariate polynomial in frame entries with a reframe-stable zero
  set. Polynomiality on shears is proved by substitution, not assumed (L5/M4).
* `pullback_sections_proportional`: proportionality of two actual symplectic
  pullback determinant sections on symmetric graphs extends with the same scalar
  to every Lagrangian frame, including frames with singular projections (L5/M4).
* `presentation_pair_unique`: for `n ≥ 3` in characteristic zero, graph-frame
  proportionality by a nonzero scalar suffices for equality of the unordered
  reference pairs of the two symplectic presentations (L5/M4).

The density argument concerns identities of functions on frames. Equality of
zero sets implying proportionality of sections, intrinsic divisor statements,
normalization of arbitrary incidence presentations, and real descent remain
outside its scope. No such implication is used as a hypothesis here.
-/

namespace IntegrableSystems.HeavenlyLattice.FKNFrameDensity

open Matrix Polynomial FKNGlobalDetPair

noncomputable section

variable {K : Type*} [Field K] {n : ℕ}

/-- Upper shear of a column frame: the bottom projection remains fixed. -/
@[expose] def shearFrame (F : Frame K n) (S : Mat K n) (t : K) : Frame K n :=
  fromRows (F.toRows₁ + t • (S * F.toRows₂)) F.toRows₂

/-- Polynomial frame realizing the whole upper-shear line. -/
@[expose] def shearPolynomial (F : Frame K n) (S : Mat K n) : Frame K[X] n :=
  fromRows (F.toRows₁.map C + (X : K[X]) • (S * F.toRows₂).map C)
    (F.toRows₂.map C)

/-- Evaluation of the polynomial shear is the actual frame shear. -/
theorem shearPolynomial_eval (F : Frame K n) (S : Mat K n) (t : K) :
    (shearPolynomial F S).map (Polynomial.evalRingHom t) = shearFrame F S t := by
  ext i j
  cases i with
  | inl i =>
    change (C (F.toRows₁ i j) + X * C ((S * F.toRows₂) i j)).eval t =
      F.toRows₁ i j + t * (S * F.toRows₂) i j
    rw [eval_add, eval_mul, eval_C, eval_X, eval_C]
  | inr i => exact Polynomial.eval_C

/-- At parameter zero the shear is the original frame. -/
theorem shearFrame_zero (F : Frame K n) (S : Mat K n) : shearFrame F S 0 = F := by
  simp [shearFrame, Matrix.fromRows_toRows]

/-- Isotropy in block form is the usual symmetry condition on `XᵀY`. -/
theorem isotropic_blocks (F : Frame K n) (hF : IsLagrangian F) :
    (F.toRows₁.transpose * F.toRows₂).IsSymm := by
  have h := hF.2
  rw [← Matrix.fromRows_toRows F] at h
  simp only [Matrix.transpose_fromRows, Matrix.J, Matrix.fromCols_mul_fromBlocks,
    Matrix.fromCols_mul_fromRows, Matrix.mul_zero, Matrix.mul_one,
    Matrix.mul_neg, zero_add, add_zero] at h
  change (F.toRows₁.transpose * F.toRows₂).transpose = _
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  exact eq_of_sub_eq_zero (by simpa only [sub_eq_add_neg, Matrix.neg_mul] using h)

/-- Injectivity of a column frame gives the rank convention used by chart covering. -/
theorem rank_of_injective (F : Frame K n) (hF : Function.Injective F.mulVec) :
    F.rank = n := by
  rw [Matrix.rank, LinearMap.finrank_range_of_inj hF]
  simp

/-- Exchange the two projections, converting to the chart-covering API. -/
theorem swapped_isLagrangianFrame (F : Frame K n) (hF : IsLagrangian F) :
    FKNLagrangianCharts.IsLagrangianFrame F.toRows₂ F.toRows₁ := by
  have hs := isotropic_blocks F hF
  refine ⟨?_, rank_of_injective _ ?_⟩
  · simpa only [Matrix.transpose_mul, Matrix.transpose_transpose] using hs.transpose
  · intro x y hxy
    apply hF.1
    rw [← Matrix.fromRows_toRows F, Matrix.fromRows_mulVec, Matrix.fromRows_mulVec]
    have hx := congrArg (fun v : (Fin n ⊕ Fin n) → K ↦ v ∘ Sum.inl) hxy
    have hy := congrArg (fun v : (Fin n ⊕ Fin n) → K ↦ v ∘ Sum.inr) hxy
    simp only [Matrix.fromRows_mulVec, Function.comp_def, Sum.elim_inl,
      Sum.elim_inr] at hx hy
    change F.toRows₂ *ᵥ x = F.toRows₂ *ᵥ y at hx
    change F.toRows₁ *ᵥ x = F.toRows₁ *ᵥ y at hy
    rw [hx, hy]

/-- Upper symmetric shears preserve the standard Lagrangian-frame conditions. -/
theorem shearFrame_isLagrangian (F : Frame K n) (hF : IsLagrangian F)
    (S : Mat K n) (hS : S.IsSymm) (t : K) :
    IsLagrangian (shearFrame F S t) := by
  let M : Big K n := fromBlocks 1 (t • S) 0 1
  have he : M * F = shearFrame F S t := by
    conv_lhs => rw [← Matrix.fromRows_toRows F]
    simp only [M, Matrix.fromBlocks_mul_fromRows, Matrix.one_mul, Matrix.zero_mul,
      zero_add, Matrix.smul_mul]
    rfl
  rw [← he]
  apply lagrangian_map M 1 _ _ F hF
  · simp [M]
  · have ht : (t • S).transpose = t • S := by
      rw [Matrix.transpose_smul, hS.eq]
    simp [M, Matrix.J, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, ht]

/-- The top determinant of the shear is a genuine polynomial in its parameter. -/
theorem shear_top_det_eval (F : Frame K n) (S : Mat K n) (t : K) :
    (shearPolynomial F S).toRows₁.det.eval t = (shearFrame F S t).toRows₁.det := by
  have h := (Polynomial.evalRingHom t).map_det (shearPolynomial F S).toRows₁
  change _ = ((shearPolynomial F S).map (Polynomial.evalRingHom t)).toRows₁.det at h
  rw [shearPolynomial_eval] at h
  exact h

/-- Every Lagrangian frame has an upper symmetric shear with a nonzero top
 determinant polynomial. At parameter one the top projection is invertible. -/
theorem exists_shear_generically_in_graphChart (F : Frame K n) (hF : IsLagrangian F) :
    ∃ S : Mat K n, S.IsSymm ∧
      (shearFrame F S 1).toRows₁.det ≠ 0 ∧
      (shearPolynomial F S).toRows₁.det ≠ 0 := by
  obtain ⟨S, hS, htop⟩ :=
    FKNLagrangianChartsGlobal.exists_symmetric_shear_into_inverseChart
      F.toRows₂ F.toRows₁ (swapped_isLagrangianFrame F hF)
  have ht : (shearFrame F S 1).toRows₁.det ≠ 0 := by
    simpa only [FKNLagrangianCharts.InInverseChart, shearFrame, one_smul,
      Matrix.toRows₁_fromRows] using htop
  refine ⟨S, hS, ht, ?_⟩
  intro hz
  have he := shear_top_det_eval F S 1
  rw [hz, Polynomial.eval_zero] at he
  exact ht he.symm

/-- In the finite chart a Lagrangian frame is exactly a symmetric graph times
its invertible top block. This retains the original frame basis. -/
theorem graph_reframe (F : Frame K n) (hF : IsLagrangian F)
    (htop : F.toRows₁.det ≠ 0) :
    ∃ U : Mat K n, U.IsSymm ∧ fromRows 1 U * F.toRows₁ = F := by
  refine ⟨FKNLagrangianCharts.finiteCoord F.toRows₁ F.toRows₂,
    FKNLagrangianCharts.finiteCoord_isSymm _ _ (isotropic_blocks F hF) htop, ?_⟩
  rw [Matrix.fromRows_mul]
  simp only [Matrix.one_mul, FKNLagrangianCharts.finiteCoord, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ htop.isUnit, Matrix.mul_one, Matrix.fromRows_toRows]

/-- Polynomiality along upper symmetric shears; this is a restriction property,
not a hypothesis about vanishing or values at singular parameters. -/
@[expose] def PolynomialOnShears (f : Frame K n → K) : Prop :=
  ∀ (F : Frame K n) (S : Mat K n), S.IsSymm →
    ∃ p : K[X], ∀ t : K, p.eval t = f (shearFrame F S t)

/-- Scalar multiplication preserves polynomial restrictions to shears. -/
theorem polynomialOnShears_const_mul {f : Frame K n → K}
    (hf : PolynomialOnShears f) (c : K) : PolynomialOnShears (fun F ↦ c * f F) := by
  intro F S hS
  obtain ⟨p, hp⟩ := hf F S hS
  exact ⟨C c * p, fun t ↦ by rw [eval_mul, eval_C, hp]⟩

/-- Differences preserve polynomial restrictions to shears. -/
theorem polynomialOnShears_sub {f g : Frame K n → K}
    (hf : PolynomialOnShears f) (hg : PolynomialOnShears g) :
    PolynomialOnShears (fun F ↦ f F - g F) := by
  intro F S hS
  obtain ⟨p, hp⟩ := hf F S hS
  obtain ⟨q, hq⟩ := hg F S hS
  exact ⟨p - q, fun t ↦ by rw [eval_sub, hp, hq]⟩

/-- Generic graph density for a function with a reframe-stable zero locus.
Only polynomiality on symmetric shear lines is needed. No degree bound or
algebraic closure is assumed. -/
theorem vanishes_on_frames_of_graphs [Infinite K] (f : Frame K n → K)
    (hpoly : PolynomialOnShears f)
    (hreframe : ∀ (F : Frame K n) (A : Mat K n), A.det ≠ 0 →
      f F = 0 → f (F * A) = 0)
    (hgraphs : ∀ U : Mat K n, U.IsSymm → f (fromRows 1 U) = 0)
    (F : Frame K n) (hF : IsLagrangian F) : f F = 0 := by
  obtain ⟨S, hS, _, hdet⟩ := exists_shear_generically_in_graphChart F hF
  obtain ⟨p, hp⟩ := hpoly F S hS
  have hzero : p = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Polynomial.finite_setOfPred_isRoot hdet).infinite_compl.mono
    intro t ht
    have ht' : (shearFrame F S t).toRows₁.det ≠ 0 := by
      rw [← shear_top_det_eval]
      exact ht
    obtain ⟨U, hU, he⟩ := graph_reframe (shearFrame F S t)
      (shearFrame_isLagrangian F hF S hS t) ht'
    change p.eval t = 0
    rw [hp, ← he]
    exact hreframe _ _ ht' (hgraphs U hU)
  have h := hp 0
  rw [hzero, Polynomial.eval_zero, shearFrame_zero] at h
  exact h.symm

/-- Generic equality density for functions with the same reframe character.
The character may, for example, be `A ↦ det A ^ d` for a homogeneous section. -/
theorem eq_on_frames_of_graphs [Infinite K] (f g : Frame K n → K)
    (χ : Mat K n → K) (hf : PolynomialOnShears f) (hg : PolynomialOnShears g)
    (hfr : ∀ (F : Frame K n) (A : Mat K n), A.det ≠ 0 → f (F * A) = χ A * f F)
    (hgr : ∀ (F : Frame K n) (A : Mat K n), A.det ≠ 0 → g (F * A) = χ A * g F)
    (hgraphs : ∀ U : Mat K n, U.IsSymm → f (fromRows 1 U) = g (fromRows 1 U))
    (F : Frame K n) (hF : IsLagrangian F) : f F = g F := by
  apply sub_eq_zero.mp
  apply vanishes_on_frames_of_graphs (fun F ↦ f F - g F) (polynomialOnShears_sub hf hg) _ _ F hF
  · intro G A hA hz
    rw [hfr G A hA, hgr G A hA, ← mul_sub, hz, mul_zero]
  · intro U hU
    exact sub_eq_zero.mpr (hgraphs U hU)

/-- Evaluate an ordinary multivariate polynomial in the entries of a frame. -/
@[expose] def evalFramePolynomial
    (p : MvPolynomial ((Fin n ⊕ Fin n) × Fin n) K) (F : Frame K n) : K :=
  MvPolynomial.eval (fun ij ↦ F ij.1 ij.2) p

/-- Every polynomial in frame entries automatically has polynomial restrictions
on shear lines; no regularity assumption remains for such functions. -/
theorem framePolynomial_polynomialOnShears
    (p : MvPolynomial ((Fin n ⊕ Fin n) × Fin n) K) :
    PolynomialOnShears (evalFramePolynomial p) := by
  intro F S _
  refine ⟨MvPolynomial.eval₂Hom C (fun ij ↦ shearPolynomial F S ij.1 ij.2) p, ?_⟩
  intro t
  change (Polynomial.evalRingHom t) (MvPolynomial.eval₂Hom C _ p) = _
  rw [MvPolynomial.map_eval₂Hom]
  have hC : (Polynomial.evalRingHom t).comp C = RingHom.id K := by ext; simp
  rw [hC]
  change MvPolynomial.eval (fun ij ↦ (shearPolynomial F S ij.1 ij.2).eval t) p =
    MvPolynomial.eval (fun ij ↦ shearFrame F S t ij.1 ij.2) p
  apply congrArg (fun e : ((Fin n ⊕ Fin n) × Fin n) → K ↦ MvPolynomial.eval e p)
  funext ij
  exact congrArg (fun G : Frame K n ↦ G ij.1 ij.2) (shearPolynomial_eval F S t)

/-- A polynomial equation on frames with a reframe-stable zero set is determined
by its restriction to symmetric graphs, over every infinite field. -/
theorem framePolynomial_vanishes_of_graphs [Infinite K]
    (p : MvPolynomial ((Fin n ⊕ Fin n) × Fin n) K)
    (hreframe : ∀ (F : Frame K n) (A : Mat K n), A.det ≠ 0 →
      evalFramePolynomial p F = 0 → evalFramePolynomial p (F * A) = 0)
    (hgraphs : ∀ U : Mat K n, U.IsSymm → evalFramePolynomial p (fromRows 1 U) = 0) :
    ∀ F : Frame K n, IsLagrangian F → evalFramePolynomial p F = 0 :=
  vanishes_on_frames_of_graphs _ (framePolynomial_polynomialOnShears p) hreframe hgraphs

/-- The determinant frame section has the determinant reframe character,
even for singular changes of frame basis. -/
theorem sectionValue_reframe {R : Type*} [CommRing R]
    (F : Frame R n) (A : Mat R n) :
    sectionValue (F * A) = A.det * sectionValue F := by
  rw [← Matrix.fromRows_toRows F, Matrix.fromRows_mul]
  simp only [sectionValue, Matrix.toRows₂_fromRows, Matrix.toRows₁_fromRows,
    Matrix.det_mul, mul_sub]
  ring

/-- Evaluation of determinant sections commutes with any coefficient homomorphism. -/
theorem sectionValue_map {R T : Type*} [CommRing R] [CommRing T]
    (φ : R →+* T) (F : Frame R n) : sectionValue (F.map φ) = φ (sectionValue F) := by
  change (F.toRows₂.map φ).det - (F.toRows₁.map φ).det = _
  simp only [← RingHom.mapMatrix_apply, ← φ.map_det, ← map_sub]
  rfl

/-- Every linear pullback of the determinant section is polynomial on shears.
Symplecticity is unnecessary for this algebraic restriction identity. -/
theorem pullback_section_polynomialOnShears (M : Big K n) :
    PolynomialOnShears (fun F ↦ sectionValue (M * F)) := by
  intro F S _
  refine ⟨sectionValue (M.map C * shearPolynomial F S), ?_⟩
  intro t
  change (Polynomial.evalRingHom t) (sectionValue _) = _
  rw [← sectionValue_map, Matrix.map_mul, shearPolynomial_eval]
  have hm : (M.map C).map (Polynomial.evalRingHom t) = M := by ext; simp
  rw [hm]
  rfl

/-- The same graph-chart proportionality constant works on every Lagrangian
frame. The scalar need not be nonzero for this extension theorem. -/
theorem pullback_sections_proportional [CharZero K]
    (g h : symplecticGroup (Fin n) K) (c : K)
    (hgraphs : ∀ U : Mat K n, U.IsSymm →
      sectionValue (g.val * fromRows 1 U) = c * sectionValue (h.val * fromRows 1 U)) :
    ∀ F : Frame K n, IsLagrangian F →
      sectionValue (g.val * F) = c * sectionValue (h.val * F) := by
  apply eq_on_frames_of_graphs
    (fun F : Frame K n ↦ sectionValue (g.val * F))
    (fun F : Frame K n ↦ c * sectionValue (h.val * F)) (fun A ↦ A.det)
    (pullback_section_polynomialOnShears g.val)
    (polynomialOnShears_const_mul (pullback_section_polynomialOnShears h.val) c) _ _ hgraphs
  · intro F A _
    change sectionValue (g.val * (F * A)) = A.det * sectionValue (g.val * F)
    rw [← Matrix.mul_assoc, sectionValue_reframe]
  · intro F A _
    change c * sectionValue (h.val * (F * A)) = A.det * (c * sectionValue (h.val * F))
    rw [← Matrix.mul_assoc, sectionValue_reframe]
    ring

/-- Graph proportionality determines the intrinsic unordered pair of two
symplectic determinant presentations, in dimension at least three (Astra L5/M4). -/
theorem presentation_pair_unique [CharZero K] (hn : 3 ≤ n)
    (g h : symplecticGroup (Fin n) K) (c : K) (hc : c ≠ 0)
    (hgraphs : ∀ U : Mat K n, U.IsSymm →
      sectionValue (g.val * fromRows 1 U) = c * sectionValue (h.val * fromRows 1 U)) :
    pairImage g⁻¹ = pairImage h⁻¹ :=
  FKNGlobalDetPair.presentation_pair_unique hn g h c hc
    (pullback_sections_proportional g h c hgraphs)

end

end IntegrableSystems.HeavenlyLattice.FKNFrameDensity
