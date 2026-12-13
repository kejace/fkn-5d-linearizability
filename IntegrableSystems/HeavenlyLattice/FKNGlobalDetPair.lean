module

public import Mathlib
public import IntegrableSystems.HeavenlyLattice.FKNDetOrbitPair

public section

/-!
# Global determinant-section stabilizers and their intrinsic pair

The section is evaluated on full-rank isotropic column frames, including frames
outside the graph chart. Its projective stabilizer is defined by one nonzero
scalar valid on every such frame.

The frame-variation argument uses the polynomial congruence curve with blocks
`I+tA` and `adj(I+tA)ᵀ`. Away from finitely many parameters this curve preserves
Lagrangian frames. For trace-free `A` its first variation is `(A,0,0,-Aᵀ)`.
Polynomial coefficient comparison therefore supplies infinitesimal conjugacy,
rather than assuming invariance of either a stabilizer or a reference plane.

The global determinant-pair part of Astra L5/M4 is the scope of this module.

Main theorems:

* `section_curve_identity`: over every characteristic-zero field, global section
  proportionality on Lagrangian frames extends to the polynomial adjugate curve,
  including its singular parameters. This supplies the frame-variation bridge in L5.
* `infinitesimal_conjugacy`: for `n ≥ 3`, a symplectic global section stabilizer
  conjugates each `(A,0,0,-Aᵀ)`, `tr A = 0`, to another such matrix (L5/M4).
* `preserves_coordinate_pair` and `pairImage_preserved`: for `n ≥ 3`, that map
  preserves or exchanges the two coordinate planes (global pair part of L5/M4).
  The plane classification is `invariant_n_plane`, via `invariant_transverse_pair`.
* `presentation_pair_unique`: two symplectic pullbacks whose actual sections are
  proportional on every Lagrangian frame have the same unordered reference pair
  (L5/M4, for these normalized presentations).

All three conclusions involving stabilizers and pairs assume characteristic zero.
Remaining outside this scope are equality of divisors implying proportionality of
sections, normalization of arbitrary incidence presentations by symplectic maps,
and real-form descent. None of these is assumed as a substitute for conjugacy.
-/

namespace IntegrableSystems.HeavenlyLattice.FKNGlobalDetPair

open Matrix Polynomial Module FKNDetOrbitPair

noncomputable section

variable {K : Type*} [Field K] {n : ℕ}

abbrev Mat (K : Type*) (n : ℕ) := Matrix (Fin n) (Fin n) K
abbrev Big (K : Type*) (n : ℕ) := Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K
abbrev Frame (K : Type*) (n : ℕ) := Matrix (Fin n ⊕ Fin n) (Fin n) K

/-- Full rank and isotropy are the usual Lagrangian-frame conditions. -/
@[expose] def IsLagrangian (F : Frame K n) : Prop :=
  Function.Injective F.mulVec ∧ F.transpose * J (Fin n) K * F = 0

/-- The actual homogeneous determinant section on column frames. -/
@[expose] def sectionValue {R : Type*} [CommRing R] (F : Frame R n) : R :=
  F.toRows₂.det - F.toRows₁.det

/-- Projective preservation on all Lagrangian frames with a single nonzero scalar. -/
@[expose] def PreservesSection (g : symplecticGroup (Fin n) K) : Prop :=
  ∃ c : K, c ≠ 0 ∧ ∀ F : Frame K n, IsLagrangian F →
    sectionValue ((g : Big K n) * F) = c * sectionValue F

/-- Standard plus contragredient infinitesimal action as an ambient matrix. -/
@[expose] def lieDiagonal (A : Mat K n) : Big K n := fromBlocks A 0 0 (-A.transpose)

private theorem inv_mul (g : symplecticGroup (Fin n) K) :
    (g⁻¹ : symplecticGroup (Fin n) K).val * g.val = 1 :=
  congrArg Subtype.val (inv_mul_cancel g)

private theorem mul_inv (g : symplecticGroup (Fin n) K) :
    g.val * (g⁻¹ : symplecticGroup (Fin n) K).val = 1 :=
  congrArg Subtype.val (mul_inv_cancel g)

/-- Injectivity and isotropy are preserved by a nonsingular conformal symplectic matrix. -/
theorem lagrangian_map (M : Big K n) (d : K)
    (hM : IsUnit M.det) (hω : M.transpose * J (Fin n) K * M = d • J (Fin n) K)
    (F : Frame K n) (hF : IsLagrangian F) : IsLagrangian (M * F) := by
  refine ⟨?_, ?_⟩
  · intro x y hxy
    apply hF.1
    exact (Matrix.mulVec_injective_iff_isUnit.2
      ((Matrix.isUnit_iff_isUnit_det M).2 hM))
        (by simpa only [Matrix.mulVec_mulVec] using hxy)
  · rw [Matrix.transpose_mul]
    calc
      F.transpose * M.transpose * J (Fin n) K * (M * F) =
          F.transpose * (M.transpose * J (Fin n) K * M) * F := by
            simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hω]; simp [Matrix.mul_smul, Matrix.smul_mul, hF.2]

/-- Symplectic maps act on all Lagrangian frames. -/
theorem lagrangian_symplectic (g : symplecticGroup (Fin n) K)
    (F : Frame K n) (hF : IsLagrangian F) : IsLagrangian (g.val * F) :=
  lagrangian_map g.val 1 (SymplecticGroup.symplectic_det g.property)
    (by simpa using SymplecticGroup.mem_iff'.mp g.property) F hF

/-- Every symmetric graph is a full-rank Lagrangian frame. -/
theorem lagrangian_graph (U : Mat K n) (hU : U.IsSymm) :
    IsLagrangian (fromRows 1 U) := by
  refine ⟨?_, ?_⟩
  · intro x y hxy
    have hh := congrArg (fun v : (Fin n ⊕ Fin n) → K ↦ v ∘ Sum.inl) hxy
    simpa [Matrix.fromRows_mulVec] using hh
  · simp [Matrix.transpose_fromRows, Matrix.J, Matrix.fromCols_mul_fromBlocks,
      Matrix.fromCols_mul_fromRows, hU.eq]

/-- Inverses preserve the section with reciprocal multiplier. -/
theorem preservesSection_inv (g : symplecticGroup (Fin n) K)
    (hg : PreservesSection g) : PreservesSection g⁻¹ := by
  obtain ⟨c, hc, h⟩ := hg
  refine ⟨c⁻¹, inv_ne_zero hc, ?_⟩
  intro F hF
  have hh := h (g⁻¹.val * F) (lagrangian_symplectic g⁻¹ F hF)
  rw [← Matrix.mul_assoc, mul_inv, Matrix.one_mul] at hh
  rw [hh]
  field_simp

/-- Composition multiplies the two global section multipliers. -/
theorem preservesSection_mul (g h : symplecticGroup (Fin n) K)
    (hg : PreservesSection g) (hh : PreservesSection h) : PreservesSection (g * h) := by
  obtain ⟨a, ha, hga⟩ := hg
  obtain ⟨b, hb, hhb⟩ := hh
  refine ⟨a * b, mul_ne_zero ha hb, ?_⟩
  intro F hF
  change sectionValue (g.val * h.val * F) = _
  rw [Matrix.mul_assoc, hga _ (lagrangian_symplectic h F hF), hhb _ hF, mul_assoc]

private theorem coeff_mul_one (p q : K[X]) :
    (p * q).coeff 1 = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 := by
  simp [Polynomial.coeff_mul, Finset.Nat.antidiagonal_succ]

private theorem coeff_matrix_mul {a b c : Type*} [Fintype b]
    (P : Matrix a b K[X]) (Q : Matrix b c K[X]) :
    (P * Q).map (fun p ↦ p.coeff 1) =
      P.map (fun p ↦ p.coeff 0) * Q.map (fun p ↦ p.coeff 1) +
        P.map (fun p ↦ p.coeff 1) * Q.map (fun p ↦ p.coeff 0) := by
  ext i j
  simp [Matrix.mul_apply, coeff_mul_one, Finset.sum_add_distrib]

private theorem coeff_prod_one {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (p : ι → K[X]) :
    (∏ i ∈ s, p i).coeff 1 =
      ∑ i ∈ s, (p i).coeff 1 * ∏ j ∈ s.erase i, (p j).coeff 0 := by
  classical
  have h := congrArg (fun q : K[X] ↦ q.eval 0)
    (Polynomial.derivative_prod_finset (s := s) (f := p))
  have he (q : K[X]) : (derivative q).eval 0 = q.coeff 1 := by
    simp [← coeff_zero_eq_eval_zero, coeff_derivative]
  rw [he] at h
  change _ = (Polynomial.evalRingHom (0 : K)) _ at h
  simpa only [map_sum, map_mul, map_prod, Polynomial.coe_evalRingHom,
    he, ← coeff_zero_eq_eval_zero, mul_comm] using h

/-- The determinant's linear coefficient depends only on the entrywise first jet. -/
theorem det_coeff_one (P : Mat K[X] n) :
    P.det.coeff 1 =
      ((P.map (fun p ↦ p.coeff 0)).adjugate * P.map (fun p ↦ p.coeff 1)).trace := by
  let A := P.map (fun p ↦ p.coeff 0)
  let B := P.map (fun p ↦ p.coeff 1)
  rw [← det_directional_coeff A B]
  simp only [Matrix.det_apply', Polynomial.finsetSum_coeff, Polynomial.coeff_intCast_mul,
    Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
    coeff_prod_one]
  simp [A, B]

/-- Polynomial congruence curve, defined even at the exceptional singular parameters. -/
@[expose] def congruenceCurve (A : Mat K n) : Big K[X] n :=
  let P : Mat K[X] n := 1 + (X : K[X]) • A.map C
  fromBlocks P 0 0 P.adjugate.transpose

private theorem pencil_zero (A : Mat K n) :
    (1 + (X : K[X]) • A.map C).map (fun p ↦ p.coeff 0) = 1 := by
  ext i j
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

private theorem pencil_one (A : Mat K n) :
    (1 + (X : K[X]) • A.map C).map (fun p ↦ p.coeff 1) = A := by
  ext i j
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    coeff_add, coeff_X_mul, coeff_C, ite_true]
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij, Polynomial.coeff_one]

private theorem adjugate_zero (A : Mat K n) :
    (1 + (X : K[X]) • A.map C).adjugate.map (fun p ↦ p.coeff 0) = 1 := by
  have h := (Polynomial.evalRingHom (0 : K)).map_adjugate
    (1 + (X : K[X]) • A.map C)
  change (1 + (X : K[X]) • A.map C).adjugate.map (fun p ↦ p.eval 0) =
    ((1 + (X : K[X]) • A.map C).map (fun p ↦ p.eval 0)).adjugate at h
  simpa only [← coeff_zero_eq_eval_zero, pencil_zero, Matrix.adjugate_one] using h

/-- The curve realizes the standard/dual trace-free infinitesimal action. -/
theorem congruenceCurve_first_jet (A : Mat K n) (hA : A.trace = 0) :
    (congruenceCurve A).map (fun p ↦ p.coeff 0) = 1 ∧
      (congruenceCurve A).map (fun p ↦ p.coeff 1) = lieDiagonal A := by
  have h := congrArg (fun M : Mat K[X] n ↦ M.map (fun p ↦ p.coeff 1))
    (Matrix.adjugate_mul (1 + (X : K[X]) • A.map C))
  rw [coeff_matrix_mul, adjugate_zero, pencil_zero, pencil_one] at h
  have hd : ((1 + (X : K[X]) • A.map C).det • (1 : Mat K[X] n)).map
      (fun p ↦ p.coeff 1) = 0 := by
    ext i j
    by_cases hij : i = j <;>
      simp [hij, Matrix.coeff_det_one_add_X_smul_one, hA]
  rw [hd, Matrix.one_mul, Matrix.mul_one] at h
  have ha : (1 + (X : K[X]) • A.map C).adjugate.map (fun p ↦ p.coeff 1) = -A :=
    eq_neg_of_add_eq_zero_right h
  constructor
  · rw [congruenceCurve, Matrix.fromBlocks_map, Matrix.transpose_map,
      pencil_zero, adjugate_zero]
    have hz : (0 : Mat K[X] n).map (fun p ↦ p.coeff 0) = 0 := by ext; simp
    rw [hz, Matrix.transpose_one, Matrix.fromBlocks_one]
  · rw [congruenceCurve, Matrix.fromBlocks_map, Matrix.transpose_map, pencil_one, ha]
    have hz : (0 : Mat K[X] n).map (fun p ↦ p.coeff 1) = 0 := by ext; simp
    rw [hz, Matrix.transpose_neg]
    rfl

private theorem const_zero {a b : Type*} (M : Matrix a b K) :
    (M.map C).map (fun p ↦ p.coeff 0) = M := by ext; simp

private theorem const_one {a b : Type*} (M : Matrix a b K) :
    (M.map C).map (fun p ↦ p.coeff 1) = 0 := by ext; simp

private theorem coeff_matrix_mul_zero {a b c : Type*} [Fintype b]
    (P : Matrix a b K[X]) (Q : Matrix b c K[X]) :
    (P * Q).map (fun p ↦ p.coeff 0) =
      P.map (fun p ↦ p.coeff 0) * Q.map (fun p ↦ p.coeff 0) := by
  ext i j
  simp [Matrix.mul_apply, Polynomial.mul_coeff_zero]

private theorem sectionValue_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (F : Frame R n) : sectionValue (F.map f) = f (sectionValue F) := by
  change (F.toRows₂.map f).det - (F.toRows₁.map f).det = _
  simp only [← RingHom.mapMatrix_apply, ← f.map_det, ← map_sub]
  rfl

private theorem sectionValue_coeff (P : Frame K[X] n) :
    (sectionValue P).coeff 1 =
      ((P.map (fun p ↦ p.coeff 0)).toRows₂.adjugate *
        (P.map (fun p ↦ p.coeff 1)).toRows₂).trace -
      ((P.map (fun p ↦ p.coeff 0)).toRows₁.adjugate *
        (P.map (fun p ↦ p.coeff 1)).toRows₁).trace := by
  rw [sectionValue, coeff_sub, det_coeff_one, det_coeff_one]
  rfl

/-- A nonsingular matrix and its transposed adjugate preserve Lagrangian frames. -/
theorem lagrangian_adjugate (P : Mat K n) (hP : P.det ≠ 0)
    (F : Frame K n) (hF : IsLagrangian F) :
    IsLagrangian (fromBlocks P 0 0 P.adjugate.transpose * F) := by
  apply lagrangian_map _ P.det _ _ F hF
  · rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_transpose, Matrix.det_adjugate]
    exact isUnit_iff_ne_zero.2 (mul_ne_zero hP (pow_ne_zero _ hP))
  · simp only [Matrix.fromBlocks_transpose, Matrix.transpose_zero,
      Matrix.transpose_transpose, Matrix.J, Matrix.fromBlocks_multiply,
      Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, neg_zero,
      Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one,
      ← Matrix.transpose_mul, Matrix.adjugate_mul, Matrix.transpose_smul,
      Matrix.transpose_one, Matrix.fromBlocks_smul, smul_zero, smul_neg]

private theorem adjugate_trace (Y A : Mat K n) :
    (Y.adjugate * (A * Y)).trace = A.trace * Y.det := by
  rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle, Matrix.mul_adjugate, Matrix.smul_mul,
    Matrix.one_mul, Matrix.trace_smul, smul_eq_mul, mul_comm]

/-- Trace-free congruence variations have zero section derivative on every frame. -/
theorem congruenceCurve_section_coeff (A : Mat K n) (hA : A.trace = 0)
    (F : Frame K n) : (sectionValue (congruenceCurve A * F.map C)).coeff 1 = 0 := by
  obtain ⟨h0, h1⟩ := congruenceCurve_first_jet A hA
  rw [sectionValue_coeff, coeff_matrix_mul_zero, coeff_matrix_mul,
    const_zero, const_one, h0, h1, Matrix.one_mul, Matrix.mul_zero, zero_add]
  rw [← Matrix.fromRows_toRows F, lieDiagonal, Matrix.fromBlocks_mul_fromRows]
  simp only [add_zero, zero_add,
    Matrix.toRows₂_fromRows, Matrix.toRows₁_fromRows, Matrix.neg_mul,
    Matrix.mul_neg, Matrix.trace_neg, adjugate_trace, Matrix.trace_transpose, hA,
    zero_mul, neg_zero, sub_self]

/-- Global section equality extends along the adjugate curve across its exceptional parameters. -/
theorem section_curve_identity [CharZero K] (g : symplecticGroup (Fin n) K)
    (c : K) (hg : ∀ F : Frame K n, IsLagrangian F →
      sectionValue (g.val * F) = c * sectionValue F)
    (A : Mat K n) (F : Frame K n) (hF : IsLagrangian F) :
    sectionValue (g.val.map C * (congruenceCurve A * F.map C)) =
      C c * sectionValue (congruenceCurve A * F.map C) := by
  let P : Mat K[X] n := 1 + (X : K[X]) • A.map C
  have hp : P.det ≠ 0 := by
    intro hz
    have hh := congrArg (fun p : K[X] ↦ p.eval 0) hz
    have he : P.map (Polynomial.evalRingHom (0 : K)) = 1 := by
      change (1 + (X : K[X]) • A.map C).map (fun p ↦ p.eval 0) = 1
      simpa only [← coeff_zero_eq_eval_zero] using pencil_zero A
    have hd := (Polynomial.evalRingHom (0 : K)).map_det P
    change P.det.eval 0 = (P.map (Polynomial.evalRingHom (0 : K))).det at hd
    rw [he, Matrix.det_one] at hd
    exact one_ne_zero (hd.symm.trans (by simpa using hh))
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Polynomial.finite_setOfPred_isRoot hp).infinite_compl.mono
  intro t ht
  have ht' : (P.map (Polynomial.evalRingHom t)).det ≠ 0 := by
    change P.det.eval t ≠ 0 at ht
    rw [← RingHom.mapMatrix_apply, ← (Polynomial.evalRingHom t).map_det P]
    exact ht
  have hcurve : (congruenceCurve A).map (Polynomial.evalRingHom t) =
      fromBlocks (P.map (Polynomial.evalRingHom t)) 0 0
        (P.map (Polynomial.evalRingHom t)).adjugate.transpose := by
    have hm := (Polynomial.evalRingHom t).map_adjugate P
    simp only [RingHom.mapMatrix_apply] at hm
    change (fromBlocks P 0 0 P.adjugate.transpose).map _ = _
    rw [Matrix.fromBlocks_map, Matrix.transpose_map, hm]
    simp only [Matrix.map_zero _ (map_zero _)]
  have h := hg ((congruenceCurve A).map (Polynomial.evalRingHom t) * F)
    (by rw [hcurve]; exact lagrangian_adjugate _ ht' F hF)
  change (Polynomial.evalRingHom t) (sectionValue _) =
    (Polynomial.evalRingHom t) (C c * sectionValue _)
  rw [← sectionValue_map, map_mul, ← sectionValue_map]
  simp only [Matrix.map_mul]
  simpa only [Matrix.map_map, Polynomial.coe_evalRingHom,
    Function.comp_def, eval_C, Matrix.map_id'] using h

/-- Linearized symplectic matrices remain symplectic to first order after conjugation. -/
theorem lie_conjugate (g : symplecticGroup (Fin n) K) (A : Mat K n) :
    let D := g.val * lieDiagonal A * g⁻¹.val
    D * J (Fin n) K + J (Fin n) K * D.transpose = 0 := by
  have hg := SymplecticGroup.mem_iff.mp g.property
  have h₁ : g⁻¹.val * J (Fin n) K = J (Fin n) K * g.val.transpose := by
    have h := congrArg (fun M ↦ g⁻¹.val * M) hg
    simpa only [← Matrix.mul_assoc, inv_mul, Matrix.one_mul] using h.symm
  have h₂ : J (Fin n) K * g⁻¹.val.transpose = g.val * J (Fin n) K := by
    have h := congrArg (fun M ↦ M * g⁻¹.val.transpose) hg
    simpa only [Matrix.mul_assoc, ← Matrix.transpose_mul, inv_mul,
      Matrix.transpose_one, Matrix.mul_one] using h.symm
  have hA : lieDiagonal A * J (Fin n) K +
      J (Fin n) K * (lieDiagonal A).transpose = 0 := by
    simp only [lieDiagonal, Matrix.J, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.transpose_neg,
      Matrix.transpose_transpose, Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero,
      Matrix.mul_neg, Matrix.neg_mul, Matrix.one_mul, Matrix.mul_one, neg_neg, neg_zero]
    rw [Matrix.fromBlocks_add]
    simp
  change (g.val * lieDiagonal A * g⁻¹.val) * J (Fin n) K +
    J (Fin n) K * (g.val * lieDiagonal A * g⁻¹.val).transpose = 0
  calc
    _ = g.val * (lieDiagonal A * J (Fin n) K +
        J (Fin n) K * (lieDiagonal A).transpose) * g.val.transpose := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul]
      rw [h₁, ← Matrix.mul_assoc (J (Fin n) K), h₂]
      simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hA]; simp

/-- The linear symplectic equation gives exactly the usual three-block convention. -/
theorem lie_blocks (D : Big K n)
    (hD : D * J (Fin n) K + J (Fin n) K * D.transpose = 0) :
    D.toBlocks₁₂.IsSymm ∧ D.toBlocks₂₁.IsSymm ∧
      D.toBlocks₂₂ = -D.toBlocks₁₁.transpose := by
  have h :
      fromBlocks D.toBlocks₁₁ D.toBlocks₁₂ D.toBlocks₂₁ D.toBlocks₂₂ * J (Fin n) K +
      J (Fin n) K *
        (fromBlocks D.toBlocks₁₁ D.toBlocks₁₂ D.toBlocks₂₁ D.toBlocks₂₂).transpose = 0 := by
    simpa only [Matrix.fromBlocks_toBlocks] using hD
  simp only [Matrix.J, Matrix.fromBlocks_multiply, Matrix.fromBlocks_transpose,
    Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero,
    Matrix.mul_neg, Matrix.neg_mul, Matrix.one_mul, Matrix.mul_one,
    Matrix.fromBlocks_add] at h
  have hb := congrArg Matrix.toBlocks₁₁ h
  have hc := congrArg Matrix.toBlocks₂₂ h
  have hd := congrArg Matrix.toBlocks₂₁ h
  simp only [Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₂₂,
    Matrix.toBlocks_fromBlocks₂₁] at hb hc hd
  change D.toBlocks₁₂ + -D.toBlocks₁₂.transpose = 0 at hb
  change -D.toBlocks₂₁ + D.toBlocks₂₁.transpose = 0 at hc
  change D.toBlocks₂₂ + D.toBlocks₁₁.transpose = 0 at hd
  exact ⟨(eq_of_sub_eq_zero (by simpa only [sub_eq_add_neg] using hb)).symm,
    eq_of_sub_eq_zero (by simpa only [sub_eq_add_neg, add_comm] using hc),
    eq_neg_of_add_eq_zero_left hd⟩

/-- Global frame-section preservation forces conjugacy of the trace-free diagonal
infinitesimal stabilizer. The stabilizer equation is derived by polynomial frame
variation, then classified by `det_stabilizes_iff` (Astra L5/M4). -/
theorem infinitesimal_conjugacy [CharZero K] (hn : 3 ≤ n)
    (g : symplecticGroup (Fin n) K) (hg : PreservesSection g)
    (A : Mat K n) (hA : A.trace = 0) :
    ∃ B : Mat K n, B.trace = 0 ∧
      g.val * lieDiagonal A * g⁻¹.val = lieDiagonal B := by
  let D := g.val * lieDiagonal A * g⁻¹.val
  obtain ⟨hb, hc, hd⟩ := lie_blocks D (lie_conjugate g A)
  have hD : D = fromBlocks D.toBlocks₁₁ D.toBlocks₁₂ D.toBlocks₂₁
      (-D.toBlocks₁₁.transpose) := by
    rw [← hd, Matrix.fromBlocks_toBlocks]
  have hs : DetStabilizes (D.toBlocks₁₁, D.toBlocks₁₂, D.toBlocks₂₁) := by
    refine ⟨hb, hc, 0, ?_⟩
    intro U hU
    obtain ⟨c, _, hglobal⟩ := hg
    let V : Frame K n := fromRows 1 U
    let F := g⁻¹.val * V
    have hF : IsLagrangian F := lagrangian_symplectic g⁻¹ V (lagrangian_graph U hU)
    let P := g.val.map C * (congruenceCurve A * F.map C)
    obtain ⟨hjet₀, hjet₁⟩ := congruenceCurve_first_jet A hA
    have h₀ : P.map (fun p ↦ p.coeff 0) = V := by
      dsimp only [P]
      rw [coeff_matrix_mul_zero, coeff_matrix_mul_zero, const_zero, const_zero,
        hjet₀, Matrix.one_mul]
      simp only [F, ← Matrix.mul_assoc, mul_inv, Matrix.one_mul]
    have h₁ : P.map (fun p ↦ p.coeff 1) = D * V := by
      dsimp only [P]
      rw [coeff_matrix_mul, const_zero, const_one, Matrix.zero_mul, add_zero,
        coeff_matrix_mul, const_zero, const_one, hjet₁, Matrix.mul_zero, zero_add]
      simp only [F, D, Matrix.mul_assoc]
    have he := congrArg (fun p : K[X] ↦ p.coeff 1)
      (section_curve_identity g c hglobal A F hF)
    rw [coeff_C_mul, congruenceCurve_section_coeff A hA F, mul_zero] at he
    change (sectionValue P).coeff 1 = 0 at he
    rw [sectionValue_coeff, h₀, h₁, hD] at he
    dsimp only [V] at he
    rw [Matrix.fromBlocks_mul_fromRows] at he
    simp only [Matrix.toRows₂_fromRows, Matrix.toRows₁_fromRows, Matrix.mul_one,
      Matrix.adjugate_one, Matrix.one_mul, Matrix.mul_add, Matrix.trace_add,
      Matrix.neg_mul, Matrix.mul_neg, Matrix.trace_neg, adjugate_trace,
      Matrix.trace_transpose] at he
    simp only [zero_mul]
    linear_combination he
  obtain ⟨hb₀, hc₀, ha₀⟩ := (det_stabilizes_iff hn _).1 hs
  change D.toBlocks₁₂ = 0 at hb₀
  change D.toBlocks₂₁ = 0 at hc₀
  refine ⟨D.toBlocks₁₁, ha₀, ?_⟩
  change D = _
  calc
    D = _ := hD
    _ = lieDiagonal D.toBlocks₁₁ := by rw [hb₀, hc₀]; rfl

/-- Conversion between ambient sum-indexed coordinates and the two summands. -/
@[expose] def splitCoordinates : ((Fin n ⊕ Fin n) → K) ≃ₗ[K]
    (Fin n → K) × (Fin n → K) :=
  LinearEquiv.sumArrowLequivProdArrow (Fin n) (Fin n) K K

/-- The linear equivalence on ambient vectors induced by a symplectic matrix. -/
@[expose] def ambientEquiv (g : symplecticGroup (Fin n) K) :
    ((Fin n ⊕ Fin n) → K) ≃ₗ[K] ((Fin n ⊕ Fin n) → K) where
  toLinearMap := g.val.mulVecLin
  invFun := g⁻¹.val.mulVec
  left_inv v := by
    change g⁻¹.val *ᵥ (g.val *ᵥ v) = v
    rw [Matrix.mulVec_mulVec, inv_mul, Matrix.one_mulVec]
  right_inv v := by
    change g.val *ᵥ (g⁻¹.val *ᵥ v) = v
    rw [Matrix.mulVec_mulVec, mul_inv, Matrix.one_mulVec]

/-- Symplectic action in the standard/dual product coordinates of `invariant_n_plane`. -/
@[expose] def planeAction (g : symplecticGroup (Fin n) K) :
    ((Fin n → K) × (Fin n → K)) ≃ₗ[K] ((Fin n → K) × (Fin n → K)) :=
  (splitCoordinates.symm.trans (ambientEquiv g)).trans splitCoordinates

private theorem planeAction_apply (g : symplecticGroup (Fin n) K)
    (z : (Fin n → K) × (Fin n → K)) :
    planeAction g z = splitCoordinates (g.val *ᵥ splitCoordinates.symm z) := rfl

private theorem lieDiagonal_action (A : Mat K n)
    (z : (Fin n → K) × (Fin n → K)) :
    splitCoordinates (lieDiagonal A *ᵥ splitCoordinates.symm z) = pairAction A z := by
  rcases z with ⟨x, y⟩
  have hx : splitCoordinates.symm (x, y) ∘ Sum.inl = x := by funext i; rfl
  have hy : splitCoordinates.symm (x, y) ∘ Sum.inr = y := by funext i; rfl
  dsimp only [splitCoordinates] at hx hy
  ext i <;>
    simp [splitCoordinates, lieDiagonal, Matrix.fromBlocks_mulVec, pairAction,
      hx, hy, Matrix.neg_mulVec]

private theorem lieDiagonal_action_any (A : Mat K n)
    (v : (Fin n ⊕ Fin n) → K) :
    splitCoordinates (lieDiagonal A *ᵥ v) = pairAction A (splitCoordinates v) := by
  simpa only [LinearEquiv.symm_apply_apply] using
    lieDiagonal_action A (splitCoordinates v)

private theorem lieDiagonal_action_inv (A : Mat K n)
    (z : (Fin n → K) × (Fin n → K)) :
    lieDiagonal A *ᵥ splitCoordinates.symm z = splitCoordinates.symm (pairAction A z) := by
  apply splitCoordinates.injective
  rw [lieDiagonal_action, LinearEquiv.apply_symm_apply]

private theorem planeAction_intertwines (g : symplecticGroup (Fin n) K)
    (A B : Mat K n) (h : lieDiagonal A * g.val = g.val * lieDiagonal B)
    (z : (Fin n → K) × (Fin n → K)) :
    pairAction A (planeAction g z) = planeAction g (pairAction B z) := by
  have hv := congrArg (fun M : Big K n ↦
    splitCoordinates (M *ᵥ splitCoordinates.symm z)) h
  simpa only [← Matrix.mulVec_mulVec, lieDiagonal_action_any, lieDiagonal_action_inv,
    ← planeAction_apply] using hv

private theorem transported_invariant [CharZero K] (hn : 3 ≤ n)
    (g : symplecticGroup (Fin n) K) (hg : PreservesSection g)
    (W : Submodule K ((Fin n → K) × (Fin n → K))) (hW : PairInvariant W) :
    PairInvariant (W.map (planeAction g).toLinearMap) := by
  intro A hA z hz
  obtain ⟨w, hw, rfl⟩ := hz
  obtain ⟨B, hB, hconj⟩ :=
    infinitesimal_conjugacy hn g⁻¹ (preservesSection_inv g hg) A hA
  have hmatrix : lieDiagonal A * g.val = g.val * lieDiagonal B := by
    have h := congrArg (fun M ↦ g.val * M) hconj
    simpa only [inv_inv, ← Matrix.mul_assoc, mul_inv, Matrix.one_mul] using h
  exact ⟨pairAction B w, hW B hB w hw, (planeAction_intertwines g A B hmatrix w).symm⟩

/-- A global determinant-section stabilizer preserves or exchanges the coordinate
planes. No invariance hypothesis on a Lie algebra or plane is assumed (Astra L5/M4). -/
theorem preserves_coordinate_pair [CharZero K] (hn : 3 ≤ n)
    (g : symplecticGroup (Fin n) K) (hg : PreservesSection g) :
    (firstPlane.map (planeAction g).toLinearMap = firstPlane ∧
      secondPlane.map (planeAction g).toLinearMap = secondPlane) ∨
    (firstPlane.map (planeAction g).toLinearMap = secondPlane ∧
      secondPlane.map (planeAction g).toLinearMap = firstPlane) := by
  apply invariant_transverse_pair hn
  · exact transported_invariant hn g hg _ firstPlane_invariant
  · exact transported_invariant hn g hg _ secondPlane_invariant
  · rw [(planeAction g).finrank_map_eq, finrank_firstPlane]
  · rw [(planeAction g).finrank_map_eq, finrank_secondPlane]
  · apply Submodule.disjoint_map (planeAction g).injective
    rw [disjoint_iff]
    apply le_antisymm _ bot_le
    intro z hz
    have hy := (mem_firstPlane z).1 hz.1
    have hx := (mem_secondPlane z).1 hz.2
    exact Prod.ext hx hy

/-- The unordered image of the two coordinate planes. For the pullback section
`F ↦ sectionValue (g * F)`, its reference pair is `pairImage g⁻¹`. -/
@[expose] def pairImage (g : symplecticGroup (Fin n) K) :
    Set (Submodule K ((Fin n → K) × (Fin n → K))) :=
  {firstPlane.map (planeAction g).toLinearMap,
    secondPlane.map (planeAction g).toLinearMap}

/-- Set-valued form of global determinant-pair preservation (Astra L5/M4). -/
theorem pairImage_preserved [CharZero K] (hn : 3 ≤ n)
    (g : symplecticGroup (Fin n) K) (hg : PreservesSection g) :
    pairImage g = {firstPlane, secondPlane} := by
  rcases preserves_coordinate_pair hn g hg with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · simp only [pairImage, h₁, h₂]
  · simp only [pairImage, h₁, h₂, Set.pair_comm]

/-- The product-coordinate action respects composition of symplectic maps. -/
theorem planeAction_mul (g h : symplecticGroup (Fin n) K)
    (z : (Fin n → K) × (Fin n → K)) :
    planeAction (g * h) z = planeAction g (planeAction h z) := by
  simp only [planeAction_apply, Submonoid.coe_mul, LinearEquiv.symm_apply_apply,
    Matrix.mulVec_mulVec]

/-- Transport of planes respects composition, with the rightmost map acting first. -/
theorem map_planeAction_mul (g h : symplecticGroup (Fin n) K)
    (W : Submodule K ((Fin n → K) × (Fin n → K))) :
    W.map (planeAction (g * h)).toLinearMap =
      (W.map (planeAction h).toLinearMap).map (planeAction g).toLinearMap := by
  rw [← Submodule.map_comp]
  congr 1
  apply LinearMap.ext
  intro z
  exact planeAction_mul g h z

/-- Two symplectic pullback presentations of proportional global determinant
sections have the same unordered reference pair. This is conjugation-based
identifiability for presentations already given by symplectic maps (Astra L5/M4).
The hypothesis is equality of the actual sections on every Lagrangian frame. -/
theorem presentation_pair_unique [CharZero K] (hn : 3 ≤ n)
    (g h : symplecticGroup (Fin n) K) (c : K) (hc : c ≠ 0)
    (hsections : ∀ F : Frame K n, IsLagrangian F →
      sectionValue (g.val * F) = c * sectionValue (h.val * F)) :
    pairImage g⁻¹ = pairImage h⁻¹ := by
  have hk : PreservesSection (g * h⁻¹) := by
    refine ⟨c, hc, ?_⟩
    intro F hF
    have he := hsections (h⁻¹.val * F) (lagrangian_symplectic h⁻¹ F hF)
    change sectionValue (g.val * h⁻¹.val * F) = c * sectionValue F
    simpa only [← Matrix.mul_assoc, mul_inv, Matrix.one_mul] using he
  have he := congrArg
    (fun S : Set (Submodule K ((Fin n → K) × (Fin n → K))) ↦
      (fun W ↦ W.map (planeAction g⁻¹).toLinearMap) '' S)
    (pairImage_preserved hn (g * h⁻¹) hk)
  simpa only [pairImage, Set.image_pair, ← map_planeAction_mul, inv_mul_cancel_left]
    using he.symm

end

end IntegrableSystems.HeavenlyLattice.FKNGlobalDetPair
