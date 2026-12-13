module

public import Mathlib
public import IntegrableSystems.HeavenlyLattice.FKNRealDescent

public section

/-!
# Determinant stabilizer, invariant pair, and incidence symbols

Main results over a characteristic-zero field with `n ≥ 3`:

* `det_stabilizes_iff` identifies the projective infinitesimal stabilizer of
  `det Y - det X` with `(a,0,0)` and `tr a = 0`.
  `finrank_detStabilizer` gives dimension `n² - 1` (Astra M3).
* `fractional_action_first_order` derives `δU = c-aᵀU-Ua-UbU` from the
  first-order inverse of the upper frame. `traceSectionJet_coeff_one` derives
  the weighted trace variation from the actual frame form `tr(Y adj X)`, for frame variations
  `δX = a+bU`, `δY = c-aᵀU`. `trace_stabilizes_iff` classifies its stabilizer as
  `b=0`, symmetric trace-free `c`, and `a+aᵀ` scalar.
  `finrank_traceStabilizer` gives dimension `n²` (Astra M3).
* `no_stabilizer_linear_equiv` is the precise Lie-algebra-level dimension
  obstruction: these two stabilizer spaces have no linear equivalence.
* `invariant_n_plane` and `invariant_transverse_pair` give uniqueness of the
  standard unordered pair for the `sl_n` standard plus contragredient action.
  Three elementary generators separate standard and dual coordinates, so this
  representation-theoretic part of Astra L5/M4 works over every field.
* `det_directional_coeff` derives the determinant differential by coefficients.
  `adjugate_isUnit_iff` proves finite-chart nondegeneracy iff `det U ≠ 0`.
  `adjugate_eq_zero_of_rank_lt` and `singular_incidence_symbol` prove that
  corank at least two gives zero differential and singular incidence symbols
  have rank at most one (Astra M4's incidence bound).
* `pairEquation_line_coeff` computes the actual pair-chart differential;
  `pairSymbol_isSymm` establishes its symmetry, including singular reference
  matrices. `pairSymbol_rank_le_two` proves the boundary bound ON the section.
  `pairSymbol_nondegenerate_iff` identifies the nondegenerate locus in pair
  charts with transverse reference matrices (the chart-algebra part of L5/M4).

Remaining geometric gap: no Grassmannian chart-covering theorem, identification
of arbitrary global incidence presentations with these invariant subspaces,
or implication from symplectic section equivalence to stabilizer conjugacy is
proved here. Consequently global intrinsic-pair uniqueness and global
symplectic inequivalence are not claimed. The dimension obstruction and
nondegenerate-locus theorem above have their stated algebraic scopes.
-/

namespace IntegrableSystems.HeavenlyLattice.FKNDetOrbitPair

open Matrix Module Polynomial

noncomputable section

variable {K : Type*} [Field K] {n : ℕ}

/-- Three infinitesimal symplectic blocks, ordered as `(a,b,c)`. -/
abbrev Blocks (K : Type*) (n : ℕ) :=
  Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K

/-- Projective stabilization of `det Y - det X`, evaluated on symmetric graph frames. -/
@[expose] def DetStabilizes (p : Blocks K n) : Prop :=
  p.2.1.IsSymm ∧ p.2.2.IsSymm ∧ ∃ μ : K,
    ∀ U : Matrix (Fin n) (Fin n) K, U.IsSymm →
      (U.adjugate * p.2.2).trace - p.1.trace * U.det - p.1.trace -
        (p.2.1 * U).trace = μ * (U.det - 1)

/-- Exact set-theoretic classification, including the off-diagonal symmetry conditions. -/
theorem det_stabilizes_iff [CharZero K] (hn : 3 ≤ n) (p : Blocks K n) :
    DetStabilizes p ↔ p.2.1 = 0 ∧ p.2.2 = 0 ∧ p.1.trace = 0 := by
  constructor
  · rintro ⟨hb, hc, μ, h⟩
    obtain ⟨hb0, hc0, ha0, _⟩ :=
      FKNRealDescent.det_infinitesimal_stabilizer hn _ _ _ hb hc μ h
    exact ⟨hb0, hc0, ha0⟩
  · rintro ⟨hb, hc, ha⟩
    refine ⟨hb ▸ Matrix.isSymm_zero, hc ▸ Matrix.isSymm_zero, 0, ?_⟩
    intro U _
    rw [hb, hc]
    exact FKNRealDescent.det_infinitesimal_stabilizer_converse _ ha U

/-- The stabilizer as a linear subspace, with its original polynomial identity as carrier. -/
@[expose] def detStabilizer [CharZero K] (hn : 3 ≤ n) : Submodule K (Blocks K n) where
  carrier := {p | DetStabilizes p}
  zero_mem' := (det_stabilizes_iff hn _).2 ⟨rfl, rfl, by simp⟩
  add_mem' := by
    intro p q hp hq
    obtain ⟨hpb, hpc, hpa⟩ := (det_stabilizes_iff hn p).1 hp
    obtain ⟨hqb, hqc, hqa⟩ := (det_stabilizes_iff hn q).1 hq
    apply (det_stabilizes_iff hn _).2
    simp_all
  smul_mem' := by
    intro t p hp
    obtain ⟨hb, hc, ha⟩ := (det_stabilizes_iff hn p).1 hp
    apply (det_stabilizes_iff hn _).2
    simp_all

/-- Projection onto the trace-zero block is a linear equivalence. -/
@[expose] def detStabilizerEquiv [CharZero K] (hn : 3 ≤ n) :
    detStabilizer (K := K) hn ≃ₗ[K]
      LinearMap.ker (Matrix.traceLinearMap (Fin n) K K) where
  toFun p := ⟨p.val.1, ((det_stabilizes_iff hn p.val).1 p.property).2.2⟩
  invFun a := ⟨(a.val, 0, 0), (det_stabilizes_iff hn _).2 ⟨rfl, rfl, a.property⟩⟩
  left_inv p := by
    apply Subtype.ext
    obtain ⟨hb, hc, _⟩ := (det_stabilizes_iff hn p.val).1 p.property
    exact Prod.ext rfl (Prod.ext hb.symm hc.symm)
  right_inv a := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The trace map is onto as soon as there is a diagonal position. -/
theorem trace_surjective (hn : 0 < n) :
    Function.Surjective (Matrix.traceLinearMap (Fin n) K K) := by
  intro t
  exact ⟨Matrix.single ⟨0, hn⟩ ⟨0, hn⟩ t, by simp⟩

/-- The trace-zero matrix space has codimension one. -/
theorem finrank_trace_kernel (hn : 0 < n) :
    finrank K (LinearMap.ker (Matrix.traceLinearMap (Fin n) K K)) = n ^ 2 - 1 := by
  have h := (Matrix.traceLinearMap (Fin n) K K).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (trace_surjective (K := K) hn)] at h
  simp only [finrank_top, finrank_self, Module.finrank_matrix, Fintype.card_fin] at h
  simpa [pow_two] using (show finrank K
    (LinearMap.ker (Matrix.traceLinearMap (Fin n) K K)) = n * n - 1 by omega)

/-- Exact determinant stabilizer dimension (Astra M3, determinant side). -/
theorem finrank_detStabilizer [CharZero K] (hn : 3 ≤ n) :
    finrank K (detStabilizer (K := K) hn) = n ^ 2 - 1 := by
  rw [(detStabilizerEquiv (K := K) hn).finrank_eq]
  exact finrank_trace_kernel (by omega)

/-- The standard and contragredient infinitesimal action. -/
@[expose] def pairAction (A : Matrix (Fin n) (Fin n) K)
    (z : (Fin n → K) × (Fin n → K)) : (Fin n → K) × (Fin n → K) :=
  (A *ᵥ z.1, -(A.transpose *ᵥ z.2))

/-- Invariance under every trace-zero generator, without extra representation assumptions. -/
@[expose] def PairInvariant (W : Submodule K ((Fin n → K) × (Fin n → K))) : Prop :=
  ∀ A : Matrix (Fin n) (Fin n) K, A.trace = 0 → ∀ z ∈ W, pairAction A z ∈ W

/-- The standard summand. -/
@[expose] def firstPlane : Submodule K ((Fin n → K) × (Fin n → K)) :=
  Submodule.prod ⊤ ⊥

/-- The dual summand. -/
@[expose] def secondPlane : Submodule K ((Fin n → K) × (Fin n → K)) :=
  Submodule.prod ⊥ ⊤

@[simp] theorem mem_firstPlane (z : (Fin n → K) × (Fin n → K)) :
    z ∈ firstPlane ↔ z.2 = 0 := by simp [firstPlane]

@[simp] theorem mem_secondPlane (z : (Fin n → K) × (Fin n → K)) :
    z ∈ secondPlane ↔ z.1 = 0 := by simp [secondPlane]

/-- Inclusion of the standard summand, as a linear equivalence onto its image. -/
@[expose] def firstPlaneEquiv : (Fin n → K) ≃ₗ[K] firstPlane (K := K) (n := n) where
  toFun x := ⟨(x, 0), by simp⟩
  invFun z := z.val.1
  left_inv _ := rfl
  right_inv z := by apply Subtype.ext; exact Prod.ext rfl (mem_firstPlane _ |>.1 z.property).symm
  map_add' _ _ := by apply Subtype.ext; simp
  map_smul' _ _ := by apply Subtype.ext; simp

/-- Inclusion of the dual summand, as a linear equivalence onto its image. -/
@[expose] def secondPlaneEquiv : (Fin n → K) ≃ₗ[K] secondPlane (K := K) (n := n) where
  toFun x := ⟨(0, x), by simp⟩
  invFun z := z.val.2
  left_inv _ := rfl
  right_inv z := by apply Subtype.ext; exact Prod.ext (mem_secondPlane _ |>.1 z.property).symm rfl
  map_add' _ _ := by apply Subtype.ext; simp
  map_smul' _ _ := by apply Subtype.ext; simp

@[simp] theorem finrank_firstPlane : finrank K (firstPlane (K := K) (n := n)) = n := by
  rw [← (firstPlaneEquiv (K := K) (n := n)).finrank_eq]
  simp

@[simp] theorem finrank_secondPlane : finrank K (secondPlane (K := K) (n := n)) = n := by
  rw [← (secondPlaneEquiv (K := K) (n := n)).finrank_eq]
  simp

/-- Both members of the pair are invariant. -/
theorem firstPlane_invariant : PairInvariant (firstPlane (K := K) (n := n)) := by
  intro A _ z hz
  simp only [mem_firstPlane] at hz ⊢
  simp [pairAction, hz]

theorem secondPlane_invariant : PairInvariant (secondPlane (K := K) (n := n)) := by
  intro A _ z hz
  simp only [mem_secondPlane] at hz ⊢
  simp [pairAction, hz]

private theorem elementary_action (i j : Fin n) (z : (Fin n → K) × (Fin n → K)) :
    pairAction (Matrix.single i j 1) z = (Pi.single i (z.1 j), -Pi.single j (z.2 i)) := by
  simp [pairAction, Matrix.single_mulVec_eq, Matrix.transpose_single, ← Pi.single_smul]

private theorem third_index (hn : 3 ≤ n) (i : Fin n) :
    ∃ j k : Fin n, i ≠ j ∧ j ≠ k ∧ k ≠ i := by
  classical
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_ne (s := Finset.univ)
    (by simpa using (show 1 < n by omega)) i
  have hex : ∃ k : Fin n, k ≠ i ∧ k ≠ j := by
    by_contra! h
    have hsub : (Finset.univ : Finset (Fin n)) ⊆ {i, j} := by
      intro k _
      by_cases hki : k = i
      · simp [hki]
      · simp [h k hki]
    have hc := Finset.card_le_card hsub
    have hle := Finset.card_insert_le i ({j} : Finset (Fin n))
    simp only [Finset.card_univ, Fintype.card_fin, Finset.card_singleton] at hc hle
    omega
  obtain ⟨k, hki, hkj⟩ := hex
  exact ⟨j, k, hj.symm, hkj.symm, hki⟩

/-- Three off-diagonal generators isolate one standard coordinate without its dual weight. -/
theorem first_coordinate_mem (hn : 3 ≤ n)
    {W : Submodule K ((Fin n → K) × (Fin n → K))} (hW : PairInvariant W)
    {z : (Fin n → K) × (Fin n → K)} (hz : z ∈ W) (i : Fin n) :
    (Pi.single i (z.1 i), 0) ∈ W := by
  obtain ⟨j, k, hij, hjk, hki⟩ := third_index hn i
  have step (a b : Fin n) (hab : a ≠ b) (v) (hv : v ∈ W) :
      pairAction (Matrix.single a b 1) v ∈ W :=
    hW _ (by simp [hab]) _ hv
  have hh := step i j hij _ (step j k hjk _ (step k i hki _ hz))
  simpa [elementary_action, Pi.single_apply, hij, hjk, hki,
    Ne.symm hij, Ne.symm hjk, Ne.symm hki] using hh

/-- A nonzero standard coordinate forces the whole standard summand into an invariant space. -/
theorem firstPlane_le_of_coordinate (hn : 3 ≤ n)
    {W : Submodule K ((Fin n → K) × (Fin n → K))} (hW : PairInvariant W)
    {z : (Fin n → K) × (Fin n → K)} (hz : z ∈ W) {i : Fin n} (hi : z.1 i ≠ 0) :
    firstPlane ≤ W := by
  have he : (Pi.single i (1 : K), 0) ∈ W := by
    simpa [← Pi.single_smul, hi] using W.smul_mem (z.1 i)⁻¹ (first_coordinate_mem hn hW hz i)
  have hall (j : Fin n) : (Pi.single j (1 : K), 0) ∈ W := by
    by_cases hji : j = i
    · simpa [hji] using he
    · have hh := hW (Matrix.single j i 1) (by simp [hji]) _ he
      simpa [elementary_action, Pi.single_apply, hji, Ne.symm hji] using hh
  rintro ⟨x, y⟩ hxy
  have hy : y = 0 := (mem_firstPlane _).1 hxy
  subst y
  have hh := W.sum_mem (fun j (_ : j ∈ Finset.univ) ↦ W.smul_mem (x j) (hall j))
  have heq : (∑ j : Fin n, x j • (Pi.single j (1 : K), (0 : Fin n → K))) = (x, 0) := by
    simp only [Prod.smul_mk, smul_zero]
    rw [← prod_mk_sum]
    simp only [← Pi.single_smul, smul_eq_mul, mul_one, Finset.sum_const_zero, Prod.mk.injEq,
      and_true]
    exact Finset.univ_sum_single x
  rwa [heq] at hh

/-- The only invariant `n`-planes are the standard plane and its dual (Astra L5/M4).
No algebraic closedness assumption is required. -/
theorem invariant_n_plane (hn : 3 ≤ n)
    (W : Submodule K ((Fin n → K) × (Fin n → K))) (hW : PairInvariant W)
    (hdim : finrank K W = n) : W = firstPlane ∨ W = secondPlane := by
  by_cases hx : ∃ z ∈ W, ∃ i, z.1 i ≠ 0
  · obtain ⟨z, hz, i, hi⟩ := hx
    exact Or.inl (Submodule.eq_of_le_of_finrank_eq
      (firstPlane_le_of_coordinate hn hW hz hi) (by simpa using hdim.symm)).symm
  · right
    apply Submodule.eq_of_le_of_finrank_eq _ (by simpa using hdim)
    intro z hz
    apply (mem_secondPlane _).2
    funext i
    by_contra hi
    exact hx ⟨z, hz, i, hi⟩

/-- Any transverse invariant pair of `n`-planes is the standard unordered pair.
This is pair uniqueness for the representation, before identifying global incidence sections. -/
theorem invariant_transverse_pair (hn : 3 ≤ n)
    (P Q : Submodule K ((Fin n → K) × (Fin n → K)))
    (hP : PairInvariant P) (hQ : PairInvariant Q)
    (hdP : finrank K P = n) (hdQ : finrank K Q = n) (hPQ : Disjoint P Q) :
    (P = firstPlane ∧ Q = secondPlane) ∨ (P = secondPlane ∧ Q = firstPlane) := by
  have hne : P ≠ Q := by
    intro he
    have hself : Disjoint P P := by simpa only [← he] using hPQ
    have hz : P = ⊥ := disjoint_self.mp hself
    rw [hz, finrank_bot] at hdP
    omega
  rcases invariant_n_plane hn P hP hdP with hp | hp <;>
    rcases invariant_n_plane hn Q hQ hdQ with hq | hq
  · exact (hne (hp.trans hq.symm)).elim
  · exact Or.inl ⟨hp, hq⟩
  · exact Or.inr ⟨hp, hq⟩
  · exact (hne (hp.trans hq.symm)).elim

/-- Every cofactor vanishes when the rank is below `n - 1`. -/
theorem adjugate_eq_zero_of_rank_lt (A : Matrix (Fin n) (Fin n) K)
    (hr : A.rank < n - 1) : A.adjugate = 0 := by
  cases n with
  | zero => simp
  | succ m =>
    ext i j
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
    have hd : (A.submatrix j.succAbove i.succAbove).det = 0 := by
      by_contra h
      have hm := Matrix.rank_submatrix_le A j.succAbove i.succAbove
      rw [Matrix.rank_of_det_ne_zero h, Fintype.card_fin] at hm
      omega
    simp [hd]

/-- The adjugate of a singular matrix has rank at most one, without symmetry assumptions. -/
theorem rank_adjugate_le_one (A : Matrix (Fin n) (Fin n) K) (hd : A.det = 0) :
    A.adjugate.rank ≤ 1 := by
  by_cases hr : A.rank < n - 1
  · rw [adjugate_eq_zero_of_rank_lt A hr, Matrix.rank_zero]
    omega
  · have hh := Matrix.rank_add_rank_le_card_of_mul_eq_zero
      (show A * A.adjugate = 0 by simp [Matrix.mul_adjugate, hd])
    simp only [Fintype.card_fin] at hh
    omega

/-- Rank subadditivity for the difference of two square matrices. -/
theorem rank_sub_le (A B : Matrix (Fin n) (Fin n) K) :
    (A - B).rank ≤ A.rank + B.rank := by
  have hle : LinearMap.range (A - B).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro v ⟨x, rfl⟩
    change (A - B) *ᵥ x ∈ _
    rw [Matrix.sub_mulVec]
    exact (LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin).sub_mem
      (Submodule.mem_sup_left (show A *ᵥ x ∈ LinearMap.range A.mulVecLin from ⟨x, rfl⟩))
      (Submodule.mem_sup_right (show B *ᵥ x ∈ LinearMap.range B.mulVecLin from ⟨x, rfl⟩))
  exact (Submodule.finrank_mono hle).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

/-- The finite determinant chart has invertible adjugate exactly at invertible matrices. -/
theorem det_adjugate_ne_zero_iff (hn : 2 ≤ n) (U : Matrix (Fin n) (Fin n) K) :
    U.adjugate.det ≠ 0 ↔ U.det ≠ 0 := by
  rw [Matrix.det_adjugate, Fintype.card_fin]
  exact ⟨fun h hz ↦ h (by rw [hz]; exact zero_pow (by omega)), pow_ne_zero _⟩

/-- On the determinant-one section, the finite-chart symbol is nondegenerate. -/
theorem det_adjugate_on_section (U : Matrix (Fin n) (Fin n) K) (hU : U.det - 1 = 0) :
    U.adjugate.det = 1 := by
  rw [Matrix.det_adjugate, sub_eq_zero.mp hU, one_pow]

open Polynomial in
theorem det_directional_coeff (A B : Matrix (Fin n) (Fin n) K) :
    ((A.map C + (X : K[X]) • B.map C).det).coeff 1 = (A.adjugate * B).trace := by
  have hp (f g : Fin n → K) :
      (∏ i, (C (f i) + X * C (g i) : K[X])).coeff 1 =
        ∑ i, g i * ∏ j ∈ Finset.univ.erase i, f j := by
    have h := congrArg (fun p : K[X] ↦ p.eval 0)
      (Polynomial.derivative_prod_finset (s := Finset.univ)
        (f := fun i ↦ (C (f i) + X * C (g i) : K[X])))
    have he (p : K[X]) : (derivative p).eval 0 = p.coeff 1 := by
      simp only [← coeff_zero_eq_eval_zero, coeff_derivative, zero_add, Nat.cast_zero, mul_one]
    rw [he] at h
    simp only [derivative_add, derivative_C, derivative_mul, derivative_X, zero_add,
      one_mul, mul_zero, add_zero] at h
    change _ = (Polynomial.evalRingHom (0 : K)) _ at h
    rw [map_sum] at h
    simp only [map_mul, map_prod, Polynomial.coe_evalRingHom, eval_C, eval_add, eval_mul,
      eval_X, zero_mul, add_zero] at h
    simpa only [mul_comm] using h
  have hd : ((A.map C + (X : K[X]) • B.map C).det).coeff 1 =
      ∑ i, (A.updateCol i (fun j ↦ B j i)).det := by
    simp only [Matrix.det_apply', Polynomial.finsetSum_coeff, Matrix.add_apply,
      Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
    simp only [Polynomial.coeff_intCast_mul, hp]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro σ _
    congr 1
    have he : (fun j ↦ A.updateCol i (fun k ↦ B k i) (σ j) j) =
        Function.update (fun j ↦ A (σ j) j) i (B (σ i) i) := by
      funext j
      by_cases hj : j = i <;> simp [hj]
    rw [he, Finset.prod_update_of_mem (Finset.mem_univ i)]
    congr 1
    rw [Finset.sdiff_singleton_eq_erase]
  rw [hd]
  unfold Matrix.trace
  apply Finset.sum_congr rfl
  intro i _
  have h := congrFun (Matrix.cramer_eq_adjugate_mulVec A (fun j ↦ B j i)) i
  exact h.trans (by simp [Matrix.mul_apply, Matrix.mulVec, dotProduct])

/-- The incidence-pair equation in a graph chart. -/
@[expose] def pairEquation (S₁ S₂ U : Matrix (Fin n) (Fin n) K) : K :=
  (1 - S₁ * U).det - (1 - S₂ * U).det

/-- The matrix representing the incidence-pair differential under the trace pairing. -/
@[expose] def pairSymbol (S₁ S₂ U : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  (1 - S₂ * U).adjugate * S₂ - (1 - S₁ * U).adjugate * S₁

/-- The symbol is derived from the linear coefficient of the actual determinant pencil. -/
theorem pairEquation_directional_coeff (S₁ S₂ U V : Matrix (Fin n) (Fin n) K) :
    let C := Polynomial.C (R := K)
    let X := Polynomial.X (R := K)
    (((1 - S₁ * U).map C + X • (-S₁ * V).map C).det -
      ((1 - S₂ * U).map C + X • (-S₂ * V).map C).det).coeff 1 =
        (pairSymbol S₁ S₂ U * V).trace := by
  dsimp
  rw [det_directional_coeff, det_directional_coeff]
  simp only [pairSymbol, Matrix.sub_mul, Matrix.trace_sub, Matrix.neg_mul,
    Matrix.mul_neg, Matrix.trace_neg, Matrix.mul_assoc]
  ring

/-- The pencil used above is the pullback of the actual pair equation along `U + t V`. -/
theorem pairEquation_line_coeff (S₁ S₂ U V : Matrix (Fin n) (Fin n) K) :
    ((1 - S₁.map Polynomial.C * (U.map Polynomial.C +
        (Polynomial.X : K[X]) • V.map Polynomial.C)).det -
      (1 - S₂.map Polynomial.C * (U.map Polynomial.C +
        (Polynomial.X : K[X]) • V.map Polynomial.C)).det).coeff 1 =
      (pairSymbol S₁ S₂ U * V).trace := by
  have hp (S : Matrix (Fin n) (Fin n) K) :
      1 - S.map Polynomial.C * (U.map Polynomial.C +
          (Polynomial.X : K[X]) • V.map Polynomial.C) =
        (1 - S * U).map Polynomial.C +
          (Polynomial.X : K[X]) • (-S * V).map Polynomial.C := by
    have hsub : (1 - S * U).map Polynomial.C =
        1 - (S * U).map Polynomial.C := by
      apply Matrix.ext
      intro i j
      simp only [Matrix.map_apply, Matrix.sub_apply, map_sub]
      congr 1
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    have hneg : (-S * V).map Polynomial.C = -(S * V).map Polynomial.C := by
      apply Matrix.ext
      intro i j
      simp only [Matrix.map_apply, Matrix.neg_mul, Matrix.neg_apply, map_neg]
    rw [hsub, hneg, Matrix.mul_add, Matrix.mul_smul, ← Matrix.map_mul, ← Matrix.map_mul]
    simp only [sub_eq_add_neg, smul_neg]
    abel
  rw [hp, hp]
  exact pairEquation_directional_coeff S₁ S₂ U V

/-- At a point ON the section, a singular first incidence matrix forces the second singular. -/
theorem pairEquation_singular_both (S₁ S₂ U : Matrix (Fin n) (Fin n) K)
    (hF : pairEquation S₁ S₂ U = 0) (h₁ : (1 - S₁ * U).det = 0) :
    (1 - S₂ * U).det = 0 := by
  unfold pairEquation at hF
  exact (sub_eq_zero.mp hF).symm.trans h₁

/-- The boundary symbol has rank at most two on the incidence-pair section.
This rank statement does not require symmetry; symmetry identifies it with the PDE symbol. -/
theorem pairSymbol_rank_le_two (S₁ S₂ U : Matrix (Fin n) (Fin n) K)
    (hF : pairEquation S₁ S₂ U = 0) (h₁ : (1 - S₁ * U).det = 0) :
    (pairSymbol S₁ S₂ U).rank ≤ 2 := by
  have h₂ := pairEquation_singular_both S₁ S₂ U hF h₁
  have hr₁ := (Matrix.rank_mul_le_left (1 - S₁ * U).adjugate S₁).trans
    (rank_adjugate_le_one _ h₁)
  have hr₂ := (Matrix.rank_mul_le_left (1 - S₂ * U).adjugate S₂).trans
    (rank_adjugate_le_one _ h₂)
  exact (rank_sub_le _ _).trans (by omega)

/-- The finite-chart symbol is an invertible matrix precisely where `det U ≠ 0`. -/
theorem adjugate_isUnit_iff (hn : 2 ≤ n) (U : Matrix (Fin n) (Fin n) K) :
    IsUnit U.adjugate ↔ U.det ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  exact det_adjugate_ne_zero_iff hn U

/-- Incidence at a singular symmetric matrix has a symmetric symbol of rank at most one.
The displayed coefficient identity is the differential on every symmetric variation. -/
theorem singular_incidence_symbol (A : Matrix (Fin n) (Fin n) K)
    (hA : A.IsSymm) (hd : A.det = 0) :
    A.adjugate.IsSymm ∧ A.adjugate.rank ≤ 1 ∧
      ∀ V : Matrix (Fin n) (Fin n) K,
        ((A.map Polynomial.C + (Polynomial.X : K[X]) • V.map Polynomial.C).det).coeff 1 =
          (A.adjugate * V).trace :=
  ⟨hA.adjugate, rank_adjugate_le_one A hd, det_directional_coeff A⟩

/-- In a frame on `det Y - det X = 0`, either singular projection forces both singular. -/
theorem frame_singular_iff (X Y : Matrix (Fin n) (Fin n) K) (hF : Y.det - X.det = 0) :
    X.det = 0 ↔ Y.det = 0 := by rw [sub_eq_zero.mp hF]

/-- Symmetry of an incidence symbol holds even when its reference matrix is singular. -/
theorem incidenceSymbol_isSymm (S U : Matrix (Fin n) (Fin n) K)
    (hS : S.IsSymm) (hU : U.IsSymm) : ((1 - S * U).adjugate * S).IsSymm := by
  let P : Matrix (Fin n) (Fin n) K[X] := 1 - (Polynomial.X : K[X]) • (S * U).map Polynomial.C
  let T : Matrix (Fin n) (Fin n) K[X] := S.map Polynomial.C
  have hT : T.IsSymm := hS.map _
  have hPS : P * T = T * P.transpose := by
    simp [P, T, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_mul,
      ← Matrix.map_mul, ← Matrix.transpose_map, hS.eq, hU.eq, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.mul_assoc]
  have hP0 : P.map (Polynomial.evalRingHom (0 : K)) = 1 := by
    ext i j
    by_cases hij : i = j <;> simp [P, Matrix.one_apply, hij]
  have hd : P.det ≠ 0 := by
    intro hz
    have hh := (Polynomial.evalRingHom (0 : K)).map_det P
    change P.det.eval 0 = (P.map (Polynomial.evalRingHom (0 : K))).det at hh
    rw [hz, Polynomial.eval_zero, hP0, Matrix.det_one] at hh
    exact zero_ne_one hh
  have he : P.adjugate * T = T * P.transpose.adjugate := by
    apply (Matrix.isRegular_of_isLeftRegular_det (IsRegular.of_ne_zero hd).1).1
    calc
      P * (P.adjugate * T) = P.det • T := by
        rw [← Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.smul_mul, Matrix.one_mul]
      _ = P * (T * P.transpose.adjugate) := by
        rw [← Matrix.mul_assoc, hPS, Matrix.mul_assoc, Matrix.mul_adjugate,
          Matrix.det_transpose, Matrix.mul_smul, Matrix.mul_one]
  have hs : (P.adjugate * T).IsSymm := by
    change (P.adjugate * T).transpose = P.adjugate * T
    rw [Matrix.transpose_mul, hT.eq, Matrix.adjugate_transpose]
    exact he.symm
  let f := Polynomial.evalRingHom (1 : K)
  have hP1 : P.map f = 1 - S * U := by
    ext i j
    simp only [P, f, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Polynomial.coe_evalRingHom, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_C, one_mul]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have hT1 : T.map f = S := by ext i j; simp [T, f]
  have hAdj : P.adjugate.map f = (P.map f).adjugate := f.map_adjugate P
  have hmap : (P.adjugate * T).map f = (1 - S * U).adjugate * S := by
    rw [Matrix.map_mul, hAdj, hP1, hT1]
  rw [← hmap]
  exact hs.map _

/-- The pair-chart representative is a symmetric matrix on symmetric graph coordinates. -/
theorem pairSymbol_isSymm (S₁ S₂ U : Matrix (Fin n) (Fin n) K)
    (h₁ : S₁.IsSymm) (h₂ : S₂.IsSymm) (hU : U.IsSymm) :
    (pairSymbol S₁ S₂ U).IsSymm :=
  (incidenceSymbol_isSymm S₂ U h₂ hU).sub (incidenceSymbol_isSymm S₁ U h₁ hU)

/-- A denominator-free factorization of the pair symbol on the section. -/
theorem pairSymbol_factor (S₁ S₂ U : Matrix (Fin n) (Fin n) K)
    (h₂ : S₂.IsSymm) (hU : U.IsSymm) (hF : pairEquation S₁ S₂ U = 0) :
    (1 - S₁ * U) * pairSymbol S₁ S₂ U * (1 - S₂ * U).transpose =
      (1 - S₁ * U).det • (S₂ - S₁) := by
  let A := 1 - S₁ * U
  let B := 1 - S₂ * U
  have hd : B.det = A.det := (sub_eq_zero.mp hF).symm
  have hBS : S₂ * B.transpose = B * S₂ := by
    simp [B, Matrix.transpose_sub, Matrix.transpose_mul, h₂.eq, hU.eq,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  change A * (B.adjugate * S₂ - A.adjugate * S₁) * B.transpose = A.det • (S₂ - S₁)
  calc
    A * (B.adjugate * S₂ - A.adjugate * S₁) * B.transpose =
        A * (B.adjugate * (S₂ * B.transpose)) -
          (A * A.adjugate) * (S₁ * B.transpose) := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    _ = A.det • (A * S₂ - S₁ * B.transpose) := by
      rw [hBS, ← Matrix.mul_assoc B.adjugate B S₂, Matrix.adjugate_mul,
        Matrix.mul_adjugate, hd]
      simp [smul_sub]
    _ = A.det • (S₂ - S₁) := by
      congr 1
      simp [A, B, Matrix.transpose_sub, Matrix.transpose_mul, h₂.eq, hU.eq,
        Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]

/-- A nondegenerate point of the pair section avoids both incidence divisors when `n ≥ 3`. -/
theorem nondegenerate_pair_transverse (hn : 3 ≤ n) (S₁ S₂ U : Matrix (Fin n) (Fin n) K)
    (hF : pairEquation S₁ S₂ U = 0) (hG : (pairSymbol S₁ S₂ U).det ≠ 0) :
    (1 - S₁ * U).det ≠ 0 ∧ (1 - S₂ * U).det ≠ 0 := by
  have hr : (pairSymbol S₁ S₂ U).rank = n := by
    simpa using Matrix.rank_of_det_ne_zero hG
  have h₁ : (1 - S₁ * U).det ≠ 0 := by
    intro hz
    have hh := pairSymbol_rank_le_two S₁ S₂ U hF hz
    omega
  refine ⟨h₁, ?_⟩
  intro hz
  exact h₁ ((sub_eq_zero.mp hF).trans hz)

/-- Conversely, transversality to both members of a transverse reference pair gives a
nondegenerate symbol. The nonzero determinant of `S₂-S₁` is reference-pair transversality. -/
theorem pairSymbol_nondegenerate_of_transverse (S₁ S₂ U : Matrix (Fin n) (Fin n) K)
    (h₂ : S₂.IsSymm) (hU : U.IsSymm) (hF : pairEquation S₁ S₂ U = 0)
    (hpair : (S₂ - S₁).det ≠ 0) (h₁ : (1 - S₁ * U).det ≠ 0) :
    (pairSymbol S₁ S₂ U).det ≠ 0 := by
  have hh := congrArg Matrix.det (pairSymbol_factor S₁ S₂ U h₂ hU hF)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul,
    Fintype.card_fin] at hh
  intro hz
  rw [hz, mul_zero, zero_mul] at hh
  exact mul_ne_zero (pow_ne_zero _ h₁) hpair hh.symm

/-- Exact nondegenerate locus in any pair chart with transverse reference planes. -/
theorem pairSymbol_nondegenerate_iff (hn : 3 ≤ n) (S₁ S₂ U : Matrix (Fin n) (Fin n) K)
    (h₂ : S₂.IsSymm) (hU : U.IsSymm) (hF : pairEquation S₁ S₂ U = 0)
    (hpair : (S₂ - S₁).det ≠ 0) :
    (pairSymbol S₁ S₂ U).det ≠ 0 ↔
      (1 - S₁ * U).det ≠ 0 ∧ (1 - S₂ * U).det ≠ 0 := by
  exact ⟨nondegenerate_pair_transverse hn S₁ S₂ U hF,
    fun h ↦ pairSymbol_nondegenerate_of_transverse S₁ S₂ U h₂ hU hF hpair h.1⟩

section TraceSection

open Polynomial

/-- Pullback of the trace Plücker form `tr(Y adj X)` on an infinitesimal symplectic frame.
The upper frame is `I + t(a+bU)` and the lower frame is `U + t(c-aᵀU)`. -/
@[expose] def traceSectionJet (p : Blocks K n) (U : Matrix (Fin n) (Fin n) K) : K[X] :=
  ((U.map C + (X : K[X]) • (p.2.2 - p.1.transpose * U).map C) *
    (1 + (X : K[X]) • (p.1 + p.2.1 * U).map C).adjugate).trace

private theorem matrix_coeff_one_mul (P Q : Matrix (Fin n) (Fin n) K[X]) :
    (P * Q).map (fun p ↦ p.coeff 1) =
      P.map (fun p ↦ p.coeff 0) * Q.map (fun p ↦ p.coeff 1) +
        P.map (fun p ↦ p.coeff 1) * Q.map (fun p ↦ p.coeff 0) := by
  ext i j
  simp [Matrix.mul_apply, Polynomial.coeff_mul, Finset.Nat.antidiagonal_succ,
    Finset.sum_add_distrib]

/-- An affine matrix pencil encoding a value and its first variation. -/
@[expose] def affineJet (A B : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K[X] :=
  A.map C + (X : K[X]) • B.map C

/-- Constant coefficient of a matrix pencil. -/
theorem affineJet_coeff_zero (A B : Matrix (Fin n) (Fin n) K) :
    (affineJet A B).map (fun p ↦ p.coeff 0) = A := by
  apply Matrix.ext
  intro i j
  simp [affineJet]

/-- Linear coefficient of a matrix pencil. -/
theorem affineJet_coeff_one (A B : Matrix (Fin n) (Fin n) K) :
    (affineJet A B).map (fun p ↦ p.coeff 1) = B := by
  apply Matrix.ext
  intro i j
  simp only [affineJet, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    coeff_add, coeff_C, coeff_X_mul, one_ne_zero, ite_false, zero_add, ite_true]

/-- Product rule for first variations of matrices. -/
theorem affineJet_mul_coeff_one (A B D E : Matrix (Fin n) (Fin n) K) :
    (affineJet A B * affineJet D E).map (fun p ↦ p.coeff 1) = A * E + B * D := by
  rw [matrix_coeff_one_mul, affineJet_coeff_zero, affineJet_coeff_zero,
    affineJet_coeff_one, affineJet_coeff_one]

/-- `I-tM` is the inverse of `I+tM` to first order. Both pencils have constant term `I`. -/
theorem inverse_jet_linear_term (M : Matrix (Fin n) (Fin n) K) :
    (affineJet 1 M * affineJet 1 (-M)).map (fun p ↦ p.coeff 1) = 0 := by
  rw [affineJet_mul_coeff_one]
  simp

/-- First-order fractional graph action with the paper's block convention:
`δU = c-aᵀU-Ua-UbU`. The right factor is the first-order inverse of the upper frame. -/
theorem fractional_action_first_order (p : Blocks K n) (U : Matrix (Fin n) (Fin n) K) :
    (affineJet U (p.2.2 - p.1.transpose * U) *
      affineJet 1 (-(p.1 + p.2.1 * U))).map (fun q ↦ q.coeff 1) =
        p.2.2 - p.1.transpose * U - U * p.1 - U * p.2.1 * U := by
  rw [affineJet_mul_coeff_one]
  simp only [Matrix.mul_neg, Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc]
  abel

private theorem matrix_coeff_zero_adjugate (A : Matrix (Fin n) (Fin n) K) :
    (1 + (X : K[X]) • A.map C).adjugate.map (fun p ↦ p.coeff 0) = 1 := by
  have hh := (Polynomial.evalRingHom (0 : K)).map_adjugate
    (1 + (X : K[X]) • A.map C)
  have he : (1 + (X : K[X]) • A.map C).map (Polynomial.evalRingHom (0 : K)) = 1 := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  change (1 + (X : K[X]) • A.map C).adjugate.map (fun p ↦ p.eval 0) =
    ((1 + (X : K[X]) • A.map C).map (Polynomial.evalRingHom (0 : K))).adjugate at hh
  rw [he, Matrix.adjugate_one] at hh
  simpa only [coeff_zero_eq_eval_zero] using hh

private theorem matrix_coeff_one_adjugate (A : Matrix (Fin n) (Fin n) K) :
    (1 + (X : K[X]) • A.map C).adjugate.map (fun p ↦ p.coeff 1) = A.trace • 1 - A := by
  let P := 1 + (X : K[X]) • A.map C
  have hh := congrArg (fun M : Matrix (Fin n) (Fin n) K[X] ↦
    M.map (fun p ↦ p.coeff 1)) (Matrix.adjugate_mul P)
  rw [matrix_coeff_one_mul, matrix_coeff_zero_adjugate] at hh
  have h0 : P.map (fun p ↦ p.coeff 0) = 1 := by
    ext i j; by_cases hij : i = j <;> simp [P, Matrix.one_apply, hij]
  have h1 : P.map (fun p ↦ p.coeff 1) = A := by
    have he : P = (1 : Matrix (Fin n) (Fin n) K).map C + (X : K[X]) • A.map C := by
      simp [P]
    rw [he]
    ext i j
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [coeff_add, coeff_C, coeff_X_mul]
    simp only [one_ne_zero, ite_false, zero_add, coeff_C, ite_true]
  have hd : (P.det • (1 : Matrix (Fin n) (Fin n) K[X])).map (fun p ↦ p.coeff 1) =
      A.trace • (1 : Matrix (Fin n) (Fin n) K) := by
    have hc : P.det.coeff 1 = A.trace := Matrix.coeff_det_one_add_X_smul_one A
    ext i j
    by_cases hij : i = j <;> simp [hij, hc]
  rw [h0, h1, hd, Matrix.one_mul, Matrix.mul_one] at hh
  exact eq_sub_of_add_eq (by simpa only [add_comm] using hh)

private theorem trace_transpose_mul_symm (a U : Matrix (Fin n) (Fin n) K) (hU : U.IsSymm) :
    (a.transpose * U).trace = (a * U).trace := by
  have hh := Matrix.trace_transpose_mul a U
  rwa [hU.eq] at hh

/-- The exact coefficient of the pulled-back Plücker form, including its frame weight. -/
theorem traceSectionJet_coeff_one (p : Blocks K n) (U : Matrix (Fin n) (Fin n) K)
    (hU : U.IsSymm) :
    (traceSectionJet p U).coeff 1 = p.2.2.trace - 2 * (p.1 * U).trace +
      p.1.trace * U.trace + (p.2.1 * U).trace * U.trace - (U * p.2.1 * U).trace := by
  have ht (P : Matrix (Fin n) (Fin n) K[X]) :
      P.trace.coeff 1 = (P.map (fun p ↦ p.coeff 1)).trace := by
    simp [Matrix.trace]
  rw [traceSectionJet, ht, matrix_coeff_one_mul, matrix_coeff_one_adjugate,
    matrix_coeff_zero_adjugate]
  have h0 : (U.map C + (X : K[X]) • (p.2.2 - p.1.transpose * U).map C).map
      (fun p ↦ p.coeff 0) = U := by ext i j; simp
  have h1 : (U.map C + (X : K[X]) • (p.2.2 - p.1.transpose * U).map C).map
      (fun p ↦ p.coeff 1) = p.2.2 - p.1.transpose * U := by ext i j; simp
  rw [h0, h1]
  simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_add,
    Matrix.trace_sub, Matrix.trace_smul, Matrix.mul_add, Matrix.trace_mul_comm U p.1,
    Matrix.trace_add, trace_transpose_mul_symm _ U hU]
  rw [← Matrix.mul_assoc]
  ring

/-- Projective infinitesimal stabilization of the actual trace Plücker section. -/
@[expose] def TraceStabilizes (p : Blocks K n) : Prop :=
  p.2.1.IsSymm ∧ p.2.2.IsSymm ∧ ∃ μ : K,
    ∀ U : Matrix (Fin n) (Fin n) K, U.IsSymm →
      (traceSectionJet p U).coeff 1 = μ * U.trace

variable [CharZero K]

/-- Exact block classification for the trace section: zero `b`, trace-free symmetric `c`,
and conformal-orthogonal `a`. -/
theorem trace_stabilizes_iff (hn : 3 ≤ n) (p : Blocks K n) :
    TraceStabilizes p ↔ p.2.1 = 0 ∧ p.2.2.IsSymm ∧ p.2.2.trace = 0 ∧
      ∃ κ : K, p.1 + p.1.transpose = κ • 1 := by
  constructor
  · rintro ⟨hb, hc, μ, h⟩
    have hvar (U : Matrix (Fin n) (Fin n) K) (hU : U.IsSymm) :=
      (traceSectionJet_coeff_one p U hU).symm.trans (h U hU)
    have hctr : p.2.2.trace = 0 := by simpa using hvar 0 Matrix.isSymm_zero
    have hp (U : Matrix (Fin n) (Fin n) K) (hU : U.IsSymm) :
        (C p.2.2.trace + C (-2 * (p.1 * U).trace + p.1.trace * U.trace) * X +
          C ((p.2.1 * U).trace * U.trace - (U * p.2.1 * U).trace) * X ^ 2 : K[X]) =
        C (μ * U.trace) * X := by
      apply Polynomial.funext
      intro t
      have hh := hvar (t • U) (hU.smul t)
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul] at hh
      simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow]
      linear_combination hh
    have hquad (U : Matrix (Fin n) (Fin n) K) (hU : U.IsSymm) :
        (p.2.1 * U).trace * U.trace - (U * p.2.1 * U).trace = 0 := by
      have hh := congrArg (fun q : K[X] ↦ q.coeff 2) (hp U hU)
      simpa only [coeff_add, coeff_C, coeff_C_mul, coeff_X, coeff_X_pow,
        mul_ite, mul_one, mul_zero, add_zero, zero_add, ite_true, ite_false,
        show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
        show (1 : ℕ) ≠ 2 by decide] using hh
    have hlin (U : Matrix (Fin n) (Fin n) K) (hU : U.IsSymm) :
        2 * (p.1 * U).trace = (p.1.trace - μ) * U.trace := by
      have hh := congrArg (fun q : K[X] ↦ q.coeff 1) (hp U hU)
      simp only [coeff_add, coeff_C, coeff_C_mul, coeff_X, coeff_X_pow,
        mul_one, mul_zero, add_zero, zero_add, ite_true, ite_false,
        show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ 2 by decide] at hh
      linear_combination -hh
    have hbt : p.2.1.trace = 0 := by
      have hh := hquad 1 Matrix.isSymm_one
      simp only [Matrix.mul_one, Matrix.one_mul, Matrix.trace_one, Fintype.card_fin] at hh
      have hn1 : (n : K) - 1 ≠ 0 := by
        exact_mod_cast (show (n : ℤ) - 1 ≠ 0 by omega)
      apply (mul_eq_zero.mp (show ((n : K) - 1) * p.2.1.trace = 0 by
        linear_combination hh)).resolve_left hn1
    have hb0 : p.2.1 = 0 := by
      apply FKNRealDescent.involution_trace_pairing_zero_imp_zero _ hb hbt
      intro V hV hVs htr
      have hh := hquad V hV
      have he : (V * p.2.1 * V).trace = p.2.1.trace := by
        rw [Matrix.trace_mul_cycle, hVs, Matrix.one_mul]
      rw [he, hbt, sub_zero, htr] at hh
      have hn2 : (n : K) - 2 ≠ 0 := by
        exact_mod_cast (show (n : ℤ) - 2 ≠ 0 by omega)
      rw [Matrix.trace_mul_comm]
      exact (mul_eq_zero.mp hh).resolve_right hn2
    refine ⟨hb0, hc, hctr, p.1.trace - μ, ?_⟩
    let D := p.1 + p.1.transpose - (p.1.trace - μ) • (1 : Matrix (Fin n) (Fin n) K)
    have hD : D.IsSymm := by
      change D.transpose = D
      simp [D, Matrix.transpose_add, Matrix.transpose_sub, add_comm]
    have hDU (U : Matrix (Fin n) (Fin n) K) (hU : U.IsSymm) : (D * U).trace = 0 := by
      simp only [D, Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul,
        Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, trace_transpose_mul_symm _ U hU]
      linear_combination hlin U hU
    have hd0 : D = 0 := by
      apply FKNRealDescent.involution_trace_pairing_zero_imp_zero D hD
      · simpa using hDU 1 Matrix.isSymm_one
      · intro V hV _ _
        rw [Matrix.trace_mul_comm]
        exact hDU V hV
    exact sub_eq_zero.mp hd0
  · rintro ⟨hb, hc, hctr, κ, ha⟩
    refine ⟨hb ▸ Matrix.isSymm_zero, hc, p.1.trace - κ, ?_⟩
    intro U hU
    rw [traceSectionJet_coeff_one p U hU, hb, hctr]
    have hh := congrArg (fun A ↦ (A * U).trace) ha
    simp only [Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.one_mul,
      Matrix.trace_smul, trace_transpose_mul_symm _ U hU] at hh
    simp only [Matrix.mul_zero, Matrix.trace_zero, zero_mul, sub_zero]
    linear_combination -hh

/-- The trace-section stabilizer, retaining its Plücker polynomial definition. -/
@[expose] def traceStabilizer (hn : 3 ≤ n) : Submodule K (Blocks K n) where
  carrier := {p | TraceStabilizes p}
  zero_mem' := (trace_stabilizes_iff hn _).2 ⟨rfl, Matrix.isSymm_zero, by simp, 0, by simp⟩
  add_mem' := by
    intro p q hp hq
    obtain ⟨hb, hc, ht, κ, ha⟩ := (trace_stabilizes_iff hn p).1 hp
    obtain ⟨hb', hc', ht', κ', ha'⟩ := (trace_stabilizes_iff hn q).1 hq
    apply (trace_stabilizes_iff hn _).2
    refine ⟨by simp [hb, hb'], hc.add hc', by simp [Matrix.trace_add, ht, ht'], κ + κ', ?_⟩
    change (p.1 + q.1) + (p.1 + q.1).transpose = (κ + κ') • 1
    rw [Matrix.transpose_add, add_smul, ← ha, ← ha']
    abel
  smul_mem' := by
    intro t p hp
    obtain ⟨hb, hc, ht, κ, ha⟩ := (trace_stabilizes_iff hn p).1 hp
    apply (trace_stabilizes_iff hn _).2
    refine ⟨by simp [hb], hc.smul t, by simp [ht], t * κ, ?_⟩
    change t • p.1 + (t • p.1).transpose = (t * κ) • 1
    rw [Matrix.transpose_smul, ← smul_add, ha, smul_smul]

/-- The conformal-orthogonal component of an arbitrary matrix. -/
@[expose] def traceA (M : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  (1 / 2 : K) • (M - M.transpose) + (M.trace / (n : K)) • 1

/-- The symmetric trace-zero component complementary to `traceA`. -/
@[expose] def traceC (M : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  (1 / 2 : K) • (M + M.transpose) - (M.trace / (n : K)) • 1

omit [CharZero K] in
theorem traceC_symm (M : Matrix (Fin n) (Fin n) K) : (traceC M).IsSymm := by
  change (traceC M).transpose = traceC M
  simp [traceC, Matrix.transpose_sub, Matrix.transpose_add, add_comm]

theorem traceC_trace (hn : 3 ≤ n) (M : Matrix (Fin n) (Fin n) K) :
    (traceC M).trace = 0 := by
  have hn0 : (n : K) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  simp only [traceC, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_add,
    Matrix.trace_transpose, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  rw [div_mul_cancel₀ _ hn0]
  ring

theorem traceA_conformal (M : Matrix (Fin n) (Fin n) K) :
    traceA M + (traceA M).transpose = (2 * (M.trace / (n : K))) • 1 := by
  ext i j
  by_cases hij : i = j <;>
    simp [traceA, Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_apply,
      hij] <;> ring

theorem traceA_add_traceC (M : Matrix (Fin n) (Fin n) K) : traceA M + traceC M = M := by
  ext i j
  simp only [traceA, traceC, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.transpose_apply]
  ring

theorem traceA_recover (hn : 3 ≤ n) (p : Blocks K n) (hp : TraceStabilizes p) :
    traceA (p.1 + p.2.2) = p.1 := by
  obtain ⟨_, hc, hct, κ, ha⟩ := (trace_stabilizes_iff hn p).1 hp
  have hn0 : (n : K) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have ht := congrArg Matrix.trace ha
  simp only [Matrix.trace_add, Matrix.trace_transpose, Matrix.trace_smul,
    Matrix.trace_one, Fintype.card_fin] at ht
  have hk : κ = 2 * (p.1.trace / (n : K)) := by
    apply mul_right_cancel₀ hn0
    field_simp
    linear_combination -ht
  rw [hk] at ha
  ext i j
  have he := congrArg (fun M : Matrix (Fin n) (Fin n) K ↦ M i j) ha
  simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul] at he
  simp only [traceA, Matrix.trace_add, hct, add_zero, Matrix.add_apply, Matrix.sub_apply,
    Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, hc.apply j i]
  linear_combination -(1 / 2 : K) * he

/-- Explicit matrix coordinates on the entire trace stabilizer. -/
@[expose] def traceStabilizerEquiv (hn : 3 ≤ n) :
    traceStabilizer (K := K) hn ≃ₗ[K] Matrix (Fin n) (Fin n) K where
  toFun p := p.val.1 + p.val.2.2
  invFun M := ⟨(traceA M, 0, traceC M), (trace_stabilizes_iff hn _).2
    ⟨rfl, traceC_symm M, traceC_trace hn M, _, traceA_conformal M⟩⟩
  left_inv p := by
    apply Subtype.ext
    have ha := traceA_recover hn p.val p.property
    have hs := traceA_add_traceC (p.val.1 + p.val.2.2)
    have hc : traceC (p.val.1 + p.val.2.2) = p.val.2.2 := by
      rw [ha] at hs
      exact add_left_cancel hs
    exact Prod.ext ha (Prod.ext ((trace_stabilizes_iff hn _).1 p.property).1.symm hc)
  right_inv M := traceA_add_traceC M
  map_add' p q := by
    change (p.val.1 + q.val.1) + (p.val.2.2 + q.val.2.2) =
      (p.val.1 + p.val.2.2) + (q.val.1 + q.val.2.2)
    abel
  map_smul' t p := by
    change t • p.val.1 + t • p.val.2.2 = t • (p.val.1 + p.val.2.2)
    exact (smul_add _ _ _).symm

/-- Exact trace stabilizer dimension, including translations and conformal congruences. -/
theorem finrank_traceStabilizer (hn : 3 ≤ n) :
    finrank K (traceStabilizer (K := K) hn) = n ^ 2 := by
  rw [(traceStabilizerEquiv (K := K) hn).finrank_eq, Module.finrank_matrix]
  simp [pow_two]

/-- The trace stabilizer has strictly larger dimension than the determinant stabilizer. -/
theorem stabilizer_dimension_strict (hn : 3 ≤ n) :
    finrank K (detStabilizer (K := K) hn) < finrank K (traceStabilizer (K := K) hn) := by
  rw [finrank_detStabilizer, finrank_traceStabilizer]
  have : 0 < n ^ 2 := pow_pos (by omega) _
  omega

/-- Lie-algebra-level obstruction: the stabilizer spaces cannot be linearly equivalent.
In particular a Lie algebra isomorphism, or conjugacy induced by a symplectic section
equivalence, cannot identify these two stabilizers. The geometric conjugacy implication
is not asserted here. -/
theorem no_stabilizer_linear_equiv (hn : 3 ≤ n) :
    ¬ Nonempty (detStabilizer (K := K) hn ≃ₗ[K] traceStabilizer (K := K) hn) := by
  rintro ⟨e⟩
  exact (stabilizer_dimension_strict (K := K) hn).ne e.finrank_eq

end TraceSection

end
end IntegrableSystems.HeavenlyLattice.FKNDetOrbitPair
