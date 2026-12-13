module

public import Mathlib

public section

/-!
# Boundary symbols of the inverse linear chart

Let `P C V = trace (C * adjugate V)`. The directional derivative is the
coefficient of `ε` in the actual polynomial `P C (V + ε H)`.
`symbol C V` is the first jet of the adjugate in direction `C`, and
`symbol_represents` proves its trace-duality characterization; symmetry and
`symbol_offDiagonal_entry` establish the off-diagonal halving convention.

Main results (Astra M6 and the boundary component of L3):

* `coeff_det_one_trace`, `directionalDerivative_swap`, `symbol_represents`:
  singular-matrix Jacobi formula and determinant-Hessian symmetry over any
  commutative ring. The symbol is derived from `P`, without an invertibility input.
* `symbol_normal_eq_zero`, `directionalDerivative_normal_eq_zero`: at corank
  at least three the symbol and every directional derivative vanish.
* `symbol_normal_column_zero`, `symbol_normal_row_zero`,
  `boundary_symbol_rank_corank_two`: at corank two a symmetric `C` gives
  support in the last two-square block and `Matrix.rank ≤ 2`.
* `P_normal_singleton`, `symbol_normal_singleton_formula`,
  `boundary_symbol_rank_corank_one`: membership is exactly `C p p = 0`, and
  the symbol is `[[0,-b],[-bᵀ,tr D]]`, of rank at most two. `pivot_trace_eq_sum`
  identifies `tr D`. `symbol_normal_singleton_pivot` gives the missing `c I`
  term off the section. `offSection_symbol_rank` gives an invertible symmetric
  `C = I` example with symbol rank three and `P = 1` in characteristic zero.
* `boundary_symbol_rank_le_two`, `boundary_symbol_not_nondegenerate`:
  every nonempty diagonal kernel block on the section has symbol rank at most
  two, hence zero symbol determinant in dimension at least three, over any field.
  `boundary_symbol_rank_le_two_diagonal` uses the ordered `diag(I_(n-k),0_k)`.
* `P_congruence`, `directionalDerivative_congruence`, `symbol_congruence`,
  `symbol_rank_congruence`: the exact equation twist is
  `C' = adj(Q) * C * adj(Q)ᵀ`, with no scalar suppressed. Invertible `Q`
  preserves symbol rank.
* `exists_congruence_normal_form`, `boundary_symbol_rank_le_two_of_singular`,
  `boundary_symbol_det_eq_zero_of_singular`: over an algebraically closed
  characteristic-zero field the diagonal reduction is proved, and every
  symmetric singular matrix on the section has symbol rank at most two.

There is no remaining algebraic hypothesis for this boundary calculation.
Graph-chart covering, changes of defining unit, and connected single-map
continuation are separate geometric/analytic bridges, not assertions of this module.
-/

namespace IntegrableSystems.HeavenlyLattice.FKNBoundarySymbolRank

open Matrix Polynomial
open scoped BigOperators

noncomputable section

section Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {R : Type*} [CommRing R]

/-- The inverse-chart equation. -/
@[expose] def P (C V : Matrix ι ι R) : R := (C * V.adjugate).trace

/-- A polynomial pencil with its genuine base point and direction. -/
@[expose] def pencil (V H : Matrix ι ι R) : Matrix ι ι R[X] :=
  fun i j => Polynomial.C (V i j) + Polynomial.X * Polynomial.C (H i j)

/-- The algebraic directional derivative of the inverse-chart equation. -/
@[expose] def directionalDerivative (C V H : Matrix ι ι R) : R :=
  ((C.map Polynomial.C * (pencil V H).adjugate).trace).coeff 1

/-- The first jet of the adjugate, without assuming invertibility. -/
@[expose] def adjugateJet (V H : Matrix ι ι R) : Matrix ι ι R :=
  fun i j => ((pencil V H).adjugate i j).coeff 1

omit [Fintype ι] [DecidableEq ι] in
/-- The zeroth and first coefficients of a pencil are its input matrices. -/
theorem pencil_coeff_zero (V H : Matrix ι ι R) (i j : ι) :
    (pencil V H i j).coeff 0 = V i j := by simp [pencil]

omit [Fintype ι] [DecidableEq ι] in
theorem pencil_coeff_one (V H : Matrix ι ι R) (i j : ι) :
    (pencil V H i j).coeff 1 = H i j := by simp [pencil]

private theorem coeff_prod_one {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → R[X]) :
    (∏ i ∈ s, f i).coeff 1 =
      ∑ i ∈ s, (f i).coeff 1 * ∏ j ∈ s.erase i, (f j).coeff 0 := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Finset.sum_empty]; simp only [Polynomial.coeff_one, ite_eq_right (by decide : (1 : ℕ) ≠ 0)]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Polynomial.mul_coeff_one, ih,
      Polynomial.coeff_zero_prod, Finset.sum_insert ha]
    rw [Finset.erase_insert ha]
    rw [Finset.mul_sum]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hia : i ≠ a := by intro h; subst i; exact ha hi
    rw [Finset.erase_insert_of_ne hia.symm, Finset.prod_insert]
    · ring
    · exact fun h => ha (Finset.mem_of_mem_erase h)

/-- Jacobi's formula at every matrix, including singular matrices. -/
theorem coeff_det_one (A : Matrix ι ι R[X]) :
    A.det.coeff 1 =
      ∑ j, ((Matrix.of (fun i k => (A i k).coeff 0)).updateCol j
        (fun i => (A i j).coeff 1)).det := by
  simp only [Matrix.det_apply', Polynomial.finsetSum_coeff,
    Polynomial.coeff_intCast_mul, coeff_prod_one, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro σ _
  congr 1
  have he : (fun i =>
      ((Matrix.of (fun i k => (A i k).coeff 0)).updateCol j (fun i => (A i j).coeff 1)) (σ i) i) =
      Function.update (fun i => (A (σ i) i).coeff 0) j ((A (σ j) j).coeff 1) := by
    funext i
    by_cases h : i = j <;> simp [Matrix.updateCol, Function.update, h]
  rw [he, Finset.prod_update_of_mem (Finset.mem_univ _), Finset.sdiff_singleton_eq_erase]

/-- Jacobi's trace formula in coefficient form. -/
theorem coeff_det_one_trace (A : Matrix ι ι R[X]) :
    A.det.coeff 1 =
      ((Matrix.of (fun i j => (A i j).coeff 0)).adjugate *
        (Matrix.of (fun i j => (A i j).coeff 1))).trace := by
  rw [coeff_det_one]
  simp only [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec,
    Matrix.mulVec, dotProduct, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply]

/-- Differentiating `P` is trace pairing with the actual adjugate jet. -/
theorem directionalDerivative_eq_trace (C V H : Matrix ι ι R) :
    directionalDerivative C V H = (C * adjugateJet V H).trace := by
  simp [directionalDerivative, adjugateJet, Matrix.trace, Matrix.mul_apply,
    Polynomial.coeff_C_mul]

private theorem swap_coeff (f : R[X][X]) (a b : ℕ) :
    ((Polynomial.Bivariate.swap f).coeff a).coeff b = (f.coeff b).coeff a := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simpa only [map_add, Polynomial.coeff_add] using congrArg₂ (· + ·) hf hg
  | monomial n p =>
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simpa only [map_add, Polynomial.coeff_add] using
        congrArg₂ (· + ·) hp hq
    | monomial m r =>
      simp only [Polynomial.Bivariate.swap_monomial_monomial, Polynomial.coeff_monomial,
        Finsupp.single_apply]
      split_ifs <;> simp_all

/-- Symmetry of the determinant Hessian, proved on polynomial pencils. -/
theorem directionalDerivative_swap (C V H : Matrix ι ι R) :
    directionalDerivative C V H = directionalDerivative H V C := by
  let A : Matrix ι ι R[X][X] := pencil (pencil V H) (C.map Polynomial.C)
  let B : Matrix ι ι R[X][X] := pencil (pencil V C) (H.map Polynomial.C)
  have hs : Polynomial.Bivariate.swap.toRingHom.mapMatrix A = B := by
    apply Matrix.ext
    intro i j
    change Polynomial.Bivariate.swap (A i j) = B i j
    simp only [A, B, pencil, Matrix.map_apply, map_add, map_mul,
      Polynomial.Bivariate.swap_C, Polynomial.Bivariate.swap_Y,
      Polynomial.map_C, Polynomial.map_X]
    ring
  have hd : Polynomial.Bivariate.swap A.det = B.det := by
    rw [← hs]
    exact Polynomial.Bivariate.swap.toRingHom.map_det A
  have ha := coeff_det_one_trace A
  have hb := coeff_det_one_trace B
  simp only [A, B, pencil_coeff_zero, pencil_coeff_one] at ha hb
  change A.det.coeff 1 = ((pencil V H).adjugate * C.map Polynomial.C).trace at ha
  change B.det.coeff 1 = ((pencil V C).adjugate * H.map Polynomial.C).trace at hb
  have hc := swap_coeff A.det 1 1
  rw [hd, ha, hb] at hc
  unfold directionalDerivative
  rw [Matrix.trace_mul_comm (C.map Polynomial.C), Matrix.trace_mul_comm (H.map Polynomial.C)]
  exact hc.symm

/-- The symbol is the derivative of the adjugate in the equation direction.
Its trace-duality characterization is proved by `symbol_represents`. -/
@[expose] def symbol (C V : Matrix ι ι R) : Matrix ι ι R := adjugateJet V C

/-- This is the genuine differential of `P`, even on nonsymmetric variations. -/
theorem symbol_represents (C V H : Matrix ι ι R) :
    directionalDerivative C V H = (symbol C V * H).trace := by
  rw [directionalDerivative_swap, directionalDerivative_eq_trace, Matrix.trace_mul_comm]
  rfl

/-- Constant coefficient commutes with the adjugate. -/
theorem adjugate_coeff_zero (A : Matrix ι ι R[X]) :
    (fun i j => (A.adjugate i j).coeff 0) =
      (Matrix.of (fun i j => (A i j).coeff 0)).adjugate := by
  exact (Polynomial.constantCoeff (R := R)).map_adjugate A

/-- The differentiated adjugate identity, valid also at the boundary. -/
theorem adjugateJet_mul (V H : Matrix ι ι R) :
    adjugateJet V H * V + V.adjugate * H =
      (V.adjugate * H).trace • (1 : Matrix ι ι R) := by
  have e := Matrix.adjugate_mul (pencil V H)
  have e0 := adjugate_coeff_zero (pencil V H)
  have ed := coeff_det_one_trace (pencil V H)
  simp only [pencil_coeff_zero] at e0
  simp only [pencil_coeff_zero, pencil_coeff_one] at ed
  change (fun i j => ((pencil V H).adjugate i j).coeff 0) = V.adjugate at e0
  change (pencil V H).det.coeff 1 = (V.adjugate * H).trace at ed
  ext i j
  have h := congrArg (fun A : Matrix ι ι R[X] => (A i j).coeff 1) e
  simp only [Matrix.mul_apply, Polynomial.finsetSum_coeff,
    Polynomial.mul_coeff_one, pencil_coeff_zero, pencil_coeff_one,
    Matrix.smul_apply, smul_eq_mul, Matrix.one_apply] at h
  simp only [Finset.sum_add_distrib] at h
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.one_apply, adjugateJet]
  have h0 : ∀ a b, ((pencil V H).adjugate a b).coeff 0 = V.adjugate a b :=
    fun a b => congrArg (fun A : Matrix ι ι R => A a b) e0
  simp only [h0] at h
  split_ifs at h ⊢ <;> simp_all [Polynomial.coeff_one, add_comm]

/-- Symmetric input matrices have symmetric adjugate jets. -/
theorem adjugateJet_isSymm {V H : Matrix ι ι R}
    (hV : V.IsSymm) (hH : H.IsSymm) : (adjugateJet V H).IsSymm := by
  have hs : (pencil V H).IsSymm := by
    ext i j
    simp only [Matrix.transpose_apply, pencil, hV.apply, hH.apply]
  have ha : (pencil V H).adjugate.IsSymm := by
    rw [Matrix.IsSymm, Matrix.adjugate_transpose, hs]
  ext i j
  exact congrArg (fun p : R[X] => p.coeff 1) (ha.apply i j)

/-- The trace representative is symmetric for symmetric equation data. -/
theorem symbol_isSymm {C V : Matrix ι ι R} (hC : C.IsSymm) (hV : V.IsSymm) :
    (symbol C V).IsSymm := adjugateJet_isSymm hV hC

/-- Exact congruence covariance, with no invertibility hypothesis on `Q`. -/
theorem P_congruence (C Q V : Matrix ι ι R) :
    P C (Q * V * Qᵀ) = P (Q.adjugate * C * Q.adjugateᵀ) V := by
  simp only [P, Matrix.adjugate_mul_distrib, Matrix.adjugate_transpose]
  calc
    _ = ((C * Qᵀ.adjugate * V.adjugate) * Q.adjugate).trace := by
      simp only [Matrix.mul_assoc]
    _ = (Q.adjugate * (C * Qᵀ.adjugate * V.adjugate)).trace :=
      Matrix.trace_mul_comm _ _
    _ = _ := by simp only [Matrix.mul_assoc]

/-- The adjugate twist preserves symmetry. -/
theorem twisted_isSymm {C : Matrix ι ι R} (hC : C.IsSymm)
    (Q : Matrix ι ι R) : (Q.adjugate * C * Q.adjugateᵀ).IsSymm := by
  simp only [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [hC]
  simp only [Matrix.mul_assoc]

omit [Fintype ι] [DecidableEq ι] in
/-- Pencil notation as the usual matrix sum. -/
theorem pencil_eq (V H : Matrix ι ι R) :
    pencil V H = V.map Polynomial.C + (Polynomial.X : R[X]) • H.map Polynomial.C := rfl

omit [DecidableEq ι] in
/-- Congruence acts on the entire pencil, including its direction. -/
theorem pencil_congruence (Q V H : Matrix ι ι R) :
    pencil (Q * V * Qᵀ) (Q * H * Qᵀ) =
      Q.map Polynomial.C * pencil V H * (Q.map Polynomial.C)ᵀ := by
  simp only [pencil_eq, Matrix.map_mul, Matrix.transpose_map,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

/-- Congruence covariance of the actual directional derivative. -/
theorem directionalDerivative_congruence (C Q V H : Matrix ι ι R) :
    directionalDerivative C (Q * V * Qᵀ) (Q * H * Qᵀ) =
      directionalDerivative (Q.adjugate * C * Q.adjugateᵀ) V H := by
  have ht : (Q.map Polynomial.C).adjugate = Q.adjugate.map Polynomial.C :=
    (Polynomial.C.map_adjugate Q).symm
  have he := P_congruence (C.map Polynomial.C) (Q.map Polynomial.C) (pencil V H)
  simp only [ht, ← Matrix.transpose_map, ← Matrix.map_mul] at he
  unfold directionalDerivative
  rw [pencil_congruence]
  exact congrArg (fun p : R[X] => p.coeff 1) he

/-- The symbol transforms by congruence, with the exact adjugate twist of `C`. -/
theorem symbol_congruence (C Q V : Matrix ι ι R) :
    Qᵀ * symbol C (Q * V * Qᵀ) * Q = symbol (Q.adjugate * C * Q.adjugateᵀ) V := by
  apply Matrix.ext_iff_trace_mul_right.mpr
  intro H
  rw [← symbol_represents, ← directionalDerivative_congruence]
  rw [symbol_represents]
  calc
    _ = (Qᵀ * (symbol C (Q * V * Qᵀ) * (Q * H))).trace := by
      simp only [Matrix.mul_assoc]
    _ = ((symbol C (Q * V * Qᵀ) * (Q * H)) * Qᵀ).trace :=
      Matrix.trace_mul_comm _ _
    _ = _ := by simp only [Matrix.mul_assoc]

/-- Diagonal trace duality has no normalization factor. -/
theorem symbol_diagonal_entry (C V : Matrix ι ι R) (i : ι) :
    symbol C V i i = directionalDerivative C V (Matrix.single i i 1) := by
  rw [symbol_represents, Matrix.trace_mul_single]
  simp

/-- The diagonal normal form with zero coordinates indexed by `Z`.
Taking `Z = {i | n-k ≤ i.val}` gives `diag(I_(n-k),0_k)`. -/
@[expose] def normal (Z : Finset ι) : Matrix ι ι R :=
  Matrix.diagonal (fun i => if i ∈ Z then 0 else 1)

omit [Fintype ι] in
/-- Every normal form is symmetric. -/
theorem normal_isSymm (Z : Finset ι) : (normal (R := R) Z).IsSymm :=
  Matrix.isSymm_diagonal _

/-- Two zero rows force the adjugate to vanish. -/
theorem adjugate_eq_zero_of_two_zero_rows (A : Matrix ι ι R) (r s : ι)
    (hrs : r ≠ s) (hr : ∀ j, A r j = 0) (hs : ∀ j, A s j = 0) : A.adjugate = 0 := by
  ext i j
  rw [Matrix.adjugate_apply]
  by_cases h : r = j
  · apply Matrix.det_eq_zero_of_row_eq_zero s
    intro l
    rw [Matrix.updateRow_ne (by intro he; exact hrs (h.trans he.symm))]
    exact hs l
  · apply Matrix.det_eq_zero_of_row_eq_zero r
    intro l
    rw [Matrix.updateRow_ne h]
    exact hr l

/-- Three zero rows force the entire first jet of the adjugate to vanish. -/
theorem adjugateJet_eq_zero_of_three_zero_rows (V H : Matrix ι ι R)
    (Z : Finset ι) (hZ : 3 ≤ Z.card) (hz : ∀ i ∈ Z, ∀ j, V i j = 0) :
    adjugateJet V H = 0 := by
  ext i j
  change ((pencil V H).adjugate i j).coeff 1 = 0
  rw [Matrix.adjugate_apply, coeff_det_one_trace]
  have hc : 1 < (Z.erase j).card := by
    have := Finset.pred_card_le_card_erase (s := Z) (a := j)
    omega
  obtain ⟨r, hr⟩ := Finset.card_pos.mp (by omega : 0 < (Z.erase j).card)
  obtain ⟨s, hs, hsr⟩ := Finset.exists_mem_ne hc r
  have hrj := (Finset.mem_erase.mp hr).1
  have hsj := (Finset.mem_erase.mp hs).1
  have he : (Matrix.of fun a b =>
      (((pencil V H).updateRow j (Pi.single i 1)) a b).coeff 0) =
      V.updateRow j (Pi.single i 1) := by
    funext a b
    by_cases ha : a = j
    · subst a
      simp only [Matrix.of_apply, Matrix.updateRow_self, Pi.single_apply]
      split_ifs <;> simp
    · simp [Matrix.updateRow_ne ha, pencil_coeff_zero]
  rw [he, adjugate_eq_zero_of_two_zero_rows _ r s hsr.symm]
  · simp
  · intro l
    rw [Matrix.updateRow_ne hrj]
    exact hz r (Finset.mem_of_mem_erase hr) l
  · intro l
    rw [Matrix.updateRow_ne hsj]
    exact hz s (Finset.mem_of_mem_erase hs) l

/-- A normal form of corank at least two has zero adjugate. -/
theorem adjugate_normal_eq_zero (Z : Finset ι) (hZ : 2 ≤ Z.card) :
    (normal (R := R) Z).adjugate = 0 := by
  rw [normal, Matrix.adjugate_diagonal]
  have he : (fun i => ∏ j ∈ Finset.univ.erase i, (if j ∈ Z then (0 : R) else 1)) = 0 := by
    funext i
    obtain ⟨j, hj, hji⟩ := Finset.exists_mem_ne (by omega : 1 < Z.card) i
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩) (by simp [hj])
  rw [he]
  exact Matrix.diagonal_zero

/-- At corank one the adjugate is the final coordinate projector. -/
theorem adjugate_normal_singleton (p : ι) :
    (normal (R := R) {p}).adjugate = Matrix.single p p 1 := by
  rw [normal, Matrix.adjugate_diagonal]
  have he : (fun i => ∏ j ∈ Finset.univ.erase i, (if j ∈ ({p} : Finset ι) then (0 : R) else 1)) =
      Pi.single p 1 := by
    funext i
    by_cases hi : i = p
    · subst i
      rw [Pi.single_eq_same]
      apply Finset.prod_eq_one
      intro j hj
      simp [(Finset.mem_erase.mp hj).1]
    · rw [Pi.single_eq_of_ne hi]
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨(Ne.symm hi), Finset.mem_univ p⟩)
        (by simp)
  rw [he]
  ext i j
  by_cases hi : i = p <;> by_cases hj : j = p <;>
    simp_all [Matrix.single, Matrix.diagonal, Pi.single_apply, eq_comm]

/-- Membership in the corank-one section is precisely `C p p = 0`. -/
theorem P_normal_singleton (C : Matrix ι ι R) (p : ι) :
    P C (normal {p}) = C p p := by
  rw [P, adjugate_normal_singleton, Matrix.trace_mul_single]
  simp

/-- The corank-at-least-three symbol vanishes, without membership assumptions. -/
theorem symbol_normal_eq_zero (C : Matrix ι ι R) (Z : Finset ι) (hZ : 3 ≤ Z.card) :
    symbol C (normal Z) = 0 := by
  apply adjugateJet_eq_zero_of_three_zero_rows _ _ Z hZ
  intro i hi j
  obtain rfl | hij := eq_or_ne i j
  · simp [normal, hi]
  · simp [normal, Matrix.diagonal_apply_ne _ hij]

/-- The actual directional derivative vanishes at corank at least three. -/
theorem directionalDerivative_normal_eq_zero (C H : Matrix ι ι R)
    (Z : Finset ι) (hZ : 3 ≤ Z.card) : directionalDerivative C (normal Z) H = 0 := by
  rw [symbol_represents, symbol_normal_eq_zero C Z hZ]
  simp

/-- At corank at least two, the symbol has no columns outside the kernel block. -/
theorem symbol_normal_column_zero (C : Matrix ι ι R) (Z : Finset ι)
    (hZ : 2 ≤ Z.card) (i j : ι) (hj : j ∉ Z) : symbol C (normal Z) i j = 0 := by
  have he := adjugateJet_mul (normal (R := R) Z) C
  rw [adjugate_normal_eq_zero Z hZ] at he
  simp only [Matrix.zero_mul, Matrix.trace_zero, zero_smul, add_zero] at he
  have hc := congrArg (fun A : Matrix ι ι R => A i j) he
  simpa [normal, Matrix.mul_diagonal, hj, symbol] using hc

/-- Symmetry converts column support into row support. -/
theorem symbol_normal_row_zero {C : Matrix ι ι R} (hC : C.IsSymm) (Z : Finset ι)
    (hZ : 2 ≤ Z.card) (i j : ι) (hi : i ∉ Z) : symbol C (normal Z) i j = 0 := by
  rw [← (symbol_isSymm hC (normal_isSymm Z)).apply i j]
  exact symbol_normal_column_zero C Z hZ j i hi

/-- Off the section the pivot block is `c I`, where `c = C p p`.
Its trace pairing contributes exactly the extra term `c · trace A` in M6. -/
theorem symbol_normal_singleton_pivot (C : Matrix ι ι R) (p : ι)
    (i j : ι) (hi : i ≠ p) (hj : j ≠ p) :
    symbol C (normal {p}) i j = C p p * (if i = j then 1 else 0) := by
  have he := adjugateJet_mul (normal (R := R) {p}) C
  have ht : ((normal (R := R) {p}).adjugate * C).trace = C p p := by
    rw [Matrix.trace_mul_comm]
    exact P_normal_singleton C p
  rw [ht, adjugate_normal_singleton] at he
  have hc := congrArg (fun A : Matrix ι ι R => A i j) he
  rw [Matrix.add_apply, Matrix.single_mul_apply_of_ne 1 p p i j hi C, add_zero] at hc
  simpa only [normal, Matrix.mul_diagonal, Finset.mem_singleton, ite_eq_right hj,
    mul_one, symbol, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply] using hc

/-- The pivot trace in the block formula is exactly the sum of the diagonal
entries of the complementary block `D`. -/
theorem pivot_trace_eq_sum (C : Matrix ι ι R) (p : ι) :
    (C * normal {p}).trace = ∑ i ∈ Finset.univ.erase p, C i i := by
  simp only [normal, Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal,
    Finset.mem_singleton]
  have he := Finset.sum_erase_add Finset.univ
    (fun i => C i i * (if i = p then (0 : R) else 1)) (Finset.mem_univ p)
  simp only [ite_true, mul_zero, add_zero] at he
  rw [← he]
  apply Finset.sum_congr rfl
  intro i hi
  rw [ite_eq_right (Finset.mem_erase.mp hi).1, mul_one]

/-- On the corank-one section the pivot block of the symbol is zero. -/
theorem symbol_normal_singleton_pivot_zero (C : Matrix ι ι R) (p : ι)
    (hP : P C (normal {p}) = 0) (i j : ι) (hi : i ≠ p) (hj : j ≠ p) :
    symbol C (normal {p}) i j = 0 := by
  rw [symbol_normal_singleton_pivot C p i j hi hj, ← P_normal_singleton C p, hP, zero_mul]

/-- Varying only the missing diagonal entry differentiates the adjugate
into the identity on the pivot block. -/
theorem adjugateJet_normal_projector (p : ι) :
    adjugateJet (normal (R := R) {p}) (Matrix.single p p 1) = normal {p} := by
  have he : pencil (normal (R := R) {p}) (Matrix.single p p 1) =
      Matrix.diagonal (fun i => if i = p then (Polynomial.X : R[X]) else 1) := by
    apply Matrix.ext
    intro i j
    by_cases hij : i = j
    · subst j
      by_cases hi : i = p <;> simp [pencil, normal, Matrix.single, hi, eq_comm] ; split_ifs <;> simp_all
    · by_cases hi : i = p <;> by_cases hj : j = p <;>
        simp_all [pencil, normal, Matrix.single, Matrix.diagonal, eq_comm]
  have hp (i : ι) :
      (∏ j ∈ Finset.univ.erase i, (if j = p then (Polynomial.X : R[X]) else 1)) =
        if i = p then 1 else Polynomial.X := by
    by_cases hi : i = p
    · subst i
      rw [ite_eq_left rfl]
      apply Finset.prod_eq_one
      intro j hj
      simp [(Finset.mem_erase.mp hj).1]
    · rw [ite_eq_right hi]
      calc
        _ = (if p = p then (Polynomial.X : R[X]) else 1) :=
          Finset.prod_eq_single_of_mem p
            (Finset.mem_erase.mpr ⟨(Ne.symm hi), Finset.mem_univ p⟩)
            (fun j _ hj => by simp [hj])
        _ = _ := by simp
  apply Matrix.ext
  intro i j
  unfold adjugateJet
  rw [he, Matrix.adjugate_diagonal]
  by_cases hij : i = j
  · subst j
    simp only [Matrix.diagonal_apply_eq, hp, normal, Finset.mem_singleton]
    by_cases hi : i = p <;> simp [hi, Polynomial.coeff_one]
  · simp [normal, hij]

/-- The bottom symbol entry is the trace of `D`, expressed without choosing
an ordering of the complementary pivot coordinates. -/
theorem symbol_normal_singleton_bottom (C : Matrix ι ι R) (p : ι) :
    symbol C (normal {p}) p p = (C * normal {p}).trace := by
  have h := directionalDerivative_eq_trace C (normal {p}) (Matrix.single p p 1)
  rw [adjugateJet_normal_projector, symbol_represents, Matrix.trace_mul_single] at h
  simpa using h

/-- The last row away from its diagonal is minus the corresponding row of `C`. -/
theorem symbol_normal_singleton_last_row (C : Matrix ι ι R) (p j : ι) (hj : j ≠ p) :
    symbol C (normal {p}) p j = -C p j := by
  have he := adjugateJet_mul (normal (R := R) {p}) C
  rw [adjugate_normal_singleton] at he
  have hc := congrArg (fun A : Matrix ι ι R => A p j) he
  have hpj : p ≠ j := hj.symm
  simp [normal, Matrix.mul_diagonal, hj, Matrix.add_apply,
    Matrix.single_mul_apply_same, Matrix.one_apply_ne hpj] at hc
  simpa only [symbol, normal, Finset.mem_singleton] using (eq_neg_of_add_eq_zero_left hc)

/-- The exact M6 block formula on the section: `[[0,-b],[-bᵀ,tr D]]`. -/
theorem symbol_normal_singleton_formula {C : Matrix ι ι R} (hC : C.IsSymm)
    (p : ι) (hP : P C (normal {p}) = 0) (i j : ι) :
    symbol C (normal {p}) i j =
      if i = p then (if j = p then (C * normal {p}).trace else -C p j)
      else (if j = p then -C i p else 0) := by
  by_cases hi : i = p
  · subst i
    by_cases hj : j = p
    · subst j; simp [symbol_normal_singleton_bottom]
    · simp [hj, symbol_normal_singleton_last_row C p j hj]
  · by_cases hj : j = p
    · subst j
      rw [← (symbol_isSymm hC (normal_isSymm {p})).apply i p,
        symbol_normal_singleton_last_row C p i hi]
      simp only [hi, ↓reduceIte]
      exact congrArg Neg.neg (hC.apply i p)
    · simp [hi, hj, symbol_normal_singleton_pivot_zero C p hP i j hi hj]

end Algebra

section Rank

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {K : Type*} [Field K]

/-- Off-diagonal halving in trace duality on symmetric variations. -/
theorem symbol_offDiagonal_entry [CharZero K] {C V : Matrix ι ι K}
    (hC : C.IsSymm) (hV : V.IsSymm) (i j : ι) :
    symbol C V i j =
      directionalDerivative C V (Matrix.single i j 1 + Matrix.single j i 1) / 2 := by
  rw [symbol_represents, Matrix.mul_add, Matrix.trace_add,
    Matrix.trace_mul_single, Matrix.trace_mul_single]
  simp only [MulOpposite.op_one, one_smul]
  rw [(symbol_isSymm hC hV).apply i j]
  ring

/-- Invertible coordinate congruence preserves the symbol rank. -/
theorem symbol_rank_congruence (C Q V : Matrix ι ι K) (hQ : Q.det ≠ 0) :
    (symbol C (Q * V * Qᵀ)).rank = (symbol (Q.adjugate * C * Q.adjugateᵀ) V).rank := by
  rw [← symbol_congruence]
  rw [Matrix.rank_mul_eq_left_of_det_ne_zero _ _ hQ,
    Matrix.rank_mul_eq_right_of_det_ne_zero _ _ (by simpa using hQ)]

/-- A matrix supported on two rows has rank at most two. -/
theorem rank_le_two_of_two_rows (S : Matrix ι ι K) (a b : ι)
    (h : ∀ i, i ≠ a → i ≠ b → ∀ j, S i j = 0) : S.rank ≤ 2 := by
  apply (S.rank_le_card_of_support_subset {a, b} ?_).trans
    (Finset.card_insert_le _ _ |>.trans (by simp))
  rw [Function.support_subset_iff']
  intro i hi
  have ha : i ≠ a := by intro he; subst i; exact hi (by simp)
  have hb : i ≠ b := by intro he; subst i; exact hi (by simp)
  funext j
  exact h i ha hb j

/-- A last-row/last-column matrix factors through a space of dimension two. -/
theorem rank_le_two_of_cross (S : Matrix ι ι K) (p : ι)
    (h : ∀ i j, i ≠ p → j ≠ p → S i j = 0) : S.rank ≤ 2 := by
  let A : Matrix ι (Fin 2) K := fun i a =>
    if a = 0 then (if i = p then 1 else 0) else S i p
  let B : Matrix (Fin 2) ι K := fun a j =>
    if a = 0 then (if j = p then 0 else S p j) else (if j = p then 1 else 0)
  have he : S = A * B := by
    funext i j
    change S i j = ∑ k : Fin 2, A i k * B k j
    rw [Fin.sum_univ_two]
    by_cases hi : i = p <;> by_cases hj : j = p <;> simp [A, B, hi, hj, h]
  rw [he]
  exact (Matrix.rank_mul_le_left A B).trans (by simpa using A.rank_le_card_width)

/-- At corank two the genuine symbol is supported on the lower two-square block. -/
theorem boundary_symbol_rank_corank_two {C : Matrix ι ι K} (hC : C.IsSymm)
    (Z : Finset ι) (hZ : Z.card = 2) : (symbol C (normal Z)).rank ≤ 2 := by
  apply (Matrix.rank_le_card_of_support_subset _ Z ?_).trans hZ.le
  rw [Function.support_subset_iff']
  intro i hi
  funext j
  exact symbol_normal_row_zero hC Z (by omega) i j hi

/-- At corank one, membership removes the `c · trace A` contribution. -/
theorem boundary_symbol_rank_corank_one (C : Matrix ι ι K) (p : ι)
    (hP : P C (normal {p}) = 0) : (symbol C (normal {p})).rank ≤ 2 :=
  rank_le_two_of_cross _ p (symbol_normal_singleton_pivot_zero C p hP)

/-- Every singular diagonal normal form on the section has symbol rank at most two.
No invertibility of `C` is required. -/
theorem boundary_symbol_rank_le_two {C : Matrix ι ι K} (hC : C.IsSymm)
    (Z : Finset ι) (hZ : Z.Nonempty) (hP : P C (normal Z) = 0) :
    (symbol C (normal Z)).rank ≤ 2 := by
  by_cases h1 : Z.card = 1
  · obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp h1
    exact boundary_symbol_rank_corank_one C p hP
  by_cases h2 : Z.card = 2
  · exact boundary_symbol_rank_corank_two hC Z h2
  · rw [symbol_normal_eq_zero C Z (by have := hZ.card_pos; omega)]
    simp

/-- In dimension at least three every such boundary point is degenerate. -/
theorem boundary_symbol_not_nondegenerate {C : Matrix ι ι K} (hC : C.IsSymm)
    (hn : 3 ≤ Fintype.card ι) (Z : Finset ι) (hZ : Z.Nonempty)
    (hP : P C (normal Z) = 0) : (symbol C (normal Z)).det = 0 := by
  by_contra hd
  have hr := Matrix.rank_of_det_ne_zero hd
  have hb := boundary_symbol_rank_le_two hC Z hZ hP
  omega

/-- Reduction along any supplied invertible congruence normal form.
The factorization `V = Q * normal Z * Qᵀ` is a checkable coordinate change. -/
theorem boundary_symbol_rank_of_normal_form {C : Matrix ι ι K} (hC : C.IsSymm)
    (Q : Matrix ι ι K) (hQ : Q.det ≠ 0) (Z : Finset ι) (hZ : Z.Nonempty)
    (hP : P C (Q * normal Z * Qᵀ) = 0) :
    (symbol C (Q * normal Z * Qᵀ)).rank ≤ 2 := by
  rw [symbol_rank_congruence C Q _ hQ]
  apply boundary_symbol_rank_le_two (twisted_isSymm hC Q) Z hZ
  rwa [P_congruence] at hP


/-- Every symmetric matrix over an algebraically closed characteristic-zero
field admits a congruence normal form. Zero positions may have any ordering. -/
theorem exists_congruence_normal_form [CharZero K] [IsAlgClosed K]
    {V : Matrix ι ι K} (hV : V.IsSymm) :
    ∃ (Q : Matrix ι ι K), Q.det ≠ 0 ∧ ∃ Z : Finset ι, V = Q * normal Z * Qᵀ := by
  classical
  let : Invertible (2 : K) := invertibleOfNonzero (by norm_num)
  let B := V.toBilin'
  have hB : LinearMap.IsSymm B := LinearMap.BilinForm.isSymm_iff.mp
    (Matrix.isSymm_toBilin'_iff_isSymm.mpr hV)
  obtain ⟨b₀, hb₀⟩ := LinearMap.BilinForm.exists_orthogonal_basis hB
  let e : Fin (Module.finrank K (ι → K)) ≃ ι := Fintype.equivOfCardEq (by simp)
  let b := b₀.reindex e
  have hb : B.IsOrthoᵢ b := by
    intro i j hij
    change B (b i) (b j) = 0
    simp only [b, Module.Basis.reindex_apply]
    exact hb₀ (fun he => hij (e.symm.injective he))
  let d : ι → K := fun i => B (b i) (b i)
  have hs (i : ι) : ∃ s : K, s ≠ 0 ∧ s * s * d i = if d i = 0 then 0 else 1 := by
    by_cases hi : d i = 0
    · exact ⟨1, one_ne_zero, by simp [hi]⟩
    · obtain ⟨s, h⟩ := IsAlgClosed.exists_pow_nat_eq ((d i)⁻¹) (by decide : 0 < 2)
      refine ⟨s, ?_, ?_⟩
      · intro hz
        rw [hz, zero_pow (by decide : 2 ≠ 0)] at h
        exact inv_ne_zero hi h.symm
      · rw [← pow_two, h, inv_mul_cancel₀ hi, ite_eq_right hi]
  choose s hs0 hs1 using hs
  let w : ι → Kˣ := fun i => Units.mk0 (s i) (hs0 i)
  let c := b.unitsSMul w
  let Z : Finset ι := Finset.univ.filter (fun i => d i = 0)
  have hc : B.toMatrix c = normal Z := by
    apply Matrix.ext
    intro i j
    rw [LinearMap.BilinForm.toMatrix_apply]
    simp only [c, Module.Basis.unitsSMul_apply, Units.smul_def, w]
    change B (s i • b i) (s j • b j) = normal Z i j
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst j
      simpa only [normal, Matrix.diagonal_apply_eq, Z, Finset.mem_filter,
        Finset.mem_univ, true_and, mul_assoc, d] using hs1 i
    · rw [hb hij]
      simp [normal, Matrix.diagonal_apply_ne _ hij]
  let std := Pi.basisFun K ι
  let T : Matrix ι ι K := c.toMatrix std
  have hT : T.det ≠ 0 := by
    have he : T * std.toMatrix c = 1 := by
      simp [T, Module.Basis.toMatrix_mul_toMatrix]
    have hd := congrArg Matrix.det he
    rw [Matrix.det_mul, Matrix.det_one] at hd
    exact left_ne_zero_of_mul_eq_one hd
  refine ⟨Tᵀ, by simpa using hT, Z, ?_⟩
  have he := LinearMap.BilinForm.toMatrix_mul_basis_toMatrix c std B
  rw [hc] at he
  simpa only [T, Matrix.transpose_transpose, std,
    LinearMap.BilinForm.toMatrix_basisFun, B, LinearMap.BilinForm.toMatrix'_toBilin'] using he.symm

/-- The diagonal calculation applies to every symmetric singular matrix over
an algebraically closed characteristic-zero field, on the actual section. -/
theorem boundary_symbol_rank_le_two_of_singular [CharZero K] [IsAlgClosed K]
    {C V : Matrix ι ι K} (hC : C.IsSymm) (hV : V.IsSymm)
    (hdet : V.det = 0) (hP : P C V = 0) : (symbol C V).rank ≤ 2 := by
  obtain ⟨Q, hQ, Z, he⟩ := exists_congruence_normal_form hV
  have hZ : Z.Nonempty := by
    by_contra hz
    have hz' : Z = ∅ := Finset.not_nonempty_iff_eq_empty.mp hz
    rw [hz'] at he
    have hn : normal (R := K) (∅ : Finset ι) = 1 := by simp [normal]
    rw [hn, Matrix.mul_one] at he
    rw [he, Matrix.det_mul, Matrix.det_transpose] at hdet
    exact mul_ne_zero hQ hQ hdet
  rw [he] at hP ⊢
  exact boundary_symbol_rank_of_normal_form hC Q hQ Z hZ hP

/-- Kernel coordinates of the ordered normal form `diag(I_(n-k),0_k)`. -/
@[expose] def trailingZeros (n k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i => n - k ≤ i.val)

/-- The trailing kernel block has exactly `k` coordinates when `k ≤ n`. -/
theorem trailingZeros_card (n k : ℕ) (hk : k ≤ n) : (trailingZeros n k).card = k := by
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ (α := Fin n))
    (p := fun i => i.val < n - k)
  have hlt : (Finset.univ.filter (fun i : Fin n => i.val < n-k)).card = n-k := by
    simpa [min_eq_right (Nat.sub_le n k)] using (Fin.card_filter_val_lt (n := n) (m := n-k))
  have he : Finset.univ.filter (fun i : Fin n => ¬ i.val < n-k) = trailingZeros n k := by
    ext i
    simp [trailingZeros]
  rw [hlt, he, Finset.card_univ, Fintype.card_fin] at h
  omega

/-- The requested ordered diagonal version, for every corank `1 ≤ k ≤ n`. -/
theorem boundary_symbol_rank_le_two_diagonal {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {C : Matrix (Fin n) (Fin n) K} (hC : C.IsSymm)
    (hP : P C (normal (trailingZeros n k)) = 0) :
    (symbol C (normal (trailingZeros n k))).rank ≤ 2 := by
  apply boundary_symbol_rank_le_two hC _ ?_ hP
  apply Finset.card_pos.mp
  rw [trailingZeros_card n k hkn]
  omega

/-- Singular points on the inverse-chart section have degenerate symbols
in dimensions at least three, after the algebraically closed reduction. -/
theorem boundary_symbol_det_eq_zero_of_singular [CharZero K] [IsAlgClosed K]
    {C V : Matrix ι ι K} (hC : C.IsSymm) (hV : V.IsSymm)
    (hn : 3 ≤ Fintype.card ι) (hdet : V.det = 0) (hP : P C V = 0) :
    (symbol C V).det = 0 := by
  by_contra hs
  have hr := Matrix.rank_of_det_ne_zero hs
  have hb := boundary_symbol_rank_le_two_of_singular hC hV hdet hP
  omega

/-- An explicit three-dimensional example off the section. -/
@[expose] def offSectionBase : Matrix (Fin 3) (Fin 3) K :=
  !![1, 0, 0; 0, 1, 0; 0, 0, 0]

/-- The omitted membership hypothesis gives the extra two pivot entries. -/
theorem offSection_symbol : symbol (1 : Matrix (Fin 3) (Fin 3) K) offSectionBase =
    !![1, 0, 0; 0, 1, 0; 0, 0, 2] := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [symbol, adjugateJet, pencil, offSectionBase, Matrix.adjugate_fin_three,
      Polynomial.mul_coeff_one, Polynomial.coeff_one]

/-- This base point has `P = 1`, so it is outside the section. -/
theorem offSection_P : P (1 : Matrix (Fin 3) (Fin 3) K) offSectionBase = 1 := by
  norm_num [P, offSectionBase, Matrix.adjugate_fin_three, Matrix.trace, Matrix.diag_apply,
    Fin.sum_univ_three]

/-- In characteristic zero the off-section example has symbol rank three. -/
theorem offSection_symbol_rank [CharZero K] :
    (symbol (1 : Matrix (Fin 3) (Fin 3) K) offSectionBase).rank = 3 := by
  rw [offSection_symbol]
  have hd : (!![1, 0, 0; 0, 1, 0; 0, 0, 2] : Matrix (Fin 3) (Fin 3) K).det ≠ 0 := by
    norm_num [Matrix.det_fin_three]
  simpa using Matrix.rank_of_det_ne_zero hd

end Rank

end

end IntegrableSystems.HeavenlyLattice.FKNBoundarySymbolRank
