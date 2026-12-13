module

public import Mathlib
public import IntegrableSystems.HeavenlyLattice.FKNRealDescent
import all IntegrableSystems.HeavenlyLattice.FKNRealDescent

/-!
# Trace equations in Lagrangian charts

This module develops the algebraic part of Astra L5 / M4 for the trace orbit.
The local equations used here are `Matrix.trace` in the finite chart and
`FKNRealDescent.enm1` in the inverse chart, with graph convention `(V y, y)`.
An order test means vanishing of the coefficients below the specified degree
on every affine matrix line. Polynomial representatives are required explicitly.

Main results, with their audit scope:

* `shear_preserves_frame`, `finiteCoord_isSymm`, `inverseCoord_isSymm`, and
  `inverseCoord_shear` give the frame and chart algebra used in M4.
* `trace_inverse_shearCoord` and `enm1_traceFree_shear` prove the inverse-trace
  identity and the exact local-equation unit relation from L5 / M4. The latter
  permits singular `V`, assuming only `det (I + S V) ≠ 0`.
* `traceSection_finite`, `traceSection_inverse`, `traceSection_reframe`, and
  `traceSection_traceFree_shear` identify the two representatives of the homogeneous
  frame section `(adj X * Y).trace`, its basis character, and its shear invariance
  (the algebraic local-equation substep of M4). No closure-density theorem is claimed.
* `enm1_orderAtLeast_zero`, `enm1_not_orderAtLeast_n_zero`,
  `Linfty_unique_highOrder_inverseChart`, `trace_orderAtLeast_one_iff`, and
  `trace_not_orderAtLeast_two` prove the exact orders and inverse-chart uniqueness
  from L5. Uniqueness requires `n ≥ 3`: for `n = 2` the threshold is only one.
* `orderAtLeast_mul_unit_iff` and `SameLocalEquation.orderAtLeast_iff` prove the
  unit step for polynomial line germs. `shearLinearEquiv_tangent_equation` and
  `shearLinearEquiv_tangent_unique` identify the actual first-order chart equation;
  `orderAtLeast_shear_linearPart` proves invariance under its linear part (L5).
* `exists_traceFree_shear_into_inverseChart_of_finiteChart` proves covering for
  `det X ≠ 0`, for `n ≥ 2`. The inverse-chart case uses the zero shear.
  `exists_trace_adjustment_on_hyperplane` proves M4's trace-adjustment substep,
  including isotropic annihilators. These are partial results toward L5's covering.
* `Linfty_unique_highOrder` packages preservation and uniqueness for any given
  trace-free symmetric shear with invertible new second projection. Its chart
  denominator is explicit input, not a theorem that all frames have such a shear.

Remaining global obligations: construct a trace-free symmetric shear when both
projections of a full-rank Lagrangian frame are singular; establish invariance under
the full nonlinear rational chart change; and identify the frame section with the
projective closure by density. Consequently global intrinsic multiplicity, Galois
descent, and the whole trace-orbit part of Astra L5 remain open in this module.
-/

public section

namespace IntegrableSystems.HeavenlyLattice.FKNLagrangianCharts

open Matrix Polynomial

noncomputable section

variable {n : ℕ} {K : Type*} [Field K]

/-- A polynomial represents the restriction of a function to an affine matrix line. -/
@[expose] def RepresentsLine (f : Matrix (Fin n) (Fin n) K → K)
    (B W : Matrix (Fin n) (Fin n) K) (p : K[X]) : Prop :=
  ∀ t : K, p.eval t = f (B + t • W)

/-- Order at least `k`, tested on every matrix direction by polynomial restrictions. -/
@[expose] def orderAtLeast (f : Matrix (Fin n) (Fin n) K → K)
    (B : Matrix (Fin n) (Fin n) K) (k : ℕ) : Prop :=
  ∀ W, ∃ p : K[X], RepresentsLine f B W p ∧ ∀ j < k, p.coeff j = 0

/-- Polynomial restrictions exist on all lines through the specified point. -/
@[expose] def PolynomialOnLines (f : Matrix (Fin n) (Fin n) K → K)
    (B : Matrix (Fin n) (Fin n) K) : Prop :=
  ∀ W, ∃ p : K[X], RepresentsLine f B W p

/-- The actual adjugate-trace polynomial on a matrix line. -/
@[expose] def enm1Line (B W : Matrix (Fin n) (Fin n) K) : K[X] :=
  (B.map C + (X : K[X]) • W.map C).adjugate.trace

/-- Evaluation commutes with the adjugate and trace, including at singular matrices. -/
theorem enm1Line_eval (B W : Matrix (Fin n) (Fin n) K) (t : K) :
    (enm1Line B W).eval t = FKNRealDescent.enm1 (B + t • W) := by
  have h := (Polynomial.evalRingHom t).map_adjugate
    (B.map C + (X : K[X]) • W.map C)
  change (B.map C + (X : K[X]) • W.map C).adjugate.map
    (Polynomial.evalRingHom t) =
    ((B.map C + (X : K[X]) • W.map C).map (Polynomial.evalRingHom t)).adjugate at h
  have he : (B.map C + (X : K[X]) • W.map C).map (Polynomial.evalRingHom t) =
      B + t • W := by
    ext i j
    change (C (B i j) + X * C (W i j)).eval t = B i j + t * W i j
    rw [eval_add, eval_mul, eval_C, eval_X, eval_C]
  rw [he] at h
  have ht := AddMonoidHom.map_trace (Polynomial.evalRingHom t)
    (B.map C + (X : K[X]) • W.map C).adjugate
  change (enm1Line B W).eval t =
    ((B.map C + (X : K[X]) • W.map C).adjugate.map (Polynomial.evalRingHom t)).trace at ht
  rw [ht, h]
  rfl

/-- The adjugate-trace function has polynomial restrictions on every affine line. -/
theorem enm1_polynomialOnLines (B : Matrix (Fin n) (Fin n) K) :
    PolynomialOnLines FKNRealDescent.enm1 B := by
  intro W
  exact ⟨enm1Line B W, enm1Line_eval B W⟩

/-- The line polynomial at zero records the exact homogeneity degree `n - 1`. -/
theorem enm1Line_zero (W : Matrix (Fin n) (Fin n) K) :
    enm1Line 0 W = C (FKNRealDescent.enm1 W) * X ^ (n - 1) := by
  have hz : (0 : Matrix (Fin n) (Fin n) K).map C = 0 := by ext; simp
  have ha : (W.map C).adjugate = W.adjugate.map C := (C.map_adjugate W).symm
  have ht : (W.adjugate.map C).trace = C W.adjugate.trace :=
    (AddMonoidHom.map_trace C W.adjugate).symm
  simp only [enm1Line, hz, zero_add, Matrix.adjugate_smul,
    Fintype.card_fin, Matrix.trace_smul, smul_eq_mul]
  rw [ha, ht]
  exact mul_comm _ (C W.adjugate.trace)

/-- The adjugate trace is homogeneous of degree `n - 1`. -/
theorem enm1_smul (a : K) (W : Matrix (Fin n) (Fin n) K) :
    FKNRealDescent.enm1 (a • W) = a ^ (n - 1) * FKNRealDescent.enm1 W := by
  simp only [FKNRealDescent.enm1, Matrix.adjugate_smul, Fintype.card_fin,
    Matrix.trace_smul, smul_eq_mul]

/-- Every coefficient above the homogeneous degree vanishes on an affine line. -/
theorem enm1Line_natDegree (B W : Matrix (Fin n) (Fin n) K) :
    (enm1Line B W).natDegree ≤ n - 1 := by
  cases n with
  | zero => simp [enm1Line, Matrix.trace]
  | succ m =>
    unfold enm1Line Matrix.trace
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro i _
    change ((B.map C + (X : K[X]) • W.map C).adjugate i i).natDegree ≤ m
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
    have hs : (-1 : K[X]) ^ (i.val + i.val) = 1 := by
      rw [← two_mul, pow_mul]
      simp
    rw [hs, one_mul]
    have hm : (B.map C + (X : K[X]) • W.map C).submatrix i.succAbove i.succAbove =
        (X : K[X]) • (W.submatrix i.succAbove i.succAbove).map C +
          (B.submatrix i.succAbove i.succAbove).map C := by
      ext a b
      exact add_comm _ _
    rw [hm]
    simpa using Polynomial.natDegree_det_X_add_C_le
      (W.submatrix i.succAbove i.succAbove) (B.submatrix i.succAbove i.succAbove)

/-- At infinity the inverse-chart equation has order at least `n - 1` (Astra L5). -/
theorem enm1_orderAtLeast_zero :
    orderAtLeast (FKNRealDescent.enm1 (K := K)) (0 : Matrix (Fin n) (Fin n) K)
      (n - 1) := by
  intro W
  refine ⟨enm1Line 0 W, enm1Line_eval 0 W, ?_⟩
  intro j hj
  rw [enm1Line_zero, coeff_C_mul]
  simp [coeff_X_pow, ne_of_lt hj]

/-- Isotropy and full column rank of the stacked frame. These are the standard
algebraic inputs; no chart or transversality is assumed. -/
@[expose] def IsLagrangianFrame (X Y : Matrix (Fin n) (Fin n) K) : Prop :=
  (Xᵀ * Y).IsSymm ∧ (Matrix.fromRows X Y).rank = n

/-- The finite chart consists of frames with invertible first projection. -/
@[expose] def InFiniteChart (X : Matrix (Fin n) (Fin n) K) : Prop := X.det ≠ 0

/-- The inverse chart consists of frames with invertible second projection. -/
@[expose] def InInverseChart (Y : Matrix (Fin n) (Fin n) K) : Prop := Y.det ≠ 0

/-- Finite coordinates, with frame convention `(x, U x)`. -/
@[expose] def finiteCoord (X Y : Matrix (Fin n) (Fin n) K) := Y * X⁻¹

/-- Inverse coordinates, with frame convention `(V y, y)` and infinity `V = 0`. -/
@[expose] def inverseCoord (X Y : Matrix (Fin n) (Fin n) K) := X * Y⁻¹

/-- A symmetric shear preserves isotropy and the exact rank of a frame. -/
theorem shear_preserves_frame (X Y S : Matrix (Fin n) (Fin n) K)
    (hF : IsLagrangianFrame X Y) (hS : S.IsSymm) :
    IsLagrangianFrame X (Y + S * X) := by
  constructor
  · rw [Matrix.mul_add, ← Matrix.mul_assoc]
    apply hF.1.add
    simp only [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose,
      hS.eq, Matrix.mul_assoc]
  · let A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K := Matrix.fromBlocks 1 0 S 1
    have ha : A.det ≠ 0 := by
      simp [A]
    have he : Matrix.fromRows X (Y + S * X) = A * Matrix.fromRows X Y := by
      simp [A, Matrix.fromBlocks_mul_fromRows, add_comm]
    rw [he, Matrix.rank_mul_eq_right_of_det_ne_zero A _ ha]
    exact hF.2

/-- Isotropy becomes symmetry of finite coordinates on their actual domain. -/
theorem finiteCoord_isSymm (X Y : Matrix (Fin n) (Fin n) K)
    (h : (Xᵀ * Y).IsSymm) (hX : InFiniteChart X) : (finiteCoord X Y).IsSymm := by
  have hc : Xᵀ * Y = Yᵀ * X := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose] using h.eq.symm
  have hu : IsUnit X.det := hX.isUnit
  change (Y * X⁻¹)ᵀ = Y * X⁻¹
  rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv]
  calc
    Xᵀ⁻¹ * Yᵀ = Xᵀ⁻¹ * (Yᵀ * X) * X⁻¹ := by
      simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv X hu, Matrix.mul_one]
    _ = Xᵀ⁻¹ * (Xᵀ * Y) * X⁻¹ := by rw [hc]
    _ = Y * X⁻¹ := by
      rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul Xᵀ (X.isUnit_det_transpose hu),
        Matrix.one_mul]

/-- Isotropy becomes symmetry of inverse coordinates, even when `X` is singular. -/
theorem inverseCoord_isSymm (X Y : Matrix (Fin n) (Fin n) K)
    (h : (Xᵀ * Y).IsSymm) (hY : InInverseChart Y) : (inverseCoord X Y).IsSymm := by
  have hh : (Yᵀ * X).IsSymm := by
    have hc : Yᵀ * X = Xᵀ * Y := by
      simpa only [Matrix.transpose_mul, Matrix.transpose_transpose] using h.eq
    rw [hc]
    exact h
  exact finiteCoord_isSymm Y X hh hY

/-- Vanishing inverse coordinate means precisely that the frame spans infinity. -/
theorem inverseCoord_zero_iff (X Y : Matrix (Fin n) (Fin n) K) (hY : InInverseChart Y) :
    inverseCoord X Y = 0 ↔ X = 0 := by
  constructor
  · intro h
    have hh := congrArg (fun A ↦ A * Y) h
    simpa only [inverseCoord, Matrix.mul_assoc, Matrix.nonsing_inv_mul Y hY.isUnit,
      Matrix.mul_one, Matrix.zero_mul] using hh
  · rintro rfl
    exact Matrix.zero_mul _

/-- The inverse-chart coordinate transformation induced by a shear. -/
@[expose] def shearCoord (S V : Matrix (Fin n) (Fin n) K) := V * (1 + S * V)⁻¹

/-- Coordinate transport agrees with the action on frames on the original inverse chart. -/
theorem inverseCoord_shear (X Y S : Matrix (Fin n) (Fin n) K) (hY : InInverseChart Y) :
    inverseCoord X (Y + S * X) = shearCoord S (inverseCoord X Y) := by
  have hf : Y + S * X = (1 + S * (X * Y⁻¹)) * Y := by
    simp only [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul Y hY.isUnit, Matrix.mul_one]
  simp only [inverseCoord, shearCoord, hf, Matrix.mul_inv_rev, Matrix.mul_assoc]

/-- A trace-zero shear preserves the finite-chart trace equation exactly. -/
theorem trace_shear (U S : Matrix (Fin n) (Fin n) K) (hS : S.trace = 0) :
    (U + S).trace = U.trace := by rw [Matrix.trace_add, hS, add_zero]

/-- The trace of the inverse changes by `tr S`, on the overlap with both inverse domains. -/
theorem trace_inverse_shearCoord (V S : Matrix (Fin n) (Fin n) K)
    (hV : V.det ≠ 0) (hA : (1 + S * V).det ≠ 0) :
    (shearCoord S V)⁻¹.trace = V⁻¹.trace + S.trace := by
  rw [shearCoord, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ hA.isUnit,
    Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv V hV.isUnit,
    Matrix.mul_one, Matrix.trace_add]

private theorem adjugate_eq_det_smul_inv (A : Matrix (Fin n) (Fin n) K) (hA : A.det ≠ 0) :
    A.adjugate = A.det • A⁻¹ := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv, smul_smul, mul_inv_cancel₀ hA, one_smul]

/-- On the finite/inverse overlap the two defining equations differ by `det V`. -/
theorem enm1_eq_det_mul_trace_inv (V : Matrix (Fin n) (Fin n) K) (hV : V.det ≠ 0) :
    FKNRealDescent.enm1 V = V.det * V⁻¹.trace := by
  rw [FKNRealDescent.enm1, adjugate_eq_det_smul_inv V hV, Matrix.trace_smul,
    smul_eq_mul]

/-- The exact shear formula, valid also for singular `V`. Only the chart denominator
must be nonzero; no cancellation of `det V` is used. -/
theorem enm1_shearCoord (V S : Matrix (Fin n) (Fin n) K)
    (hA : (1 + S * V).det ≠ 0) :
    FKNRealDescent.enm1 (shearCoord S V) =
      (FKNRealDescent.enm1 V + V.det * S.trace) / (1 + S * V).det := by
  let A := 1 + S * V
  have hi : A⁻¹.adjugate = A.det⁻¹ • A := by
    rw [adjugate_eq_det_smul_inv A⁻¹
      ((Matrix.isUnit_nonsing_inv_det A hA.isUnit).ne_zero),
      Matrix.det_nonsing_inv, Ring.inverse_eq_inv,
      Matrix.nonsing_inv_nonsing_inv A hA.isUnit]
  change (V * A⁻¹).adjugate.trace = _
  rw [Matrix.adjugate_mul_distrib, hi, Matrix.smul_mul, Matrix.trace_smul]
  have he : (A * V.adjugate).trace = FKNRealDescent.enm1 V + V.det * S.trace := by
    simp only [A, Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_adjugate,
      Matrix.mul_smul, Matrix.mul_one, Matrix.trace_add, Matrix.trace_smul,
      smul_eq_mul, FKNRealDescent.enm1]
  rw [he]
  exact (div_eq_mul_inv _ _).trans (mul_comm _ _ ) |>.symm

/-- For a trace-free shear, inverse-chart local equations differ by the nonzero
factor `det (I + S V)`. This proves the unit relation requested in Astra L5 / M4. -/
theorem enm1_traceFree_shear (V S : Matrix (Fin n) (Fin n) K)
    (hS : S.trace = 0) (hA : (1 + S * V).det ≠ 0) :
    FKNRealDescent.enm1 (shearCoord S V) =
      FKNRealDescent.enm1 V / (1 + S * V).det := by
  rw [enm1_shearCoord V S hA, hS, mul_zero, add_zero]

/-- The homogeneous frame equation extending the finite-chart trace equation. -/
@[expose] def traceSection (X Y : Matrix (Fin n) (Fin n) K) : K :=
  (X.adjugate * Y).trace

/-- Finite-chart normalization of the homogeneous frame equation. -/
theorem traceSection_finite (X Y : Matrix (Fin n) (Fin n) K) (hX : InFiniteChart X) :
    traceSection X Y = X.det * (finiteCoord X Y).trace := by
  rw [traceSection, adjugate_eq_det_smul_inv X hX, Matrix.smul_mul, Matrix.trace_smul,
    smul_eq_mul, Matrix.trace_mul_comm]
  rfl

/-- Inverse-chart normalization, including at every singular `X` in that chart. -/
theorem traceSection_inverse (X Y : Matrix (Fin n) (Fin n) K) (hY : InInverseChart Y) :
    traceSection X Y = Y.det * FKNRealDescent.enm1 (inverseCoord X Y) := by
  have hx : X = inverseCoord X Y * Y := by
    simp only [inverseCoord, Matrix.mul_assoc, Matrix.nonsing_inv_mul Y hY.isUnit,
      Matrix.mul_one]
  unfold traceSection
  conv_lhs => rw [hx]
  rw [Matrix.adjugate_mul_distrib, Matrix.trace_mul_comm,
    ← Matrix.mul_assoc Y, Matrix.mul_adjugate, Matrix.smul_mul, Matrix.one_mul,
    Matrix.trace_smul, smul_eq_mul]
  rfl

/-- The frame equation changes by `det X * tr S` under a shear. This is a polynomial
identity on all frames, so no invertibility hypothesis is needed. -/
theorem traceSection_shear (X Y S : Matrix (Fin n) (Fin n) K) :
    traceSection X (Y + S * X) = traceSection X Y + X.det * S.trace := by
  unfold traceSection
  rw [Matrix.mul_add, Matrix.trace_add]
  congr 1
  rw [Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_adjugate,
    Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]

/-- Trace-free shears preserve the entire homogeneous frame equation. -/
theorem traceSection_traceFree_shear (X Y S : Matrix (Fin n) (Fin n) K)
    (hS : S.trace = 0) : traceSection X (Y + S * X) = traceSection X Y := by
  rw [traceSection_shear, hS, mul_zero, add_zero]

/-- Inverse coordinates are independent of an invertible change of frame basis. -/
theorem inverseCoord_reframe (X Y P : Matrix (Fin n) (Fin n) K) (hP : P.det ≠ 0) :
    inverseCoord (X * P) (Y * P) = inverseCoord X Y := by
  unfold inverseCoord
  rw [Matrix.mul_inv_rev]
  calc
    X * P * (P⁻¹ * Y⁻¹) = X * (P * P⁻¹) * Y⁻¹ := by simp only [Matrix.mul_assoc]
    _ = X * Y⁻¹ := by rw [Matrix.mul_nonsing_inv P hP.isUnit, Matrix.mul_one]

/-- Finite coordinates are likewise independent of a change of frame basis. -/
theorem finiteCoord_reframe (X Y P : Matrix (Fin n) (Fin n) K) (hP : P.det ≠ 0) :
    finiteCoord (X * P) (Y * P) = finiteCoord X Y := inverseCoord_reframe Y X P hP

/-- The homogeneous trace section transforms by the determinant character of the frame.
In particular its zero locus is independent of any invertible choice of frame basis. -/
theorem traceSection_reframe (X Y P : Matrix (Fin n) (Fin n) K) :
    traceSection (X * P) (Y * P) = P.det * traceSection X Y := by
  unfold traceSection
  rw [Matrix.adjugate_mul_distrib]
  have he : P.adjugate * X.adjugate * (Y * P) =
      P.adjugate * (X.adjugate * Y) * P := by simp only [Matrix.mul_assoc]
  rw [he, Matrix.trace_mul_cycle, Matrix.mul_adjugate, Matrix.smul_mul,
    Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]

/-- The symmetric tensor used to adjust trace on the kernel of a restriction map.
It is twice the conventionally normalized product `α ⊙ β`. -/
@[expose] def traceAdjuster (α β : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  vecMulVec α β + vecMulVec β α

/-- The trace-adjustment tensor is symmetric, with trace `2 (α · β)`. -/
theorem traceAdjuster_properties (α β : Fin n → K) :
    (traceAdjuster α β).IsSymm ∧ (traceAdjuster α β).trace = 2 * (α ⬝ᵥ β) := by
  constructor
  · ext i j
    simp only [traceAdjuster, Matrix.transpose_apply, Matrix.add_apply, vecMulVec_apply]
    ring
  · simp only [traceAdjuster, Matrix.trace_add, Matrix.trace_vecMulVec]
    rw [dotProduct_comm β α]
    ring

/-- Its bilinear form vanishes on the hyperplane annihilated by `α`, even if `α`
is isotropic. This is the trace-adjustment step of the missing covering argument. -/
theorem traceAdjuster_restrict_zero (α β u v : Fin n → K)
    (hu : α ⬝ᵥ u = 0) (hv : α ⬝ᵥ v = 0) :
    u ⬝ᵥ (traceAdjuster α β *ᵥ v) = 0 := by
  simp [traceAdjuster, Matrix.add_mulVec, Matrix.vecMulVec_mulVec,
    dotProduct_smul, dotProduct_comm u α, hu, hv]

/-- The coefficient order test is monotone in its threshold. -/
theorem orderAtLeast_mono (f : Matrix (Fin n) (Fin n) K → K)
    (B : Matrix (Fin n) (Fin n) K) {j k : ℕ} (hjk : j ≤ k)
    (h : orderAtLeast f B k) : orderAtLeast f B j := by
  intro W
  obtain ⟨p, hp, hc⟩ := h W
  exact ⟨p, hp, fun i hi ↦ hc i (lt_of_lt_of_le hi hjk)⟩

/-- Inverse congruence on tangent matrices is a linear equivalence whenever the
chart denominator is invertible. This construction acts on all matrices. -/
@[expose] def inverseCongruence (A : Matrix (Fin n) (Fin n) K) (hA : A.det ≠ 0) :
    Matrix (Fin n) (Fin n) K ≃ₗ[K] Matrix (Fin n) (Fin n) K where
  toFun W := A⁻¹ᵀ * W * A⁻¹
  invFun W := Aᵀ * W * A
  left_inv W := by
    have ht : Aᵀ * A⁻¹ᵀ = 1 := by
      rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul A hA.isUnit, Matrix.transpose_one]
    calc
      Aᵀ * (A⁻¹ᵀ * W * A⁻¹) * A = (Aᵀ * A⁻¹ᵀ) * W * (A⁻¹ * A) := by
        simp only [Matrix.mul_assoc]
      _ = W := by rw [ht, Matrix.nonsing_inv_mul A hA.isUnit, Matrix.one_mul, Matrix.mul_one]
  right_inv W := by
    have ht : A⁻¹ᵀ * Aᵀ = 1 := by
      rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv A hA.isUnit, Matrix.transpose_one]
    calc
      A⁻¹ᵀ * (Aᵀ * W * A) * A⁻¹ = (A⁻¹ᵀ * Aᵀ) * W * (A * A⁻¹) := by
        simp only [Matrix.mul_assoc]
      _ = W := by rw [ht, Matrix.mul_nonsing_inv A hA.isUnit, Matrix.one_mul, Matrix.mul_one]
  map_add' W Z := by simp only [Matrix.mul_add, Matrix.add_mul]
  map_smul' c W := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

/-- Inverse congruence preserves symmetric tangent matrices. -/
theorem inverseCongruence_isSymm (A : Matrix (Fin n) (Fin n) K) (hA : A.det ≠ 0)
    (W : Matrix (Fin n) (Fin n) K) (hW : W.IsSymm) : (inverseCongruence A hA W).IsSymm := by
  change (A⁻¹ᵀ * W * A⁻¹)ᵀ = A⁻¹ᵀ * W * A⁻¹
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hW.eq, Matrix.mul_assoc]

/-- The explicit linear part of the shear in symmetric coordinates. -/
@[expose] def shearLinearEquiv (S B : Matrix (Fin n) (Fin n) K)
    (hA : (1 + S * B).det ≠ 0) := inverseCongruence (1 + S * B) hA

/-- This congruence equals the linear expression obtained by the inverse product rule. -/
theorem shearLinearEquiv_formula (S B W : Matrix (Fin n) (Fin n) K)
    (hS : S.IsSymm) (hB : B.IsSymm) (hA : (1 + S * B).det ≠ 0) :
    shearLinearEquiv S B hA W =
      W * (1 + S * B)⁻¹ - shearCoord S B * S * W * (1 + S * B)⁻¹ := by
  let A := 1 + S * B
  have ht : Aᵀ = 1 + B * S := by
    simp only [A, Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_mul, hS.eq, hB.eq]
  have hc : Aᵀ * B = B * A := by
    rw [ht]
    simp only [A, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_assoc]
  have hk : Aᵀ * (B * A⁻¹ * S) = B * S := by
    calc
      Aᵀ * (B * A⁻¹ * S) = (Aᵀ * B) * A⁻¹ * S := by simp only [Matrix.mul_assoc]
      _ = B * S := by
        rw [hc, Matrix.mul_assoc B A, Matrix.mul_nonsing_inv A hA.isUnit, Matrix.mul_one]
  have hi : A⁻¹ᵀ = 1 - B * A⁻¹ * S := by
    rw [Matrix.transpose_nonsing_inv]
    apply Matrix.inv_eq_right_inv
    rw [Matrix.mul_sub, Matrix.mul_one, hk, ht]
    abel
  change A⁻¹ᵀ * W * A⁻¹ = _
  rw [hi, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul]
  rfl

/-- The coefficient-one equation of `C(V) (I + S V) = V` characterizes the
linear part. Thus the linear equivalence above is tied to the actual chart map. -/
theorem shearLinearEquiv_tangent_equation (S B W : Matrix (Fin n) (Fin n) K)
    (hS : S.IsSymm) (hB : B.IsSymm) (hA : (1 + S * B).det ≠ 0) :
    shearLinearEquiv S B hA W * (1 + S * B) + shearCoord S B * S * W = W := by
  rw [shearLinearEquiv_formula S B W hS hB hA, Matrix.sub_mul]
  simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hA.isUnit, Matrix.mul_one]
  abel

/-- There is only one solution of the first-order chart equation. -/
theorem shearLinearEquiv_tangent_unique (S B W D : Matrix (Fin n) (Fin n) K)
    (hS : S.IsSymm) (hB : B.IsSymm) (hA : (1 + S * B).det ≠ 0)
    (hD : D * (1 + S * B) + shearCoord S B * S * W = W) :
    D = shearLinearEquiv S B hA W := by
  have he : D * (1 + S * B) = shearLinearEquiv S B hA W * (1 + S * B) :=
    add_right_cancel (hD.trans (shearLinearEquiv_tangent_equation S B W hS hB hA).symm)
  have hh := congrArg (fun M ↦ M * (1 + S * B)⁻¹) he
  simpa only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hA.isUnit, Matrix.mul_one] using hh

variable [Infinite K]

/-- Polynomial line representatives are unique over an infinite field. -/
theorem RepresentsLine.unique {f : Matrix (Fin n) (Fin n) K → K}
    {B W : Matrix (Fin n) (Fin n) K} {p q : K[X]}
    (hp : RepresentsLine f B W p) (hq : RepresentsLine f B W q) : p = q :=
  Polynomial.funext fun t ↦ (hp t).trans (hq t).symm

/-- Homogeneity reverses the coefficients when base point and direction are exchanged. -/
theorem enm1Line_reflect (B W : Matrix (Fin n) (Fin n) K) :
    enm1Line B W = (enm1Line W B).reflect (n - 1) := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.finite_singleton (0 : K)).infinite_compl.mono
  intro t ht
  have ht0 : t ≠ 0 := ht
  let : Invertible (t⁻¹) := invertibleOfNonzero (inv_ne_zero ht0)
  have hr := Polynomial.eval₂_reflect_mul_pow (RingHom.id K) (t⁻¹)
    (n - 1) (enm1Line W B) (enm1Line_natDegree W B)
  have hr' : ((enm1Line W B).reflect (n - 1)).eval t * (t⁻¹) ^ (n - 1) =
      (enm1Line W B).eval t⁻¹ := by
    simpa only [Polynomial.eval₂_id, invOf_eq_inv, inv_inv] using hr
  apply mul_right_cancel₀ (pow_ne_zero _ (inv_ne_zero ht0))
  rw [hr', enm1Line_eval, enm1Line_eval, mul_comm, ← enm1_smul]
  congr 1
  simp [smul_add, smul_smul, ht0, add_comm]

/-- The degree `n - 2` coefficient is the existing exact directional derivative. -/
theorem enm1Line_coeff_pred (hn : 2 ≤ n) (B W : Matrix (Fin n) (Fin n) K) :
    (enm1Line B W).coeff (n - 2) = FKNRealDescent.deriv_tr_adj W B := by
  rw [enm1Line_reflect, Polynomial.coeff_reflect,
    Polynomial.revAt_le (show n - 2 ≤ n - 1 by omega)]
  have he : n - 1 - (n - 2) = 1 := by omega
  rw [he]
  rfl

omit [Infinite K] in
/-- The coefficient definition of order is equivalent to divisibility by `X ^ k`. -/
theorem orderAtLeast_iff_dvd (f : Matrix (Fin n) (Fin n) K → K)
    (B : Matrix (Fin n) (Fin n) K) (k : ℕ) :
    orderAtLeast f B k ↔
      ∀ W, ∃ p : K[X], RepresentsLine f B W p ∧ X ^ k ∣ p := by
  simp only [orderAtLeast, Polynomial.X_pow_dvd_iff]

/-- Multiplication by a function with polynomial line restrictions and nonzero value
preserves order. This is the local unit step of Astra L5, for polynomial line germs. -/
theorem orderAtLeast_mul_unit_iff (f u : Matrix (Fin n) (Fin n) K → K)
    (B : Matrix (Fin n) (Fin n) K) (k : ℕ)
    (hf : PolynomialOnLines f B) (hu : PolynomialOnLines u B) (huB : u B ≠ 0) :
    orderAtLeast (fun A ↦ u A * f A) B k ↔ orderAtLeast f B k := by
  simp only [orderAtLeast_iff_dvd]
  constructor
  · intro h W
    obtain ⟨p, hp⟩ := hf W
    obtain ⟨q, hq⟩ := hu W
    obtain ⟨r, hr, hd⟩ := h W
    have hqp : RepresentsLine (fun A ↦ u A * f A) B W (q * p) := by
      intro t
      simp only [eval_mul, hq t, hp t]
    rw [hr.unique hqp] at hd
    refine ⟨p, hp, Polynomial.prime_X.pow_dvd_of_dvd_mul_left k ?_ hd⟩
    rw [Polynomial.X_dvd_iff, coeff_zero_eq_eval_zero, hq 0]
    simpa using huB
  · intro h W
    obtain ⟨p, hp, hd⟩ := h W
    obtain ⟨q, hq⟩ := hu W
    refine ⟨q * p, ?_, dvd_mul_of_dvd_right hd q⟩
    intro t
    simp only [eval_mul, hq t, hp t]

/-- A concrete localization relation for polynomial line germs: after multiplication
by two factors nonzero at the point the equations agree. The factors are required to
have polynomial line restrictions, not merely to have a nonzero point value. -/
@[expose] def SameLocalEquation (f g : Matrix (Fin n) (Fin n) K → K)
    (B : Matrix (Fin n) (Fin n) K) : Prop :=
  ∃ u v : Matrix (Fin n) (Fin n) K → K,
    PolynomialOnLines u B ∧ PolynomialOnLines v B ∧ u B ≠ 0 ∧ v B ≠ 0 ∧
      ∀ A, u A * f A = v A * g A

/-- Order is independent of the representative of a polynomial local equation. -/
theorem SameLocalEquation.orderAtLeast_iff
    {f g : Matrix (Fin n) (Fin n) K → K} {B : Matrix (Fin n) (Fin n) K}
    (h : SameLocalEquation f g B) (hf : PolynomialOnLines f B)
    (hg : PolynomialOnLines g B) (k : ℕ) : orderAtLeast f B k ↔ orderAtLeast g B k := by
  obtain ⟨u, v, hu, hv, huB, hvB, he⟩ := h
  have heq : (fun A ↦ u A * f A) = (fun A ↦ v A * g A) := funext he
  calc
    orderAtLeast f B k ↔ orderAtLeast (fun A ↦ u A * f A) B k :=
      (orderAtLeast_mul_unit_iff f u B k hf hu huB).symm
    _ ↔ orderAtLeast (fun A ↦ v A * g A) B k := by rw [heq]
    _ ↔ orderAtLeast g B k := orderAtLeast_mul_unit_iff g v B k hg hv hvB

omit [Infinite K] in
/-- Trace restricted to an affine line, as an actual polynomial. -/
theorem trace_representsLine (B W : Matrix (Fin n) (Fin n) K) :
    RepresentsLine Matrix.trace B W (C B.trace + C W.trace * X) := by
  intro t
  simp only [eval_add, eval_C, eval_mul, eval_X, Matrix.trace_add, Matrix.trace_smul,
    smul_eq_mul]
  ring

omit [Infinite K] in
/-- The trace equation has polynomial restrictions on every line. -/
theorem trace_polynomialOnLines (B : Matrix (Fin n) (Fin n) K) :
    PolynomialOnLines Matrix.trace B := by
  intro W
  exact ⟨_, trace_representsLine B W⟩

omit [Infinite K] in
/-- Order at least one of the finite-chart equation is exactly membership in it. -/
theorem trace_orderAtLeast_one_iff (B : Matrix (Fin n) (Fin n) K) :
    orderAtLeast Matrix.trace B 1 ↔ B.trace = 0 := by
  constructor
  · intro h
    obtain ⟨p, hp, hc⟩ := h 0
    have hh := hc 0 (by omega)
    simpa only [coeff_zero_eq_eval_zero, hp 0, zero_smul, add_zero] using hh
  · intro h W
    refine ⟨_, trace_representsLine B W, ?_⟩
    intro j hj
    have : j = 0 := by omega
    subst j
    simp [h]

/-- Every point on the finite trace hypersurface has order exactly one. The direction
`single i i 1` is symmetric, so this also witnesses exact order within symmetric matrices. -/
theorem trace_not_orderAtLeast_two (hn : 1 ≤ n) (B : Matrix (Fin n) (Fin n) K) :
    ¬ orderAtLeast Matrix.trace B 2 := by
  intro h
  let i : Fin n := ⟨0, hn⟩
  obtain ⟨p, hp, hc⟩ := h (Matrix.single i i 1)
  have he := hp.unique (trace_representsLine B (Matrix.single i i 1))
  have hh := hc 1 (by omega)
  rw [he] at hh
  simp at hh

/-- No finite-chart point has the high order used to characterize infinity for `n ≥ 3`. -/
theorem finiteChart_no_highOrder (hn : 3 ≤ n) (B : Matrix (Fin n) (Fin n) K) :
    ¬ orderAtLeast Matrix.trace B (n - 1) := by
  intro h
  exact trace_not_orderAtLeast_two (by omega) B
    (orderAtLeast_mono Matrix.trace B (by omega : 2 ≤ n - 1) h)

omit [Infinite K] in
/-- A bijective linear coordinate change preserves the order test. This includes the
linear part of an invertible chart change, but does not assert rational invariance. -/
theorem orderAtLeast_linearEquiv (f : Matrix (Fin n) (Fin n) K → K)
    (A : Matrix (Fin n) (Fin n) K ≃ₗ[K] Matrix (Fin n) (Fin n) K)
    (B : Matrix (Fin n) (Fin n) K) (k : ℕ) :
    orderAtLeast (fun V ↦ f (A V)) B k ↔ orderAtLeast f (A B) k := by
  constructor
  · intro h W
    obtain ⟨D, rfl⟩ := A.surjective W
    obtain ⟨p, hp, hc⟩ := h D
    refine ⟨p, ?_, hc⟩
    intro t
    simpa only [map_add, map_smul] using hp t
  · intro h W
    obtain ⟨p, hp, hc⟩ := h (A W)
    refine ⟨p, ?_, hc⟩
    intro t
    simpa only [map_add, map_smul] using hp t

omit [Infinite K] in
/-- Translation of a base point preserves the coefficient formulation of order. -/
theorem orderAtLeast_translate (f : Matrix (Fin n) (Fin n) K → K)
    (B : Matrix (Fin n) (Fin n) K) (k : ℕ) :
    orderAtLeast (fun V ↦ f (B + V)) 0 k ↔ orderAtLeast f B k := by
  simp only [orderAtLeast, RepresentsLine, zero_add]

omit [Infinite K] in
/-- In particular, the actual shear's linear part preserves order at its image point.
The nonlinear rational coordinate-invariance theorem remains separate. -/
theorem orderAtLeast_shear_linearPart (f : Matrix (Fin n) (Fin n) K → K)
    (S B : Matrix (Fin n) (Fin n) K) (hA : (1 + S * B).det ≠ 0) (k : ℕ) :
    orderAtLeast (fun W ↦ f (shearCoord S B + shearLinearEquiv S B hA W)) 0 k ↔
      orderAtLeast f (shearCoord S B) k := by
  have h := orderAtLeast_linearEquiv (fun V ↦ f (shearCoord S B + V))
    (shearLinearEquiv S B hA) 0 k
  simpa only [map_zero, orderAtLeast_translate] using h

section CharacteristicZero

variable [CharZero K]

/-- The inverse-chart equation has order exactly `n - 1` at zero. -/
theorem enm1_not_orderAtLeast_n_zero (hn : 1 ≤ n) :
    ¬ orderAtLeast (FKNRealDescent.enm1 (K := K)) (0 : Matrix (Fin n) (Fin n) K) n := by
  intro h
  obtain ⟨p, hp, hc⟩ := h 1
  have he := hp.unique (enm1Line_eval 0 1)
  have hh := hc (n - 1) (by omega)
  rw [he, enm1Line_zero] at hh
  simp only [coeff_C_mul, coeff_X_pow_self, mul_one, FKNRealDescent.enm1,
    Matrix.adjugate_one, Matrix.trace_one, Fintype.card_fin] at hh
  exact (Nat.cast_ne_zero.mpr (by omega : n ≠ 0)) hh

/-- Among symmetric matrices in the inverse chart, only zero has order at least
`n - 1`. This closes the inverse-chart multiplicity step of Astra L5, not chart coverage. -/
theorem Linfty_unique_highOrder_inverseChart (hn : 3 ≤ n)
    (B : Matrix (Fin n) (Fin n) K) (hB : B.IsSymm) :
    orderAtLeast FKNRealDescent.enm1 B (n - 1) ↔ B = 0 := by
  constructor
  · intro h
    apply FKNRealDescent.directional_deriv_enm1_zero_imp_zero hn B hB
    intro W _
    obtain ⟨p, hp, hc⟩ := h W
    have he := hp.unique (enm1Line_eval B W)
    have hh := hc (n - 2) (by omega)
    rw [he, enm1Line_coeff_pred (by omega)] at hh
    exact hh
  · rintro rfl
    exact enm1_orderAtLeast_zero

/-- A nonzero symmetric inverse-chart point fails the high-order test. -/
theorem enm1_not_highOrder_of_ne_zero (hn : 3 ≤ n)
    (B : Matrix (Fin n) (Fin n) K) (hB : B.IsSymm) (hne : B ≠ 0) :
    ¬ orderAtLeast FKNRealDescent.enm1 B (n - 1) := by
  exact fun h ↦ hne ((Linfty_unique_highOrder_inverseChart hn B hB).mp h)

/-- In any valid trace-preserving sheared inverse chart of a Lagrangian frame,
the frame equation is preserved and high order occurs exactly at `X = 0`.
The shear is explicit input; existence for every frame is not asserted here. -/
theorem Linfty_unique_highOrder (hn : 3 ≤ n) (X Y S : Matrix (Fin n) (Fin n) K)
    (hF : IsLagrangianFrame X Y) (hS : S.IsSymm) (ht : S.trace = 0)
    (hY : InInverseChart (Y + S * X)) :
    traceSection X (Y + S * X) = traceSection X Y ∧
      (orderAtLeast FKNRealDescent.enm1 (inverseCoord X (Y + S * X)) (n - 1) ↔ X = 0) := by
  refine ⟨traceSection_traceFree_shear X Y S ht, ?_⟩
  exact (Linfty_unique_highOrder_inverseChart hn _
    (inverseCoord_isSymm X (Y + S * X) (shear_preserves_frame X Y S hF hS).1 hY)).trans
      (inverseCoord_zero_iff X (Y + S * X) hY)

/-- An explicit invertible trace-free symmetric direction when `n ≥ 2`. -/
@[expose] def traceFreeDiagonal (i : Fin n) : Matrix (Fin n) (Fin n) K :=
  Matrix.diagonal (fun j ↦ 1 - (n : K) * (Pi.single i (1 : K) : Fin n → K) j)

omit [Infinite K] [CharZero K] in
/-- Trace and symmetry of the diagonal direction, without a dimension restriction. -/
theorem traceFreeDiagonal_properties (i : Fin n) :
    (traceFreeDiagonal (K := K) i).IsSymm ∧ (traceFreeDiagonal (K := K) i).trace = 0 := by
  constructor
  · exact Matrix.isSymm_diagonal _
  · simp [traceFreeDiagonal, Finset.sum_sub_distrib, ← Finset.mul_sum]

omit [Infinite K] in
/-- In dimension at least two this direction is invertible in every characteristic-zero field. -/
theorem traceFreeDiagonal_det_ne_zero (hn : 2 ≤ n) (i : Fin n) :
    (traceFreeDiagonal (K := K) i).det ≠ 0 := by
  rw [traceFreeDiagonal, Matrix.det_diagonal]
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  by_cases h : j = i
  · subst j
    simp only [Pi.single_eq_same, mul_one]
    exact sub_ne_zero.mpr (by exact_mod_cast (show (1 : ℤ) ≠ (n : ℤ) by omega))
  · simp [Pi.single_eq_of_ne h]

/-- Every finite-chart frame admits a trace-free symmetric shear into the inverse chart.
This is the finite-chart case of the requested covering theorem, with no isotropy needed. -/
theorem exists_traceFree_shear_into_inverseChart_of_finiteChart (hn : 2 ≤ n)
    (X Y : Matrix (Fin n) (Fin n) K) (hX : InFiniteChart X) :
    ∃ S : Matrix (Fin n) (Fin n) K, S.IsSymm ∧ S.trace = 0 ∧ InInverseChart (Y + S * X) := by
  let i : Fin n := ⟨0, by omega⟩
  let D := traceFreeDiagonal (K := K) i
  have hd : (D * X).det ≠ 0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero (traceFreeDiagonal_det_ne_zero hn i) hX
  let p : K[X] := ((Polynomial.X : K[X]) • (D * X).map C + Y.map C).det
  have hc : p.coeff n = (D * X).det := by
    simpa only [p, Fintype.card_fin] using Polynomial.coeff_det_X_add_C_card (D * X) Y
  have hp : p ≠ 0 := by
    intro hz
    apply hd
    rw [← hc, hz, coeff_zero]
  have hex : ∃ t : K, p.eval t ≠ 0 := by
    by_contra! h
    apply hp
    exact Polynomial.funext fun t ↦ by simpa only [eval_zero] using h t
  obtain ⟨t, ht⟩ := hex
  refine ⟨t • D, (traceFreeDiagonal_properties i).1.smul t, ?_, ?_⟩
  · rw [Matrix.trace_smul, (traceFreeDiagonal_properties i).2, smul_zero]
  · have he : p.eval t = (Y + (t • D) * X).det := by
      have hm := (Polynomial.evalRingHom t).map_det
        ((Polynomial.X : K[X]) • (D * X).map C + Y.map C)
      change p.eval t =
        (((Polynomial.X : K[X]) • (D * X).map C + Y.map C).map
          (Polynomial.evalRingHom t)).det at hm
      rw [hm]
      congr 1
      rw [Matrix.smul_mul]
      ext a b
      change (Polynomial.X * C ((D * X) a b) + C (Y a b)).eval t =
        Y a b + t * (D * X) a b
      rw [eval_add, eval_mul, eval_X, eval_C, eval_C, add_comm]
    exact fun hz ↦ ht (he.trans hz)

omit [Infinite K] [CharZero K] in
/-- An inverse-chart frame already admits the zero shear. -/
theorem exists_traceFree_shear_into_inverseChart_of_inverseChart
    (X Y : Matrix (Fin n) (Fin n) K) (hY : InInverseChart Y) :
    ∃ S : Matrix (Fin n) (Fin n) K, S.IsSymm ∧ S.trace = 0 ∧ InInverseChart (Y + S * X) := by
  exact ⟨0, Matrix.isSymm_zero, by simp, by simpa using hY⟩

omit [Infinite K] in
/-- Any trace can be prescribed by a symmetric form vanishing on the hyperplane
annihilated by a nonzero covector. No nonisotropy hypothesis on that covector is needed.
This closes the trace-adjustment substep identified explicitly in Astra M4. -/
theorem exists_trace_adjustment_on_hyperplane (α : Fin n → K) (hα : α ≠ 0) (c : K) :
    ∃ R : Matrix (Fin n) (Fin n) K, R.IsSymm ∧ R.trace = c ∧
      ∀ u v : Fin n → K, α ⬝ᵥ u = 0 → α ⬝ᵥ v = 0 → u ⬝ᵥ (R *ᵥ v) = 0 := by
  have hex : ∃ i, α i ≠ 0 := by
    by_contra! h
    exact hα (funext h)
  obtain ⟨i, hi⟩ := hex
  let β : Fin n → K := Pi.single i 1
  let A := traceAdjuster α β
  have ht : A.trace = 2 * α i := by
    simpa only [A, β, dotProduct_single_one] using (traceAdjuster_properties α β).2
  have hA : A.trace ≠ 0 := by
    rw [ht]
    exact mul_ne_zero (by norm_num) hi
  refine ⟨(c / A.trace) • A, (traceAdjuster_properties α β).1.smul _, ?_, ?_⟩
  · rw [Matrix.trace_smul, smul_eq_mul, div_mul_cancel₀ c hA]
  · intro u v hu hv
    rw [Matrix.smul_mulVec, dotProduct_smul, traceAdjuster_restrict_zero α β u v hu hv,
      smul_zero]

end CharacteristicZero

end
end IntegrableSystems.HeavenlyLattice.FKNLagrangianCharts
