module

public import Mathlib
public import IntegrableSystems.HeavenlyLattice.FKNLagrangianCharts

/-!
# Global trace-free inverse charts for Lagrangian frames

* `exists_traceFree_shear_into_inverseChart`: over an infinite characteristic-zero
  field, every full-rank Lagrangian frame in dimension `n ≥ 2` admits a symmetric
  trace-zero shear with invertible second projection. Both original projections
  may be singular. This closes the trace-orbit chart-covering part of Astra L5/M4.
* `inverseChart_of_restriction_zero`: a symmetric restriction-zero correction
  preserves inverse-chart transversality of an isotropic frame. Together with a
  rank-normal-form construction of an unrestricted shear and the hyperplane trace
  adjuster, this proves covering without any nonisotropy assumption on `range X`.
* `pulledBackTraceSection_eq`: the frame section in the inverse chart pulled back
  by the shear equals `det A * enm1 V`, on every matrix in that chart. Thus the
  equation is identified by an explicit nonzero constant unit, including singular
  first projections; no overlap cancellation or density argument is used.
* `Linfty_unique_global`: for `n ≥ 3`, every Lagrangian frame has such a chart,
  and its explicitly identified frame-section equation has order at least `n-1`
  exactly when `X = 0`. This closes the remaining covering prerequisite for the
  chartwise trace-orbit uniqueness of Astra L5.

Scope: order is precisely the imported polynomial-on-lines order test (on all
matrix directions). The one remaining coordinate-order gap is invariance under
full nonlinear rational chart changes. Intrinsic scheme multiplicity and the
identification with the projective closure are not asserted by these statements.

The unrestricted-shear proof below adapts the rank-normal-form argument in
Mathlib's `LinearAlgebra/SymplecticGroup.lean` (the corresponding helper there is
private). All hypotheses here are ordinary isotropy, rank, and field hypotheses.
-/

public section

namespace IntegrableSystems.HeavenlyLattice.FKNLagrangianChartsGlobal

open Matrix Polynomial FKNLagrangianCharts

noncomputable section

variable {n : ℕ} {K : Type*} [Field K]

/-- Full column rank of the stacked frame excludes a nonzero common kernel vector. -/
theorem common_kernel_eq_zero (X Y : Matrix (Fin n) (Fin n) K)
    (hF : IsLagrangianFrame X Y) (c : Fin n → K)
    (hX : X *ᵥ c = 0) (hY : Y *ᵥ c = 0) : c = 0 := by
  have hs : Function.Surjective (Matrix.fromRows X Y).vecMul :=
    Matrix.vecMul_surjective_iff_rank_eq_card.mpr (by simpa using hF.2)
  apply dotProduct_eq_zero
  intro v
  obtain ⟨w, rfl⟩ := hs v
  rw [dotProduct_comm, ← Matrix.dotProduct_mulVec, Matrix.fromRows_mulVec, hX, hY]
  simp

/-- An unrestricted symmetric shear exists from isotropy and the common-kernel
condition alone. Rank normal form prescribes a nondegenerate form on `range C`.
This construction works over every field, including finite fields. -/
theorem exists_symmetric_shear_of_common_kernel_eq_zero
    {A C : Matrix (Fin n) (Fin n) K} (hker : ∀ (x : Fin n → K), (A • x = 0) → (C • x = 0) → x = 0)
    (hsymm : Aᵀ * C = Cᵀ * A) :
    ∃ (X : Matrix (Fin n) (Fin n) K), X.IsSymm ∧ IsUnit (A + X * C) := by
  -- `C` is transformed into `P = fromBlocks 1 0 0 0` by invertible matrices `V` and `U`.
  rcases exists_rank_normal_form C with ⟨V, U, s, hV, hU, heq⟩
  set P := V * C * U with P_def; set Q := Vᵀ⁻¹ * A * U with Q_def
  set f := fun (x : Matrix (Fin n) (Fin n) K) ↦ x.submatrix s.symm s.symm
  have hf (x) : f x = x.submatrix s.symm s.symm := rfl
  have f_unit {x} : IsUnit x → IsUnit (f x) := (isUnit_submatrix_equiv ..).2
  have f_mul (x y) : f (x * y) = f x * f y := submatrix_mul _ _ _ _ _ s.symm.bijective
  have _ : Invertible V := hV.invertible
  have _ : Invertible U := hU.invertible
  have _ : Invertible (f Vᵀ) := (f_unit (V.isUnit_transpose.2 hV)).invertible
  -- The hypothesis that the only vector annihilated by both matrices is 0, holds for `P` and `Q`.
  have con1 (x : Fin C.rank ⊕ Fin (Fintype.card (Fin n) - C.rank) → K)
      (heq1 : (f Q) • x = 0) (heq2 : (f P) • x = 0) : x = 0 := by
    refine (f_unit hU).smul_left_cancel.1 ?_
    rw [f_mul, f_mul, mul_assoc, mul_smul, IsUnit.smul_eq_zero, mul_smul, hf,
      smul_eq_mulVec, submatrix_mulVec_equiv, Equiv.symm_symm] at heq1 heq2
    · rw [Equiv.comp_symm_eq, Pi.zero_comp] at heq1 heq2
      exact s.surjective.injective_comp_right <| by simpa using hker _ heq1 heq2
    · exact f_unit hV
    · exact f_unit <| isUnit_nonsing_inv_iff.2 <| V.isUnit_transpose.2 hV
  -- The symmetry relation also holds for `P` and `Q`.
  have con2 : Qᵀ * P = Pᵀ * Q := by
    simp only [P_def, mul_assoc, transpose_mul, transpose_nonsing_inv, transpose_transpose, Q_def,
      inv_mul_cancel_left_of_invertible, mul_inv_cancel_left_of_invertible]
    rw [← mul_assoc Aᵀ, hsymm, mul_assoc]
  replace con2 : (f Q).toBlocks₁₁ᵀ = (f Q).toBlocks₁₁ ∧ (f Q).toBlocks₁₂ = 0 := by
    apply_fun reindex s s at con2
    rw [reindex_apply, reindex_apply, ← hf, ← hf, f_mul, f_mul Pᵀ, heq, hf,
      ← transpose_submatrix, ← hf Q, ← (f Q).fromBlocks_toBlocks, hf (_)ᵀ, hf
      ((fromBlocks 1 0 0 0).submatrix _ _)] at con2
    simp [fromBlocks_transpose, fromBlocks_multiply] at con2; tauto
  -- The lower-right block of `Q` is invertible.
  have con3 : IsUnit (f Q).toBlocks₂₂ := by
    refine mulVec_injective_iff_isUnit.1 ?_
    rw [← coe_mulVecLin, ← LinearMap.ker_eq_bot]
    refine ker_mulVecLin_eq_bot_iff.2 fun x hx ↦ Sum.elim_injective' <|
      (con1 _ ?_ ?_).trans Sum.elim_zero_zero.symm
    · rw [← (f Q).fromBlocks_toBlocks]; simp [hx, con2.2, fromBlocks_mulVec]
    · simp [hf, heq, fromBlocks_mulVec]
  set Y : Matrix (Fin C.rank ⊕ Fin (Fintype.card (Fin n) - C.rank)) (Fin C.rank ⊕
    Fin (Fintype.card (Fin n) - C.rank)) K := fromBlocks (1 - (f Q).toBlocks₁₁) 0 0 0 with Y_def
  have hY_symm : Y.IsSymm := by
    rw [Y_def, isSymm_fromBlocks_iff]
    exact ⟨IsSymm.sub isSymm_one con2.1, by simp⟩
  -- We now take `X = Vᵀ * Y * V` and this gives the desired matrix `X.submatrix s s`.
  set X := (f Vᵀ) * Y * (f V) with X_def
  refine ⟨X.submatrix s s, IsSymm.submatrix ?_ s, (isUnit_submatrix_equiv s.symm s.symm).1 ?_⟩
  · simp_rw [X_def, Matrix.IsSymm, transpose_mul, hY_symm.eq, hf, transpose_submatrix,
      transpose_transpose, mul_assoc]
  · have heq' : f (A + X.submatrix s s * C) = (f Vᵀ) * (f Q + Y * (f P)) * f (U⁻¹) := by
      simp_rw [hf, submatrix_add, Pi.add_apply, Q_def, P_def, ← hf, f_mul, hf, mul_add, ← mul_assoc,
        ← inv_submatrix_equiv, add_mul, mul_assoc _ (U.submatrix _ _), mul_inv_of_invertible]
      simp [X_def]; rfl
    rw [← hf, heq', IsUnit.mul_iff, IsUnit.mul_iff]
    refine ⟨⟨isUnit_of_invertible _, ?_⟩, ?_⟩
    · nth_rw 1 [Y_def, heq, ← (f Q).fromBlocks_toBlocks, con2.2]
      simpa [hf, fromBlocks_multiply, fromBlocks_add]
    · exact f_unit <| isUnit_nonsing_inv_iff.2 hU

/-- An unrestricted symmetric shear for every Lagrangian frame, without any
assumption that either projection is invertible. -/
theorem exists_symmetric_shear_into_inverseChart (X Y : Matrix (Fin n) (Fin n) K)
    (hF : IsLagrangianFrame X Y) :
    ∃ S : Matrix (Fin n) (Fin n) K, S.IsSymm ∧ InInverseChart (Y + S * X) := by
  have hs : Yᵀ * X = Xᵀ * Y := by
    simpa only [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose] using hF.1
  obtain ⟨S, hS, hu⟩ := exists_symmetric_shear_of_common_kernel_eq_zero
    (A := Y) (C := X) (fun c hy hx ↦ common_kernel_eq_zero X Y hF c hx hy) hs
  exact ⟨S, hS, (Matrix.isUnit_iff_isUnit_det _).mp hu |>.ne_zero⟩

/-- A vanishing bilinear restriction is equivalent to a zero pullback matrix.
This implication needs no symmetry or nondegeneracy of the standard dot product
restricted to `range X`. -/
theorem restriction_matrix_zero (X R : Matrix (Fin n) (Fin n) K)
    (h : ∀ c d : Fin n → K, (X *ᵥ c) ⬝ᵥ (R *ᵥ (X *ᵥ d)) = 0) :
    Xᵀ * R * X = 0 := by
  have hz (c d : Fin n → K) : c ⬝ᵥ ((Xᵀ * R * X) *ᵥ d) = 0 := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_transpose_mulVec, dotProduct_comm]
    exact h c d
  ext i j
  simpa only [single_one_dotProduct, Matrix.mulVec_single_one, Matrix.col_apply,
    Matrix.zero_apply] using
    hz (Pi.single i 1) (Pi.single j 1)

/-- Corrections vanishing on `range X × range X` preserve inverse-chart
transversality. Isotropy and an invertible second projection suffice; no condition
on `rank X`, and no definiteness, is required. -/
theorem inverseChart_of_restriction_zero (X A R : Matrix (Fin n) (Fin n) K)
    (hF : (Xᵀ * A).IsSymm) (hA : InInverseChart A)
    (hR : Xᵀ * R * X = 0) : InInverseChart (A + R * X) := by
  have hB : (X * A⁻¹).IsSymm := inverseCoord_isSymm X A hF hA
  have hz : X * A⁻¹ * R * X = 0 := by
    calc
      X * A⁻¹ * R * X = (X * A⁻¹)ᵀ * R * X := by rw [hB.eq]
      _ = A⁻¹ᵀ * (Xᵀ * R * X) := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 0 := by rw [hR, Matrix.mul_zero]
  have hr : R * X * A⁻¹ * R * X = 0 := by
    simpa only [Matrix.mul_assoc, Matrix.mul_zero] using congrArg (R * ·) hz
  have hi : (1 - R * X * A⁻¹) * (A + R * X) = A := by
    calc
      (1 - R * X * A⁻¹) * (A + R * X) =
          A + R * X - (R * X * A⁻¹ * A + R * X * A⁻¹ * R * X) := by noncomm_ring
      _ = A := by
        rw [Matrix.mul_assoc (R * X), Matrix.nonsing_inv_mul A hA.isUnit,
          Matrix.mul_one, hr, add_zero]
        abel
  have hd := congrArg Matrix.det hi
  rw [Matrix.det_mul] at hd
  intro hzero
  exact hA (by rw [hzero, mul_zero] at hd; exact hd.symm)

section CharacteristicZero

variable [Infinite K] [CharZero K]

/-- Every Lagrangian frame admits a trace-free symmetric shear into the inverse
chart, including frames whose two projections are both singular (Astra L5/M4).
Only full column rank and the usual Lagrangian symmetry are required. -/
theorem exists_traceFree_shear_into_inverseChart (hn : 2 ≤ n)
    (X Y : Matrix (Fin n) (Fin n) K) (hF : IsLagrangianFrame X Y) :
    ∃ S : Matrix (Fin n) (Fin n) K, S.IsSymm ∧ S.trace = 0 ∧
      InInverseChart (Y + S * X) := by
  by_cases hX : InFiniteChart X
  · exact exists_traceFree_shear_into_inverseChart_of_finiteChart hn X Y hX
  obtain ⟨S₀, hS₀, hA⟩ := exists_symmetric_shear_into_inverseChart X Y hF
  obtain ⟨α, hα, hαX⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr
    (show Xᵀ.det = 0 by rw [Matrix.det_transpose]; exact not_ne_iff.mp hX)
  obtain ⟨R, hR, htR, hv⟩ := exists_trace_adjustment_on_hyperplane α hα (-S₀.trace)
  have horth (c : Fin n → K) : α ⬝ᵥ (X *ᵥ c) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hαX, zero_dotProduct]
  have hz : Xᵀ * R * X = 0 :=
    restriction_matrix_zero X R (fun c d ↦ hv _ _ (horth c) (horth d))
  refine ⟨S₀ + R, hS₀.add hR, ?_, ?_⟩
  · rw [Matrix.trace_add, htR, add_neg_cancel]
  · have hh := inverseChart_of_restriction_zero X (Y + S₀ * X) R
      (shear_preserves_frame X Y S₀ hF hS₀).1 hA hz
    simpa only [Matrix.add_mul, add_assoc] using hh

end CharacteristicZero

/-- The original frame section written in the inverse chart after a shear.
`A` is a fixed invertible frame basis, so this is a polynomial in `V`. -/
@[expose] def pulledBackTraceSection (S A V : Matrix (Fin n) (Fin n) K) : K :=
  traceSection (V * A) (A - S * (V * A))

/-- Exact identification of the pulled-back equation with the adjugate trace,
by the constant unit `det A`. It holds on all matrices, including singular `V`. -/
theorem pulledBackTraceSection_eq (S A V : Matrix (Fin n) (Fin n) K)
    (ht : S.trace = 0) (hA : InInverseChart A) :
    pulledBackTraceSection S A V = A.det * FKNRealDescent.enm1 V := by
  have ht' : (-S).trace = 0 := by rw [Matrix.trace_neg, ht, neg_zero]
  have he := traceSection_traceFree_shear (V * A) A (-S) ht'
  change traceSection (V * A) (A - S * (V * A)) = _
  rw [show A - S * (V * A) = A + (-S) * (V * A) by rw [Matrix.neg_mul, sub_eq_add_neg],
    he, traceSection_inverse (V * A) A hA]
  congr 2
  change V * A * A⁻¹ = V
  rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv A hA.isUnit, Matrix.mul_one]

/-- The coordinates in this chart reconstruct the original frame exactly. -/
theorem sheared_inverseChart_reconstruct (X Y S : Matrix (Fin n) (Fin n) K)
    (hA : InInverseChart (Y + S * X)) :
    inverseCoord X (Y + S * X) * (Y + S * X) = X ∧
      (Y + S * X) - S * X = Y := by
  constructor
  · change X * (Y + S * X)⁻¹ * (Y + S * X) = X
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hA.isUnit, Matrix.mul_one]
  · abel

variable [Infinite K]

/-- The exact unit identification also identifies the polynomial line-order test. -/
theorem pulledBackTraceSection_orderAtLeast_iff (S A B : Matrix (Fin n) (Fin n) K)
    (ht : S.trace = 0) (hA : InInverseChart A) (k : ℕ) :
    orderAtLeast (pulledBackTraceSection S A) B k ↔
      orderAtLeast FKNRealDescent.enm1 B k := by
  have he : pulledBackTraceSection S A = fun V ↦ A.det * FKNRealDescent.enm1 V :=
    funext (fun V ↦ pulledBackTraceSection_eq S A V ht hA)
  rw [he]
  apply orderAtLeast_mul_unit_iff
  · exact enm1_polynomialOnLines B
  · intro W
    exact ⟨Polynomial.C A.det, fun _ ↦ Polynomial.eval_C⟩
  · exact hA

variable [CharZero K]

/-- Global chartwise uniqueness of infinity for the trace frame section.
The exhibited local equation is the original frame section pulled back by the
actual shear, with its constant unit factor identified explicitly. The threshold
requires `n ≥ 3`; for `n = 2`, order one does not characterize infinity. -/
theorem Linfty_unique_global (hn : 3 ≤ n)
    (X Y : Matrix (Fin n) (Fin n) K) (hF : IsLagrangianFrame X Y) :
    ∃ S : Matrix (Fin n) (Fin n) K, S.IsSymm ∧ S.trace = 0 ∧
      InInverseChart (Y + S * X) ∧
      traceSection X (Y + S * X) = traceSection X Y ∧
      (∀ V, pulledBackTraceSection S (Y + S * X) V =
        (Y + S * X).det * FKNRealDescent.enm1 V) ∧
      (orderAtLeast (pulledBackTraceSection S (Y + S * X))
        (inverseCoord X (Y + S * X)) (n - 1) ↔ X = 0) := by
  obtain ⟨S, hS, ht, hA⟩ := exists_traceFree_shear_into_inverseChart (by omega) X Y hF
  obtain ⟨he, ho⟩ := Linfty_unique_highOrder hn X Y S hF hS ht hA
  exact ⟨S, hS, ht, hA, he, fun V ↦ pulledBackTraceSection_eq S _ V ht hA,
    (pulledBackTraceSection_orderAtLeast_iff S _ _ ht hA (n - 1)).trans ho⟩

end
end IntegrableSystems.HeavenlyLattice.FKNLagrangianChartsGlobal
