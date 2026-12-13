module

public import Mathlib

public section

/-!
# Integer rank certificate for the four-dimensional third-order uniqueness test

This module certifies the integer linear algebra in Astra 6.3 finding **M9**, step 4.
The data are copied literally from `scripts/cas/fkn5d/results/f5_rank10_minors.json`,
produced by `scripts/cas/fkn5d/f5_rank10_cert.py`. No external computation is trusted
by the proofs below.

The script stacks the third-order half-Weyl tests for the ten cubic jets
`tr (K adj U)`, with symmetric matrix units `K` in upper-triangular lexicographic
order. The selected zero-based output positions are
`0, 9, 10, 11, 13, 14, 18, 20, 23, 46`. Its stored matrix is the transpose of the
selected-output matrix (the ten cubic jets index rows). Transposition preserves
rank, so these certificates provide the rank input for uniqueness on the span
of the cubic minors, for each chirality.

## Main results and precise scope

* `M_plus_mul_A_plus`, `M_minus_mul_A_minus`: the literal integer matrices times
  their supplied adjugate candidates equal respectively `4809263859892224 • 1`
  and `(-4809263859892224) • 1`, by kernel computation.
* `M_plus_det_ne_zero`, `M_minus_det_ne_zero`: both integer determinants are
  nonzero, deduced from determinant multiplicativity and the nonzero scalar.
* `M_plus_rank`, `M_minus_rank`, `M_plus_rat_rank`, `M_minus_rat_rank`: rank ten
  over the integers and the rationals. These close the linear-algebra part of M9.
* `M_plus_mulVec_injective`, `M_minus_mulVec_injective` and their rational
  variants: injectivity, hence uniqueness of coefficient vectors with the same
  ten matrix outputs; `M_plus_rat_unique`, `M_minus_rat_unique` state this directly.
* `M_plus_selected_outputs_unique`, `M_minus_selected_outputs_unique`: the same
  uniqueness for the transposes, matching the script's selected-output convention.

The link between the literal matrix and the geometric map is the computation in
that script, as described in M9; it is **not** formalized here. In particular this
module does not formalize curvature, quartic-completion independence, or the
existence part of the third-order law, and makes no claim about arbitrary cubics.
The JSON reports exact determinants with the displayed signs. Only their
nonvanishing, not those exact determinant values, is proved here.

Kernel-check benchmark on Lean v4.36.0: one profiled rebuild per method, with
identical data and the same two product statements. `of_decide_eq_true rfl`
took 9.3 s for the module (2.78 s tactic execution, 1.76 s type checking);
`by decide +kernel` took 16 s (0.00938 s tactic execution, 9.46 s type checking).
The module times are Lake's reported leaf build times, excluding governor waits
and preflight; these are shared-host measurements. The faster `rfl` method is
retained below, with profiling disabled. Both methods use only kernel reduction.
-/

namespace IntegrableSystems.HeavenlyLattice.FKNRank10Certificate

open Matrix

/-- The positive-chirality integer pivot minor, with cubic jets indexing rows. -/
@[expose] def M_plus : Matrix (Fin 10) (Fin 10) ℤ :=
  !![0, -32, 0, 0, 16, 0, 16, 0, 0, 0;
     0, 0, 0, 0, 0, 48, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, -48, 0, 0;
     0, 0, 48, 0, 0, 0, 0, 0, 0, 0;
     -16, 16, 0, 0, 16, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, -48;
     0, 0, 0, -48, 0, 0, 0, 0, 0, 0;
     -16, 0, 0, 0, 0, 0, 16, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, -48, 0;
     0, 16, 0, 0, -32, 0, -32, 0, 0, 0]

/-- The negative-chirality integer pivot minor in the same ordering. -/
@[expose] def M_minus : Matrix (Fin 10) (Fin 10) ℤ :=
  !![0, -32, 0, 0, 16, 0, 16, 0, 0, 0;
     0, 0, 0, 0, 0, -48, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 48, 0, 0;
     0, 0, -48, 0, 0, 0, 0, 0, 0, 0;
     -16, 16, 0, 0, 16, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, -48;
     0, 0, 0, -48, 0, 0, 0, 0, 0, 0;
     -16, 0, 0, 0, 0, 0, 16, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, -48, 0;
     0, 16, 0, 0, -32, 0, -32, 0, 0, 0]

/-- The supplied positive-chirality adjugate candidate, copied entry for entry. -/
@[expose] def A_plus : Matrix (Fin 10) (Fin 10) ℤ :=
  !![-150289495621632, 0, 0, 0, -150289495621632, 0, 0, -150289495621632, 0, -150289495621632;
     -200385994162176, 0, 0, 0, 0, 0, 0, 0, 0, -100192997081088;
     0, 0, 0, 100192997081088, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, -100192997081088, 0, 0, 0;
     50096498540544, 0, 0, 0, 150289495621632, 0, 0, -150289495621632, 0, -50096498540544;
     0, 100192997081088, 0, 0, 0, 0, 0, 0, 0, 0;
     -150289495621632, 0, 0, 0, -150289495621632, 0, 0, 150289495621632, 0, -150289495621632;
     0, 0, -100192997081088, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, -100192997081088, 0;
     0, 0, 0, 0, 0, -100192997081088, 0, 0, 0, 0]

/-- The supplied negative-chirality adjugate candidate, copied entry for entry. -/
@[expose] def A_minus : Matrix (Fin 10) (Fin 10) ℤ :=
  !![150289495621632, 0, 0, 0, 150289495621632, 0, 0, 150289495621632, 0, 150289495621632;
     200385994162176, 0, 0, 0, 0, 0, 0, 0, 0, 100192997081088;
     0, 0, 0, 100192997081088, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 100192997081088, 0, 0, 0;
     -50096498540544, 0, 0, 0, -150289495621632, 0, 0, 150289495621632, 0, 50096498540544;
     0, 100192997081088, 0, 0, 0, 0, 0, 0, 0, 0;
     150289495621632, 0, 0, 0, 150289495621632, 0, 0, -150289495621632, 0, 150289495621632;
     0, 0, -100192997081088, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 100192997081088, 0;
     0, 0, 0, 0, 0, 100192997081088, 0, 0, 0, 0]

/-- Kernel-checked positive-chirality scaled right-inverse certificate. -/
theorem M_plus_mul_A_plus :
    M_plus * A_plus = (4809263859892224 : ℤ) • (1 : Matrix (Fin 10) (Fin 10) ℤ) := by
  exact of_decide_eq_true rfl

/-- Kernel-checked negative-chirality scaled right-inverse certificate. -/
theorem M_minus_mul_A_minus :
    M_minus * A_minus = (-4809263859892224 : ℤ) • (1 : Matrix (Fin 10) (Fin 10) ℤ) := by
  exact of_decide_eq_true rfl

/-- A nonzero scalar right-inverse certificate forces a nonzero determinant. -/
private theorem det_ne_zero_of_certificate
    (M A : Matrix (Fin 10) (Fin 10) ℤ) (c : ℤ) (hc : c ≠ 0)
    (h : M * A = c • 1) : M.det ≠ 0 := by
  have hd := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one] at hd
  intro hz
  apply pow_ne_zero (Fintype.card (Fin 10)) hc
  rw [← hd, hz, zero_mul]

/-- The positive-chirality integer minor has nonzero determinant. -/
theorem M_plus_det_ne_zero : M_plus.det ≠ 0 :=
  det_ne_zero_of_certificate M_plus A_plus 4809263859892224 (by decide)
    M_plus_mul_A_plus

/-- The negative-chirality integer minor has nonzero determinant. -/
theorem M_minus_det_ne_zero : M_minus.det ≠ 0 :=
  det_ne_zero_of_certificate M_minus A_minus (-4809263859892224) (by decide)
    M_minus_mul_A_minus

/-- Rank ten over the integers, for the positive chirality. -/
theorem M_plus_rank : Matrix.rank M_plus = 10 := by
  simpa using Matrix.rank_of_det_ne_zero M_plus_det_ne_zero

/-- Rank ten over the integers, for the negative chirality. -/
theorem M_minus_rank : Matrix.rank M_minus = 10 := by
  simpa using Matrix.rank_of_det_ne_zero M_minus_det_ne_zero

/-- Casting to the rationals preserves the nonzero positive determinant. -/
theorem M_plus_rat_det_ne_zero : (M_plus.map (Int.cast : ℤ → ℚ)).det ≠ 0 := by
  rw [← Int.cast_det]
  exact_mod_cast M_plus_det_ne_zero

/-- Casting to the rationals preserves the nonzero negative determinant. -/
theorem M_minus_rat_det_ne_zero : (M_minus.map (Int.cast : ℤ → ℚ)).det ≠ 0 := by
  rw [← Int.cast_det]
  exact_mod_cast M_minus_det_ne_zero

/-- Rank ten over the rationals, for the positive chirality. -/
theorem M_plus_rat_rank : Matrix.rank (M_plus.map (Int.cast : ℤ → ℚ)) = 10 := by
  simpa using Matrix.rank_of_det_ne_zero M_plus_rat_det_ne_zero

/-- Rank ten over the rationals, for the negative chirality. -/
theorem M_minus_rat_rank : Matrix.rank (M_minus.map (Int.cast : ℤ → ℚ)) = 10 := by
  simpa using Matrix.rank_of_det_ne_zero M_minus_rat_det_ne_zero

/-- The integer positive matrix separates all ten-component coefficient vectors. -/
theorem M_plus_mulVec_injective : Function.Injective M_plus.mulVec :=
  Matrix.mulVec_injective_of_det_ne_zero M_plus_det_ne_zero

/-- The integer negative matrix separates all ten-component coefficient vectors. -/
theorem M_minus_mulVec_injective : Function.Injective M_minus.mulVec :=
  Matrix.mulVec_injective_of_det_ne_zero M_minus_det_ne_zero

/-- The rational positive matrix separates all ten-component coefficient vectors. -/
theorem M_plus_rat_mulVec_injective :
    Function.Injective (M_plus.map (Int.cast : ℤ → ℚ)).mulVec :=
  Matrix.mulVec_injective_of_det_ne_zero M_plus_rat_det_ne_zero

/-- The rational negative matrix separates all ten-component coefficient vectors. -/
theorem M_minus_rat_mulVec_injective :
    Function.Injective (M_minus.map (Int.cast : ℤ → ℚ)).mulVec :=
  Matrix.mulVec_injective_of_det_ne_zero M_minus_rat_det_ne_zero

/-- Equal positive-chirality rational matrix outputs force equal coefficients. -/
theorem M_plus_rat_unique (x y : Fin 10 → ℚ)
    (h : (M_plus.map (Int.cast : ℤ → ℚ)).mulVec x =
      (M_plus.map (Int.cast : ℤ → ℚ)).mulVec y) : x = y :=
  M_plus_rat_mulVec_injective h

/-- Equal negative-chirality rational matrix outputs force equal coefficients. -/
theorem M_minus_rat_unique (x y : Fin 10 → ℚ)
    (h : (M_minus.map (Int.cast : ℤ → ℚ)).mulVec x =
      (M_minus.map (Int.cast : ℤ → ℚ)).mulVec y) : x = y :=
  M_minus_rat_mulVec_injective h

/-- The positive selected-output map, transposed back to the script's column convention,
is injective over the rationals. -/
theorem M_plus_rat_transpose_mulVec_injective :
    Function.Injective (M_plus.map (Int.cast : ℤ → ℚ)).transpose.mulVec := by
  apply Matrix.mulVec_injective_of_det_ne_zero
  simpa only [Matrix.det_transpose] using M_plus_rat_det_ne_zero

/-- The negative selected-output map is also injective in the column convention. -/
theorem M_minus_rat_transpose_mulVec_injective :
    Function.Injective (M_minus.map (Int.cast : ℤ → ℚ)).transpose.mulVec := by
  apply Matrix.mulVec_injective_of_det_ne_zero
  simpa only [Matrix.det_transpose] using M_minus_rat_det_ne_zero

/-- Positive selected test outputs determine the rational cubic-minor coefficient vector. -/
theorem M_plus_selected_outputs_unique (x y : Fin 10 → ℚ)
    (h : (M_plus.map (Int.cast : ℤ → ℚ)).transpose.mulVec x =
      (M_plus.map (Int.cast : ℤ → ℚ)).transpose.mulVec y) : x = y :=
  M_plus_rat_transpose_mulVec_injective h

/-- Negative selected test outputs determine the rational cubic-minor coefficient vector. -/
theorem M_minus_selected_outputs_unique (x y : Fin 10 → ℚ)
    (h : (M_minus.map (Int.cast : ℤ → ℚ)).transpose.mulVec x =
      (M_minus.map (Int.cast : ℤ → ℚ)).transpose.mulVec y) : x = y :=
  M_minus_rat_transpose_mulVec_injective h

end IntegrableSystems.HeavenlyLattice.FKNRank10Certificate
