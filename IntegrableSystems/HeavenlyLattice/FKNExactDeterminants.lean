module

public import Mathlib
public import IntegrableSystems.HeavenlyLattice.FKNRank10Certificate

public section

/-!
# Exact signed determinants of the two F5 integer minors

This module completes the exact-determinant part of Tier-1 package **F5**,
Astra 6.3 finding **M9**, step 4. It uses the existing literal matrices from
`FKNRank10Certificate`, whose entries are those in
`scripts/cas/fkn5d/results/f5_rank10_minors.json`.

Kernel-reduction benchmark on Lean v4.36.0, changing only the two matrix-product
proofs in otherwise identical 203-line modules: `of_decide_eq_true rfl` built in
8.2 seconds, versus 6.7 seconds for `by decide +kernel` (Lake leaf timings on a
shared host, excluding governor waits). The latter is retained below.

## Main theorems and exact scope

* `M_plus_det`: the determinant of the existing positive-chirality matrix is
  exactly `4809263859892224` in the integers.
* `M_minus_det`: the determinant of the existing negative-chirality matrix is
  exactly `-4809263859892224` in the integers.
* `M_plus_transpose_det`, `M_minus_transpose_det`: the same signed values hold
  for the selected-output matrices in the producer script's column convention.
* `M_plus_rat_det`, `M_minus_rat_det`: the same exact values hold after casting
  the matrices to the rationals.

The certificate is an integer elimination, with no determinant expansion over
permutations. First reorder the positive matrix's rows as
`4, 0, 3, 6, 9, 1, 7, 2, 8, 5`. This permutation is odd. Left multiplication
by the lower triangular matrix `elimination` gives `upper`, an upper triangular
matrix. The multiplier has determinant four. Thus determinant multiplicativity
and the product of the ten diagonal entries determine the original determinant,
including its sign. Writing the reordered rows as `R_i`, the two nontrivial
new rows are `R_1 + 2 R_4` and `-2 R_0 - 2 R_1 - 2 R_4 + 2 R_6`.
The other eight rows are unchanged. These formulas explain both the integer
scaling and the two diagonal entries equal to two in the multiplier.

The other chirality changes precisely rows 1, 2 and 3 by a
factor of minus one, which is checked as a second integer matrix product.

All certificate entries are explicit integers. Products are checked by kernel
reduction, and triangularity is checked at every pair of finite indices. The
matrices are certificates to be verified, not definitions of determinants or
hypotheses asserting the desired answers.

This closes the exact signed numerical claim in **M9** and the corresponding
finite matrix calculation mentioned in **L7**. As in the imported module, the
identification of these literal matrices with the geometric third-order
half-Weyl map remains outside this file. No curvature derivation, existence
part of the third-order law, or analytic bridge is claimed here.
-/

namespace IntegrableSystems.HeavenlyLattice.FKNExactDeterminants

open Matrix FKNRank10Certificate

/-- Row permutation exposing the four interacting pivot rows, as seven swaps. -/
@[expose] def rowPerm : Equiv.Perm (Fin 10) :=
  Equiv.swap 0 1 * Equiv.swap 0 5 * Equiv.swap 0 9 * Equiv.swap 0 4 *
    Equiv.swap 2 7 * Equiv.swap 2 6 * Equiv.swap 2 3

/-- The row order used by the elimination certificate, checked independently. -/
theorem rowPerm_apply :
    (fun i ↦ rowPerm i) = (![4, 0, 3, 6, 9, 1, 7, 2, 8, 5] : Fin 10 → Fin 10) := by
  exact of_decide_eq_true rfl

/-- Seven transpositions give an odd row permutation. -/
theorem rowPerm_sign : Equiv.Perm.sign rowPerm = -1 := by
  norm_num [rowPerm, Equiv.Perm.sign_swap']

/-- Integer row operations; rows 4 and 6 are scaled by two to avoid fractions. -/
@[expose] def elimination : Matrix (Fin 10) (Fin 10) ℤ :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 2, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     -2, -2, 0, 0, -2, 0, 2, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

/-- The resulting upper triangular matrix, with all pivots retained with signs. -/
@[expose] def upper : Matrix (Fin 10) (Fin 10) ℤ :=
  !![-16, 16, 0, 0, 16, 0, 0, 0, 0, 0;
     0, -32, 0, 0, 16, 0, 16, 0, 0, 0;
     0, 0, 48, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, -48, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, -48, 0, -48, 0, 0, 0;
     0, 0, 0, 0, 0, 48, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 64, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, -48, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, -48, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, -48]

/-- Every entry of the integer elimination identity is checked by the kernel. -/
theorem elimination_mul_permuted_plus :
    elimination * M_plus.submatrix rowPerm id = upper := by
  decide +kernel

/-- Entries above the diagonal of the row multiplier vanish. -/
theorem elimination_lower : elimination.IsLowerTriangular := by
  decide +kernel

/-- Entries below the diagonal of the resulting matrix vanish. -/
theorem upper_triangular : upper.IsUpperTriangular := by
  decide +kernel

/-- The row multiplier has diagonal product four. -/
theorem elimination_det : elimination.det = 4 := by
  rw [Matrix.det_of_isLowerTriangular elimination elimination_lower]
  norm_num [elimination, Fin.prod_univ_succ]

/-- Signed diagonal product of the upper triangular result. -/
theorem upper_det : upper.det = -19237055439568896 := by
  rw [Matrix.det_of_isUpperTriangular upper_triangular]
  norm_num [upper, Fin.prod_univ_succ]

/-- The reordered positive minor has the opposite determinant. -/
theorem permuted_plus_det :
    (M_plus.submatrix rowPerm id).det = -M_plus.det := by
  rw [Matrix.det_permute, rowPerm_sign]
  simp

/-- Exact positive-chirality determinant in the original JSON row ordering. -/
theorem M_plus_det : M_plus.det = (4809263859892224 : ℤ) := by
  have h := congrArg Matrix.det elimination_mul_permuted_plus
  rw [Matrix.det_mul, elimination_det, permuted_plus_det, upper_det] at h
  omega

/-- Changing chirality reverses exactly the three indicated rows. -/
@[expose] def chiralityChange : Matrix (Fin 10) (Fin 10) ℤ :=
  Matrix.diagonal ![1, -1, -1, -1, 1, 1, 1, 1, 1, 1]

/-- Kernel-checked relationship between the two existing literal matrices. -/
theorem chiralityChange_mul_plus : chiralityChange * M_plus = M_minus := by
  decide +kernel

/-- Three row sign changes reverse the determinant. -/
theorem chiralityChange_det : chiralityChange.det = -1 := by
  rw [chiralityChange, Matrix.det_diagonal]
  norm_num [Fin.prod_univ_succ]

/-- The negative-chirality minor has the opposite signed determinant. -/
theorem M_minus_det_eq_neg : M_minus.det = -M_plus.det := by
  rw [← chiralityChange_mul_plus, Matrix.det_mul, chiralityChange_det, neg_one_mul]

/-- Exact negative-chirality determinant in the original JSON row ordering. -/
theorem M_minus_det : M_minus.det = (-4809263859892224 : ℤ) := by
  rw [M_minus_det_eq_neg, M_plus_det]

/-- Both signs of the F5 certificate, with no additional hypotheses. -/
theorem exact_determinants :
    M_plus.det = (4809263859892224 : ℤ) ∧
      M_minus.det = (-4809263859892224 : ℤ) :=
  ⟨M_plus_det, M_minus_det⟩

/-- Determinant in the producer's selected-output column convention, positive sign. -/
theorem M_plus_transpose_det : M_plus.transpose.det = (4809263859892224 : ℤ) := by
  rw [Matrix.det_transpose, M_plus_det]

/-- Determinant in the producer's selected-output column convention, negative sign. -/
theorem M_minus_transpose_det : M_minus.transpose.det = (-4809263859892224 : ℤ) := by
  rw [Matrix.det_transpose, M_minus_det]

/-- The same exact positive signed value after extension of scalars to the rationals. -/
theorem M_plus_rat_det :
    (M_plus.map (Int.cast : ℤ → ℚ)).det = (4809263859892224 : ℚ) := by
  rw [← Int.cast_det, M_plus_det]
  norm_num

/-- The same exact negative signed value after extension of scalars to the rationals. -/
theorem M_minus_rat_det :
    (M_minus.map (Int.cast : ℤ → ℚ)).det = (-4809263859892224 : ℚ) := by
  rw [← Int.cast_det, M_minus_det]
  norm_num

/-- The positive selected-output matrix has the exact rational determinant as well. -/
theorem M_plus_rat_transpose_det :
    (M_plus.map (Int.cast : ℤ → ℚ)).transpose.det = (4809263859892224 : ℚ) := by
  rw [Matrix.det_transpose, M_plus_rat_det]

/-- The negative selected-output matrix has the exact rational determinant as well. -/
theorem M_minus_rat_transpose_det :
    (M_minus.map (Int.cast : ℤ → ℚ)).transpose.det = (-4809263859892224 : ℚ) := by
  rw [Matrix.det_transpose, M_minus_rat_det]

/-- Absolute determinant of the positive minor, now deduced from its exact signed value. -/
theorem M_plus_abs_det : |M_plus.det| = (4809263859892224 : ℤ) := by
  rw [M_plus_det]
  norm_num

/-- Absolute determinant of the negative minor has the same positive value. -/
theorem M_minus_abs_det : |M_minus.det| = (4809263859892224 : ℤ) := by
  rw [M_minus_det]
  norm_num

/-- Both selected minors have equal absolute determinant. -/
theorem abs_determinants_eq : |M_plus.det| = |M_minus.det| := by
  rw [M_plus_abs_det, M_minus_abs_det]

end IntegrableSystems.HeavenlyLattice.FKNExactDeterminants
