module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.Tactic

/-!
# Cayley determinants and Sylvester reduction

The algebraic identities used in Lemmas 3 and 6 of the FKN draft. The Cayley and
Sylvester identities hold over arbitrary commutative rings, including in dimension zero.
The inverse-chart and quadratic coefficient formulas use a field; only the latter
requires characteristic zero. No symmetry hypothesis on the matrices is needed.
-/

public section

noncomputable section

namespace IntegrableSystems.HeavenlyLattice.FKNCayleySylvester

open Matrix Polynomial

variable {K : Type*} {n m : ℕ}

section Ring

variable [CommRing K]

/-- The generating polynomial for the elementary symmetric principal minor sums. -/
def minorPoly (U : Matrix (Fin n) (Fin n) K) : K[X] :=
  det (1 + (X : K[X]) • U.map C)

/-- The sum of the principal minors of size `k`, defined by its generating coefficient. -/
def elemSymmMinor (k : ℕ) (U : Matrix (Fin n) (Fin n) K) : K :=
  (minorPoly U).coeff k

/-- The odd part of the determinant pencil, with the linear parameter factored out. -/
def cayleyPoly (n : ℕ) (c : K) (U : Matrix (Fin n) (Fin n) K) : K :=
  ∑ r ∈ Finset.range ((n + 1) / 2), c ^ r * elemSymmMinor (2 * r + 1) U

/-- The coefficient definition agrees with the sum of principal minors. -/
theorem elemSymmMinor_eq_sum (k : ℕ) (U : Matrix (Fin n) (Fin n) K) :
    elemSymmMinor k U = ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      (U.submatrix (Subtype.val : s → Fin n) (Subtype.val : s → Fin n)).det :=
  Matrix.coeff_det_one_add_X_smul_eq_sum_minors U k

/-- Substitution in the determinant pencil commutes with taking the determinant. -/
lemma minorPoly_eval (U : Matrix (Fin n) (Fin n) K) (t : K) :
    (minorPoly U).eval t = det (1 + t • U) := by
  rw [minorPoly, ← coe_evalRingHom, RingHom.map_det, RingHom.mapMatrix_apply]
  congr 1
  apply Matrix.ext
  intro i j
  change eval t ((1 + (X : K[X]) • U.map C) i j) = _
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.map_apply, Matrix.smul_apply,
    smul_eq_mul, eval_add, eval_mul, eval_X, eval_C]
  split_ifs <;> simp

lemma minorPoly_natDegree (U : Matrix (Fin n) (Fin n) K) :
    (minorPoly U).natDegree ≤ n := by
  simpa [minorPoly, add_comm] using natDegree_det_X_add_C_le U 1

/-- Taking the odd part of a finite power sum. -/
private lemma odd_sum (a : ℕ → K) (t : K) (N : ℕ) :
    (∑ k ∈ Finset.range N, a k * t ^ k) -
      (∑ k ∈ Finset.range N, a k * (-t) ^ k) =
        2 * t * ∑ r ∈ Finset.range (N / 2), (t ^ 2) ^ r * a (2 * r + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    simp only [Finset.sum_range_succ]
    by_cases h : N % 2 = 0
    · have hN : N = 2 * (N / 2) := by omega
      have hdiv : (N + 1) / 2 = N / 2 := by omega
      rw [hdiv]
      have hp : (-t) ^ N = t ^ N := by rw [hN, pow_mul, neg_sq, ← pow_mul]
      rw [hp]
      linear_combination ih
    · have hN : N = 2 * (N / 2) + 1 := by omega
      have hdiv : (N + 1) / 2 = N / 2 + 1 := by omega
      rw [hdiv, Finset.sum_range_succ]
      have hp : (-t) ^ N = -(t ^ N) := by
        rw [hN, pow_add, pow_mul, neg_sq, pow_one, pow_add, pow_mul, pow_one]
        ring
      rw [hp]
      have ht : t ^ N = (t ^ 2) ^ (N / 2) * t := by
        conv_lhs => rw [hN]
        rw [pow_add, pow_mul, pow_one]
      rw [← hN, ht]
      linear_combination ih

/-- The odd determinant pencil is `2λ` times the Cayley polynomial. -/
theorem cayley_det_identity (lam : K) (U : Matrix (Fin n) (Fin n) K) :
    det (1 + lam • U) - det (1 - lam • U) = 2 * lam * cayleyPoly n (lam ^ 2) U := by
  have hm : (1 - lam • U) = 1 + (-lam) • U := by module
  rw [hm, ← minorPoly_eval, ← minorPoly_eval]
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (minorPoly_natDegree U)),
    eval_eq_sum_range' (Nat.lt_succ_of_le (minorPoly_natDegree U))]
  exact odd_sum (fun k ↦ elemSymmMinor k U) lam (n + 1)

/-- The standard symplectic form on two copies of `Kⁿ`. -/
def J_n (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K :=
  Matrix.fromBlocks 0 1 (-1) 0

/-- The matrix inducing the Cayley change of graph chart. -/
def cayleyMat (lam : K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K :=
  Matrix.fromBlocks 1 (-lam • 1) 1 (lam • 1)

/-- The Cayley matrix has symplectic multiplier `2λ`, also when that multiplier vanishes. -/
theorem cayleyMat_symplectic (lam : K) :
    (cayleyMat (n := n) lam)ᵀ * J_n n * cayleyMat lam = (2 * lam) • J_n n := by
  simp only [cayleyMat, J_n, fromBlocks_transpose, transpose_one, transpose_smul,
    fromBlocks_multiply, fromBlocks_smul]
  congr 1 <;> simp only [Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg, add_zero,
    zero_add, Matrix.mul_smul, smul_zero] <;> module

/-- Sylvester's identity, obtained by eliminating either identity block. -/
theorem sylvester_det_identity (X : Matrix (Fin n) (Fin m) K)
    (Y : Matrix (Fin m) (Fin n) K) : det (1 - X * Y) = det (1 - Y * X) := by
  calc
    det (1 - X * Y) = det (Matrix.fromBlocks 1 X Y 1) :=
      (Matrix.det_fromBlocks_one₂₂ 1 X Y).symm
    _ = det (1 - Y * X) := Matrix.det_fromBlocks_one₁₁ X Y 1

/-- Restriction to `U = Aᵀ V A` needs no choice of a base point or invertible block. -/
theorem basePointFree_det_reduction (S₁ S₂ : Matrix (Fin n) (Fin n) K)
    (A : Matrix (Fin m) (Fin n) K) (V : Matrix (Fin m) (Fin m) K) :
    det (1 - S₁ * (Aᵀ * V * A)) - det (1 - S₂ * (Aᵀ * V * A)) =
      det (1 - (A * S₁ * Aᵀ) * V) - det (1 - (A * S₂ * Aᵀ) * V) := by
  have h (S : Matrix (Fin n) (Fin n) K) :
      det (1 - S * (Aᵀ * V * A)) = det (1 - (A * S * Aᵀ) * V) := by
    simpa only [Matrix.mul_assoc] using sylvester_det_identity (S * Aᵀ * V) A
  rw [h S₁, h S₂]

/-- Scaling a matrix scales its minors homogeneously. -/
lemma elemSymmMinor_smul (k : ℕ) (s : K) (M : Matrix (Fin n) (Fin n) K) :
    elemSymmMinor k (s • M) = s ^ k * elemSymmMinor k M := by
  simp only [elemSymmMinor_eq_sum, Finset.mul_sum, submatrix_smul, Pi.smul_apply, det_smul]
  apply Finset.sum_congr rfl
  intro t ht
  rw [Fintype.card_coe, (Finset.mem_powersetCard.mp ht).2]

@[simp] lemma elemSymmMinor_zero (M : Matrix (Fin n) (Fin n) K) :
    elemSymmMinor 0 M = 1 := by
  rw [elemSymmMinor, coeff_zero_eq_eval_zero, minorPoly_eval]
  simp

@[simp] lemma elemSymmMinor_one (M : Matrix (Fin n) (Fin n) K) :
    elemSymmMinor 1 M = M.trace := Matrix.coeff_det_one_add_X_smul_one M

/-- Substitution of `t²` in the determinant pencil. -/
private lemma expand_minorPoly (M : Matrix (Fin n) (Fin n) K) :
    Polynomial.expand K 2 (minorPoly M) = det (1 + (X : K[X]) ^ 2 • M.map C) := by
  change (Polynomial.expand K 2).toRingHom (minorPoly M) = _
  rw [minorPoly, RingHom.map_det, RingHom.mapMatrix_apply]
  congr 1
  apply Matrix.ext
  intro i j
  change (Polynomial.expand K 2) ((1 + (X : K[X]) • M.map C) i j) = _
  simp only [Matrix.add_apply, Matrix.map_apply, Matrix.one_apply, Matrix.smul_apply,
    smul_eq_mul, map_add, map_mul]
  split_ifs <;> simp

/-- The product of the positive and negative determinant pencils is an even pencil. -/
private lemma minorPoly_mul_neg (M : Matrix (Fin n) (Fin n) K) :
    minorPoly M * minorPoly (-M) = Polynomial.expand K 2 (minorPoly (-(M * M))) := by
  rw [minorPoly, minorPoly, ← det_mul, expand_minorPoly]
  congr 1
  rw [Matrix.map_neg C (map_neg C) M, Matrix.map_neg C (map_neg C) (M * M),
    Matrix.map_mul]
  simp only [smul_neg, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul]
  module

/-- Newton's quadratic trace identity, without division or characteristic assumptions. -/
theorem two_mul_elemSymmMinor_two (M : Matrix (Fin n) (Fin n) K) :
    2 * elemSymmMinor 2 M = M.trace ^ 2 - (M * M).trace := by
  have h := congrArg (fun p : K[X] ↦ p.coeff 2) (minorPoly_mul_neg M)
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  change elemSymmMinor 0 M * elemSymmMinor 2 (-M) +
      elemSymmMinor 1 M * elemSymmMinor 1 (-M) +
      elemSymmMinor 2 M * elemSymmMinor 0 (-M) = _ at h
  have hn : elemSymmMinor 2 (-M) = elemSymmMinor 2 M := by
    simpa using elemSymmMinor_smul 2 (-1 : K) M
  rw [Polynomial.coeff_expand (by decide : 0 < 2), ite_eq_left (by decide),
    show 2 / 2 = 1 from rfl] at h
  change _ = elemSymmMinor 1 (-(M * M)) at h
  simp only [elemSymmMinor_zero, elemSymmMinor_one, trace_neg, hn, one_mul, mul_one] at h
  linear_combination h

end Ring

section Field

variable [Field K]

/-- The denominator-cleared Cayley pullback, together with its odd-polynomial expression. -/
theorem cayley_pullback_det (lam : K) (U V : Matrix (Fin n) (Fin n) K)
    (hU : det (1 - lam • U) ≠ 0)
    (hV : V = (1 + lam • U) * (1 - lam • U)⁻¹) :
    det (1 - lam • U) * (det V - 1) =
      det (1 + lam • U) - det (1 - lam • U) ∧
    det (1 + lam • U) - det (1 - lam • U) = 2 * lam * cayleyPoly n (lam ^ 2) U := by
  constructor
  · rw [hV, det_mul, det_nonsing_inv, Ring.inverse_eq_inv]
    field_simp
  · exact cayley_det_identity lam U

/-- The polynomial in the displacement parameter at a matrix `U`. -/
def detPencil (U M : Matrix (Fin n) (Fin n) K) : K[X] :=
  det (U.map C + (X : K[X]) • M.map C)

/-- Factoring out an invertible base matrix identifies all Taylor coefficients. -/
lemma detPencil_eq (U M : Matrix (Fin n) (Fin n) K) (hU : det U ≠ 0) :
    detPencil U M = C (det U) * minorPoly (U⁻¹ * M) := by
  rw [detPencil, minorPoly, show C (det U) = det (U.map C) from RingHom.map_det C U,
    ← det_mul]
  congr 1
  simp only [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul,
    ← Matrix.map_mul, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv U (isUnit_iff_ne_zero.mpr hU),
    Matrix.one_mul]

/-- The constant, linear, and quadratic Taylor coefficients at an invertible matrix.
The second coefficient is the quadratic term itself, hence includes the factor `1/2`. -/
theorem det_orbit_quadratic_at_inv [CharZero K]
    (U M G : Matrix (Fin n) (Fin n) K) (hU : det U ≠ 0) (hG : G = U⁻¹) :
    (detPencil U M).coeff 0 = det U ∧
    (detPencil U M).coeff 1 = det U * (G * M).trace ∧
    (detPencil U M).coeff 2 =
      (1 / 2 : K) * det U * ((G * M).trace ^ 2 - (G * M * G * M).trace) := by
  rw [hG, detPencil_eq U M hU]
  simp only [coeff_C_mul]
  change det U * elemSymmMinor 0 (U⁻¹ * M) = det U ∧
    det U * elemSymmMinor 1 (U⁻¹ * M) = _ ∧
    det U * elemSymmMinor 2 (U⁻¹ * M) = _
  simp only [elemSymmMinor_zero, elemSymmMinor_one, mul_one, true_and]
  have h := two_mul_elemSymmMinor_two (U⁻¹ * M)
  rw [← Matrix.mul_assoc] at h
  rw [← h]
  ring

end Field

end IntegrableSystems.HeavenlyLattice.FKNCayleySylvester
