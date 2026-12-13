module

public import Mathlib
public import IntegrableSystems.HeavenlyLattice.FKNGibbonsTsarev

/-!
# Deriving the rational Gibbons–Tsarev residual from a cubic Taylor model

The scalar extensions below evaluate the actual cubic Taylor model in nested
square-zero rings. Taking the outer coefficient differentiates in a probe
parameter; the inner coefficient records the moving base point. Thus neither
the quotient rule nor a differentiated Hessian is an input hypothesis.

Main results (over an arbitrary characteristic-zero field, in any dimension):
* `firstJet_eq` and `secondJet_eq` compute the first two derivatives of the
  cubic Taylor model at a moving base point, including moving matrix inputs.
* `gt_residual_cleared_eq` identifies the rational residual with the existing
  five-term polynomial (Astra L6, derivation part).
* `gt_doublePole_coeff` identifies its regularized double-pole coefficient
  on the open set where the other two pairings are nonzero (Astra L6).
* `B_homogeneous` and `euler_normalisation` compute the Euler correction for
  the normalized reduction derivative (Astra M1, normalization part).

This module concerns finite Taylor jets and algebraic differentiation. It
makes no assertion about existence or generic attainability of reductions,
irreducibility of null-frame varieties, or analytic PDE solutions. Those
parts of M1 and L6 are separate obligations.
-/

@[expose] public section

namespace IntegrableSystems.HeavenlyLattice.FKNGTDerivation

set_option backward.isDefEq.respectTransparency false

open FKNGibbonsTsarev
open scoped BigOperators

variable {K : Type*} [Field K] {n : ℕ}

/-- Matrices in the ambient Taylor space. Symmetric directions are used below. -/
abbrev Mat (K : Type*) (n : ℕ) := Matrix (Fin n) (Fin n) K

/-- Standard Taylor data, with the ordinary symmetry of second and third derivatives. -/
structure TaylorData (K : Type*) [Field K] (n : ℕ) where
  G : Mat K n
  H : Mat K n →ₗ[K] Mat K n →ₗ[K] K
  T : Mat K n →ₗ[K] Mat K n →ₗ[K] Mat K n →ₗ[K] K
  symbol_symm : G.IsSymm
  hessian_symm : ∀ A B, H A B = H B A
  third_swap12 : ∀ A B C, T A B C = T B A C
  third_swap23 : ∀ A B C, T A B C = T A C B

/-- A scalar dual number, retaining its square-zero ring type during elaboration. -/
def dual {R : Type*} [AddZeroClass R] (a b : R) : DualNumber R :=
  TrivSqZeroExt.inl a + TrivSqZeroExt.inr b

@[simp] theorem dual_fst {R : Type*} [AddZeroClass R] (a b : R) :
    (dual a b).fst = a := by simp [dual]

@[simp] theorem dual_snd {R : Type*} [AddZeroClass R] (a b : R) :
    (dual a b).snd = b := by simp [dual]

/-- Scalar extension of a linear form to dual inputs. -/
def extendOne {E R : Type*} [AddZeroClass R] (L : E → R) (A : E × E) : DualNumber R :=
  dual (L A.1) (L A.2)

/-- Scalar extension of a bilinear form: expand using ε² = 0. -/
def extendTwo {E R : Type*} [AddZeroClass R] (H : E → E → R)
    (A B : E × E) : DualNumber R :=
  dual (H A.1 B.1) (H A.2 B.1 + H A.1 B.2)

/-- Scalar extension of a trilinear form, again discarding only ε² terms. -/
def extendThree {E R : Type*} [AddZeroClass R] (T : E → E → E → R)
    (A B C : E × E) : DualNumber R :=
  dual (T A.1 B.1 C.1)
    (T A.2 B.1 C.1 + T A.1 B.2 C.1 + T A.1 B.1 C.2)

/-- The cubic Taylor model, with its factorial coefficients supplied explicitly
so that the same expression can be evaluated in nested dual-number rings. -/
def cubic {E R : Type*} [CommRing R] (half sixth : R)
    (L : E → R) (H : E → E → R) (T : E → E → E → R) (M : E) : R :=
  L M + half * H M M + sixth * T M M M

/-- Coefficient of the probe λ in the model at `M + λ A`, λ² = 0. -/
def firstCoeff {E R : Type*} [CommRing R] (half sixth : R)
    (L : E → R) (H : E → E → R) (T : E → E → E → R) (M A : E) : R :=
  (cubic (TrivSqZeroExt.inl half) (TrivSqZeroExt.inl sixth)
    (extendOne L) (extendTwo H) (extendThree T) (M, A)).snd

/-- Coefficient of λμ in the same model at `M + λ A + μ B`.
The λ-direction has zero μ-component, so no mixed displacement is inserted. -/
def secondCoeff {E R : Type*} [Zero E] [CommRing R] (half sixth : R)
    (L : E → R) (H : E → E → R) (T : E → E → E → R) (M A B : E) : R :=
  (firstCoeff (TrivSqZeroExt.inl half) (TrivSqZeroExt.inl sixth)
    (extendOne L) (extendTwo H) (extendThree T) (M, B) (A, 0)).snd

/-- Direct expansion of the λ-linear coefficient, with no differentiation rule assumed. -/
theorem firstCoeff_eq {E R : Type*} [CommRing R] (half sixth : R)
    (L : E → R) (H : E → E → R) (T : E → E → E → R) (M A : E) :
    firstCoeff half sixth L H T M A =
      L A + half * (H A M + H M A) +
        sixth * (T A M M + T M A M + T M M A) := by
  simp [firstCoeff, cubic, extendOne, extendTwo, extendThree]

/-- The linear Taylor term is the trace pairing specified in the question. -/
def TaylorData.linear (D : TaylorData K n) (A : Mat K n) : K :=
  (D.G * A).trace

/-- The first model derivative at εZ, evaluated on A + εA'. -/
def firstJet (D : TaylorData K n) (Z A A' : Mat K n) : DualNumber K :=
  firstCoeff (TrivSqZeroExt.inl (1 / 2 : K)) (TrivSqZeroExt.inl (1 / 6 : K))
    (extendOne D.linear) (extendTwo fun X Y ↦ D.H X Y)
    (extendThree fun X Y W ↦ D.T X Y W) (0, Z) (A, A')

/-- The mixed model derivative at εZ on A + εA' and B + εB'. -/
def secondJet (D : TaylorData K n) (Z A A' B B' : Mat K n) : DualNumber K :=
  secondCoeff (TrivSqZeroExt.inl (1 / 2 : K)) (TrivSqZeroExt.inl (1 / 6 : K))
    (extendOne D.linear) (extendTwo fun X Y ↦ D.H X Y)
    (extendThree fun X Y W ↦ D.T X Y W) (0, Z) (A, A') (B, B')

/-- Trace is linear; this also justifies its scalar extension in the model. -/
theorem linear_add_smul (D : TaylorData K n) (A B : Mat K n) (a : K) :
    D.linear (A + a • B) = D.linear A + a * D.linear B := by
  simp [TaylorData.linear, Matrix.mul_add, Matrix.trace_add,
    Matrix.trace_smul]

/-- The computed first derivative, with both base point and input moving. -/
theorem firstJet_eq [CharZero K] (D : TaylorData K n) (Z A A' : Mat K n) :
    firstJet D Z A A' =
      dual (D.linear A) (D.linear A' + D.H A Z) := by
  apply TrivSqZeroExt.ext <;>
    simp [firstJet, firstCoeff_eq, extendOne, extendTwo, extendThree,
      D.hessian_symm Z A]; ring

namespace TaylorData

/-- A useful cyclic permutation of the symmetric third derivative. -/
theorem third_cycle (D : TaylorData K n) (A B C : Mat K n) :
    D.T C A B = D.T A B C := by
  rw [D.third_swap12 C A B, D.third_swap23 A C B]

end TaylorData

/-- The computed second derivative, including the two moving-input terms. -/
theorem secondJet_eq [CharZero K] (D : TaylorData K n) (Z A A' B B' : Mat K n) :
    secondJet D Z A A' B B' =
      dual (D.H A B) (D.H A' B + D.H A B' + D.T A B Z) := by
  have hz : D.linear 0 = 0 := by simp [TaylorData.linear]
  apply TrivSqZeroExt.ext <;>
    simp [hz, secondJet, secondCoeff, firstCoeff_eq, extendOne, extendTwo, extendThree,
      D.hessian_symm B A, D.hessian_symm B A', D.hessian_symm B' A,
      D.third_swap23 A Z B, D.third_swap12 B A Z,
      D.third_cycle Z A B, D.third_cycle A B Z, D.third_cycle B A Z] <;> ring

/-- The constant-input version is precisely the first-order moved pairing. -/
theorem firstJet_fixed [CharZero K] (D : TaylorData K n) (Z A : Mat K n) :
    firstJet D Z A 0 = dual (D.linear A) (D.H A Z) := by
  rw [firstJet_eq]
  simp [TaylorData.linear]

/-- The constant-input Hessian gains exactly the third Taylor derivative. -/
theorem secondJet_fixed [CharZero K] (D : TaylorData K n) (Z A B : Mat K n) :
    secondJet D Z A 0 B 0 = dual (D.H A B) (D.T A B Z) := by
  rw [secondJet_eq]
  simp

/-- Squaring a moving vector is computed in the dual-number ring. -/
def rankJet (x dx : Fin n → K) : Mat K n × Mat K n :=
  (fun i j ↦ ((dual (x i) (dx i)) * (dual (x j) (dx j))).fst,
   fun i j ↦ ((dual (x i) (dx i)) * (dual (x j) (dx j))).snd)

/-- Exact first-order rank-one expansion. -/
theorem rankJet_eq [CharZero K] (x dx : Fin n → K) :
    rankJet x dx = (rankOne x, 2 • symOuter x dx) := by
  apply Prod.ext
  · ext i j
    simp [rankJet, rankOne]
  · ext i j
    simp [rankJet, symOuter]

/-- The symmetric outer product is symmetric in its vector arguments. -/
theorem symOuter_comm (x y : Fin n → K) : symOuter x y = symOuter y x := by
  ext i j
  simp only [symOuter, Matrix.of_apply]
  ring

/-- Trace of the symmetric outer product agrees with the symbol pairing. -/
theorem linear_symOuter [CharZero K] (D : TaylorData K n) (x y : Fin n → K) :
    D.linear (symOuter x y) = gDot D.G x y := by
  have he : D.linear (symOuter x y) =
      (1 / 2 : K) * (gDot D.G x y + gDot D.G y x) := by
    simp only [TaylorData.linear, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      symOuter, Matrix.of_apply, gDot]
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he, gDot_comm D.symbol_symm y x]
  ring

/-- The base Taylor model is the specified cubic with factorial normalization. -/
def TaylorData.model (D : TaylorData K n) (M : Mat K n) : K :=
  cubic (1 / 2) (1 / 6) D.linear (fun A B ↦ D.H A B)
    (fun A B C ↦ D.T A B C) M

/-- Compute the symmetric product of two dual-number vector paths. -/
def outerJet (x dx y dy : Fin n → K) : Mat K n × Mat K n :=
  let entry (i j : Fin n) : DualNumber K :=
    TrivSqZeroExt.inl (1 / 2 : K) *
      ((dual (x i) (dx i)) * (dual (y j) (dy j)) +
        (dual (y i) (dy i)) * (dual (x j) (dx j)))
  (fun i j ↦ (entry i j).fst, fun i j ↦ (entry i j).snd)

/-- Actual dual-number multiplication gives the product-rule displacement. -/
theorem outerJet_eq (x dx y dy : Fin n → K) :
    outerJet x dx y dy =
      (symOuter x y, symOuter dx y + symOuter x dy) := by
  apply Prod.ext <;> ext i j <;>
    simp [outerJet, symOuter]; ring

/-- Pairing obtained by differentiating the Taylor model on the moving outer product. -/
def pairingJet (D : TaylorData K n) (Z : Mat K n) (x dx y dy : Fin n → K) :
    DualNumber K :=
  firstJet D Z (outerJet x dx y dy).1 (outerJet x dx y dy).2

/-- Hessian obtained by two probe derivatives on the moving rank-one matrices. -/
def hessianJet (D : TaylorData K n) (Z : Mat K n) (x dx y dy : Fin n → K) :
    DualNumber K :=
  secondJet D Z (rankJet x dx).1 (rankJet x dx).2
    (rankJet y dy).1 (rankJet y dy).2

/-- Trace additivity in the notation of the Taylor model. -/
theorem linear_add (D : TaylorData K n) (A B : Mat K n) :
    D.linear (A + B) = D.linear A + D.linear B := by
  simpa using linear_add_smul D A B 1

/-- Computed pairing and its first variation for arbitrary vector motions. -/
theorem pairingJet_eq [CharZero K] (D : TaylorData K n) (Z : Mat K n)
    (x dx y dy : Fin n → K) :
    pairingJet D Z x dx y dy =
      dual (gDot D.G x y) (D.H (symOuter x y) Z + gDot D.G dx y + gDot D.G x dy) := by
  unfold pairingJet
  rw [outerJet_eq]
  dsimp only
  rw [firstJet_eq, linear_add, linear_symOuter, linear_symOuter, linear_symOuter]
  congr 1
  ring

/-- Computed Hessian and its first variation for arbitrary vector motions. -/
theorem hessianJet_eq [CharZero K] (D : TaylorData K n) (Z : Mat K n)
    (x dx y dy : Fin n → K) :
    hessianJet D Z x dx y dy =
      dual (D.H (rankOne x) (rankOne y))
        (D.T (rankOne x) (rankOne y) Z +
          2 * D.H (symOuter x dx) (rankOne y) +
          2 * D.H (rankOne x) (symOuter y dy)) := by
  unfold hessianJet
  rw [rankJet_eq, rankJet_eq]
  dsimp only
  rw [secondJet_eq]
  congr 1
  simp only [two_smul, map_add, LinearMap.add_apply]
  ring

/-- The rational speed coefficient at the base point. -/
def B (D : TaylorData K n) (x y : Fin n → K) : K :=
  -D.H (rankOne x) (rankOne y) / (2 * gDot D.G x y)

/-- Evaluate that rational coefficient in dual numbers using the model-derived
pairing and Hessian. Inversion is valid whenever the pairing's constant term is nonzero. -/
def BJet (D : TaylorData K n) (Z : Mat K n) (x dx y dy : Fin n → K) : DualNumber K :=
  -hessianJet D Z x dx y dy * (TrivSqZeroExt.inl (2 : K) * pairingJet D Z x dx y dy)⁻¹

/-- The denominator really is a unit on the stated regular open set. -/
theorem pairingJet_isUnit [CharZero K] (D : TaylorData K n) (Z : Mat K n)
    (x dx y dy : Fin n → K) (ht : gDot D.G x y ≠ 0) :
    IsUnit (TrivSqZeroExt.inl (2 : K) * pairingJet D Z x dx y dy) := by
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, pairingJet_eq]
  simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl, dual_fst]
  exact isUnit_iff_ne_zero.mpr (mul_ne_zero (by norm_num) ht)

/-- The quotient rule is a calculation with the inverse in the square-zero ring. -/
theorem dual_quotient_coeff [CharZero K] (P Q : DualNumber K) :
    (-P * (TrivSqZeroExt.inl (2 : K) * Q)⁻¹).snd =
      -P.snd / (2 * Q.fst) + P.fst * Q.snd / (2 * Q.fst ^ 2) := by
  simp only [DualNumber.snd_mul, TrivSqZeroExt.fst_neg, TrivSqZeroExt.snd_neg,
    TrivSqZeroExt.fst_inv, TrivSqZeroExt.snd_inv, TrivSqZeroExt.fst_mul,
    TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl,
    op_smul_eq_smul, smul_eq_mul]
  by_cases hq : Q.fst = 0
  · simp [hq]
  · field_simp
    ring

/-- First-order rational GT derivative along the prescribed unnormalized motion. -/
def DzB (D : TaylorData K n) (x y z : Fin n → K) : K :=
  (BJet D (rankOne z) x (fun i ↦ B D x z * z i)
    y (fun i ↦ B D y z * z i)).snd

/-- First-order pairing derivative along exactly the same motion. -/
def DzT (D : TaylorData K n) (x y z : Fin n → K) : K :=
  (pairingJet D (rankOne z) x (fun i ↦ B D x z * z i)
    y (fun i ↦ B D y z * z i)).snd

/-- Bilinearity of the symmetric product in its second argument. -/
theorem symOuter_lin_right (x y z : Fin n → K) (a b : K) :
    symOuter x (fun i ↦ a * y i + b * z i) =
      a • symOuter x y + b • symOuter x z := by
  ext i j
  simp only [symOuter, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Bilinearity of the symmetric product in its first argument. -/
theorem symOuter_lin_left (x y z : Fin n → K) (a b : K) :
    symOuter (fun i ↦ a * x i + b * y i) z =
      a • symOuter x z + b • symOuter y z := by
  rw [symOuter_comm, symOuter_lin_right, symOuter_comm z x, symOuter_comm z y]

/-- Homogeneity of the rank-one square. -/
theorem rankOne_scale (x : Fin n → K) (a : K) :
    rankOne (fun i ↦ a * x i) = a ^ 2 • rankOne x := by
  ext i j
  simp only [rankOne, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Scaling the first slot of the symbol pairing. -/
theorem gDot_scale_left (G : Mat K n) (x y : Fin n → K) (a : K) :
    gDot G (fun i ↦ a * x i) y = a * gDot G x y := by
  simpa using gDot_lin_left G a 0 x x y

/-- Scaling the second slot of the symbol pairing. -/
theorem gDot_scale_right (G : Mat K n) (x y : Fin n → K) (a : K) :
    gDot G x (fun i ↦ a * y i) = a * gDot G x y := by
  simpa using gDot_lin_right G a 0 x y y

/-- Homogeneity holds also at zero scalars and at a zero base pairing,
using the field's total division convention. -/
theorem B_homogeneous (D : TaylorData K n) (x y : Fin n → K) (a c : K) :
    B D (fun i ↦ a * x i) (fun i ↦ c * y i) = a * c * B D x y := by
  simp only [B, rankOne_scale, map_smul, LinearMap.smul_apply, smul_eq_mul,
    gDot_scale_left, gDot_scale_right]
  by_cases ha : a = 0
  · simp [ha]
  by_cases hc : c = 0
  · simp [hc]
  by_cases ht : gDot D.G x y = 0
  · simp [ht]
  field_simp

/-- A scaled vector in the second slot of the symmetric product. -/
theorem symOuter_scale_right (x z : Fin n → K) (b : K) :
    symOuter x (fun i ↦ b * z i) = b • symOuter x z := by
  simpa using symOuter_lin_right x z z b 0

/-- The quotient coefficient with constant terms substituted from the model. -/
theorem BJet_coeff [CharZero K] (D : TaylorData K n) (Z : Mat K n)
    (x dx y dy : Fin n → K) :
    (BJet D Z x dx y dy).snd =
      -(hessianJet D Z x dx y dy).snd / (2 * gDot D.G x y) +
        D.H (rankOne x) (rankOne y) * (pairingJet D Z x dx y dy).snd /
          (2 * (gDot D.G x y) ^ 2) := by
  unfold BJet
  rw [dual_quotient_coeff, hessianJet_eq, pairingJet_eq]
  simp only [dual_fst, dual_snd]

/-- The moving pairing differentiates to the regrouped pole-vector square.
No null assumption is needed for this algebraic identity. -/
theorem DzT_eq [CharZero K] (D : TaylorData K n) (x y z : Fin n → K)
    (hr : gDot D.G x z ≠ 0) (hs : gDot D.G y z ≠ 0) :
    DzT D x y z =
      -D.H (rankOne (wVec D.G x y z)) (rankOne z) /
        (2 * gDot D.G x z * gDot D.G y z) := by
  unfold DzT
  rw [pairingJet_eq, dual_snd, gDot_scale_left, gDot_scale_right,
    gDot_comm D.symbol_symm z y]
  unfold B
  have hw := wVec_rankOne_identity D.G D.H x y z
  field_simp
  linear_combination hw

/-- Differentiating the moving rank-one Hessian gives the cubic and two
polarized Hessian terms, by the previously computed model derivatives. -/
theorem DzB_eq [CharZero K] (D : TaylorData K n) (x y z : Fin n → K) :
    DzB D x y z =
      -(D.T (rankOne x) (rankOne y) (rankOne z) +
        2 * B D x z * D.H (symOuter x z) (rankOne y) +
        2 * B D y z * D.H (rankOne x) (symOuter y z)) / (2 * gDot D.G x y) +
      D.H (rankOne x) (rankOne y) * DzT D x y z / (2 * (gDot D.G x y) ^ 2) := by
  unfold DzB
  rw [BJet_coeff, hessianJet_eq, dual_snd]
  simp only [symOuter_scale_right, map_smul, LinearMap.smul_apply, smul_eq_mul]
  unfold DzT
  ring

/-- The actual rational residual clears to the five-term polynomial.
This stronger identity holds for every regular triple, including null triples. -/
theorem gt_residual_cleared_eq [CharZero K] (D : TaylorData K n) (x y z : Fin n → K)
    (ht : gDot D.G x y ≠ 0) (hr : gDot D.G x z ≠ 0) (hs : gDot D.G y z ≠ 0) :
    2 * gDot D.G x z * gDot D.G y z * (gDot D.G x y) ^ 2 *
      (DzB D x y z - B D x z * B D y z) =
        gtClearedPoly D.G D.H (fun A B C ↦ D.T A B C) x y z := by
  rw [DzB_eq, DzT_eq D x y z hr hs]
  unfold gtClearedPoly B
  field_simp
  ring

/-- Restriction of the now-derived polynomial to the orthogonality divisor. -/
theorem gt_at_t_zero (D : TaylorData K n) (x y z : Fin n → K)
    (ht : gDot D.G x y = 0) :
    gtClearedPoly D.G D.H (fun A B C ↦ D.T A B C) x y z =
      -(1 / 2 : K) * D.H (rankOne x) (rankOne y) *
        D.H (rankOne (wVec D.G x y z)) (rankOne z) :=
  gtClearedPoly_eq_doublePole_of_orth D.G D.H (fun A B C ↦ D.T A B C) x y z ht

/-- Clearing only the double pole, retaining the two other regular denominators. -/
theorem gt_t_sq_residual [CharZero K] (D : TaylorData K n) (x y z : Fin n → K)
    (ht : gDot D.G x y ≠ 0) (hr : gDot D.G x z ≠ 0) (hs : gDot D.G y z ≠ 0) :
    (gDot D.G x y) ^ 2 * (DzB D x y z - B D x z * B D y z) =
      gtClearedPoly D.G D.H (fun A B C ↦ D.T A B C) x y z /
        (2 * gDot D.G x z * gDot D.G y z) := by
  rw [eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num) hr) hs)]
  convert gt_residual_cleared_eq D x y z ht hr hs using 1; ring

/-- Regularization computed from the differentiated numerator. This expression
has no division by `g(x,y)`, so is defined across that divisor on `rs ≠ 0`. -/
def regularizedResidual (D : TaylorData K n) (x y z : Fin n → K) : K :=
  -gDot D.G x y *
      (hessianJet D (rankOne z) x (fun i ↦ B D x z * z i)
        y (fun i ↦ B D y z * z i)).snd / 2 +
    D.H (rankOne x) (rankOne y) * DzT D x y z / 2 -
    (gDot D.G x y) ^ 2 * B D x z * B D y z

/-- On its regular domain the computed regularization equals `t² E`. -/
theorem regularizedResidual_agrees [CharZero K] (D : TaylorData K n) (x y z : Fin n → K)
    (ht : gDot D.G x y ≠ 0) :
    regularizedResidual D x y z =
      (gDot D.G x y) ^ 2 * (DzB D x y z - B D x z * B D y z) := by
  unfold regularizedResidual DzB DzT
  rw [BJet_coeff]
  field_simp

/-- The exact double-pole coefficient of the regular extension of `t² E`.
The nonzero `r,s` hypotheses specify the open set on which it is regular. -/
theorem gt_doublePole_coeff [CharZero K] (D : TaylorData K n) (x y z : Fin n → K)
    (ht : gDot D.G x y = 0) (hr : gDot D.G x z ≠ 0) (hs : gDot D.G y z ≠ 0) :
    regularizedResidual D x y z =
      -D.H (rankOne x) (rankOne y) * D.H (rankOne (wVec D.G x y z)) (rankOne z) /
        (4 * gDot D.G x z * gDot D.G y z) := by
  unfold regularizedResidual
  rw [ht, DzT_eq D x y z hr hs]
  ring

/-- The diagonal symmetric product is the rank-one matrix. -/
theorem symOuter_self [CharZero K] (x : Fin n → K) : symOuter x x = rankOne x := by
  ext i j
  simp only [symOuter, rankOne, Matrix.of_apply]
  ring

/-- Additive form of bilinearity in the first vector slot. -/
theorem gDot_lin_add_left (G : Mat K n) (x y z : Fin n → K) (a c : K) :
    gDot G (fun i ↦ a * x i + c * y i) z = a * gDot G x z + c * gDot G y z := by
  simpa only [neg_mul, sub_neg_eq_add] using gDot_lin_left G a (-c) x y z

/-- Additive form of bilinearity in the second vector slot. -/
theorem gDot_lin_add_right (G : Mat K n) (x y z : Fin n → K) (a c : K) :
    gDot G x (fun i ↦ a * y i + c * z i) = a * gDot G x y + c * gDot G x z := by
  simpa only [neg_mul, sub_neg_eq_add] using gDot_lin_right G a (-c) x y z

/-- The first-order quotient coefficient is linear in the entire motion.
This is proved from the computed model coefficients, not assumed as a chain rule. -/
theorem BJet_motion_linear [CharZero K] (D : TaylorData K n) (Z W : Mat K n)
    (x dx ex y dy ey : Fin n → K) (a c : K) :
    (BJet D (a • Z + c • W) x (fun i ↦ a * dx i + c * ex i)
      y (fun i ↦ a * dy i + c * ey i)).snd =
      a * (BJet D Z x dx y dy).snd + c * (BJet D W x ex y ey).snd := by
  simp only [BJet_coeff, hessianJet_eq, pairingJet_eq, dual_snd,
    symOuter_lin_right, gDot_lin_add_left, gDot_lin_add_right,
    map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- Compute the two Euler vector motions directly in dual numbers. -/
theorem BJet_euler_motion [CharZero K] (D : TaylorData K n) (x y : Fin n → K)
    (b c : K) (ht : gDot D.G x y ≠ 0) :
    (BJet D 0 x (fun i ↦ -b * x i) y (fun i ↦ -c * y i)).snd =
      -(b + c) * B D x y := by
  rw [BJet_coeff, hessianJet_eq, pairingJet_eq]
  simp only [dual_snd, symOuter_scale_right, symOuter_self, map_smul,
    LinearMap.smul_apply, map_zero, gDot_scale_left, gDot_scale_right, smul_eq_mul]
  unfold B
  field_simp
  ring

/-- Coefficient of the actual normalized reduction motion, including amplitude. -/
def normalizedDzB (D : TaylorData K n) (a : K) (x y z : Fin n → K) : K :=
  (BJet D (a • rankOne z) x (fun i ↦ a * B D x z * (z i - x i))
    y (fun i ↦ a * B D y z * (z i - y i))).snd

/-- The normalized derivative is the unnormalized derivative minus its Euler terms. -/
theorem normalizedDzB_eq [CharZero K] (D : TaylorData K n) (a : K)
    (x y z : Fin n → K) (ht : gDot D.G x y ≠ 0) :
    normalizedDzB D a x y z =
      a * (DzB D x y z - (B D x z + B D y z) * B D x y) := by
  have h := BJet_motion_linear D (rankOne z) 0
    x (fun i ↦ B D x z * z i) (fun i ↦ -B D x z * x i)
    y (fun i ↦ B D y z * z i) (fun i ↦ -B D y z * y i) a a
  simp only [smul_zero, add_zero] at h
  have hx : (fun i ↦ a * (B D x z * z i) + a * (-B D x z * x i)) =
      (fun i ↦ a * B D x z * (z i - x i)) := by
    funext i
    ring
  have hy : (fun i ↦ a * (B D y z * z i) + a * (-B D y z * y i)) =
      (fun i ↦ a * B D y z * (z i - y i)) := by
    funext i
    ring
  rw [hx, hy, BJet_euler_motion D x y (B D x z) (B D y z) ht] at h
  change normalizedDzB D a x y z = a * DzB D x y z +
    a * (-(B D x z + B D y z) * B D x y) at h
  rw [h]
  ring

/-- Exact (fc) residual normalization (Astra M1). It holds even at zero
amplitude; nonzero amplitude is needed only to divide the identity by it. -/
theorem euler_normalisation [CharZero K] (D : TaylorData K n) (a : K)
    (x y z : Fin n → K) (ht : gDot D.G x y ≠ 0) :
    normalizedDzB D a x y z -
      a * (B D x z * B D y z - B D x z * B D x y - B D x y * B D y z) =
        a * (DzB D x y z - B D x z * B D y z) := by
  rw [normalizedDzB_eq D a x y z ht]
  ring

/-- The coefficient construction agrees with expansion of the ordinary model
on every scalar line. This links the square-zero probe to the given function. -/
theorem model_line_expansion (D : TaylorData K n) (M A : Mat K n) (a : K) :
    D.model (M + a • A) = D.model M +
      a * firstCoeff (1 / 2 : K) (1 / 6 : K) D.linear
        (fun X Y ↦ D.H X Y) (fun X Y Z ↦ D.T X Y Z) M A +
      a ^ 2 * (D.H A A / 2 +
        (D.T A A M + D.T A M A + D.T M A A) / 6) +
      a ^ 3 * D.T A A A / 6 := by
  simp only [TaylorData.model, cubic, firstCoeff_eq, linear_add_smul,
    map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- The constant coefficient of the model quotient is the original rational B. -/
theorem BJet_fst [CharZero K] (D : TaylorData K n) (Z : Mat K n)
    (x dx y dy : Fin n → K) : (BJet D Z x dx y dy).fst = B D x y := by
  simp [BJet, hessianJet_eq, pairingJet_eq, B, div_eq_mul_inv]

/-- Fixed covectors have exactly the moved symbol prescribed by the cubic model. -/
theorem pairingJet_fixed [CharZero K] (D : TaylorData K n) (Z : Mat K n)
    (x y : Fin n → K) :
    pairingJet D Z x 0 y 0 = dual (gDot D.G x y) (D.H (symOuter x y) Z) := by
  simp [pairingJet_eq, gDot]

/-- A null rank-one base displacement is tangent to the defining equation. -/
theorem base_motion_tangent [CharZero K] (D : TaylorData K n) (z : Fin n → K)
    (hz : gDot D.G z z = 0) : D.linear (rankOne z) = 0 := by
  rw [← symOuter_self, linear_symOuter, hz]

/-- The prescribed null-vector motion satisfies the linearized null equation,
computed using the same Taylor model and vector path as the residual. -/
theorem null_motion_preserved [CharZero K] (D : TaylorData K n) (x z : Fin n → K)
    (hx : gDot D.G x x = 0) (hr : gDot D.G x z ≠ 0) :
    pairingJet D (rankOne z) x (fun i ↦ B D x z * z i)
      x (fun i ↦ B D x z * z i) = dual 0 0 := by
  rw [pairingJet_eq, symOuter_self, hx, gDot_scale_left, gDot_scale_right,
    gDot_comm D.symbol_symm z x]
  unfold B
  congr 1
  field_simp
  ring

end IntegrableSystems.HeavenlyLattice.FKNGTDerivation
