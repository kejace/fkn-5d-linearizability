module

public import Mathlib
public import IntegrableSystems.HeavenlyLattice.FKNGibbonsTsarev

/-!
# Covariance calculations for the explicit Gibbons–Tsarev residual

The residual in this file is exactly `gtClearedPoly / (2 r s t²)`.
The conventions are pullbacks of defining functions: the shear substitution is
`M - MSM + MSMSM`, so its Hessian correction has the minus sign.

Main results and exact scope (Astra M7):
* `substitutionPoly_eval`, `shear_coeff_one/two/three`, and
  `shear_coeff_two_polarized` / `shear_coeff_three_polarized` derive the
  shear jets from the cubic Taylor model with the degree-three substitution.
* `unit_coeff_one/two/three` and their polarized versions derive the product
  jets, including the first and second derivatives of a nonconstant unit.
  `transformed_coeff_one/two/three` check the combined direct substitution.
* `unit_residual_invariant`, `shear_residual_invariant`, and
  `congr_residual_invariant` establish equality of the explicit rational
  residual, using only nullity for the unit step and symmetry for the shear.
* `gtResidual_vanishing_invariant` gives a two-way vanishing equivalence for
  the composite, with inverse-transpose vector transport. `composite_pairing`
  gives its exact pairing law, hence preservation of regular null triples.
* `symplectic_stabilizer_factorization` factors the horizontal-plane stabilizer
  in Mathlib's symplectic group into a congruence block and symmetric shear.
* `adapted_chart_divided_residual` gives `E = -c r s`, and
  `composite_adapted_forces_c_zero` excludes nonzero `c` on this entire orbit
  whenever a regular null triple is supplied.

These are finite-jet identities over any characteristic-zero field, in any
matrix dimension; no nondegeneracy or dimension hypothesis is needed beyond
what is explicitly stated. Congruence is parametrized by the pullback
`U ↦ Aᵀ U A`; the transported vector is `A⁻ᵀ x`. Replacing `A` by its transpose
or inverse gives the other usual graph-action conventions.

This closes the algebraic base-point content of M7 for the three stated
operations. The module does not construct analytic germs, identify analytic
jets of a rational chart map with its polynomial truncation, or formalize
arbitrary-base-point chart coverage. The analytic chart-to-Taylor interface
remains for a theorem phrased as an action on analytic germs rather than on
the explicit Taylor models used here.
-/

@[expose] public section

namespace IntegrableSystems.HeavenlyLattice.FKNGTCovariance

open scoped BigOperators
open Matrix Polynomial
open FKNGibbonsTsarev

variable {K : Type*} [Field K] [CharZero K] {n : ℕ}

abbrev Mat (K : Type*) (n : ℕ) := Matrix (Fin n) (Fin n) K
abbrev Hess (K : Type*) [Field K] (n : ℕ) := Mat K n →ₗ[K] Mat K n →ₗ[K] K

/-- The conormal functional, on arbitrary matrices. -/
def conormal (G : Mat K n) : Mat K n →ₗ[K] K :=
  { toFun := fun A ↦ (G * A).trace
    map_add' := by intros; simp [Matrix.mul_add]
    map_smul' := by intros; simp }

omit [CharZero K] in
lemma conormal_apply (G A : Mat K n) : conormal G A = (G * A).trace := rfl

omit [CharZero K] in
lemma conormal_rankOne (G : Mat K n) (x : Fin n → K) :
    conormal G (rankOne x) = gDot G x x := by
  change (G * vecMulVec x x).trace = _
  rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm, ← gDot_eq_dotProduct]

lemma conormal_symOuter (G : Mat K n) (hG : G.IsSymm) (x y : Fin n → K) :
    conormal G (symOuter x y) = gDot G x y := by
  have hs : symOuter x y = (1 / 2 : K) • (vecMulVec x y + vecMulVec y x) := by
    ext i j
    rfl
  rw [hs, map_smul, map_add]
  change (1 / 2 : K) * ((G * vecMulVec x y).trace + (G * vecMulVec y x).trace) = _
  simp only [mul_vecMulVec, trace_vecMulVec]
  rw [dotProduct_comm (G *ᵥ x) y, dotProduct_comm (G *ᵥ y) x,
    ← gDot_eq_dotProduct, ← gDot_eq_dotProduct, gDot_comm hG y x]
  ring

/-- The rational residual; mathematical uses below require the three pairings nonzero. -/
def gtResidual (G : Mat K n) (H : Hess K n)
    (T : Mat K n → Mat K n → Mat K n → K) (x y z : Fin n → K) : K :=
  gtClearedPoly G H T x y z /
    (2 * gDot G x z * gDot G y z * (gDot G x y) ^ 2)

/-- The numerator with the pole-vector square expanded by bilinearity. -/
def cleared (t r s a b c k d e τ : K) : K :=
  a * (r * s * k - (s ^ 2 * b + r ^ 2 * c) / 2) - t * r * s * τ +
    t * s * b * d + t * r * c * e - t ^ 2 * b * c / 2

lemma gtClearedPoly_expanded (G : Mat K n) (H : Hess K n)
    (T : Mat K n → Mat K n → Mat K n → K) (x y z : Fin n → K) :
    gtClearedPoly G H T x y z =
      cleared (gDot G x y) (gDot G x z) (gDot G y z)
        (H (rankOne x) (rankOne y)) (H (rankOne x) (rankOne z))
        (H (rankOne y) (rankOne z)) (H (symOuter x y) (rankOne z))
        (H (symOuter x z) (rankOne y)) (H (rankOne x) (symOuter y z))
        (T (rankOne x) (rankOne y) (rankOne z)) := by
  have hw := wVec_rankOne_identity G H x y z
  unfold gtClearedPoly cleared
  linear_combination -H (rankOne x) (rankOne y) / 2 * hw

/-- All nonconstant-unit terms cancel; no regularity is needed for this polynomial identity. -/
theorem unit_scalar_cancellation (t r s a b c k d e τ ρ lx ly lz : K) :
    cleared (ρ * t) (ρ * r) (ρ * s) (ρ * a) (ρ * b) (ρ * c)
      (ρ * k + lz * t) (ρ * d + ly * r) (ρ * e + lx * s)
      (ρ * τ + lx * c + ly * b + lz * a) =
      ρ ^ 4 * cleared t r s a b c k d e τ := by
  unfold cleared
  ring

/-- Universal shear cancellation, with the minus-sign pullback convention. -/
theorem shear_scalar_cancellation (t r s a b c k d e τ u v w : K) :
    cleared t r s (a - 2 * t * u) (b - 2 * r * v) (c - 2 * s * w)
      (k - r * w - s * v) (d - t * w - s * u) (e - t * v - r * u)
      (τ - 2 * u * k - 2 * v * d - 2 * w * e +
        2 * (t * v * w + r * u * w + s * u * v)) =
      cleared t r s a b c k d e τ := by
  unfold cleared
  ring

/-- Hessian of the product of a unit and a defining function vanishing at zero. -/
def unitH (ρ : K) (L ℓ : Mat K n →ₗ[K] K) (H : Hess K n) : Hess K n :=
  ρ • H + L.smulRight ℓ + ℓ.smulRight L

omit [CharZero K] in
lemma unitH_apply (ρ : K) (L ℓ : Mat K n →ₗ[K] K) (H : Hess K n) (A B : Mat K n) :
    unitH ρ L ℓ H A B = ρ * H A B + L A * ℓ B + ℓ A * L B := rfl

/-- Third derivative of that product. `Q` is the symmetric second derivative of the unit. -/
def unitT (ρ : K) (L ℓ : Mat K n →ₗ[K] K) (Q H : Hess K n)
    (T : Mat K n → Mat K n → Mat K n → K) (A B C : Mat K n) : K :=
  ρ * T A B C + L A * H B C + L B * H A C + L C * H A B +
    Q A B * ℓ C + Q A C * ℓ B + Q B C * ℓ A

omit [CharZero K] in
lemma gDot_smul (ρ : K) (G : Mat K n) (x y : Fin n → K) :
    gDot (ρ • G) x y = ρ * gDot G x y := by
  simp only [gDot, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

omit [CharZero K] in
/-- Nullity and regularity are preserved in both directions by a nonzero defining unit. -/
theorem unit_pairing_zero_iff (ρ : K) (hρ : ρ ≠ 0) (G : Mat K n) (x y : Fin n → K) :
    gDot (ρ • G) x y = 0 ↔ gDot G x y = 0 := by
  rw [gDot_smul, mul_eq_zero]
  simp [hρ]

/-- The actual cleared polynomial, including its pole-vector term, scales by `ρ⁴`. -/
theorem unit_cleared_covariance (ρ : K) (L : Mat K n →ₗ[K] K) (Q H : Hess K n)
    (T : Mat K n → Mat K n → Mat K n → K) (G : Mat K n) (hG : G.IsSymm)
    (x y z : Fin n → K) (hx : gDot G x x = 0) (hy : gDot G y y = 0)
    (hz : gDot G z z = 0) :
    gtClearedPoly (ρ • G) (unitH ρ L (conormal G) H)
      (unitT ρ L (conormal G) Q H T) x y z = ρ ^ 4 * gtClearedPoly G H T x y z := by
  rw [gtClearedPoly_expanded, gtClearedPoly_expanded]
  simp only [gDot_smul, unitH_apply, unitT, conormal_rankOne, conormal_symOuter G hG,
    hx, hy, hz, mul_zero, zero_mul, add_zero]
  convert unit_scalar_cancellation (gDot G x y) (gDot G x z) (gDot G y z)
    (H (rankOne x) (rankOne y)) (H (rankOne x) (rankOne z))
    (H (rankOne y) (rankOne z)) (H (symOuter x y) (rankOne z))
    (H (symOuter x z) (rankOne y)) (H (rankOne x) (symOuter y z))
    (T (rankOne x) (rankOne y) (rankOne z)) ρ (L (rankOne x))
    (L (rankOne y)) (L (rankOne z)) using 1
  unfold cleared
  ring

/-- Invariance of the explicitly divided residual under every defining unit. -/
theorem unit_residual_invariant (ρ : K) (hρ : ρ ≠ 0) (L : Mat K n →ₗ[K] K)
    (Q H : Hess K n) (T : Mat K n → Mat K n → Mat K n → K)
    (G : Mat K n) (hG : G.IsSymm)
    (x y z : Fin n → K) (hx : gDot G x x = 0) (hy : gDot G y y = 0)
    (hz : gDot G z z = 0) :
    gtResidual (ρ • G) (unitH ρ L (conormal G) H)
      (unitT ρ L (conormal G) Q H T) x y z = gtResidual G H T x y z := by
  unfold gtResidual
  rw [unit_cleared_covariance ρ L Q H T G hG x y z hx hy hz]
  simp only [gDot_smul]
  have hd : 2 * (ρ * gDot G x z) * (ρ * gDot G y z) * (ρ * gDot G x y) ^ 2 =
      ρ ^ 4 * (2 * gDot G x z * gDot G y z * gDot G x y ^ 2) := by ring
  rw [hd, mul_div_mul_left _ _ (pow_ne_zero 4 hρ)]

/-- The ratio `B` on regular null pairs. -/
def gtB (G : Mat K n) (H : Hess K n) (x y : Fin n → K) : K :=
  -H (rankOne x) (rankOne y) / (2 * gDot G x y)

omit [CharZero K] in
/-- Unit invariance already holds for `B`, before differentiating. -/
theorem unit_B_invariant (ρ : K) (hρ : ρ ≠ 0) (L : Mat K n →ₗ[K] K)
    (G : Mat K n) (H : Hess K n) (x y : Fin n → K)
    (hx : gDot G x x = 0) (hy : gDot G y y = 0) :
    gtB (ρ • G) (unitH ρ L (conormal G) H) x y = gtB G H x y := by
  simp only [gtB, unitH_apply, conormal_rankOne, hx, hy, mul_zero, zero_mul,
    add_zero, gDot_smul]
  rw [show -(ρ * H (rankOne x) (rankOne y)) =
    ρ * -H (rankOne x) (rankOne y) by ring,
    show 2 * (ρ * gDot G x y) = ρ * (2 * gDot G x y) by ring,
    mul_div_mul_left _ _ hρ]

/-- Polarized quadratic term of the shear. -/
def shearC (S : Mat K n) (A B : Mat K n) : Mat K n := A * S * B + B * S * A

/-- The Hessian obtained by substitution in the cubic Taylor model. -/
def shearH (S G : Mat K n) (H : Hess K n) : Hess K n :=
  LinearMap.mk₂ K (fun A B ↦ H A B - conormal G (shearC S A B))
    (by intros; simp [shearC, Matrix.add_mul, Matrix.mul_add]; ring)
    (by intros; simp [shearC]; ring)
    (by intros; simp [shearC, Matrix.add_mul, Matrix.mul_add]; ring)
    (by intros; simp [shearC]; ring)

omit [CharZero K] in
lemma shearH_apply (S G : Mat K n) (H : Hess K n) (A B : Mat K n) :
    shearH S G H A B = H A B - conormal G (shearC S A B) := rfl

/-- Polarization of the cubic term `MSMSM` of the shear series. -/
def shearD (S : Mat K n) (A B C : Mat K n) : Mat K n :=
  A * S * B * S * C + A * S * C * S * B + B * S * A * S * C +
    B * S * C * S * A + C * S * A * S * B + C * S * B * S * A

/-- Cubic derivative of the shear pullback. -/
def shearT (S G : Mat K n) (H : Hess K n)
    (T : Mat K n → Mat K n → Mat K n → K) (A B C : Mat K n) : K :=
  T A B C - H (shearC S A B) C - H (shearC S A C) B - H (shearC S B C) A +
    conormal G (shearD S A B C)

omit [CharZero K] in
lemma outer_sandwich (S : Mat K n) (x y z w : Fin n → K) :
    vecMulVec x y * S * vecMulVec z w = gDot S y z • vecMulVec x w := by
  rw [vecMulVec_mul, vecMulVec_mul_vecMulVec, vecMulVec_smul,
    ← dotProduct_mulVec, ← gDot_eq_dotProduct]

omit [CharZero K] in
lemma conormal_outer (G : Mat K n) (x y : Fin n → K) :
    conormal G (vecMulVec x y) = gDot G y x := by
  change (G * vecMulVec x y).trace = _
  rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm, ← gDot_eq_dotProduct]

omit [CharZero K] in
lemma symOuter_as_sum (x y : Fin n → K) :
    symOuter x y = (1 / 2 : K) • (vecMulVec x y + vecMulVec y x) := by
  ext i j
  rfl

lemma shearC_rankOne (S : Mat K n) (hS : S.IsSymm) (x y : Fin n → K) :
    shearC S (rankOne x) (rankOne y) = (2 * gDot S x y) • symOuter x y := by
  change vecMulVec x x * S * vecMulVec y y + vecMulVec y y * S * vecMulVec x x = _
  rw [outer_sandwich, outer_sandwich, gDot_comm hS y x, symOuter_as_sum]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply]
  ring

lemma conormal_shearC_rankOne (S G : Mat K n) (hS : S.IsSymm) (hG : G.IsSymm)
    (x y : Fin n → K) :
    conormal G (shearC S (rankOne x) (rankOne y)) =
      2 * gDot G x y * gDot S x y := by
  rw [shearC_rankOne S hS, map_smul, conormal_symOuter G hG, smul_eq_mul]
  ring

lemma conormal_shearC_mixed (S G : Mat K n) (hS : S.IsSymm) (hG : G.IsSymm)
    (x y z : Fin n → K) :
    conormal G (shearC S (symOuter x z) (rankOne y)) =
      gDot G x y * gDot S y z + gDot G y z * gDot S x y := by
  rw [symOuter_as_sum]
  change conormal G (_ * S * vecMulVec y y + vecMulVec y y * S * _) = _
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
    map_add, map_smul, outer_sandwich, conormal_outer, smul_eq_mul]
  rw [gDot_comm hS z y, gDot_comm hS y x, gDot_comm hG y x, gDot_comm hG z y]
  ring

omit [CharZero K] in
lemma conormal_rank_chain (S G : Mat K n) (x y z : Fin n → K) :
    conormal G (rankOne x * S * rankOne y * S * rankOne z) =
      gDot S x y * gDot S y z * gDot G z x := by
  change conormal G (vecMulVec x x * S * vecMulVec y y * S * vecMulVec z z) = _
  rw [outer_sandwich, Matrix.smul_mul, Matrix.smul_mul, outer_sandwich]
  simp only [map_smul, conormal_outer, smul_eq_mul]
  ring

omit [CharZero K] in
lemma conormal_shearD_rankOne (S G : Mat K n) (hS : S.IsSymm) (hG : G.IsSymm)
    (x y z : Fin n → K) :
    conormal G (shearD S (rankOne x) (rankOne y) (rankOne z)) =
      2 * (gDot G x y * gDot S x z * gDot S y z +
        gDot G x z * gDot S x y * gDot S y z +
        gDot G y z * gDot S x y * gDot S x z) := by
  simp only [shearD, map_add, conormal_rank_chain]
  rw [gDot_comm hS z y, gDot_comm hS y x, gDot_comm hS z x,
    gDot_comm hG z x, gDot_comm hG y x, gDot_comm hG z y]
  ring

/-- The Hessian correction on rank-one pairs is derived from matrix multiplication. -/
theorem shear_h_transformation (S G : Mat K n) (hS : S.IsSymm) (hG : G.IsSymm)
    (H : Hess K n) (x y : Fin n → K) :
    shearH S G H (rankOne x) (rankOne y) =
      H (rankOne x) (rankOne y) - 2 * gDot G x y * gDot S x y := by
  rw [shearH_apply, conormal_shearC_rankOne S G hS hG]

/-- The cubic correction is derived on the three rank-one inputs. -/
theorem shear_T_transformation (S G : Mat K n) (hS : S.IsSymm) (hG : G.IsSymm)
    (H : Hess K n) (hH : ∀ A B, H A B = H B A)
    (T : Mat K n → Mat K n → Mat K n → K) (x y z : Fin n → K) :
    shearT S G H T (rankOne x) (rankOne y) (rankOne z) =
      T (rankOne x) (rankOne y) (rankOne z) -
        2 * gDot S x y * H (symOuter x y) (rankOne z) -
        2 * gDot S x z * H (symOuter x z) (rankOne y) -
        2 * gDot S y z * H (rankOne x) (symOuter y z) +
        2 * (gDot G x y * gDot S x z * gDot S y z +
          gDot G x z * gDot S x y * gDot S y z +
          gDot G y z * gDot S x y * gDot S x z) := by
  simp only [shearT, shearC_rankOne S hS, map_smul, LinearMap.smul_apply, smul_eq_mul,
    conormal_shearD_rankOne S G hS hG]
  rw [hH (symOuter y z) (rankOne x)]

/-- Covariance of the concrete five-term polynomial under the shear Taylor law. -/
theorem shear_cleared_invariant (S G : Mat K n) (hS : S.IsSymm) (hG : G.IsSymm)
    (H : Hess K n) (hH : ∀ A B, H A B = H B A)
    (T : Mat K n → Mat K n → Mat K n → K) (x y z : Fin n → K) :
    gtClearedPoly G (shearH S G H) (shearT S G H T) x y z =
      gtClearedPoly G H T x y z := by
  rw [gtClearedPoly_expanded, gtClearedPoly_expanded]
  simp only [shear_h_transformation S G hS hG, shearH_apply,
    conormal_shearC_mixed S G hS hG, shear_T_transformation S G hS hG H hH]
  have he : conormal G (shearC S (rankOne x) (symOuter y z)) =
      gDot G x y * gDot S x z + gDot G x z * gDot S x y := by
    rw [shearC, add_comm]
    exact conormal_shearC_mixed S G hS hG y x z |>.trans (by
      rw [gDot_comm hG y x, gDot_comm hS y x])
  rw [he, gDot_comm hS z y, gDot_comm hG z y]
  convert shear_scalar_cancellation (gDot G x y) (gDot G x z) (gDot G y z)
    (H (rankOne x) (rankOne y)) (H (rankOne x) (rankOne z))
    (H (rankOne y) (rankOne z)) (H (symOuter x y) (rankOne z))
    (H (symOuter x z) (rankOne y)) (H (rankOne x) (symOuter y z))
    (T (rankOne x) (rankOne y) (rankOne z)) (gDot S x y) (gDot S x z)
    (gDot S y z) using 1
  unfold cleared
  ring

/-- Shear invariance of the explicit rational residual. -/
theorem shear_residual_invariant (S G : Mat K n) (hS : S.IsSymm) (hG : G.IsSymm)
    (H : Hess K n) (hH : ∀ A B, H A B = H B A)
    (T : Mat K n → Mat K n → Mat K n → K) (x y z : Fin n → K) :
    gtResidual G (shearH S G H) (shearT S G H T) x y z = gtResidual G H T x y z := by
  unfold gtResidual
  rw [shear_cleared_invariant S G hS hG H hH]

/-- With this pullback convention `B` acquires `+xᵀSy`. -/
theorem shear_B_transformation (S G : Mat K n) (hS : S.IsSymm) (hG : G.IsSymm)
    (H : Hess K n) (x y : Fin n → K) (ht : gDot G x y ≠ 0) :
    gtB G (shearH S G H) x y = gtB G H x y + gDot S x y := by
  simp only [gtB, shear_h_transformation S G hS hG]
  field_simp
  ring

/-- Pullback on matrix directions for a congruence. -/
def congrMap (A : Mat K n) : Mat K n →ₗ[K] Mat K n where
  toFun U := Aᵀ * U * A
  map_add' := by intros; simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' := by intros; simp

/-- Hessian pullback by the linear congruence substitution. -/
def congrH (A : Mat K n) (H : Hess K n) : Hess K n :=
  (H.comp (congrMap A)).compl₂ (congrMap A)

/-- Third-jet pullback by the same substitution. -/
def congrT (A : Mat K n) (T : Mat K n → Mat K n → Mat K n → K)
    (U V W : Mat K n) : K := T (congrMap A U) (congrMap A V) (congrMap A W)

omit [CharZero K] in
lemma congrMap_outer (A : Mat K n) (x y : Fin n → K) :
    congrMap A (vecMulVec x y) = vecMulVec (Aᵀ *ᵥ x) (Aᵀ *ᵥ y) := by
  change Aᵀ * vecMulVec x y * A = _
  rw [mul_vecMulVec, vecMulVec_mul, mulVec_transpose A y]

omit [CharZero K] in
lemma congrMap_rankOne (A : Mat K n) (x : Fin n → K) :
    congrMap A (rankOne x) = rankOne (Aᵀ *ᵥ x) := congrMap_outer A x x

omit [CharZero K] in
lemma congrMap_symOuter (A : Mat K n) (x y : Fin n → K) :
    congrMap A (symOuter x y) = symOuter (Aᵀ *ᵥ x) (Aᵀ *ᵥ y) := by
  simp only [symOuter_as_sum, map_smul, map_add, congrMap_outer]

omit [CharZero K] in
lemma congr_pairing (A G : Mat K n) (x y : Fin n → K) :
    gDot (A * G * Aᵀ) x y = gDot G (Aᵀ *ᵥ x) (Aᵀ *ᵥ y) := by
  simp only [gDot_eq_dotProduct, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
  rw [dotProduct_mulVec x A, ← mulVec_transpose]

/-- Congruence covariance follows by contraction, before any null restriction. -/
theorem congr_residual_pullback (A G : Mat K n) (H : Hess K n)
    (T : Mat K n → Mat K n → Mat K n → K) (x y z : Fin n → K) :
    gtResidual (A * G * Aᵀ) (congrH A H) (congrT A T) x y z =
      gtResidual G H T (Aᵀ *ᵥ x) (Aᵀ *ᵥ y) (Aᵀ *ᵥ z) := by
  unfold gtResidual
  rw [gtClearedPoly_expanded, gtClearedPoly_expanded]
  simp only [congr_pairing, congrH, LinearMap.compl₂_apply, LinearMap.comp_apply,
    congrT, congrMap_rankOne, congrMap_symOuter]

omit [CharZero K] in
lemma inverse_transpose_transport (A B : Mat K n) (hBA : B * A = 1) (x : Fin n → K) :
    Aᵀ *ᵥ (Bᵀ *ᵥ x) = x := by
  rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hBA, transpose_one, one_mulVec]

/-- Transport uses the inverse transpose of the congruence matrix. -/
theorem congr_residual_invariant (A B G : Mat K n) (hBA : B * A = 1) (H : Hess K n)
    (T : Mat K n → Mat K n → Mat K n → K) (x y z : Fin n → K) :
    gtResidual (A * G * Aᵀ) (congrH A H) (congrT A T)
      (Bᵀ *ᵥ x) (Bᵀ *ᵥ y) (Bᵀ *ᵥ z) = gtResidual G H T x y z := by
  rw [congr_residual_pullback]
  simp only [inverse_transpose_transport A B hBA]

omit [CharZero K] in
/-- Pairings, hence nullity and regularity, are preserved by this transport. -/
theorem congr_pairing_invariant (A B G : Mat K n) (hBA : B * A = 1) (x y : Fin n → K) :
    gDot (A * G * Aᵀ) (Bᵀ *ᵥ x) (Bᵀ *ᵥ y) = gDot G x y := by
  rw [congr_pairing, inverse_transpose_transport A B hBA,
    inverse_transpose_transport A B hBA]

/-- Composite covariance for the explicit, derived jet transformations. -/
theorem gtResidual_composite_invariant (A B S G : Mat K n) (hBA : B * A = 1)
    (hS : S.IsSymm) (hG : G.IsSymm) (ρ : K) (hρ : ρ ≠ 0)
    (L : Mat K n →ₗ[K] K) (Q H : Hess K n) (hH : ∀ U V, H U V = H V U)
    (T : Mat K n → Mat K n → Mat K n → K) (x y z : Fin n → K)
    (hx : gDot G x x = 0) (hy : gDot G y y = 0) (hz : gDot G z z = 0) :
    gtResidual (A * (ρ • G) * Aᵀ)
      (congrH A (unitH ρ L (conormal G) (shearH S G H)))
      (congrT A (unitT ρ L (conormal G) Q (shearH S G H) (shearT S G H T)))
      (Bᵀ *ᵥ x) (Bᵀ *ᵥ y) (Bᵀ *ᵥ z) = gtResidual G H T x y z := by
  rw [congr_residual_invariant A B _ hBA,
    unit_residual_invariant ρ hρ L Q _ _ G hG x y z hx hy hz,
    shear_residual_invariant S G hS hG H hH]

/-- Vanishing is invariant under the composite, in both directions. -/
theorem gtResidual_vanishing_invariant (A B S G : Mat K n) (hBA : B * A = 1)
    (hS : S.IsSymm) (hG : G.IsSymm) (ρ : K) (hρ : ρ ≠ 0)
    (L : Mat K n →ₗ[K] K) (Q H : Hess K n) (hH : ∀ U V, H U V = H V U)
    (T : Mat K n → Mat K n → Mat K n → K) (x y z : Fin n → K)
    (hx : gDot G x x = 0) (hy : gDot G y y = 0) (hz : gDot G z z = 0) :
    gtResidual (A * (ρ • G) * Aᵀ)
      (congrH A (unitH ρ L (conormal G) (shearH S G H)))
      (congrT A (unitT ρ L (conormal G) Q (shearH S G H) (shearT S G H T)))
      (Bᵀ *ᵥ x) (Bᵀ *ᵥ y) (Bᵀ *ᵥ z) = 0 ↔ gtResidual G H T x y z = 0 := by
  rw [gtResidual_composite_invariant A B S G hBA hS hG ρ hρ L Q H hH T x y z hx hy hz]

/-- Dividing the adapted-chart obstruction gives exactly `-c r s`. -/
theorem adapted_chart_divided_residual (J : Mat K n) (hJ : J.IsSymm)
    (c : K) (x y z : Fin n → K) (ht : gDot J x y ≠ 0)
    (hr : gDot J x z ≠ 0) (hs : gDot J y z ≠ 0) :
    gtResidual J 0 (fun U V W ↦ c * e3Polar J U V W) x y z =
      -c * gDot J x z * gDot J y z := by
  unfold gtResidual
  rw [adapted_chart_gt_residual J hJ]
  field_simp

/-- A regular null-triple test excludes every nonzero cubic parameter throughout this orbit. -/
theorem composite_adapted_forces_c_zero (A B S J : Mat K n) (hBA : B * A = 1)
    (hS : S.IsSymm) (hJ : J.IsSymm) (ρ : K) (hρ : ρ ≠ 0)
    (L : Mat K n →ₗ[K] K) (Q : Hess K n) (c : K) (x y z : Fin n → K)
    (hx : gDot J x x = 0) (hy : gDot J y y = 0) (hz : gDot J z z = 0)
    (ht : gDot J x y ≠ 0) (hr : gDot J x z ≠ 0) (hs : gDot J y z ≠ 0)
    (hE : gtResidual (A * (ρ • J) * Aᵀ)
      (congrH A (unitH ρ L (conormal J) (shearH S J 0)))
      (congrT A (unitT ρ L (conormal J) Q (shearH S J 0)
        (shearT S J 0 (fun U V W ↦ c * e3Polar J U V W))))
      (Bᵀ *ᵥ x) (Bᵀ *ᵥ y) (Bᵀ *ᵥ z) = 0) : c = 0 := by
  rw [gtResidual_composite_invariant A B S J hBA hS hJ ρ hρ L Q 0 (by simp)
    _ x y z hx hy hz, adapted_chart_divided_residual J hJ c x y z ht hr hs] at hE
  exact neg_eq_zero.mp (((mul_eq_zero.mp hE).resolve_right hs |> mul_eq_zero.mp).resolve_right hr)

/-- The third derivative as an actual trilinear map, for the Taylor calculations. -/
abbrev Third (K : Type*) [Field K] (n : ℕ) :=
  Mat K n →ₗ[K] Mat K n →ₗ[K] Mat K n →ₗ[K] K

/-- Multilinear expansion of the Taylor model along
`ε v₀ + ε² v₁ + ε³ v₂`; all powers up to nine are retained. -/
noncomputable def substitutionPoly (ℓ : Mat K n →ₗ[K] K) (H : Hess K n) (T : Third K n)
    (v : Fin 3 → Mat K n) : Polynomial K :=
  (∑ i, C (ℓ (v i)) * X ^ (i.val + 1)) +
  (∑ i, ∑ j, C (H (v i) (v j) / 2) * X ^ (i.val + j.val + 2)) +
  ∑ i, ∑ j, ∑ k, C (T (v i) (v j) (v k) / 6) *
    X ^ (i.val + j.val + k.val + 3)

/-- The polynomial really evaluates to the original cubic Taylor model after substitution. -/
theorem substitutionPoly_eval (ℓ : Mat K n →ₗ[K] K) (H : Hess K n) (T : Third K n)
    (v : Fin 3 → Mat K n) (ε : K) :
    (substitutionPoly ℓ H T v).eval ε =
      let U := ε • v 0 + ε ^ 2 • v 1 + ε ^ 3 • v 2
      ℓ U + H U U / 2 + T U U U / 6 := by
  simp [substitutionPoly, Fin.sum_univ_succ, map_add, map_smul,
    LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

omit [CharZero K] in
lemma substitution_coeff_one (ℓ : Mat K n →ₗ[K] K) (H : Hess K n) (T : Third K n)
    (v : Fin 3 → Mat K n) : (substitutionPoly ℓ H T v).coeff 1 = ℓ (v 0) := by
  norm_num [substitutionPoly, Fin.sum_univ_succ, coeff_add, coeff_C_mul_X_pow]

omit [CharZero K] in
lemma substitution_coeff_two (ℓ : Mat K n →ₗ[K] K) (H : Hess K n) (T : Third K n)
    (v : Fin 3 → Mat K n) :
    (substitutionPoly ℓ H T v).coeff 2 = ℓ (v 1) + H (v 0) (v 0) / 2 := by
  norm_num [substitutionPoly, Fin.sum_univ_succ, coeff_add, coeff_C_mul_X_pow]

lemma substitution_coeff_three (ℓ : Mat K n →ₗ[K] K) (H : Hess K n) (T : Third K n)
    (v : Fin 3 → Mat K n) :
    (substitutionPoly ℓ H T v).coeff 3 = ℓ (v 2) +
      (H (v 0) (v 1) + H (v 1) (v 0)) / 2 + T (v 0) (v 0) (v 0) / 6 := by
  norm_num [substitutionPoly, Fin.sum_univ_succ, coeff_add, coeff_C_mul_X_pow]
  ring

/-- Direct shear substitution, rather than a polynomial built from the desired answer. -/
noncomputable def shearPoly (S G : Mat K n) (H : Hess K n) (T : Third K n) (U : Mat K n) :
    Polynomial K :=
  substitutionPoly (conormal G) H T ![U, -(U * S * U), U * S * U * S * U]

omit [CharZero K] in
/-- The linear coefficient is unchanged by shear. -/
theorem shear_coeff_one (S G : Mat K n) (H : Hess K n) (T : Third K n) (U : Mat K n) :
    (shearPoly S G H T U).coeff 1 = conormal G U := by
  exact substitution_coeff_one _ _ _ _

/-- The coefficient of `ε²` is half the derived Hessian. -/
theorem shear_coeff_two (S G : Mat K n) (H : Hess K n) (T : Third K n) (U : Mat K n) :
    (shearPoly S G H T U).coeff 2 = shearH S G H U U / 2 := by
  rw [shearPoly, substitution_coeff_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, shearH_apply, shearC, map_neg, map_add]
  ring

/-- The coefficient of `ε³` is one sixth of the derived cubic. -/
theorem shear_coeff_three (S G : Mat K n) (H : Hess K n) (hH : ∀ U V, H U V = H V U)
    (T : Third K n) (U : Mat K n) :
    (shearPoly S G H T U).coeff 3 =
      shearT S G H (fun A B C ↦ T A B C) U U U / 6 := by
  rw [shearPoly, substitution_coeff_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons,
    shearT, shearC, shearD, map_neg, map_add, LinearMap.add_apply, LinearMap.neg_apply]
  rw [hH U (U * S * U)]
  ring

/-- Polynomial value of the original Taylor model along the straight line `ε U`. -/
noncomputable def taylorPoly (ℓ : Mat K n →ₗ[K] K) (H : Hess K n)
    (T : Mat K n → Mat K n → Mat K n → K) (U : Mat K n) : Polynomial K :=
  C (ℓ U) * X + C (H U U / 2) * X ^ 2 + C (T U U U / 6) * X ^ 3

/-- Direct multiplication by the quadratic Taylor model of a defining unit. -/
noncomputable def unitPoly (ρ : K) (L ℓ : Mat K n →ₗ[K] K) (Q H : Hess K n)
    (T : Mat K n → Mat K n → Mat K n → K) (U : Mat K n) : Polynomial K :=
  (C ρ + C (L U) * X + C (Q U U / 2) * X ^ 2) * taylorPoly ℓ H T U

omit [CharZero K] in
/-- The linear coefficient derives the conormal scaling, including its scalar value. -/
theorem unit_coeff_one (ρ : K) (L ℓ : Mat K n →ₗ[K] K) (Q H : Hess K n)
    (T : Mat K n → Mat K n → Mat K n → K) (U : Mat K n) :
    (unitPoly ρ L ℓ Q H T U).coeff 1 = ρ * ℓ U := by
  norm_num [unitPoly, taylorPoly, coeff_mul, Finset.Nat.antidiagonal_succ,
    Finset.Nat.antidiagonal_zero, coeff_add, coeff_C_mul_X_pow]

/-- The second coefficient derives the entire Hessian law of multiplication by a unit. -/
theorem unit_coeff_two (ρ : K) (L ℓ : Mat K n →ₗ[K] K) (Q H : Hess K n)
    (T : Mat K n → Mat K n → Mat K n → K) (U : Mat K n) :
    (unitPoly ρ L ℓ Q H T U).coeff 2 = unitH ρ L ℓ H U U / 2 := by
  norm_num [unitPoly, taylorPoly, coeff_mul, coeff_X, Finset.Nat.antidiagonal_succ,
    Finset.Nat.antidiagonal_zero, coeff_add, coeff_C_mul_X_pow, unitH_apply]
  ring

/-- The third coefficient derives the entire cubic law, including the unit's second derivative. -/
theorem unit_coeff_three (ρ : K) (L ℓ : Mat K n →ₗ[K] K) (Q H : Hess K n)
    (T : Mat K n → Mat K n → Mat K n → K) (U : Mat K n) :
    (unitPoly ρ L ℓ Q H T U).coeff 3 = unitT ρ L ℓ Q H T U U U / 6 := by
  norm_num [unitPoly, taylorPoly, coeff_mul, coeff_X, Finset.Nat.antidiagonal_succ,
    Finset.Nat.antidiagonal_zero, coeff_add, coeff_C_mul_X_pow, unitT]
  ring

/-- Finite-difference polarization of a quadratic diagonal, with its Taylor normalization. -/
def polarTwo (f : Mat K n → K) (U V : Mat K n) : K := f (U + V) - f U - f V

/-- Finite-difference polarization of a cubic diagonal, with its Taylor normalization. -/
def polarThree (f : Mat K n → K) (U V W : Mat K n) : K :=
  f (U + V + W) - f (U + V) - f (U + W) - f (V + W) + f U + f V + f W

/-- Polarization derives every mixed Hessian entry from the shear substitution. -/
theorem shear_coeff_two_polarized (S G : Mat K n) (H : Hess K n)
    (hH : ∀ U V, H U V = H V U) (T : Third K n) (U V : Mat K n) :
    polarTwo (fun M ↦ (shearPoly S G H T M).coeff 2) U V = shearH S G H U V := by
  simp only [polarTwo, shear_coeff_two, shearH_apply, shearC, map_add, LinearMap.add_apply]
  rw [hH V U]
  ring

/-- Polarization derives every mixed cubic entry from the shear substitution.
The only inputs are the usual symmetry and multilinearity of Taylor derivatives. -/
theorem shear_coeff_three_polarized (S G : Mat K n) (H : Hess K n)
    (hH : ∀ U V, H U V = H V U) (T : Third K n)
    (h₁₂ : ∀ U V W, T U V W = T V U W) (h₂₃ : ∀ U V W, T U V W = T U W V)
    (U V W : Mat K n) :
    polarThree (fun M ↦ (shearPoly S G H T M).coeff 3) U V W =
      shearT S G H (fun A B C ↦ T A B C) U V W := by
  simp only [polarThree, shear_coeff_three S G H hH, shearT, shearC, shearD,
    Matrix.mul_add, Matrix.add_mul, map_add, LinearMap.add_apply]
  simp only [hH, h₁₂, h₂₃]
  ring

/-- Mixed Hessian entries of a unit multiple are obtained by polarization of the product. -/
theorem unit_coeff_two_polarized (ρ : K) (L ℓ : Mat K n →ₗ[K] K) (Q H : Hess K n)
    (hH : ∀ U V, H U V = H V U) (T : Third K n) (U V : Mat K n) :
    polarTwo (fun M ↦ (unitPoly ρ L ℓ Q H (fun A B C ↦ T A B C) M).coeff 2) U V =
      unitH ρ L ℓ H U V := by
  simp only [polarTwo, unit_coeff_two, unitH_apply, map_add, LinearMap.add_apply]
  rw [hH V U]
  ring

/-- Mixed third derivatives of a unit multiple, including its polarized second derivative. -/
theorem unit_coeff_three_polarized (ρ : K) (L ℓ : Mat K n →ₗ[K] K) (Q H : Hess K n)
    (hQ : ∀ U V, Q U V = Q V U) (hH : ∀ U V, H U V = H V U) (T : Third K n)
    (h₁₂ : ∀ U V W, T U V W = T V U W) (h₂₃ : ∀ U V W, T U V W = T U W V)
    (U V W : Mat K n) :
    polarThree (fun M ↦ (unitPoly ρ L ℓ Q H (fun A B C ↦ T A B C) M).coeff 3) U V W =
      unitT ρ L ℓ Q H (fun A B C ↦ T A B C) U V W := by
  simp only [polarThree, unit_coeff_three, unitT, map_add, LinearMap.add_apply]
  simp only [hQ, hH, h₁₂, h₂₃]
  ring

omit [CharZero K] in
/-- The full Taylor polynomial transforms by the congruence substitution. -/
theorem congr_taylor_substitution (A G : Mat K n) (H : Hess K n)
    (T : Mat K n → Mat K n → Mat K n → K) (U : Mat K n) :
    taylorPoly (conormal (A * G * Aᵀ)) (congrH A H) (congrT A T) U =
      taylorPoly (conormal G) H T (congrMap A U) := by
  have hℓ : conormal (A * G * Aᵀ) U = conormal G (congrMap A U) := by
    change (A * G * Aᵀ * U).trace = (G * (Aᵀ * U * A)).trace
    simp only [Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm A]
    simp only [Matrix.mul_assoc]
  simp only [taylorPoly, congrH, congrT, LinearMap.compl₂_apply, LinearMap.comp_apply, hℓ]

omit [CharZero K] in
/-- The composite scales every pairing by precisely the value of its defining unit. -/
theorem composite_pairing (A B G : Mat K n) (hBA : B * A = 1) (ρ : K)
    (x y : Fin n → K) :
    gDot (A * (ρ • G) * Aᵀ) (Bᵀ *ᵥ x) (Bᵀ *ᵥ y) = ρ * gDot G x y := by
  rw [congr_pairing_invariant A B _ hBA, gDot_smul]

omit [CharZero K] in
/-- Nullity and regularity of all three transported pairings follow from the same scalar law. -/
theorem composite_pairing_zero_iff (A B G : Mat K n) (hBA : B * A = 1)
    (ρ : K) (hρ : ρ ≠ 0) (x y : Fin n → K) :
    gDot (A * (ρ • G) * Aᵀ) (Bᵀ *ᵥ x) (Bᵀ *ᵥ y) = 0 ↔ gDot G x y = 0 := by
  rw [composite_pairing A B G hBA, mul_eq_zero]
  simp [hρ]

omit [CharZero K] in
lemma conormal_smul (ρ : K) (G U : Mat K n) : conormal (ρ • G) U = ρ * conormal G U := by
  simp [conormal_apply]

omit [CharZero K] in
/-- Identification of the derived linear coefficient with the scaled symbol matrix. -/
theorem unit_symbol_coefficient (ρ : K) (L : Mat K n →ₗ[K] K) (G : Mat K n)
    (Q H : Hess K n) (T : Mat K n → Mat K n → Mat K n → K) (U : Mat K n) :
    (unitPoly ρ L (conormal G) Q H T U).coeff 1 = conormal (ρ • G) U := by
  rw [unit_coeff_one, conormal_smul]

/-- Direct evaluation of multiplication by the unit's quadratic Taylor model. -/
theorem unitPoly_eval (ρ : K) (L ℓ : Mat K n →ₗ[K] K) (Q H : Hess K n)
    (T : Mat K n → Mat K n → Mat K n → K) (U : Mat K n) (ε : K) :
    (unitPoly ρ L ℓ Q H T U).eval ε =
      (ρ + ε * L U + ε ^ 2 * Q U U / 2) *
        (ε * ℓ U + ε ^ 2 * H U U / 2 + ε ^ 3 * T U U U / 6) := by
  simp only [unitPoly, taylorPoly, eval_mul, eval_add, eval_C, eval_X, eval_pow]
  ring

/-- Full direct substitution: the quadratic unit multiplied by the cubic Taylor
model evaluated on the degree-three shear truncation. Higher powers are retained. -/
noncomputable def transformedPoly (ρ : K) (L : Mat K n →ₗ[K] K) (Q : Hess K n)
    (S G : Mat K n) (H : Hess K n) (T : Third K n) (U : Mat K n) : Polynomial K :=
  (C ρ + C (L U) * X + C (Q U U / 2) * X ^ 2) * shearPoly S G H T U

omit [CharZero K] in
lemma shear_coeff_zero (S G : Mat K n) (H : Hess K n) (T : Third K n) (U : Mat K n) :
    (shearPoly S G H T U).coeff 0 = 0 := by
  norm_num [shearPoly, substitutionPoly, Fin.sum_univ_succ, coeff_add, coeff_C_mul_X_pow]

omit [CharZero K] in
/-- The complete substituted polynomial has the expected conormal coefficient. -/
theorem transformed_coeff_one (ρ : K) (L : Mat K n →ₗ[K] K) (Q : Hess K n)
    (S G : Mat K n) (H : Hess K n) (T : Third K n) (U : Mat K n) :
    (transformedPoly ρ L Q S G H T U).coeff 1 = conormal (ρ • G) U := by
  rw [conormal_smul]
  norm_num [transformedPoly, coeff_mul, Finset.Nat.antidiagonal_succ,
    Finset.Nat.antidiagonal_zero, shear_coeff_zero, shear_coeff_one]

/-- The complete substituted polynomial derives the composite Hessian. -/
theorem transformed_coeff_two (ρ : K) (L : Mat K n →ₗ[K] K) (Q : Hess K n)
    (S G : Mat K n) (H : Hess K n) (T : Third K n) (U : Mat K n) :
    (transformedPoly ρ L Q S G H T U).coeff 2 =
      unitH ρ L (conormal G) (shearH S G H) U U / 2 := by
  norm_num [transformedPoly, coeff_mul, Finset.Nat.antidiagonal_succ,
    Finset.Nat.antidiagonal_zero, shear_coeff_zero, shear_coeff_one, shear_coeff_two,
    unitH_apply]
  ring

/-- The complete substituted polynomial derives the composite cubic. -/
theorem transformed_coeff_three (ρ : K) (L : Mat K n →ₗ[K] K) (Q : Hess K n)
    (S G : Mat K n) (H : Hess K n) (hH : ∀ U V, H U V = H V U)
    (T : Third K n) (U : Mat K n) :
    (transformedPoly ρ L Q S G H T U).coeff 3 =
      unitT ρ L (conormal G) Q (shearH S G H)
        (shearT S G H (fun A B C ↦ T A B C)) U U U / 6 := by
  norm_num [transformedPoly, coeff_mul, coeff_X, Finset.Nat.antidiagonal_succ,
    Finset.Nat.antidiagonal_zero, shear_coeff_zero, shear_coeff_one, shear_coeff_two,
    shear_coeff_three S G H hH, unitT]
  ring

omit [CharZero K] in
/-- A symmetric upper shear is symplectic in Mathlib's block convention. -/
theorem shear_block_symplectic (S : Mat K n) (hS : S.IsSymm) :
    fromBlocks (1 : Mat K n) S 0 1 ∈ symplecticGroup (Fin n) K := by
  apply SymplecticGroup.fromBlocks_mem_iff.mpr
  simpa only [transpose_one, transpose_zero, mul_zero, zero_mul, mul_one, one_mul,
    sub_zero] using
    (show (0 : Mat K n) = 0 ∧ Sᵀ = S ∧ (1 : Mat K n) = 1 from ⟨rfl, hS.eq, rfl⟩)

omit [CharZero K] in
/-- The actual symplectic stabilizer of the horizontal plane factors as a
congruence block and a symmetric shear. No transformation law is assumed. -/
theorem symplectic_stabilizer_factorization (a b d : Mat K n)
    (h : fromBlocks a b 0 d ∈ symplecticGroup (Fin n) K) :
    ∃ S : Mat K n, S.IsSymm ∧ dᵀ * a = 1 ∧ a * dᵀ = 1 ∧
      fromBlocks a b 0 d = fromBlocks a 0 0 d * fromBlocks 1 S 0 1 := by
  obtain ⟨_, hbd, had⟩ := SymplecticGroup.fromBlocks_mem_iff.mp h
  simp only [transpose_zero, zero_mul, sub_zero] at had
  have hda : dᵀ * a = 1 := by
    simpa only [transpose_mul, transpose_transpose, transpose_one] using
      congrArg Matrix.transpose had
  have had' : a * dᵀ = 1 := mul_eq_one_comm.mpr hda
  have hs : (dᵀ * b).IsSymm := by
    change (dᵀ * b)ᵀ = dᵀ * b
    rw [transpose_mul, transpose_transpose, hbd]
  refine ⟨dᵀ * b, hs, hda, had', ?_⟩
  rw [fromBlocks_multiply]
  simp only [mul_one, mul_zero, zero_mul, add_zero, zero_add]
  rw [← Matrix.mul_assoc, had', one_mul]

omit [CharZero K] in
/-- Multiplication by the shear denominator leaves exactly a degree-four error.
Thus the substitution used above is the degree-three shear series, algebraically. -/
theorem shear_series_remainder (S U : Mat K n) :
    (U - U * S * U + U * S * U * S * U) * (1 + S * U) =
      U + U * S * U * S * U * S * U := by
  noncomm_ring

end IntegrableSystems.HeavenlyLattice.FKNGTCovariance
