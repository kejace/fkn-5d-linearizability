module

public import IntegrableSystems.HeavenlyLattice.FKNQuadricVanishing

import Mathlib
import IntegrableSystems.HeavenlyLattice.FKNGTCovariance

/-!
# Reconstruction, the five-term residual, and the symbol Riccati equation

The normalization is that of `FKNGibbonsTsarev.gtClearedPoly`. The Hessian
reconstruction and its first variation are algebraic identities on matrices;
no inverse of the symbol occurs. In particular the gauge matrix and its
variation cancel from the residual on null triples.
-/

public section

noncomputable section

namespace IntegrableSystems.HeavenlyLattice.FKNSymbolRiccati

open Matrix Polynomial FKNGibbonsTsarev FKNQuadricVanishing
open scoped BigOperators

variable {K : Type*} [Field K] {d : ℕ}

/-- The reconstructed Hessian on two rank-one directions. -/
def hSC (G S C : Matrix (Fin d) (Fin d) K) (x y : Fin d → K) : K :=
  -2 * gDot G x y * gDot S x y +
    gDot G x x * gDot C y y + gDot G y y * gDot C x x

/-- Polarized symbol differential, including the transverse gauge term. -/
def symbolDifferential (G S C Z : Matrix (Fin d) (Fin d) K) :
    Matrix (Fin d) (Fin d) K :=
  -S * Z * G - G * Z * S + (C * Z).trace • G + (G * Z).trace • C

/-- Variation of the reconstructed Hessian with the vectors held fixed. -/
def hSCVariation (G S C D sigma dC : Matrix (Fin d) (Fin d) K)
    (x y : Fin d → K) : K :=
  -2 * (gDot D x y * gDot S x y + gDot G x y * gDot sigma x y) +
    gDot D x x * gDot C y y + gDot G x x * gDot dC y y +
    gDot D y y * gDot C x x + gDot G y y * gDot dC x x

private lemma dot_add_left (A : Matrix (Fin d) (Fin d) K) (x y z : Fin d → K) :
    gDot A (x + y) z = gDot A x z + gDot A y z := by
  simp only [gDot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private lemma dot_add_right (A : Matrix (Fin d) (Fin d) K) (x y z : Fin d → K) :
    gDot A x (y + z) = gDot A x y + gDot A x z := by
  simp only [gDot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma dot_matrix_add (A B : Matrix (Fin d) (Fin d) K) (x y : Fin d → K) :
    gDot (A + B) x y = gDot A x y + gDot B x y := by
  simp only [gDot, Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

private lemma dot_matrix_sub (A B : Matrix (Fin d) (Fin d) K) (x y : Fin d → K) :
    gDot (A - B) x y = gDot A x y - gDot B x y := by
  simp only [gDot, Matrix.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]

private lemma dot_matrix_neg (A : Matrix (Fin d) (Fin d) K) (x y : Fin d → K) :
    gDot (-A) x y = -gDot A x y := by
  simp only [gDot, Matrix.neg_apply, mul_neg, neg_mul, Finset.sum_neg_distrib]

/-- Evaluation of a rank-one matrix sandwich. -/
theorem gDot_rankOne_sandwich (A B : Matrix (Fin d) (Fin d) K)
    (x z y : Fin d → K) :
    gDot (A * rankOne z * B) x y = gDot A x z * gDot B z y := by
  simp only [gDot_eq_dotProduct, ← Matrix.mulVec_mulVec]
  change x ⬝ᵥ (A *ᵥ (vecMulVec z z *ᵥ (B *ᵥ y))) = _
  rw [vecMulVec_mulVec, op_smul_eq_smul, Matrix.mulVec_smul, dotProduct_smul]
  ring

/-- The full symbol differential on a rank-one direction. -/
theorem symbolDifferential_rankOne (G S C : Matrix (Fin d) (Fin d) K)
    (x y z : Fin d → K) :
    gDot (symbolDifferential G S C (rankOne z)) x y =
      -gDot S x z * gDot G z y - gDot G x z * gDot S z y +
        gDot C z z * gDot G x y + gDot G z z * gDot C x y := by
  rw [symbolDifferential, neg_mul, neg_mul]
  simp only [dot_matrix_add, dot_matrix_sub, dot_matrix_neg, gDot_rankOne_sandwich,
    FKNGTCovariance.gDot_smul]
  rw [← FKNGTCovariance.conormal_apply, FKNGTCovariance.conormal_rankOne,
    ← FKNGTCovariance.conormal_apply, FKNGTCovariance.conormal_rankOne]
  ring

/-- The symbol equation restricted to a tangent matrix. -/
theorem symbolDifferential_tangent (G S C Z : Matrix (Fin d) (Fin d) K)
    (hZ : (G * Z).trace = 0) :
    symbolDifferential G S C Z = -S * Z * G - G * Z * S + (C * Z).trace • G := by
  simp [symbolDifferential, hZ]

private def polyDot (A : Matrix (Fin d) (Fin d) K[X]) (x y : Fin d → K[X]) : K[X] :=
  ∑ i, ∑ j, x i * A i j * y j

private lemma eval_polyDot (A : Matrix (Fin d) (Fin d) K[X])
    (x y : Fin d → K[X]) (t : K) :
    (polyDot A x y).eval t = gDot (Matrix.of fun i j ↦ (A i j).eval t)
      (fun i ↦ (x i).eval t) (fun i ↦ (y i).eval t) := by
  simp only [polyDot, gDot, Polynomial.eval_finsetSum, Polynomial.eval_mul, Matrix.of_apply]

private def polyLift
    (L : Matrix (Fin d) (Fin d) K →ₗ[K] Matrix (Fin d) (Fin d) K)
    (A : Matrix (Fin d) (Fin d) K[X]) : Matrix (Fin d) (Fin d) K[X] :=
  Matrix.of fun i j ↦ ∑ k, ∑ l, Polynomial.C ((L (Matrix.single k l 1)) i j) * A k l

private lemma eval_polyLift
    (L : Matrix (Fin d) (Fin d) K →ₗ[K] Matrix (Fin d) (Fin d) K)
    (A : Matrix (Fin d) (Fin d) K[X]) (t : K) :
    (Matrix.of fun i j ↦ (polyLift L A i j).eval t) =
      L (Matrix.of fun k l ↦ (A k l).eval t) := by
  classical
  have hex (B : Matrix (Fin d) (Fin d) K) :
      B = ∑ k, ∑ l, B k l • Matrix.single k l 1 := by
    simpa only [Matrix.smul_single, smul_eq_mul, mul_one] using Matrix.matrix_eq_sum_single B
  ext i j
  conv_rhs => rw [hex (Matrix.of fun k l ↦ (A k l).eval t)]
  simp only [polyLift, map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

private lemma dot_linear (G : Matrix (Fin d) (Fin d) K)
    (x y : Fin d → K) (a b : K) :
    gDot G (a • x + b • y) (a • x + b • y) =
      a ^ 2 * gDot G x x + a * b * (gDot G x y + gDot G y x) + b ^ 2 * gDot G y y := by
  simp only [gDot, ← Matrix.toBilin'_apply]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

private def differentialLinear (G S C : Matrix (Fin d) (Fin d) K) :
    Matrix (Fin d) (Fin d) K →ₗ[K] Matrix (Fin d) (Fin d) K :=
  -(LinearMap.mulRight K G).comp (LinearMap.mulLeft K S) -
    (LinearMap.mulRight K S).comp (LinearMap.mulLeft K G) +
    (FKNGTCovariance.conormal C).smulRight G + (FKNGTCovariance.conormal G).smulRight C

private lemma differentialLinear_apply (G S C Z : Matrix (Fin d) (Fin d) K) :
    differentialLinear G S C Z = symbolDifferential G S C Z := by
  simp [differentialLinear, symbolDifferential, FKNGTCovariance.conormal, neg_mul]

variable [CharZero K]

/-- A linear symbol derivative prescribed on null squares is prescribed on
every symmetric tangent direction, including all radical directions. -/
theorem symbol_pde_of_null_rankOne (G S C : Matrix (Fin d) (Fin d) K)
    (hG : G.IsSymm) (p : HyperbolicPair G)
    (dG : Matrix (Fin d) (Fin d) K →ₗ[K] Matrix (Fin d) (Fin d) K)
    (hDG : ∀ z, gDot G z z = 0 → dG (rankOne z) = symbolDifferential G S C (rankOne z))
    (Z : Matrix (Fin d) (Fin d) K) (hZ : Z.IsSymm) (ht : (G * Z).trace = 0) :
    dG Z = -S * Z * G - G * Z * S + (C * Z).trace • G := by
  let D := dG - differentialLinear G S C
  have hk : Submodule.span K (rankOne '' {z : Fin d → K | gDot G z z = 0}) ≤
      LinearMap.ker D := by
    apply Submodule.span_le.mpr
    rintro _ ⟨z, hz, rfl⟩
    change dG (rankOne z) - differentialLinear G S C (rankOne z) = 0
    rw [hDG z hz, differentialLinear_apply, sub_self]
  have hm : Z ∈ Submodule.span K (rankOne '' {z : Fin d → K | gDot G z z = 0}) := by
    rw [nullRankOne_span_ker_trace G hG p]
    exact ⟨hZ, ht⟩
  have he : dG Z - differentialLinear G S C Z = 0 := hk hm
  exact (sub_eq_zero.mp he).trans
    ((differentialLinear_apply G S C Z).trans (symbolDifferential_tangent G S C Z ht))

private lemma rankOne_add (x z : Fin d → K) :
    rankOne (x + z) = rankOne x + rankOne z + (2 : K) • symOuter x z := by
  ext i j
  simp only [rankOne, symOuter, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
    Pi.add_apply, smul_eq_mul]
  ring

private lemma mixed_left (G S C : Matrix (Fin d) (Fin d) K)
    (hG : G.IsSymm) (_hS : S.IsSymm) (hC : C.IsSymm)
    (H : Matrix (Fin d) (Fin d) K →ₗ[K] Matrix (Fin d) (Fin d) K →ₗ[K] K)
    (hH : ∀ u v, H (rankOne u) (rankOne v) = hSC G S C u v)
    (x z y : Fin d → K) :
    H (symOuter x z) (rankOne y) =
      -gDot G x y * gDot S z y - gDot G z y * gDot S x y +
        gDot G x z * gDot C y y + gDot G y y * gDot C x z := by
  have h := hH (x + z) y
  rw [rankOne_add] at h
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    hH, hSC, dot_add_left, dot_add_right, gDot_comm hG z x, gDot_comm hC z x] at h
  linear_combination h / 2

private lemma mixed_right (G S C : Matrix (Fin d) (Fin d) K)
    (hG : G.IsSymm) (_hS : S.IsSymm) (hC : C.IsSymm)
    (H : Matrix (Fin d) (Fin d) K →ₗ[K] Matrix (Fin d) (Fin d) K →ₗ[K] K)
    (hH : ∀ u v, H (rankOne u) (rankOne v) = hSC G S C u v)
    (x y z : Fin d → K) :
    H (rankOne x) (symOuter y z) =
      -gDot G x y * gDot S x z - gDot G x z * gDot S x y +
        gDot G x x * gDot C y z + gDot G y z * gDot C x x := by
  have h := hH x (y + z)
  rw [rankOne_add] at h
  simp only [map_add, map_smul, smul_eq_mul, hH, hSC, dot_add_left, dot_add_right,
    gDot_comm hG z y, gDot_comm hC z y] at h
  linear_combination h / 2

/-- Exact five-term identity. The derivative is the ordinary variation of
`hSC`; the third-jet gauge `dC` is unrestricted. The coefficient is positive
`2 r s t²`, with precisely the convention of `gtClearedPoly`. -/
theorem fiveTerm_eq_riccati (G S C sigma dC : Matrix (Fin d) (Fin d) K)
    (hG : G.IsSymm) (hS : S.IsSymm) (hC : C.IsSymm)
    (H : Matrix (Fin d) (Fin d) K →ₗ[K] Matrix (Fin d) (Fin d) K →ₗ[K] K)
    (T : Matrix (Fin d) (Fin d) K → Matrix (Fin d) (Fin d) K →
      Matrix (Fin d) (Fin d) K → K)
    (hH : ∀ u v, H (rankOne u) (rankOne v) = hSC G S C u v)
    (x y z : Fin d → K)
    (hT : T (rankOne x) (rankOne y) (rankOne z) =
      hSCVariation G S C (symbolDifferential G S C (rankOne z)) sigma dC x y)
    (hx : gDot G x x = 0) (hy : gDot G y y = 0) (hz : gDot G z z = 0) :
    gtClearedPoly G H T x y z =
      2 * gDot G x z * gDot G y z * (gDot G x y) ^ 2 *
        gDot (sigma + S * rankOne z * S) x y := by
  rw [FKNGTCovariance.gtClearedPoly_expanded]
  simp only [hH, mixed_left G S C hG hS hC H hH,
    mixed_right G S C hG hS hC H hH, hT, hSCVariation, hSC,
    symbolDifferential_rankOne, dot_matrix_add, gDot_rankOne_sandwich,
    gDot_comm hG z y, gDot_comm hG z x, gDot_comm hS z y,
    gDot_comm hS z x,
    hx, hy, hz, FKNGTCovariance.cleared]
  ring

private theorem polynomial_transport
    (G : Matrix (Fin d) (Fin d) K)
    (L : Matrix (Fin d) (Fin d) K →ₗ[K] Matrix (Fin d) (Fin d) K)
    (x y z : Fin d → K[X])
    (hn : ∀ t : K,
      gDot G (fun i ↦ (x i).eval t) (fun i ↦ (x i).eval t) = 0 ∧
      gDot G (fun i ↦ (y i).eval t) (fun i ↦ (y i).eval t) = 0 ∧
      gDot G (fun i ↦ (z i).eval t) (fun i ↦ (z i).eval t) = 0)
    (hr : gDot G (fun i ↦ (x i).eval 1) (fun i ↦ (y i).eval 1) ≠ 0 ∧
      gDot G (fun i ↦ (x i).eval 1) (fun i ↦ (z i).eval 1) ≠ 0 ∧
      gDot G (fun i ↦ (y i).eval 1) (fun i ↦ (z i).eval 1) ≠ 0)
    (h : ∀ a b c, gDot G a a = 0 → gDot G b b = 0 → gDot G c c = 0 →
      gDot G a b ≠ 0 → gDot G a c ≠ 0 → gDot G b c ≠ 0 →
      gDot (L (rankOne c)) a b = 0) :
    gDot (L (rankOne (fun i ↦ (z i).eval 0)))
      (fun i ↦ (x i).eval 0) (fun i ↦ (y i).eval 0) = 0 := by
  let A : Matrix (Fin d) (Fin d) K[X] := Matrix.of fun i j ↦ Polynomial.C (G i j)
  have hA (t : K) : (Matrix.of fun i j ↦ (A i j).eval t) = G := by ext; simp [A]
  let f := polyDot (polyLift L (Matrix.of fun i j ↦ z i * z j)) x y
  let q := polyDot A x y * polyDot A x z * polyDot A y z
  have hf (t : K) : f.eval t =
      gDot (L (rankOne (fun i ↦ (z i).eval t)))
        (fun i ↦ (x i).eval t) (fun i ↦ (y i).eval t) := by
    dsimp [f]
    rw [eval_polyDot, eval_polyLift]
    simp only [Matrix.of_apply, Polynomial.eval_mul, rankOne]
  have hq (t : K) : q.eval t =
      gDot G (fun i ↦ (x i).eval t) (fun i ↦ (y i).eval t) *
      gDot G (fun i ↦ (x i).eval t) (fun i ↦ (z i).eval t) *
      gDot G (fun i ↦ (y i).eval t) (fun i ↦ (z i).eval t) := by
    simp only [q, Polynomial.eval_mul, eval_polyDot, hA]
  have hq1 : q.eval 1 ≠ 0 := by rw [hq]; exact mul_ne_zero (mul_ne_zero hr.1 hr.2.1) hr.2.2
  have hpq : f * q = 0 := Polynomial.zero_of_eval_zero _ (by
    intro t
    rw [Polynomial.eval_mul]
    by_cases ht : q.eval t = 0
    · rw [ht, mul_zero]
    · rw [hq] at ht
      have hr1 := (mul_ne_zero_iff.mp ht).1
      rw [hf, h _ _ _ (hn t).1 (hn t).2.1 (hn t).2.2
        (mul_ne_zero_iff.mp hr1).1 (mul_ne_zero_iff.mp hr1).2
        (mul_ne_zero_iff.mp ht).2, zero_mul])
  have hz : f = 0 := (mul_eq_zero.mp hpq).resolve_right (fun hzero ↦ hq1 (by simp [hzero]))
  rw [← hf, hz, Polynomial.eval_zero]

private def curve (G : Matrix (Fin d) (Fin d) K) (p : HyperbolicPair G)
    (a b : Fin d → K) (i : Fin d) : K[X] :=
  C (p.u i) + (1 - X) * C (a i) + X * C (b i) - C (p.v i / 2) *
    (C (gDot G a a) * (1 - X) ^ 2 + C (2 * gDot G a b) * (1 - X) * X +
      C (gDot G b b) * X ^ 2)

private lemma eval_curve (G : Matrix (Fin d) (Fin d) K) (hG : G.IsSymm)
    (p : HyperbolicPair G) (a b : Fin d → K) (t : K) :
    (fun i ↦ (curve G p a b i).eval t) = nullChart G p ((1 - t) • a + t • b) := by
  ext i
  simp only [curve, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_pow,
    nullChart, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    dot_linear, gDot_comm hG b a]
  ring

private lemma pair_chart (G : Matrix (Fin d) (Fin d) K) (hG : G.IsSymm)
    (p : HyperbolicPair G) (a b : Fin d → K)
    (hau : gDot G p.u a = 0) (hav : gDot G p.v a = 0)
    (hbu : gDot G p.u b = 0) (hbv : gDot G p.v b = 0) :
    gDot G (nullChart G p a) (nullChart G p b) =
      gDot G a b - gDot G a a / 2 - gDot G b b / 2 := by
  simp only [nullChart, gDot, ← Matrix.toBilin'_apply] at *
  have huv : G.toBilin' p.u p.v = 1 := by
    simpa only [Matrix.toBilin'_apply, gDot] using p.pairing
  have huu : G.toBilin' p.u p.u = 0 := by
    simpa only [Matrix.toBilin'_apply, gDot] using p.left_null
  have hvv : G.toBilin' p.v p.v = 0 := by
    simpa only [Matrix.toBilin'_apply, gDot] using p.right_null
  have hs := Matrix.isSymm_toBilin'_iff_isSymm.mpr hG
  simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul, hau, hav, hbu, hbv, huv, huu, hvv,
    hs.eq a p.u, hs.eq a p.v, hs.eq p.v p.u]
  ring

private theorem chart_triples_extend (G : Matrix (Fin d) (Fin d) K)
    (hG : G.IsSymm) (p : HyperbolicPair G) (w : Fin d → K)
    (hu : gDot G p.u w = 0) (hv : gDot G p.v w = 0) (hw : gDot G w w ≠ 0)
    (L : Matrix (Fin d) (Fin d) K →ₗ[K] Matrix (Fin d) (Fin d) K)
    (h : ∀ a b c, gDot G a a = 0 → gDot G b b = 0 → gDot G c c = 0 →
      gDot G a b ≠ 0 → gDot G a c ≠ 0 → gDot G b c ≠ 0 →
      gDot (L (rankOne c)) a b = 0) :
    ∀ x ∈ chartSet G p, ∀ y ∈ chartSet G p, ∀ z ∈ chartSet G p,
      gDot (L (rankOne z)) x y = 0 := by
  have interp (v a b : Fin d → K) (ha : gDot G v a = 0)
      (hb : gDot G v b = 0) (t : K) : gDot G v ((1 - t) • a + t • b) = 0 := by
    simp only [gDot, ← Matrix.toBilin'_apply] at *
    simp only [map_add, map_smul, smul_eq_mul, ha, hb, mul_zero, add_zero]
  have hun : gDot G p.u (-w) = 0 := by
    simpa only [gDot, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, neg_zero] using
      congrArg Neg.neg hu
  have hvn : gDot G p.v (-w) = 0 := by
    simpa only [gDot, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, neg_zero] using
      congrArg Neg.neg hv
  have hn (a b : Fin d → K) (ha : gDot G p.u a = 0) (ha' : gDot G p.v a = 0)
      (hb : gDot G p.u b = 0) (hb' : gDot G p.v b = 0) (t : K) :
      gDot G (fun i ↦ (curve G p a b i).eval t) (fun i ↦ (curve G p a b i).eval t) = 0 := by
    rw [eval_curve G hG]
    exact nullChart_null G hG p _ (interp _ _ _ ha hb t) (interp _ _ _ ha' hb' t)
  have h0 (v : Fin d → K) : gDot G v 0 = 0 := by simp [gDot]
  have h0' (v : Fin d → K) : gDot G 0 v = 0 := by simp [gDot]
  have qn : gDot G (-w) (-w) = gDot G w w := by
    simp only [gDot, Pi.neg_apply, mul_neg, neg_mul, neg_neg]
  have pn : gDot G w (-w) = -gDot G w w := by
    simp only [gDot, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
  have half : -(gDot G w w / 2) ≠ 0 := neg_ne_zero.mpr (div_ne_zero hw (by norm_num))
  have two : -2 * gDot G w w ≠ 0 := mul_ne_zero (by norm_num) hw
  rintro x ⟨a, hau, hav, rfl⟩ y ⟨b, hbu, hbv, rfl⟩ z ⟨c, hcu, hcv, rfl⟩
  have hr : gDot G (nullChart G p 0) (nullChart G p w) ≠ 0 ∧
      gDot G (nullChart G p 0) (nullChart G p (-w)) ≠ 0 ∧
      gDot G (nullChart G p w) (nullChart G p (-w)) ≠ 0 := by
    rw [pair_chart G hG p 0 w (h0 _) (h0 _) hu hv,
      pair_chart G hG p 0 (-w) (h0 _) (h0 _) hun hvn,
      pair_chart G hG p w (-w) hu hv hun hvn]
    simp only [h0', qn, pn, zero_div, sub_zero, zero_sub]
    refine ⟨half, half, ?_⟩
    convert two using 1
    ring
  have he := polynomial_transport G L (curve G p a 0) (curve G p b w) (curve G p c (-w))
    (fun t ↦ ⟨hn a 0 hau hav (h0 _) (h0 _) t, hn b w hbu hbv hu hv t,
      hn c (-w) hcu hcv hun hvn t⟩)
    (by simpa only [eval_curve G hG, sub_self, zero_smul, one_smul, zero_add] using hr) h
  simpa only [eval_curve G hG, sub_zero, one_smul, zero_smul, add_zero] using he

/-- The regular null-triple test forces the Riccati equation on every
symmetric tangent direction. The frame controls a chart on the null cone;
the symbol can have an arbitrary radical outside this frame. -/
theorem riccati_and_symbol_pde (G S C : Matrix (Fin d) (Fin d) K)
    (hG : G.IsSymm) (hS : S.IsSymm) (hC : C.IsSymm)
    (p : HyperbolicPair G) (w : Fin d → K)
    (hu : gDot G p.u w = 0) (hv : gDot G p.v w = 0) (hw : gDot G w w ≠ 0)
    (dS : Matrix (Fin d) (Fin d) K →ₗ[K] Matrix (Fin d) (Fin d) K)
    (dG : Matrix (Fin d) (Fin d) K →ₗ[K] Matrix (Fin d) (Fin d) K)
    (dC : Matrix (Fin d) (Fin d) K → Matrix (Fin d) (Fin d) K)
    (H : Matrix (Fin d) (Fin d) K →ₗ[K] Matrix (Fin d) (Fin d) K →ₗ[K] K)
    (T : Matrix (Fin d) (Fin d) K → Matrix (Fin d) (Fin d) K →
      Matrix (Fin d) (Fin d) K → K)
    (hH : ∀ x y, H (rankOne x) (rankOne y) = hSC G S C x y)
    (hDG : ∀ z, gDot G z z = 0 → dG (rankOne z) = symbolDifferential G S C (rankOne z))
    (hT : ∀ x y z, gDot G x x = 0 → gDot G y y = 0 → gDot G z z = 0 →
      T (rankOne x) (rankOne y) (rankOne z) =
        hSCVariation G S C (symbolDifferential G S C (rankOne z))
          (dS (rankOne z)) (dC (rankOne z)) x y)
    (hGT : ∀ x y z, gDot G x x = 0 → gDot G y y = 0 → gDot G z z = 0 →
      gDot G x y ≠ 0 → gDot G x z ≠ 0 → gDot G y z ≠ 0 →
      gtClearedPoly G H T x y z = 0) :
    ∀ Z : Matrix (Fin d) (Fin d) K, Z.IsSymm → (G * Z).trace = 0 →
      dS Z = -S * Z * S ∧
      dG Z = -S * Z * G - G * Z * S + (C * Z).trace • G := by
  let L := dS + (LinearMap.mulRight K S).comp (LinearMap.mulLeft K S)
  have hL (Z : Matrix (Fin d) (Fin d) K) : L Z = dS Z + S * Z * S := rfl
  have hreg (x y z : Fin d → K) (hx : gDot G x x = 0)
      (hy : gDot G y y = 0) (hz : gDot G z z = 0)
      (hxy : gDot G x y ≠ 0) (hxz : gDot G x z ≠ 0) (hyz : gDot G y z ≠ 0) :
      gDot (L (rankOne z)) x y = 0 := by
    have he := fiveTerm_eq_riccati G S C (dS (rankOne z)) (dC (rankOne z))
      hG hS hC H T hH x y z (hT x y z hx hy hz) hx hy hz
    rw [hGT x y z hx hy hz hxy hxz hyz] at he
    have hc : 2 * gDot G x z * gDot G y z * (gDot G x y) ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hxz) hyz) (pow_ne_zero 2 hxy)
    rw [hL]
    exact (mul_eq_zero.mp he.symm).resolve_left hc
  have hall := chart_triples_extend G hG p w hu hv hw L hreg
  have hs := chart_span_eq_top G hG p w hu hv hw
  have hgen (z : Fin d → K) (hz : z ∈ chartSet G p) : L (rankOne z) = 0 := by
    have hb : (L (rankOne z)).toBilin' = 0 := by
      apply (Submodule.linearMap_eq_zero_iff_of_span_eq_top _ hs).mpr
      intro x
      apply (Submodule.linearMap_eq_zero_iff_of_span_eq_top _ hs).mpr
      intro y
      simpa only [Matrix.toBilin'_apply, gDot] using hall x x.property y y.property z hz
    apply Matrix.toBilin'.injective
    rw [map_zero]
    exact hb
  have hk : Submodule.span K (rankOne '' chartSet G p) ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨z, hz, rfl⟩
    exact hgen z hz
  intro Z hZ ht
  have hm : Z ∈ Submodule.span K (rankOne '' chartSet G p) := by
    rw [chartRankOne_span_ker_trace G hG p w hu hv hw]
    exact ⟨hZ, ht⟩
  have he : dS Z + S * Z * S = 0 := by
    have hz : L Z = 0 := hk hm
    simpa only [hL] using hz
  refine ⟨?_, symbol_pde_of_null_rankOne G S C hG p dG hDG Z hZ ht⟩
  simpa only [neg_mul] using eq_neg_of_add_eq_zero_left he

/-- Algebraically closed rank formulation, with the required frame constructed
from the symbol rather than supplied as data. -/
theorem riccati_and_symbol_pde_of_rank_ge_three [IsAlgClosed K]
    (G S C : Matrix (Fin d) (Fin d) K)
    (hG : G.IsSymm) (hS : S.IsSymm) (hC : C.IsSymm) (hr : 3 ≤ G.rank)
    (dS : Matrix (Fin d) (Fin d) K →ₗ[K] Matrix (Fin d) (Fin d) K)
    (dG : Matrix (Fin d) (Fin d) K →ₗ[K] Matrix (Fin d) (Fin d) K)
    (dC : Matrix (Fin d) (Fin d) K → Matrix (Fin d) (Fin d) K)
    (H : Matrix (Fin d) (Fin d) K →ₗ[K] Matrix (Fin d) (Fin d) K →ₗ[K] K)
    (T : Matrix (Fin d) (Fin d) K → Matrix (Fin d) (Fin d) K →
      Matrix (Fin d) (Fin d) K → K)
    (hH : ∀ x y, H (rankOne x) (rankOne y) = hSC G S C x y)
    (hDG : ∀ z, gDot G z z = 0 → dG (rankOne z) = symbolDifferential G S C (rankOne z))
    (hT : ∀ x y z, gDot G x x = 0 → gDot G y y = 0 → gDot G z z = 0 →
      T (rankOne x) (rankOne y) (rankOne z) =
        hSCVariation G S C (symbolDifferential G S C (rankOne z))
          (dS (rankOne z)) (dC (rankOne z)) x y)
    (hGT : ∀ x y z, gDot G x x = 0 → gDot G y y = 0 → gDot G z z = 0 →
      gDot G x y ≠ 0 → gDot G x z ≠ 0 → gDot G y z ≠ 0 →
      gtClearedPoly G H T x y z = 0) :
    ∀ Z : Matrix (Fin d) (Fin d) K, Z.IsSymm → (G * Z).trace = 0 →
      dS Z = -S * Z * S ∧
      dG Z = -S * Z * G - G * Z * S + (C * Z).trace • G := by
  obtain ⟨p, w, hu, hv, hw⟩ := exists_hyperbolic_frame_of_rank_ge_three G hG hr
  exact riccati_and_symbol_pde G S C hG hS hC p w hu hv hw dS dG dC H T hH hDG hT hGT

/-- Symbol at the origin of `2u₁₃ + 2u₂₄ + u₅₅ + u₁₆²`, in trace convention. -/
def rank5Symbol : Matrix (Fin 6) (Fin 6) ℚ :=
  !![0, 0, 1, 0, 0, 0;
     0, 0, 0, 1, 0, 0;
     1, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0]

private def rank5Permutation : Matrix (Fin 6) (Fin 6) ℚ :=
  !![0, 0, 1, 0, 0, 0;
     0, 0, 0, 1, 0, 0;
     1, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 1]

/-- Hessian of the nonlinear term `u₁₆²`. -/
def rank5Hessian :
    Matrix (Fin 6) (Fin 6) ℚ →ₗ[ℚ] Matrix (Fin 6) (Fin 6) ℚ →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ (fun A B ↦ 2 * A 0 5 * B 0 5)
    (by intros; dsimp; ring) (by intros; dsimp; ring)
    (by intros; dsimp; ring) (by intros; dsimp; ring)

private theorem rank5Symbol_rank : rank5Symbol.rank = 5 := by
  let D : Matrix (Fin 6) (Fin 6) ℚ := diagonal ![1, 1, 1, 1, 1, 0]
  have h₁ : rank5Symbol * rank5Permutation = D := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [rank5Symbol, rank5Permutation, D, Matrix.mul_apply, Fin.sum_univ_succ]
  have h₂ : D * rank5Permutation = rank5Symbol := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [rank5Symbol, rank5Permutation, D, Matrix.mul_apply, Fin.sum_univ_succ]
  have h : rank5Symbol.rank = D.rank := by
    apply Nat.le_antisymm
    · rw [← h₂]
      exact Matrix.rank_mul_le_left _ _
    · rw [← h₁]
      exact Matrix.rank_mul_le_left _ _
  rw [h]
  norm_num [D, Matrix.rank_diagonal, Fintype.card_subtype]
  decide

/-- Rank five alone does not imply the GT equations. This exact rational
certificate uses the specified triple, including its radical components. -/
theorem rank5_without_gt_fails :
    let x : Fin 6 → ℚ := ![1, 0, 0, 0, 0, 1]
    let y : Fin 6 → ℚ := ![1, 1, 0, 0, 0, 1]
    let z : Fin 6 → ℚ := ![1, -1, 1, 1, 0, 1]
    rank5Symbol.rank = 5 ∧ gDot rank5Symbol x x = 0 ∧
      gDot rank5Symbol y y = 0 ∧ gDot rank5Symbol z z = 0 ∧
      gDot rank5Symbol x y = 0 ∧ gDot rank5Symbol x z = 1 ∧
      gDot rank5Symbol y z = 2 ∧
      gtClearedPoly rank5Symbol rank5Hessian (fun _ _ _ ↦ 0) x y z = -2 ∧
      (-2 : ℚ) ≠ 0 := by
  dsimp only
  refine ⟨rank5Symbol_rank, ?_⟩
  norm_num [gDot, rank5Symbol, Fin.sum_univ_succ, gtClearedPoly, rank5Hessian,
    rankOne, wVec, symOuter, LinearMap.mk₂_apply]

/-- Symbol of the second heavenly cylinder; `a = u₂₂`, `b = u₁₁`,
`c = -u₁₂`. The final `k` coordinates are radical directions. -/
def heavenlySymbol (k : ℕ) (a b c : ℚ) : Matrix (Fin (k + 4)) (Fin (k + 4)) ℚ :=
  Matrix.single 0 2 1 + Matrix.single 2 0 1 + Matrix.single 1 3 1 + Matrix.single 3 1 1 +
    Matrix.single 0 0 a + Matrix.single 1 1 b + Matrix.single 0 1 c + Matrix.single 1 0 c

private lemma heavenly_dot {k : ℕ} (a b c : ℚ) (x y : Fin (k + 4) → ℚ) :
    gDot (heavenlySymbol k a b c) x y =
      x 0 * y 2 + x 2 * y 0 + x 1 * y 3 + x 3 * y 1 +
        x 0 * a * y 0 + x 1 * b * y 1 + x 0 * c * y 1 + x 1 * c * y 0 := by
  simp [gDot, heavenlySymbol, Matrix.single_apply, Finset.sum_add_distrib,
    mul_add, add_mul, ite_and]

/-- Constant Hessian of `u₁₁u₂₂ - u₁₂²` in symmetric trace coordinates. -/
def heavenlyHessian (k : ℕ) : Matrix (Fin (k + 4)) (Fin (k + 4)) ℚ →ₗ[ℚ]
    Matrix (Fin (k + 4)) (Fin (k + 4)) ℚ →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ (fun A B ↦ A 0 0 * B 1 1 + A 1 1 * B 0 0 - 2 * A 0 1 * B 0 1)
    (by intros; dsimp; ring) (by intros; dsimp; ring)
    (by intros; dsimp; ring) (by intros; dsimp; ring)

/-- The second heavenly defining polynomial with unused radical coordinates. -/
def heavenlyEquation (k : ℕ) (U : Matrix (Fin (k + 4)) (Fin (k + 4)) ℚ) : ℚ :=
  2 * U 0 2 + 2 * U 1 3 + U 0 0 * U 1 1 - (U 0 1) ^ 2

/-- Exact Taylor expansion identifies the symbol and Hessian of the example. -/
theorem heavenlyEquation_taylor (k : ℕ)
    (U V : Matrix (Fin (k + 4)) (Fin (k + 4)) ℚ) (hV : V.IsSymm) :
    heavenlyEquation k (U + V) = heavenlyEquation k U +
      (heavenlySymbol k (U 1 1) (U 0 0) (-U 0 1) * V).trace +
        heavenlyHessian k V V / 2 := by
  simp only [heavenlyEquation, Matrix.add_apply, heavenlySymbol, Matrix.add_mul,
    Matrix.trace_add, Matrix.trace_single_mul, heavenlyHessian, LinearMap.mk₂_apply,
    hV.apply 2 0, hV.apply 3 1, hV.apply 1 0]
  ring

private def wedge {k : ℕ} (x y : Fin (k + 4) → ℚ) := x 0 * y 1 - x 1 * y 0

private lemma heavenly_rankOne {k : ℕ} (x y : Fin (k + 4) → ℚ) :
    heavenlyHessian k (rankOne x) (rankOne y) = (wedge x y) ^ 2 := by
  simp only [heavenlyHessian, LinearMap.mk₂_apply, rankOne, Matrix.of_apply, wedge]
  ring

private lemma heavenly_mix_a {k : ℕ} (x y z : Fin (k + 4) → ℚ) :
    heavenlyHessian k (symOuter x y) (rankOne z) = wedge x z * wedge y z := by
  simp only [heavenlyHessian, LinearMap.mk₂_apply, rankOne, symOuter, Matrix.of_apply, wedge]
  ring

private lemma heavenly_mix_b {k : ℕ} (x y z : Fin (k + 4) → ℚ) :
    heavenlyHessian k (symOuter x z) (rankOne y) = -wedge x y * wedge y z := by
  simp only [heavenlyHessian, LinearMap.mk₂_apply, rankOne, symOuter, Matrix.of_apply, wedge]
  ring

private lemma heavenly_mix_c {k : ℕ} (x y z : Fin (k + 4) → ℚ) :
    heavenlyHessian k (rankOne x) (symOuter y z) = wedge x y * wedge x z := by
  simp only [heavenlyHessian, LinearMap.mk₂_apply, rankOne, symOuter, Matrix.of_apply, wedge]
  ring

private lemma heavenly_factor {k : ℕ} (a b c : ℚ) (x y z : Fin (k + 4) → ℚ) :
    gtClearedPoly (heavenlySymbol k a b c) (heavenlyHessian k) (fun _ _ _ ↦ 0) x y z =
      -(1 / 2 : ℚ) * (wedge x y * gDot (heavenlySymbol k a b c) y z * wedge x z -
        wedge x y * gDot (heavenlySymbol k a b c) x z * wedge y z +
        gDot (heavenlySymbol k a b c) x y * wedge x z * wedge y z) ^ 2 := by
  rw [FKNGTCovariance.gtClearedPoly_expanded, heavenly_rankOne, heavenly_rankOne,
    heavenly_rankOne, heavenly_mix_a, heavenly_mix_b, heavenly_mix_c]
  unfold FKNGTCovariance.cleared
  ring

private lemma heavenly_certificate {k : ℕ} (a b c : ℚ) (x y z : Fin (k + 4) → ℚ) :
    2 * (wedge x y * gDot (heavenlySymbol k a b c) y z * wedge x z -
      wedge x y * gDot (heavenlySymbol k a b c) x z * wedge y z +
      gDot (heavenlySymbol k a b c) x y * wedge x z * wedge y z) =
    gDot (heavenlySymbol k a b c) z z * (wedge x y) ^ 2 +
      gDot (heavenlySymbol k a b c) x x * (wedge y z) ^ 2 +
      gDot (heavenlySymbol k a b c) y y * (wedge x z) ^ 2 := by
  simp only [heavenly_dot, wedge]
  ring

/-- The second heavenly cylinder passes GT in every dimension at least four,
at every base point, with arbitrary radical coordinates. -/
theorem heavenly_gt_vanishes {k : ℕ} (a b c : ℚ) (x y z : Fin (k + 4) → ℚ)
    (hx : gDot (heavenlySymbol k a b c) x x = 0)
    (hy : gDot (heavenlySymbol k a b c) y y = 0)
    (hz : gDot (heavenlySymbol k a b c) z z = 0) :
    gtClearedPoly (heavenlySymbol k a b c) (heavenlyHessian k) (fun _ _ _ ↦ 0) x y z = 0 := by
  rw [heavenly_factor]
  have hc := heavenly_certificate a b c x y z
  rw [hx, hy, hz] at hc
  have he : wedge x y * gDot (heavenlySymbol k a b c) y z * wedge x z -
      wedge x y * gDot (heavenlySymbol k a b c) x z * wedge y z +
      gDot (heavenlySymbol k a b c) x y * wedge x z * wedge y z = 0 := by linarith
  rw [he]
  norm_num

private def heavenlySupportInverse (k : ℕ) (a b c : ℚ) :
    Matrix (Fin (k + 4)) (Fin (k + 4)) ℚ :=
  Matrix.single 0 2 1 + Matrix.single 2 0 1 + Matrix.single 1 3 1 + Matrix.single 3 1 1 -
    Matrix.single 2 2 a - Matrix.single 3 3 b - Matrix.single 2 3 c - Matrix.single 3 2 c

private theorem heavenly_rank (k : ℕ) (hk : k = 1 ∨ k = 2) (a b c : ℚ) :
    (heavenlySymbol k a b c).rank = 4 := by
  let D : Matrix (Fin (k + 4)) (Fin (k + 4)) ℚ :=
    Matrix.diagonal (fun i ↦ if i.val < 4 then 1 else 0)
  have h₁ : heavenlySymbol k a b c * heavenlySupportInverse k a b c = D := by
    rcases hk with rfl | rfl <;>
      ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [heavenlySymbol, heavenlySupportInverse, D, Matrix.single_apply,
        Matrix.mul_apply, Fin.sum_univ_succ]
  have h₂ : D * heavenlySymbol k a b c = heavenlySymbol k a b c := by
    rcases hk with rfl | rfl <;>
      ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [heavenlySymbol, D, Matrix.single_apply, Matrix.mul_apply, Fin.sum_univ_succ]
  have h : (heavenlySymbol k a b c).rank = D.rank := by
    apply Nat.le_antisymm
    · rw [← h₂]
      exact Matrix.rank_mul_le_left D (heavenlySymbol k a b c)
    · rw [← h₁]
      exact Matrix.rank_mul_le_left (heavenlySymbol k a b c) (heavenlySupportInverse k a b c)
  rw [h]
  rcases hk with rfl | rfl <;>
    norm_num [D, Matrix.rank_diagonal, Fintype.card_subtype] <;> decide

/-- In both dimensions five and six, the heavenly cylinder has rank four and
passes the whole GT polynomial at every point. At the origin its Hessian is
nonzero on the orthogonal null pair `(e₁,e₂)`. -/
theorem rank4_heavenly_cylinder_passes (k : ℕ) (hk : k = 1 ∨ k = 2) :
    (∀ a b c : ℚ, (heavenlySymbol k a b c).rank = 4 ∧
      ∀ x y z : Fin (k + 4) → ℚ,
        gDot (heavenlySymbol k a b c) x x = 0 →
        gDot (heavenlySymbol k a b c) y y = 0 →
        gDot (heavenlySymbol k a b c) z z = 0 →
        gtClearedPoly (heavenlySymbol k a b c) (heavenlyHessian k)
          (fun _ _ _ ↦ 0) x y z = 0) ∧
    let x : Fin (k + 4) → ℚ := Pi.single 0 1
    let y : Fin (k + 4) → ℚ := Pi.single 1 1
    gDot (heavenlySymbol k 0 0 0) x x = 0 ∧
      gDot (heavenlySymbol k 0 0 0) y y = 0 ∧
      gDot (heavenlySymbol k 0 0 0) x y = 0 ∧
      heavenlyHessian k (rankOne x) (rankOne y) = 1 ∧ (1 : ℚ) ≠ 0 := by
  refine ⟨fun a b c ↦ ⟨heavenly_rank k hk a b c, heavenly_gt_vanishes a b c⟩, ?_⟩
  rcases hk with rfl | rfl <;>
    norm_num [heavenly_dot, heavenly_rankOne, wedge, Pi.single_apply, Fin.ext_iff]

/-- Symbol of the rank-five control at an arbitrary value of `u₁₆`. -/
def rank5SymbolAt (u : ℚ) : Matrix (Fin 6) (Fin 6) ℚ :=
  !![0, 0, 1, 0, 0, u; 0, 0, 0, 1, 0, 0; 1, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0; 0, 0, 0, 0, 1, 0; u, 0, 0, 0, 0, 0]

private def rank5Transport (u : ℚ) : Matrix (Fin 6) (Fin 6) ℚ :=
  1 + Matrix.single 5 2 u

/-- The nonlinear control has rank five at every base point. -/
theorem rank5SymbolAt_rank (u : ℚ) : (rank5SymbolAt u).rank = 5 := by
  have h1 : rank5Transport u * rank5Symbol * (rank5Transport u)ᵀ = rank5SymbolAt u := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [rank5Transport, rank5Symbol, rank5SymbolAt, Matrix.mul_apply,
        Matrix.single_apply, Matrix.one_apply, Fin.sum_univ_succ]
  have h2 : rank5Transport (-u) * rank5SymbolAt u * (rank5Transport (-u))ᵀ = rank5Symbol := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [rank5Transport, rank5Symbol, rank5SymbolAt, Matrix.mul_apply,
        Matrix.single_apply, Matrix.one_apply, Fin.sum_univ_succ]
  have hr : (rank5SymbolAt u).rank = rank5Symbol.rank := by
    apply Nat.le_antisymm
    · rw [← h1]
      exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
    · rw [← h2]
      exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  exact hr.trans rank5_without_gt_fails.1

/-- The defining polynomial of the rank-five control. -/
def rank5Equation (U : Matrix (Fin 6) (Fin 6) ℚ) : ℚ :=
  2 * U 0 2 + 2 * U 1 3 + U 4 4 + (U 0 5) ^ 2

/-- Exact Taylor expansion in every symmetric direction; the cubic jet is zero. -/
theorem rank5Equation_taylor (U V : Matrix (Fin 6) (Fin 6) ℚ) (hV : V.IsSymm) (t : ℚ) :
    rank5Equation (U + t • V) = rank5Equation U +
      t * (rank5SymbolAt (U 0 5) * V).trace + t ^ 2 / 2 * rank5Hessian V V := by
  have ht : (rank5SymbolAt (U 0 5) * V).trace =
      2 * V 0 2 + 2 * V 1 3 + V 4 4 + 2 * U 0 5 * V 0 5 := by
    change (∑ i : Fin 6, ∑ j : Fin 6, rank5SymbolAt (U 0 5) i j * V j i) = _
    norm_num [rank5SymbolAt, Fin.sum_univ_succ]
    rw [hV.apply 0 2, hV.apply 1 3, hV.apply 0 5]
    ring
  rw [ht]
  simp only [rank5Equation, rank5Hessian, LinearMap.mk₂_apply,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

end IntegrableSystems.HeavenlyLattice.FKNSymbolRiccati
