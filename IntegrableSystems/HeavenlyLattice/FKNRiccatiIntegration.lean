module

import IntegrableSystems.HeavenlyLattice.FKNBidegreeReconstruction
public import IntegrableSystems.HeavenlyLattice.FKNSymbolRiccati
import all IntegrableSystems.HeavenlyLattice.FKNSymbolRiccati
import all IntegrableSystems.HeavenlyLattice.FKNCayleyClassification
public import IntegrableSystems.HeavenlyLattice.FKNCoefficientRegularity
import all IntegrableSystems.HeavenlyLattice.FKNCoefficientRegularity
import IntegrableSystems.HeavenlyLattice.FKNSymmetricChartOrder

/-!+# Integration of the degenerate-symbol Riccati system

The time parameter is real for both real and complex matrix curves. No inverse
of the conormal matrix occurs in the integration argument. Invertibility is
required only of the shear denominator.
-/

noncomputable section

namespace IntegrableSystems.HeavenlyLattice.FKNRiccatiIntegration

open Matrix Set Filter
open scoped Topology BigOperators Matrix.Norms.Elementwise

variable {K : Type*} [RCLike K] {d : ℕ}

private abbrev Mat := Matrix (Fin d) (Fin d) K

@[reducible] local instance : AddCommGroup (Mat (K := K) (d := d)) :=
  (inferInstance : NormedAddCommGroup (Mat (K := K) (d := d))).toAddCommGroup
@[reducible] local instance : AddCommMonoid (Mat (K := K) (d := d)) :=
  (inferInstance : NormedAddCommGroup (Mat (K := K) (d := d))).toAddCommMonoid
@[reducible] local instance : TopologicalSpace (Mat (K := K) (d := d)) :=
  (inferInstance : NormedAddCommGroup (Mat (K := K) (d := d))).toUniformSpace.toTopologicalSpace
@[reducible] local instance : Module K (Mat (K := K) (d := d)) :=
  (inferInstance : NormedSpace K (Mat (K := K) (d := d))).toModule

private def mulB : Mat (K := K) (d := d) →L[ℝ]
    Mat (K := K) (d := d) →L[ℝ] Mat (K := K) (d := d) :=
  (LinearMap.mul ℝ _).toContinuousBilinearMap

private theorem matrix_mul_deriv {A B : ℝ → Mat (K := K) (d := d)}
    {A' B' : Mat (K := K) (d := d)} {t : ℝ}
    (hA : HasDerivAt A A' t) (hB : HasDerivAt B B' t) :
    HasDerivAt (fun u ↦ A u * B u) (A' * B t + A t * B') t := by
  convert (mulB (K := K) (d := d)).hasDerivAt_of_bilinear
    (fun _ ↦ hA) (fun _ ↦ hB) using 1
  · rfl
  · exact add_comm _ _

private theorem homogeneous_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (A : ℝ → E →L[ℝ] E) (f : ℝ → E)
    (hA : ContinuousOn A (Icc a b)) (hf : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Icc a b, HasDerivAt f (A t (f t)) t) (hz : f a = 0) :
    ∀ t ∈ Icc a b, f t = 0 := by
  obtain ⟨c, hc⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  apply eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right hf
    (fun t ht ↦ (hd t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) hz
  intro t ht
  exact (A t).le_of_opNorm_le (hc t ⟨ht.1, ht.2.le⟩) (f t)

/-- The Riccati solution along a path is fixed by its initial value. The proof
uses the homogeneous linear equation for `(1 + S₀ V) S - S₀`. -/
public theorem riccati_solution_eq
    (V Z S : ℝ → Matrix (Fin d) (Fin d) K) {b : ℝ}
    (hV : ∀ t ∈ Icc 0 b, HasDerivAt V (Z t) t)
    (hS : ∀ t ∈ Icc 0 b, HasDerivAt S (-S t * Z t * S t) t)
    (hZ : ContinuousOn Z (Icc 0 b)) (hV0 : V 0 = 0)
    (hinv : ∀ t ∈ Icc 0 b, (1 + S 0 * V t).det ≠ 0) :
    ∀ t ∈ Icc 0 b, S t = (1 + S 0 * V t)⁻¹ * S 0 := by
  let N := fun t ↦ 1 + S 0 * V t
  let W := fun t ↦ N t * S t - S 0
  have hSc : ContinuousOn S (Icc 0 b) := fun t ht ↦ (hS t ht).continuousAt.continuousWithinAt
  have hVc : ContinuousOn V (Icc 0 b) := fun t ht ↦ (hV t ht).continuousAt.continuousWithinAt
  let A := fun t ↦ -(mulB (K := K) (d := d)).flip (Z t * S t)
  have hAc : ContinuousOn A (Icc 0 b) :=
    ((mulB (K := K) (d := d)).flip.continuous.comp_continuousOn
      ((mulB (K := K) (d := d)).continuous.comp_continuousOn hZ |>.clm_apply hSc)).neg
  have hNc : ContinuousOn N (Icc 0 b) :=
    continuousOn_const.add ((mulB (K := K) (d := d) (S 0)).continuous.comp_continuousOn hVc)
  have hWc : ContinuousOn W (Icc 0 b) :=
    ((mulB (K := K) (d := d)).continuous.comp_continuousOn hNc |>.clm_apply hSc).sub
      continuousOn_const
  have hd (t : ℝ) (ht : t ∈ Icc 0 b) : HasDerivAt W (A t (W t)) t := by
    have hn : HasDerivAt N (S 0 * Z t) t := by
      simpa only [N, zero_mul, zero_add] using
        (matrix_mul_deriv (hasDerivAt_const t (S 0)) (hV t ht)).const_add 1
    convert (matrix_mul_deriv hn (hS t ht)).sub_const (S 0) using 1
    change -((N t * S t - S 0) * (Z t * S t)) =
      S 0 * Z t * S t + N t * (-S t * Z t * S t)
    noncomm_ring
  have hz : W 0 = 0 := by simp [W, N, hV0]
  have he := homogeneous_zero A W hAc hWc hd hz
  intro t ht
  have hw : N t * S t = S 0 := sub_eq_zero.mp (he t ht)
  have hi := congrArg (fun M ↦ (N t)⁻¹ * M) hw
  simpa only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (hinv t ht).isUnit,
    Matrix.one_mul, N] using hi

private theorem transpose_deriv {A : ℝ → Mat (K := K) (d := d)}
    {A' : Mat (K := K) (d := d)} {t : ℝ} (hA : HasDerivAt A A' t) :
    HasDerivAt (fun u ↦ (A u)ᵀ) A'ᵀ t :=
  ((Matrix.transposeLinearEquiv (Fin d) (Fin d) ℝ K).toLinearMap.toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt t hA

private theorem trace_deriv {A : ℝ → Mat (K := K) (d := d)}
    {A' : Mat (K := K) (d := d)} {t : ℝ} (hA : HasDerivAt A A' t) :
    HasDerivAt (fun u ↦ (A u).trace) A'.trace t :=
  (Matrix.traceLinearMap (Fin d) ℝ K).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hA

private theorem inverse_deriv {A : ℝ → Mat (K := K) (d := d)}
    {A' : Mat (K := K) (d := d)} {t : ℝ} (hA : HasDerivAt A A' t)
    (hi : (A t).det ≠ 0) :
    HasDerivAt (fun u ↦ (A u)⁻¹) (-((A t)⁻¹ * A' * (A t)⁻¹)) t := by
  have hd := ((FKNCayleyClassification.inv_smooth (A t) hi).differentiableAt
    (by simp)).hasFDerivAt.restrictScalars ℝ
  convert hd.comp_hasDerivAt t hA using 1
  · rfl
  · exact (FKNCayleyClassification.matrixInv_fderiv (A t) A' hi).symm

/-- The nonvanishing integrating factor for the scalar conormal equation. -/
public def conormalScale (a : ℝ → K) (t : ℝ) : K :=
  NormedSpace.exp (∫ u in (0 : ℝ)..t, a u)

/-- The conormal integrating factor never vanishes. -/
public theorem conormalScale_ne_zero (a : ℝ → K) (t : ℝ) : conormalScale a t ≠ 0 :=
  (NormedSpace.isUnit_exp _).ne_zero

private theorem scale_deriv (a : ℝ → K) (ha : Continuous a) (t : ℝ) :
    HasDerivAt (conormalScale a) (a t * conormalScale a t) t := by
  have hi := intervalIntegral.integral_hasDerivAt_right (ha.intervalIntegrable 0 t)
    (ha.stronglyMeasurableAtFilter _ _) ha.continuousAt
  convert (hasFDerivAt_exp (𝕂 := ℝ)).comp_hasDerivAt t hi using 1
  · rfl
  · change a t * conormalScale a t = conormalScale a t * a t
    exact mul_comm _ _

private theorem scalar_solution_eq (a : ℝ → K) (ha : Continuous a)
    (Q : ℝ → Mat (K := K) (d := d)) {b : ℝ}
    (hQ : ∀ t ∈ Icc 0 b, HasDerivAt Q (a t • Q t) t) :
    ∀ t ∈ Icc 0 b, Q t = conormalScale a t • Q 0 := by
  let W := fun t ↦ Q t - conormalScale a t • Q 0
  let A := fun t ↦ (a t • ContinuousLinearMap.id K (Mat (K := K) (d := d))).restrictScalars ℝ
  have hA : Continuous A := by fun_prop
  have hd (t : ℝ) (ht : t ∈ Icc 0 b) : HasDerivAt W (A t (W t)) t := by
    convert (hQ t ht).sub ((scale_deriv a ha t).smul_const (Q 0)) using 1
    change a t • (Q t - conormalScale a t • Q 0) =
      a t • Q t - (a t * conormalScale a t) • Q 0
    rw [smul_sub, mul_smul]
  have hz : W 0 = 0 := by simp [W, conormalScale, NormedSpace.exp_zero]
  exact fun t ht ↦ sub_eq_zero.mp (homogeneous_zero A W hA.continuousOn
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt) hd hz t ht)

/-- Congruence of the conormal to its initial value along the entire path.
The multiplier is the explicit exponential of the gauge trace integral. -/
public theorem conormal_congruence_const
    (V Z S G : ℝ → Matrix (Fin d) (Fin d) K) (a : ℝ → K) {b : ℝ}
    (hV : ∀ t ∈ Icc 0 b, HasDerivAt V (Z t) t)
    (hS : ∀ t ∈ Icc 0 b, HasDerivAt S (-S t * Z t * S t) t)
    (hG : ∀ t ∈ Icc 0 b, HasDerivAt G
      (-S t * Z t * G t - G t * Z t * S t + a t • G t) t)
    (hZ : ContinuousOn Z (Icc 0 b)) (ha : Continuous a)
    (hSsym : ∀ t, (S t).IsSymm) (hZsym : ∀ t, (Z t).IsSymm)
    (hV0 : V 0 = 0)
    (hinv : ∀ t ∈ Icc 0 b, (1 + S 0 * V t).det ≠ 0) :
    ∀ t ∈ Icc 0 b, (1 + S 0 * V t) * G t * (1 + S 0 * V t)ᵀ =
      conormalScale a t • G 0 := by
  let N := fun t ↦ 1 + S 0 * V t
  have hs := riccati_solution_eq V Z S hV hS hZ hV0 hinv
  have hNS (t : ℝ) (ht : t ∈ Icc 0 b) : N t * S t = S 0 := by
    rw [hs t ht, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (hinv t ht).isUnit,
      Matrix.one_mul]
  have hSN (t : ℝ) (ht : t ∈ Icc 0 b) : S t * (N t)ᵀ = S 0 := by
    simpa only [Matrix.transpose_mul, (hSsym t).eq, (hSsym 0).eq] using
      congrArg Matrix.transpose (hNS t ht)
  have hd (t : ℝ) (ht : t ∈ Icc 0 b) : HasDerivAt
      (fun u ↦ N u * G u * (N u)ᵀ) (a t • (N t * G t * (N t)ᵀ)) t := by
    have hn : HasDerivAt N (S 0 * Z t) t := by
      simpa only [N, zero_mul, zero_add] using
        (matrix_mul_deriv (hasDerivAt_const t (S 0)) (hV t ht)).const_add 1
    convert matrix_mul_deriv (matrix_mul_deriv hn (hG t ht)) (transpose_deriv hn) using 1
    simp only [Matrix.transpose_mul, (hZsym t).eq, (hSsym 0).eq,
      Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_assoc]
    have hc₁ : N t * (S t * (Z t * (G t * (N t)ᵀ))) =
        S 0 * (Z t * (G t * (N t)ᵀ)) := by
      rw [← Matrix.mul_assoc (N t) (S t), hNS t ht]
    have hc₂ : N t * (G t * (Z t * (S t * (N t)ᵀ))) =
        N t * (G t * (Z t * S 0)) := by rw [hSN t ht]
    rw [hc₁, hc₂]
    abel
  have h := scalar_solution_eq a ha (fun t ↦ N t * G t * (N t)ᵀ) hd
  simpa only [N, hV0, Matrix.mul_zero, add_zero, Matrix.transpose_one,
    Matrix.one_mul, Matrix.mul_one] using h

/-- Rank constancy is a consequence of the conormal congruence, including
when the initial conormal is singular. -/
public theorem rank_eq_of_conormal_congruence
    (N G G₀ : Matrix (Fin d) (Fin d) K) (lam : K)
    (hN : N.det ≠ 0) (hlam : lam ≠ 0) (h : N * G * Nᵀ = lam • G₀) :
    G.rank = G₀.rank := by
  have hr := congrArg Matrix.rank h
  rwa [Matrix.rank_mul_eq_left_of_isUnit_det _ _ (by simpa using hN.isUnit),
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ hN.isUnit,
    Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_iff_ne_zero.mpr hlam)] at hr

/-- Differential of the symmetric symplectic shear, for real or complex paths. -/
public theorem symplectic_shear_deriv
    (S₀ : Matrix (Fin d) (Fin d) K) (hS₀ : S₀.IsSymm)
    {V : ℝ → Matrix (Fin d) (Fin d) K} {Z : Matrix (Fin d) (Fin d) K} {t : ℝ}
    (hV : HasDerivAt V Z t) (hs : (V t).IsSymm)
    (hi : (1 + S₀ * V t).det ≠ 0) :
    (V t * (1 + S₀ * V t)⁻¹).IsSymm ∧
      HasDerivAt (fun u ↦ V u * (1 + S₀ * V u)⁻¹)
        ((1 + S₀ * V t)ᵀ⁻¹ * Z * (1 + S₀ * V t)⁻¹) t := by
  refine ⟨FKNSymmetricChartOrder.symmetric_rational_coordinate S₀ (V t) hS₀ hs hi.isUnit, ?_⟩
  have hn : HasDerivAt (fun u ↦ 1 + S₀ * V u) (S₀ * Z) t := by
    simpa only [zero_mul, zero_add] using
      (matrix_mul_deriv (hasDerivAt_const t S₀) hV).const_add 1
  convert matrix_mul_deriv hV (inverse_deriv hn hi) using 1
  all_goals try rfl
  have he := FKNLagrangianCharts.shearLinearEquiv_formula S₀ (V t) Z hS₀ hs hi
  change (1 + S₀ * V t)⁻¹ᵀ * Z * (1 + S₀ * V t)⁻¹ = _ at he
  rw [← Matrix.transpose_nonsing_inv]
  rw [he]
  change Z * (1 + S₀ * V t)⁻¹ -
    V t * (1 + S₀ * V t)⁻¹ * S₀ * Z * (1 + S₀ * V t)⁻¹ = _
  noncomm_ring

private theorem trace_transport (N G G₀ Z : Mat (K := K) (d := d))
    (lam : K) (hi : N.det ≠ 0) (hlam : lam ≠ 0)
    (h : N * G * Nᵀ = lam • G₀) :
    (G₀ * (Nᵀ⁻¹ * Z * N⁻¹)).trace = lam⁻¹ * (G * Z).trace := by
  have ht : IsUnit Nᵀ.det := by simpa using hi.isUnit
  have he : (G * Z).trace = lam * (G₀ * (Nᵀ⁻¹ * Z * N⁻¹)).trace := by
    calc
      (G * Z).trace = ((N * G * Nᵀ) * (Nᵀ⁻¹ * Z * N⁻¹)).trace := by
        simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Nᵀ Nᵀ⁻¹,
          Matrix.mul_nonsing_inv _ ht, Matrix.one_mul]
        rw [← Matrix.mul_assoc G Z N⁻¹, Matrix.trace_mul_comm N,
          Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hi.isUnit, Matrix.mul_one]
      _ = _ := by rw [h, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  rw [he]
  field_simp

/-- The transformed hyperplane equation is zero on the whole path, rather
than only to finite order at its initial point. -/
public theorem symplectic_shear_constant
    (V Z G : ℝ → Matrix (Fin d) (Fin d) K)
    (S₀ : Matrix (Fin d) (Fin d) K) (hS₀ : S₀.IsSymm)
    (lam : ℝ → K) {b : ℝ}
    (hV : ∀ t ∈ Icc 0 b, HasDerivAt V (Z t) t)
    (hs : ∀ t ∈ Icc 0 b, (V t).IsSymm) (hV0 : V 0 = 0)
    (hi : ∀ t ∈ Icc 0 b, (1 + S₀ * V t).det ≠ 0)
    (hlam : ∀ t ∈ Icc 0 b, lam t ≠ 0)
    (hcon : ∀ t ∈ Icc 0 b, (1 + S₀ * V t) * G t * (1 + S₀ * V t)ᵀ =
      lam t • G 0)
    (htan : ∀ t ∈ Icc 0 b, (G t * Z t).trace = 0) :
    ∀ t ∈ Icc 0 b, (G 0 * (V t * (1 + S₀ * V t)⁻¹)).trace = 0 := by
  let f := fun t ↦ (G 0 * (V t * (1 + S₀ * V t)⁻¹)).trace
  have hd (t : ℝ) (ht : t ∈ Icc 0 b) : HasDerivAt f 0 t := by
    have h := trace_deriv (matrix_mul_deriv (hasDerivAt_const t (G 0))
      (symplectic_shear_deriv S₀ hS₀ (hV t ht) (hs t ht) (hi t ht)).2)
    simpa only [Matrix.zero_mul, zero_add,
      trace_transport _ _ _ _ _ (hi t ht) (hlam t ht) (hcon t ht),
      htan t ht, mul_zero] using h
  have hz : f 0 = 0 := by simp [f, hV0]
  exact homogeneous_zero (fun _ ↦ (0 : K →L[ℝ] K)) f continuousOn_const
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt) hd hz

/-- Pathwise integration of the coupled Riccati and conormal equations.
The scalar coefficient `a` is `tr(C V')` in the reconstructed Hessian system. -/
public theorem riccati_integration_along_curve
    (V Z S G : ℝ → Matrix (Fin d) (Fin d) K) (a : ℝ → K) {b : ℝ}
    (hV : ∀ t ∈ Icc 0 b, HasDerivAt V (Z t) t)
    (hS : ∀ t ∈ Icc 0 b, HasDerivAt S (-S t * Z t * S t) t)
    (hG : ∀ t ∈ Icc 0 b, HasDerivAt G
      (-S t * Z t * G t - G t * Z t * S t + a t • G t) t)
    (hZ : ContinuousOn Z (Icc 0 b)) (ha : Continuous a)
    (hSsym : ∀ t, (S t).IsSymm) (hZsym : ∀ t, (Z t).IsSymm)
    (hVsym : ∀ t ∈ Icc 0 b, (V t).IsSymm) (hV0 : V 0 = 0)
    (hinv : ∀ t ∈ Icc 0 b, (1 + S 0 * V t).det ≠ 0)
    (htan : ∀ t ∈ Icc 0 b, (G t * Z t).trace = 0) :
    ∀ t ∈ Icc 0 b,
      S t = (1 + S 0 * V t)⁻¹ * S 0 ∧
      (1 + S 0 * V t) * G t * (1 + S 0 * V t)ᵀ = conormalScale a t • G 0 ∧
      (G t).rank = (G 0).rank ∧
      (G 0 * (V t * (1 + S 0 * V t)⁻¹)).trace = 0 := by
  have hr := riccati_solution_eq V Z S hV hS hZ hV0 hinv
  have hc := conormal_congruence_const V Z S G a hV hS hG hZ ha hSsym hZsym hV0 hinv
  have he := symplectic_shear_constant V Z G (S 0) (hSsym 0) (conormalScale a)
    hV hVsym hV0 hinv (fun t _ ↦ conormalScale_ne_zero a t) hc htan
  intro t ht
  exact ⟨hr t ht, hc t ht,
    rank_eq_of_conormal_congruence _ _ _ _ (hinv t ht) (conormalScale_ne_zero a t) (hc t ht),
    he t ht⟩

/-- Scalar extension from real to complex matrices preserves rank. -/
public theorem complexification_rank (G : Matrix (Fin d) (Fin d) ℝ) :
    (G.map Complex.ofReal).rank = G.rank := by
  classical
  obtain ⟨A, B, e, hA, hB, he⟩ := Matrix.exists_rank_normal_form G
  have hAc := hA.map Complex.ofRealHom.mapMatrix
  have hBc := hB.map Complex.ofRealHom.mapMatrix
  change IsUnit (A.map Complex.ofRealHom) at hAc
  change IsUnit (B.map Complex.ofRealHom) at hBc
  have hc := congrArg Complex.ofRealHom.mapMatrix he
  change (A * G * B).map Complex.ofRealHom = _ at hc
  rw [Matrix.map_mul (f := Complex.ofRealHom), Matrix.map_mul (f := Complex.ofRealHom)] at hc
  have hn : ((Matrix.fromBlocks (1 : Matrix (Fin G.rank) (Fin G.rank) ℝ)
      0 0 (0 : Matrix (Fin (Fintype.card (Fin d) - G.rank)) (Fin (Fintype.card (Fin d) - G.rank)) ℝ)).submatrix e e).map
      Complex.ofReal = (Matrix.fromBlocks (1 : Matrix (Fin G.rank) (Fin G.rank) ℂ)
        0 0 (0 : Matrix (Fin (Fintype.card (Fin d) - G.rank)) (Fin (Fintype.card (Fin d) - G.rank)) ℂ)).submatrix e e := by
    rw [← Matrix.submatrix_map, Matrix.fromBlocks_map]
    congr 1
    simp [Matrix.map_one]
  change _ = ((Matrix.fromBlocks (1 : Matrix (Fin G.rank) (Fin G.rank) ℝ)
    0 0 (0 : Matrix (Fin (Fintype.card (Fin d) - G.rank)) (Fin (Fintype.card (Fin d) - G.rank)) ℝ)).submatrix e e).map
    Complex.ofReal at hc
  rw [hn] at hc
  have hr := congrArg Matrix.rank hc
  rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _
      ((Matrix.isUnit_iff_isUnit_det _).mp hBc),
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hAc),
    Matrix.rank_submatrix, ← Matrix.diagonal_one, ← Matrix.diagonal_zero,
    Matrix.fromBlocks_diagonal, Matrix.rank_diagonal,
    Fintype.card_congr Equiv.subtypeSum] at hr
  change (G.map Complex.ofRealHom).rank = G.rank
  simpa using hr

private def entry (i : Fin d × Fin d) : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] ℂ :=
  (LinearMap.proj i.2 : (Fin d → ℂ) →ₗ[ℂ] ℂ).comp
    ((LinearMap.proj i.1 : (Fin d → Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ)).comp
      (Matrix.ofLinearEquiv ℂ).symm.toLinearMap)

private theorem entry_apply (i : Fin d × Fin d) (A : Matrix (Fin d) (Fin d) ℂ) :
    entry i A = A i.1 i.2 := rfl

/-- Scalar extension of a real bilinear Hessian, using the matrix-unit basis. -/
public def complexifyHessian
    (H : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] ℝ) :
    Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] ℂ :=
  ∑ i : Fin d × Fin d, ∑ j : Fin d × Fin d,
    (H (Matrix.single i.1 i.2 1) (Matrix.single j.1 j.2 1) : ℂ) •
      (entry i).smulRight (entry j)

private theorem complexify_apply
    (H : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] ℝ)
    (A B : Matrix (Fin d) (Fin d) ℂ) :
    complexifyHessian H A B = ∑ i : Fin d × Fin d, ∑ j : Fin d × Fin d,
      (H (Matrix.single i.1 i.2 1) (Matrix.single j.1 j.2 1) : ℂ) * A i.1 i.2 * B j.1 j.2 := by
  simp only [complexifyHessian, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.smulRight_apply, entry_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem complexify_symmetric
    (H : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] ℝ)
    (hs : ∀ A B, H A B = H B A) (A B : Matrix (Fin d) (Fin d) ℂ) :
    complexifyHessian H A B = complexifyHessian H B A := by
  rw [complexify_apply, complexify_apply, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hs]
  ring

private theorem complexify_conj
    (H : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] ℝ)
    (A B : Matrix (Fin d) (Fin d) ℂ) :
    (starRingEnd ℂ) (complexifyHessian H A B) =
      complexifyHessian H (A.map (starRingEnd ℂ)) (B.map (starRingEnd ℂ)) := by
  simp only [complexify_apply, map_sum, map_mul, Complex.conj_ofReal, Matrix.map_apply]

private theorem dot_conj (A : Matrix (Fin d) (Fin d) ℂ) (x y : Fin d → ℂ) :
    (starRingEnd ℂ) (FKNGibbonsTsarev.gDot A x y) =
      FKNGibbonsTsarev.gDot (A.map (starRingEnd ℂ))
        (fun i ↦ star (x i)) (fun i ↦ star (y i)) := by
  simp only [FKNGibbonsTsarev.gDot, map_sum, map_mul, Matrix.map_apply,
    starRingEnd_apply]

private theorem map_symmetric {L M : Type*} {A : Matrix (Fin d) (Fin d) L}
    (hA : A.IsSymm) (f : L → M) : (A.map f).IsSymm := by
  change (A.map f)ᵀ = A.map f
  rw [← Matrix.transpose_map, hA.eq]

private theorem rankOne_conj (x : Fin d → ℂ) :
    (FKNGibbonsTsarev.rankOne (fun i ↦ star (x i))).map (starRingEnd ℂ) =
      FKNGibbonsTsarev.rankOne x := by
  ext i j
  simp [FKNGibbonsTsarev.rankOne]

/-- Real descent of the unique degenerate Hessian reconstruction. The null
test is on the complexification, even for a definite real symbol. Both
coefficients in the conclusion are real symmetric matrices. -/
public theorem degenerate_hessian_reconstruction_real
    (G : Matrix (Fin d) (Fin d) ℝ) (hG : G.IsSymm) (hr : 5 ≤ G.rank)
    (H : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] ℝ)
    (hs : ∀ A B, H A B = H B A)
    (hv : ∀ x y : Fin d → ℂ,
      FKNGibbonsTsarev.gDot (G.map Complex.ofReal) x x = 0 →
      FKNGibbonsTsarev.gDot (G.map Complex.ofReal) y y = 0 →
      FKNGibbonsTsarev.gDot (G.map Complex.ofReal) x y = 0 →
      complexifyHessian H (FKNGibbonsTsarev.rankOne x) (FKNGibbonsTsarev.rankOne y) = 0) :
    ∃! p : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ,
      p.1.IsSymm ∧ p.2.IsSymm ∧ ∀ x y : Fin d → ℂ,
        complexifyHessian H (FKNGibbonsTsarev.rankOne x) (FKNGibbonsTsarev.rankOne y) =
          -2 * FKNGibbonsTsarev.gDot (G.map Complex.ofReal) x y *
              FKNGibbonsTsarev.gDot (p.1.map Complex.ofReal) x y +
            FKNGibbonsTsarev.gDot (G.map Complex.ofReal) x x *
              FKNGibbonsTsarev.gDot (p.2.map Complex.ofReal) y y +
            FKNGibbonsTsarev.gDot (G.map Complex.ofReal) y y *
              FKNGibbonsTsarev.gDot (p.2.map Complex.ofReal) x x := by
  have hrc : 5 ≤ (G.map Complex.ofReal).rank := by rwa [complexification_rank]
  obtain ⟨p, hp, hu⟩ := FKNBidegreeReconstruction.degenerate_hessian_reconstruction
    (G.map Complex.ofReal) (map_symmetric hG _) hrc (complexifyHessian H)
    (fun A B _ _ ↦ complexify_symmetric H hs A B) hv
  have hgconj : (G.map Complex.ofReal).map (starRingEnd ℂ) = G.map Complex.ofReal := by
    ext i j
    simp
  have hq : (p.1.map (starRingEnd ℂ)).IsSymm ∧
      (p.2.map (starRingEnd ℂ)).IsSymm ∧ ∀ x y,
        complexifyHessian H (FKNGibbonsTsarev.rankOne x) (FKNGibbonsTsarev.rankOne y) =
          -2 * FKNGibbonsTsarev.gDot (G.map Complex.ofReal) x y *
              FKNGibbonsTsarev.gDot (p.1.map (starRingEnd ℂ)) x y +
            FKNGibbonsTsarev.gDot (G.map Complex.ofReal) x x *
              FKNGibbonsTsarev.gDot (p.2.map (starRingEnd ℂ)) y y +
            FKNGibbonsTsarev.gDot (G.map Complex.ofReal) y y *
              FKNGibbonsTsarev.gDot (p.2.map (starRingEnd ℂ)) x x := by
    refine ⟨map_symmetric hp.1 _, map_symmetric hp.2.1 _, ?_⟩
    intro x y
    have he := congrArg (starRingEnd ℂ) (hp.2.2 (fun i ↦ star (x i)) (fun i ↦ star (y i)))
    simpa only [complexify_conj, rankOne_conj, map_add, map_mul, map_neg,
      map_ofNat, dot_conj, star_star, hgconj] using he
  have he := hu (p.1.map (starRingEnd ℂ), p.2.map (starRingEnd ℂ)) hq
  let S := p.1.map Complex.re
  let C := p.2.map Complex.re
  have hS : S.map Complex.ofReal = p.1 := by
    ext i j
    exact Complex.conj_eq_iff_re.mp (congrArg (fun q ↦ q.1 i j) he)
  have hC : C.map Complex.ofReal = p.2 := by
    ext i j
    exact Complex.conj_eq_iff_re.mp (congrArg (fun q ↦ q.2 i j) he)
  refine ⟨(S, C), ⟨map_symmetric hp.1 _, map_symmetric hp.2.1 _, ?_⟩, ?_⟩
  · simpa only [hS, hC] using hp.2.2
  · intro q hq'
    have heq := hu (q.1.map Complex.ofReal, q.2.map Complex.ofReal)
      ⟨map_symmetric hq'.1 _, map_symmetric hq'.2.1 _, hq'.2.2⟩
    apply Prod.ext
    · ext i j
      exact congrArg Complex.re (congrArg (fun q ↦ q.1 i j) heq)
    · ext i j
      exact congrArg Complex.re (congrArg (fun q ↦ q.2 i j) heq)

private theorem model_rankOne (G B S : Mat (K := K) (d := d))
    (hG : G.IsSymm) (hS : S.IsSymm) (x y : Fin d → K) :
    FKNHessianReconstruction.model G B S (FKNGibbonsTsarev.rankOne x)
      (FKNGibbonsTsarev.rankOne y) = FKNSymbolRiccati.hSC G (-S) B x y := by
  have hr := FKNGTCovariance.conormal_shearC_rankOne S G hS hG x y
  have hr' : FKNProlongation.ricciHessian G S (FKNGibbonsTsarev.rankOne x)
      (FKNGibbonsTsarev.rankOne y) =
        2 * FKNGibbonsTsarev.gDot G x y * FKNGibbonsTsarev.gDot S x y := by
    simpa only [FKNProlongation.ricciHessian, FKNGTCovariance.conormal_apply,
      FKNGTCovariance.shearC, Matrix.mul_add, Matrix.mul_assoc] using hr
  rw [FKNHessianReconstruction.model_apply, hr']
  simp only [FKNProlongation.gaugeHessian, ← FKNGTCovariance.conormal_apply,
    FKNGTCovariance.conormal_rankOne, FKNSymbolRiccati.hSC,
    FKNSymbolRiccati.dot_matrix_neg]
  ring

/-- The finite Hessian coefficient map is injective at every symbol of rank
at least five over an algebraically closed normed field. -/
public theorem degenerate_coefficient_map_injective [IsAlgClosed K]
    (G : Matrix (Fin d) (Fin d) K) (hG : G.IsSymm) (hr : 5 ≤ G.rank) :
    Function.Injective (FKNCoefficientRegularity.coefficientFamily (K := K) G) := by
  intro p q hpq
  have he := FKNCoefficientRegularity.samples_determine
    (FKNHessianReconstruction.model G p.1 p.2)
    (FKNHessianReconstruction.model G q.1 q.2)
    (fun a b c e ↦ by
      simpa only [FKNCoefficientRegularity.coefficientFamily_apply] using
        congrFun (congrFun (congrFun (congrFun hpq a) b) c) e)
  let H := FKNHessianReconstruction.model G p.1 p.2
  have hid (x y : Fin d → K) :
      H (FKNGibbonsTsarev.rankOne x) (FKNGibbonsTsarev.rankOne y) =
        FKNSymbolRiccati.hSC G (-p.2) p.1 x y :=
    model_rankOne G p.1 p.2 hG p.2.property x y
  have hsym (x : Fin d → K) : (FKNGibbonsTsarev.rankOne x).IsSymm := by
    ext i j
    simp [FKNGibbonsTsarev.rankOne, mul_comm]
  have hidq (x y : Fin d → K) :
      H (FKNGibbonsTsarev.rankOne x) (FKNGibbonsTsarev.rankOne y) =
        FKNSymbolRiccati.hSC G (-q.2) q.1 x y :=
    (he _ _ (hsym x) (hsym y)).trans (model_rankOne G q.1 q.2 hG q.2.property x y)
  obtain ⟨v, _, hu⟩ := FKNBidegreeReconstruction.degenerate_hessian_reconstruction G hG hr H
    (FKNHessianReconstruction.model_symmetric G p.1 p.2) (by
      intro x y hx hy hxy
      simp only [hid, FKNSymbolRiccati.hSC, hx, hy, hxy, mul_zero, zero_mul, add_zero])
  have hp : (-↑p.2, ↑p.1) = v := hu _ ⟨p.2.property.neg, p.1.property, hid⟩
  have hq : (-↑q.2, ↑q.1) = v := hu _ ⟨q.2.property.neg, q.1.property, hidq⟩
  have h := hp.trans hq.symm
  exact Prod.ext (Subtype.ext (congrArg Prod.snd h))
    (Subtype.ext (neg_injective (congrArg Prod.fst h)))

private theorem local_choice
    {X E Y : Type*} [NormedAddCommGroup X] [NormedSpace K X]
    [NormedAddCommGroup E] [NormedSpace K E] [FiniteDimensional K E]
    [NormedAddCommGroup Y] [NormedSpace K Y] [FiniteDimensional K Y]
    (L : X → E →L[K] Y) (H : X → Y) (x : X)
    (hL : DifferentiableAt K L x) (hH : DifferentiableAt K H x)
    (hi : Function.Injective (L x)) :
    ∃ c : X → E, DifferentiableAt K c x ∧
      ∀ᶠ u in 𝓝 x, ∀ v, L u v = H u → c u = v := by
  let : CompleteSpace E := FiniteDimensional.completeSpace K E
  obtain ⟨A, hA⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional hi
  let T := fun u ↦ A.comp (L u)
  have hT0 : T x = 1 := by ext v; exact hA v
  have hT : DifferentiableAt K T x := (differentiableAt_const A).clm_comp hL
  let c := fun u ↦ Ring.inverse (T u) (A (H u))
  refine ⟨c, (hT.inverse (hT0 ▸ isUnit_one)).clm_apply
    (A.differentiableAt.comp x hH), ?_⟩
  have hu : ∀ᶠ u in 𝓝 x, IsUnit (T u) :=
    hT.continuousAt (Units.isOpen.mem_nhds (hT0 ▸ isUnit_one))
  filter_upwards [hu] with u hu v hv
  change Ring.inverse (T u) (A (H u)) = v
  rw [← hv]
  change (Ring.inverse (T u) * T u) v = v
  rw [Ring.inverse_mul_cancel _ hu]
  rfl

/-- A fixed left inverse gives differentiable local coefficients without any
regularity assumption on the supplied pointwise reconstruction. The pair in
this sampled interface has the existing order `(C, -S)`. -/
public theorem degenerate_SC_differentiable [IsAlgClosed K]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace K X]
    (G : X → Matrix (Fin d) (Fin d) K)
    (H : X → FKNCoefficientRegularity.Samples K d)
    (c : X → FKNCoefficientRegularity.Coefficients K d) (x : X)
    (hG : DifferentiableAt K G x) (hH : DifferentiableAt K H x)
    (hs : (G x).IsSymm) (hr : 5 ≤ (G x).rank)
    (he : ∀ᶠ u in 𝓝 x,
      FKNCoefficientRegularity.coefficientFamily (K := K) (G u) (c u) = H u) :
    DifferentiableAt K c x := by
  obtain ⟨v, hv, heq⟩ := local_choice
    (fun u ↦ FKNCoefficientRegularity.coefficientFamily (K := K) (G u)) H x
    ((FKNCoefficientRegularity.coefficientFamily (K := K)).differentiableAt.comp x hG) hH
    (degenerate_coefficient_map_injective (G x) hs hr)
  apply hv.congr_of_eventuallyEq
  filter_upwards [he, heq] with u hu hv using (hv (c u) hu).symm

private theorem model_complex (G B S A D : Matrix (Fin d) (Fin d) ℝ) :
    (FKNHessianReconstruction.model G B S A D : ℂ) =
      FKNHessianReconstruction.model (G.map Complex.ofReal) (B.map Complex.ofReal)
        (S.map Complex.ofReal) (A.map Complex.ofReal) (D.map Complex.ofReal) := by
  have ht (M : Matrix (Fin d) (Fin d) ℝ) :
      (M.trace : ℂ) = (M.map Complex.ofReal).trace := by
    simp [Matrix.trace]
  have hm (M N : Matrix (Fin d) (Fin d) ℝ) :
      (M * N).map Complex.ofReal = M.map Complex.ofReal * N.map Complex.ofReal :=
    Matrix.map_mul (f := Complex.ofRealHom)
  simp only [FKNHessianReconstruction.model_apply, FKNProlongation.gaugeHessian,
    FKNProlongation.ricciHessian, Matrix.trace_add, Complex.ofReal_add, Complex.ofReal_mul, ht, hm]

private theorem symPair_complex (a b : Fin d) :
    (FKNProlongation.symPair (K := ℝ) a b).map Complex.ofReal =
      FKNProlongation.symPair (K := ℂ) a b := by
  ext i j
  simp only [FKNProlongation.symPair, Matrix.single_apply, Matrix.map_apply,
    Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  split_ifs <;> norm_num

/-- The real coefficient map is injective because its complexification is.
This argument uses complex null pairs even when the real cone is empty. -/
public theorem degenerate_coefficient_map_injective_real
    (G : Matrix (Fin d) (Fin d) ℝ) (hG : G.IsSymm) (hr : 5 ≤ G.rank) :
    Function.Injective (FKNCoefficientRegularity.coefficientFamily (K := ℝ) G) := by
  intro p q hpq
  let pc : FKNCoefficientRegularity.Coefficients ℂ d :=
    (⟨(p.1 : Matrix (Fin d) (Fin d) ℝ).map Complex.ofReal, map_symmetric p.1.property _⟩,
      ⟨(p.2 : Matrix (Fin d) (Fin d) ℝ).map Complex.ofReal, map_symmetric p.2.property _⟩)
  let qc : FKNCoefficientRegularity.Coefficients ℂ d :=
    (⟨(q.1 : Matrix (Fin d) (Fin d) ℝ).map Complex.ofReal, map_symmetric q.1.property _⟩,
      ⟨(q.2 : Matrix (Fin d) (Fin d) ℝ).map Complex.ofReal, map_symmetric q.2.property _⟩)
  have he : FKNCoefficientRegularity.coefficientFamily (K := ℂ) (G.map Complex.ofReal) pc =
      FKNCoefficientRegularity.coefficientFamily (K := ℂ) (G.map Complex.ofReal) qc := by
    funext a b c e
    simp only [FKNCoefficientRegularity.coefficientFamily_apply]
    change FKNHessianReconstruction.model (G.map Complex.ofReal)
      ((p.1 : Matrix (Fin d) (Fin d) ℝ).map Complex.ofReal)
      ((p.2 : Matrix (Fin d) (Fin d) ℝ).map Complex.ofReal) _ _ =
      FKNHessianReconstruction.model (G.map Complex.ofReal)
      ((q.1 : Matrix (Fin d) (Fin d) ℝ).map Complex.ofReal)
      ((q.2 : Matrix (Fin d) (Fin d) ℝ).map Complex.ofReal) _ _
    rw [← symPair_complex a b, ← symPair_complex c e, ← model_complex, ← model_complex]
    exact congrArg Complex.ofReal (by
      simpa only [FKNCoefficientRegularity.coefficientFamily_apply] using
        congrFun (congrFun (congrFun (congrFun hpq a) b) c) e)
  have hc := degenerate_coefficient_map_injective (G.map Complex.ofReal)
    (map_symmetric hG _) (by rwa [complexification_rank]) he
  apply Prod.ext
  · apply Subtype.ext
    ext i j
    exact Complex.ofReal_injective (congrArg (fun v ↦ (v.1 : Matrix (Fin d) (Fin d) ℂ) i j) hc)
  · apply Subtype.ext
    ext i j
    exact Complex.ofReal_injective (congrArg (fun v ↦ (v.2 : Matrix (Fin d) (Fin d) ℂ) i j) hc)

/-- Real differentiability of the unique reconstructed coefficients, with
no assumption that pointwise choices are continuous. -/
public theorem degenerate_SC_differentiable_real
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (G : X → Matrix (Fin d) (Fin d) ℝ)
    (H : X → FKNCoefficientRegularity.Samples ℝ d)
    (c : X → FKNCoefficientRegularity.Coefficients ℝ d) (x : X)
    (hG : DifferentiableAt ℝ G x) (hH : DifferentiableAt ℝ H x)
    (hs : (G x).IsSymm) (hr : 5 ≤ (G x).rank)
    (he : ∀ᶠ u in 𝓝 x,
      FKNCoefficientRegularity.coefficientFamily (K := ℝ) (G u) (c u) = H u) :
    DifferentiableAt ℝ c x := by
  obtain ⟨v, hv, heq⟩ := local_choice
    (fun u ↦ FKNCoefficientRegularity.coefficientFamily (K := ℝ) (G u)) H x
    ((FKNCoefficientRegularity.coefficientFamily (K := ℝ)).differentiableAt.comp x hG) hH
    (degenerate_coefficient_map_injective_real (G x) hs hr)
  apply hv.congr_of_eventuallyEq
  filter_upwards [he, heq] with u hu hv using (hv (c u) hu).symm

private theorem contDiff_of_coefficients
    {X E Y : Type*} [NormedAddCommGroup X] [NormedSpace K X]
    [NormedAddCommGroup E] [NormedSpace K E] [FiniteDimensional K E]
    [NormedAddCommGroup Y] [NormedSpace K Y] [FiniteDimensional K Y]
    (L : X → E →L[K] Y) (H : X → Y) (c : X → E) (x : X)
    (hL : ContDiffAt K 1 L x) (hH : ContDiffAt K 1 H x)
    (hi : Function.Injective (L x))
    (he : ∀ᶠ u in 𝓝 x, L u (c u) = H u) : ContDiffAt K 1 c x := by
  let : CompleteSpace E := FiniteDimensional.completeSpace K E
  obtain ⟨A, hA⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional hi
  let T := fun u ↦ A.comp (L u)
  have hT0 : T x = 1 := by ext v; exact hA v
  have hT : ContDiffAt K 1 T x := contDiffAt_const.clm_comp hL
  have hinv : ContDiffAt K 1 Ring.inverse (T x) := by
    rw [hT0]
    exact contDiffAt_ringInverse K (1 : (E →L[K] E)ˣ)
  have hv : ContDiffAt K 1 (fun u ↦ Ring.inverse (T u) (A (H u))) x :=
    (hinv.comp x hT).clm_apply (A.contDiff.contDiffAt.comp x hH)
  apply hv.congr_of_eventuallyEq
  have hu : ∀ᶠ u in 𝓝 x, IsUnit (T u) :=
    hT.continuousAt (Units.isOpen.mem_nhds (hT0 ▸ isUnit_one))
  filter_upwards [he, hu] with u he hu
  rw [← he]
  change c u = (Ring.inverse (T u) * T u) (c u)
  rw [Ring.inverse_mul_cancel _ hu]
  rfl

private def regularityFamily : Mat (K := K) (d := d) →L[K]
    (FKNCoefficientRegularity.Coefficients K d →L[K] FKNCoefficientRegularity.Samples K d) where
  toFun G := FKNCoefficientRegularity.coefficientFamily (K := K) G
  map_add' A B := map_add _ A B
  map_smul' a A := map_smul _ a A
  cont := FKNCoefficientRegularity.coefficientFamily.continuous

set_option backward.isDefEq.respectTransparency false in
private theorem contDiff_coefficient_family
    {X : Type*} [NormedAddCommGroup X] [NormedSpace K X]
    (G : X → Matrix (Fin d) (Fin d) K)
    (H : X → FKNCoefficientRegularity.Samples K d)
    (c : X → FKNCoefficientRegularity.Coefficients K d) (x : X)
    (hG : ContDiffAt K 1 G x) (hH : ContDiffAt K 1 H x)
    (hi : Function.Injective (FKNCoefficientRegularity.coefficientFamily (K := K) (G x)))
    (he : ∀ᶠ u in 𝓝 x,
      FKNCoefficientRegularity.coefficientFamily (K := K) (G u) (c u) = H u) :
    ContDiffAt K 1 c x :=
  contDiff_of_coefficients
    (fun u ↦ FKNCoefficientRegularity.coefficientFamily (K := K) (n := d) (G u)) H c x
    ((regularityFamily (K := K) (d := d)).contDiff.contDiffAt.comp x hG) hH hi he

/-- The coefficient fields are `C¹` whenever their symbol and sampled
Hessian are `C¹`. No regularity of the pointwise choice is assumed. -/
public theorem degenerate_SC_contDiffAt [IsAlgClosed K]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace K X]
    (G : X → Matrix (Fin d) (Fin d) K)
    (H : X → FKNCoefficientRegularity.Samples K d)
    (c : X → FKNCoefficientRegularity.Coefficients K d) (x : X)
    (hG : ContDiffAt K 1 G x) (hH : ContDiffAt K 1 H x)
    (hs : (G x).IsSymm) (hr : 5 ≤ (G x).rank)
    (he : ∀ᶠ u in 𝓝 x,
      FKNCoefficientRegularity.coefficientFamily (K := K) (G u) (c u) = H u) :
    ContDiffAt K 1 c x :=
  contDiff_coefficient_family G H c x hG hH
    (degenerate_coefficient_map_injective (G x) hs hr) he

/-- Real `C¹` coefficient regularity, including definite real symbols. -/
public theorem degenerate_SC_contDiffAt_real
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (G : X → Matrix (Fin d) (Fin d) ℝ)
    (H : X → FKNCoefficientRegularity.Samples ℝ d)
    (c : X → FKNCoefficientRegularity.Coefficients ℝ d) (x : X)
    (hG : ContDiffAt ℝ 1 G x) (hH : ContDiffAt ℝ 1 H x)
    (hs : (G x).IsSymm) (hr : 5 ≤ (G x).rank)
    (he : ∀ᶠ u in 𝓝 x,
      FKNCoefficientRegularity.coefficientFamily (K := ℝ) (G u) (c u) = H u) :
    ContDiffAt ℝ 1 c x :=
  contDiff_coefficient_family G H c x hG hH
    (degenerate_coefficient_map_injective_real (G x) hs hr) he

private theorem dot_deriv {G : ℝ → Matrix (Fin d) (Fin d) K}
    {D : Matrix (Fin d) (Fin d) K} {t : ℝ} (hG : HasDerivAt G D t)
    (x y : Fin d → K) : HasDerivAt (fun u ↦ FKNGibbonsTsarev.gDot (G u) x y)
      (FKNGibbonsTsarev.gDot D x y) t := by
  exact HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦
    HasDerivAt.fun_sum (u := Finset.univ) (fun j _ ↦
      (((hasDerivAt_pi.mp (hasDerivAt_pi.mp hG i)) j).const_mul (x i)).mul_const (y j)))

/-- Differentiating the coefficient identity along a real path gives exactly
the variation used by the algebraic Riccati theorem, over both base fields. -/
public theorem hSC_hasDerivAt
    {G S C : ℝ → Matrix (Fin d) (Fin d) K}
    {D sigma dC : Matrix (Fin d) (Fin d) K} {t : ℝ}
    (hG : HasDerivAt G D t) (hS : HasDerivAt S sigma t) (hC : HasDerivAt C dC t)
    (x y : Fin d → K) :
    HasDerivAt (fun u ↦ FKNSymbolRiccati.hSC (G u) (S u) (C u) x y)
      (FKNSymbolRiccati.hSCVariation (G t) (S t) (C t) D sigma dC x y) t := by
  have h := ((((dot_deriv hG x y).const_mul (-2)).mul (dot_deriv hS x y)).add
    ((dot_deriv hG x x).mul (dot_deriv hC y y))).add
      ((dot_deriv hG y y).mul (dot_deriv hC x x))
  convert h using 1
  · rfl
  · dsimp [FKNSymbolRiccati.hSCVariation]
    ring

end IntegrableSystems.HeavenlyLattice.FKNRiccatiIntegration
