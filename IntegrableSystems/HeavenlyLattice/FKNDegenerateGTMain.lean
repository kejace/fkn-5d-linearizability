module

public import IntegrableSystems.HeavenlyLattice.FKNRiccatiIntegration
public import IntegrableSystems.HeavenlyLattice.FKNGTCovariance
import IntegrableSystems.HeavenlyLattice.FKNBidegreeReconstruction

/-!+# Degenerate GT reconstruction and pathwise linearization

This module assembles the algebraic reconstruction, the pathwise integration,
the formal shear converse, and the two sharpness controls. The pathwise theorem
states its Riccati-path hypotheses explicitly. Deriving those hypotheses from
a raw `C³` defining function, and constructing a connected hypersurface chart,
are not conclusions of this module.
-/

noncomputable section

namespace IntegrableSystems.HeavenlyLattice.FKNDegenerateGTMain

open Matrix Set Filter FKNGibbonsTsarev FKNRiccatiIntegration
open scoped Topology BigOperators Matrix.Norms.Elementwise

section Algebra

variable {K : Type*} [Field K] [CharZero K] {d : ℕ}

omit [CharZero K] in
/-- The rank hypothesis already contains the ambient dimension restriction. -/
public theorem dimension_ge_five_of_symbol_rank
    (G : Matrix (Fin d) (Fin d) K) (hr : 5 ≤ G.rank) : 5 ≤ d :=
  hr.trans (by simpa using Matrix.rank_le_card_width G)

/-- The formal cleared test, including all complex null triples in the real
case. It is a condition at a point, with no regularity or rank in its definition. -/
public def ClearedGT (G : Matrix (Fin d) (Fin d) K)
    (H : Matrix (Fin d) (Fin d) K →ₗ[K] Matrix (Fin d) (Fin d) K →ₗ[K] K)
    (T : Matrix (Fin d) (Fin d) K → Matrix (Fin d) (Fin d) K →
      Matrix (Fin d) (Fin d) K → K) : Prop :=
  ∀ x y z, gDot G x x = 0 → gDot G y y = 0 → gDot G z z = 0 →
    gtClearedPoly G H T x y z = 0

/-- The rank-five GT test determines the symmetric Riccati and gauge
coefficients uniquely, with every radical direction retained. -/
public theorem degenerate_gt_reconstruction [IsAlgClosed K]
    (G : Matrix (Fin d) (Fin d) K) (hG : G.IsSymm) (hr : 5 ≤ G.rank)
    (H : Matrix (Fin d) (Fin d) K →ₗ[K] Matrix (Fin d) (Fin d) K →ₗ[K] K)
    (T : Matrix (Fin d) (Fin d) K → Matrix (Fin d) (Fin d) K →
      Matrix (Fin d) (Fin d) K → K)
    (hs : ∀ A B, A.IsSymm → B.IsSymm → H A B = H B A)
    (hGT : ClearedGT G H T) :
    ∃! p : Matrix (Fin d) (Fin d) K × Matrix (Fin d) (Fin d) K,
      p.1.IsSymm ∧ p.2.IsSymm ∧ ∀ x y,
        H (rankOne x) (rankOne y) = -2 * gDot G x y * gDot p.1 x y +
          gDot G x x * gDot p.2 y y + gDot G y y * gDot p.2 x x :=
  FKNBidegreeReconstruction.degenerate_hessian_reconstruction G hG hr H hs
    (FKNDegenerateNullPairs.degenerate_orthogonal_null_vanishing_of_gtCleared G hG hr H T hGT)

/-- Reconstruction is pointwise throughout the tested set. This prevents a
test at the base point from being used as a test on a hypersurface germ. -/
public theorem degenerate_gt_reconstruction_on_set [IsAlgClosed K]
    {X : Type*} (Ω : Set X)
    (G : X → Matrix (Fin d) (Fin d) K)
    (H : X → Matrix (Fin d) (Fin d) K →ₗ[K] Matrix (Fin d) (Fin d) K →ₗ[K] K)
    (T : X → Matrix (Fin d) (Fin d) K → Matrix (Fin d) (Fin d) K →
      Matrix (Fin d) (Fin d) K → K)
    (hG : ∀ U ∈ Ω, (G U).IsSymm) (hr : ∀ U ∈ Ω, 5 ≤ (G U).rank)
    (hs : ∀ U ∈ Ω, ∀ A B, A.IsSymm → B.IsSymm → H U A B = H U B A)
    (hGT : ∀ U ∈ Ω, ClearedGT (G U) (H U) (T U)) :
    ∃ S C : X → Matrix (Fin d) (Fin d) K,
      ∀ U ∈ Ω, (S U).IsSymm ∧ (C U).IsSymm ∧
        (∀ x y, H U (rankOne x) (rankOne y) = -2 * gDot (G U) x y * gDot (S U) x y +
          gDot (G U) x x * gDot (C U) y y + gDot (G U) y y * gDot (C U) x x) ∧
        ∀ S' C', S'.IsSymm → C'.IsSymm →
          (∀ x y, H U (rankOne x) (rankOne y) = -2 * gDot (G U) x y * gDot S' x y +
            gDot (G U) x x * gDot C' y y + gDot (G U) y y * gDot C' x x) →
          S' = S U ∧ C' = C U := by
  classical
  have hex (U : X) : ∃ p : Matrix (Fin d) (Fin d) K × Matrix (Fin d) (Fin d) K,
      U ∈ Ω → p.1.IsSymm ∧ p.2.IsSymm ∧ ∀ x y,
        H U (rankOne x) (rankOne y) = -2 * gDot (G U) x y * gDot p.1 x y +
          gDot (G U) x x * gDot p.2 y y + gDot (G U) y y * gDot p.2 x x := by
    by_cases hU : U ∈ Ω
    · obtain ⟨p, hp, _⟩ := degenerate_gt_reconstruction (G U) (hG U hU) (hr U hU)
        (H U) (T U) (hs U hU) (hGT U hU)
      exact ⟨p, fun _ ↦ hp⟩
    · exact ⟨(0, 0), fun h ↦ (hU h).elim⟩
  choose p hp using hex
  refine ⟨fun U ↦ (p U).1, fun U ↦ (p U).2, ?_⟩
  intro U hU
  obtain ⟨v, _, hu⟩ := degenerate_gt_reconstruction (G U) (hG U hU) (hr U hU)
    (H U) (T U) (hs U hU) (hGT U hU)
  refine ⟨(hp U hU).1, (hp U hU).2.1, (hp U hU).2.2, ?_⟩
  intro S' C' hS' hC' he
  have hv := (hu (S', C') ⟨hS', hC', he⟩).trans (hu (p U) (hp U hU)).symm
  exact ⟨congrArg Prod.fst hv, congrArg Prod.snd hv⟩

omit [CharZero K] in
/-- A hyperplane has zero formal residual, with no condition on its rank. -/
public theorem hyperplane_passes_gt
    (G : Matrix (Fin d) (Fin d) K) (x y z : Fin d → K) :
    gtClearedPoly G 0 (fun _ _ _ ↦ 0) x y z = 0 := by
  simp [gtClearedPoly]

/-- The formal two- and three-jets of a symplectic shear of a hyperplane
pass the cleared GT identity. This holds for every symmetric conormal of
every rank, including ranks below five and the zero conormal. -/
public theorem symplectic_shear_hyperplane_passes_gt
    (G₀ S₀ : Matrix (Fin d) (Fin d) K) (hG₀ : G₀.IsSymm) (hS₀ : S₀.IsSymm)
    (x y z : Fin d → K) :
    gtClearedPoly G₀ (FKNGTCovariance.shearH S₀ G₀ 0)
      (FKNGTCovariance.shearT S₀ G₀ 0 (fun _ _ _ ↦ 0)) x y z = 0 := by
  rw [FKNGTCovariance.shear_cleared_invariant S₀ G₀ hS₀ hG₀ 0 (by simp)]
  exact hyperplane_passes_gt G₀ x y z

/-- Congruence changes of frame preserve the same formal converse. The
conormal is not inverted; the inverse frame is supplied by `B * A = 1`. -/
public theorem congruence_shear_hyperplane_passes_gt
    (A B G₀ S₀ : Matrix (Fin d) (Fin d) K) (hBA : B * A = 1)
    (hG₀ : G₀.IsSymm) (hS₀ : S₀.IsSymm) (x y z : Fin d → K) :
    gtClearedPoly (A * G₀ * Aᵀ)
      (FKNGTCovariance.congrH A (FKNGTCovariance.shearH S₀ G₀ 0))
      (FKNGTCovariance.congrT A (FKNGTCovariance.shearT S₀ G₀ 0 (fun _ _ _ ↦ 0)))
      (Bᵀ *ᵥ x) (Bᵀ *ᵥ y) (Bᵀ *ᵥ z) = 0 := by
  have h := symplectic_shear_hyperplane_passes_gt G₀ S₀ hG₀ hS₀ x y z
  rw [FKNGTCovariance.gtClearedPoly_expanded] at h ⊢
  simpa only [FKNGTCovariance.congr_pairing, FKNGTCovariance.congrH,
    LinearMap.compl₂_apply, LinearMap.comp_apply, FKNGTCovariance.congrT,
    FKNGTCovariance.congrMap_rankOne, FKNGTCovariance.congrMap_symOuter,
    FKNGTCovariance.inverse_transpose_transport A B hBA] using h

/-- Multiplying a sheared hyperplane equation by a defining unit preserves
the null-triple cleared test, including when its conormal is singular. -/
public theorem unit_shear_hyperplane_passes_gt
    (G₀ S₀ : Matrix (Fin d) (Fin d) K) (hG₀ : G₀.IsSymm) (hS₀ : S₀.IsSymm)
    (ρ : K) (L : Matrix (Fin d) (Fin d) K →ₗ[K] K)
    (Q : Matrix (Fin d) (Fin d) K →ₗ[K] Matrix (Fin d) (Fin d) K →ₗ[K] K)
    (x y z : Fin d → K) (hx : gDot G₀ x x = 0)
    (hy : gDot G₀ y y = 0) (hz : gDot G₀ z z = 0) :
    gtClearedPoly (ρ • G₀)
      (FKNGTCovariance.unitH ρ L (FKNGTCovariance.conormal G₀)
        (FKNGTCovariance.shearH S₀ G₀ 0))
      (FKNGTCovariance.unitT ρ L (FKNGTCovariance.conormal G₀) Q
        (FKNGTCovariance.shearH S₀ G₀ 0)
        (FKNGTCovariance.shearT S₀ G₀ 0 (fun _ _ _ ↦ 0))) x y z = 0 := by
  rw [FKNGTCovariance.unit_cleared_covariance ρ L Q _ _ G₀ hG₀ x y z hx hy hz,
    symplectic_shear_hyperplane_passes_gt G₀ S₀ hG₀ hS₀, mul_zero]

end Algebra

/-- The real GT test also gives unique real symmetric coefficients. The
residual and the null test are taken after scalar extension to `ℂ`. -/
public theorem degenerate_gt_reconstruction_real {d : ℕ}
    (G : Matrix (Fin d) (Fin d) ℝ) (hG : G.IsSymm) (hr : 5 ≤ G.rank)
    (H : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] ℝ)
    (T : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ →
      Matrix (Fin d) (Fin d) ℂ → ℂ)
    (hs : ∀ A B, H A B = H B A)
    (hGT : ClearedGT (G.map Complex.ofReal) (complexifyHessian H) T) :
    ∃! p : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ,
      p.1.IsSymm ∧ p.2.IsSymm ∧ ∀ x y : Fin d → ℂ,
        complexifyHessian H (rankOne x) (rankOne y) =
          -2 * gDot (G.map Complex.ofReal) x y * gDot (p.1.map Complex.ofReal) x y +
            gDot (G.map Complex.ofReal) x x * gDot (p.2.map Complex.ofReal) y y +
            gDot (G.map Complex.ofReal) y y * gDot (p.2.map Complex.ofReal) x x := by
  have hsG : (G.map Complex.ofReal).IsSymm := by
    change (G.map Complex.ofReal)ᵀ = G.map Complex.ofReal
    rw [← Matrix.transpose_map, hG.eq]
  have hrc : 5 ≤ (G.map Complex.ofReal).rank := by
    rwa [complexification_rank]
  exact degenerate_hessian_reconstruction_real G hG hr H hs
    (FKNDegenerateNullPairs.degenerate_orthogonal_null_vanishing_of_gtCleared
      (G.map Complex.ofReal) hsG hrc (complexifyHessian H) T hGT)

section Paths

variable {K : Type*} [RCLike K] {d : ℕ}

/-- Every fixed shear has a neighborhood of zero on which its denominator
is invertible. This condition is independent of conormal rank. -/
public theorem shear_denominator_eventually_invertible
    (S₀ : Matrix (Fin d) (Fin d) K) :
    ∀ᶠ U : Matrix (Fin d) (Fin d) K in 𝓝 0, (1 + S₀ * U).det ≠ 0 := by
  have hc : Continuous (fun U : Matrix (Fin d) (Fin d) K ↦ (1 + S₀ * U).det) := by
    apply Continuous.matrix_det
    fun_prop
  exact hc.continuousAt.eventually_ne (by simp)

/-- Data for one path on a hypersurface with its reconstructed fields. All
derivative, tangency, and denominator conditions are explicit. In particular,
this structure does not assert that a `C³` GT hypersurface supplies such data. -/
public structure RiccatiPath (p U : Matrix (Fin d) (Fin d) K)
    (G₀ S₀ : Matrix (Fin d) (Fin d) K) where
  V : ℝ → Matrix (Fin d) (Fin d) K
  Z : ℝ → Matrix (Fin d) (Fin d) K
  S : ℝ → Matrix (Fin d) (Fin d) K
  G : ℝ → Matrix (Fin d) (Fin d) K
  a : ℝ → K
  deriv_V : ∀ t ∈ Icc 0 1, HasDerivAt V (Z t) t
  deriv_S : ∀ t ∈ Icc 0 1, HasDerivAt S (-S t * Z t * S t) t
  deriv_G : ∀ t ∈ Icc 0 1, HasDerivAt G
    (-S t * Z t * G t - G t * Z t * S t + a t • G t) t
  continuous_Z : ContinuousOn Z (Icc 0 1)
  continuous_a : Continuous a
  symmetric_S : ∀ t, (S t).IsSymm
  symmetric_Z : ∀ t, (Z t).IsSymm
  symmetric_V : ∀ t ∈ Icc 0 1, (V t).IsSymm
  initial_V : V 0 = 0
  initial_S : S 0 = S₀
  initial_G : G 0 = G₀
  endpoint : V 1 = U - p
  invertible : ∀ t ∈ Icc 0 1, (1 + S 0 * V t).det ≠ 0
  tangent : ∀ t ∈ Icc 0 1, (G t * Z t).trace = 0

/-- The endpoint Riccati coefficient is the rational expression determined
by the initial coefficient; no path-dependent choice remains. -/
public theorem RiccatiPath.coefficient_eq
    {p U G₀ S₀ : Matrix (Fin d) (Fin d) K} (P : RiccatiPath p U G₀ S₀) :
    P.S 1 = (1 + S₀ * (U - p))⁻¹ * S₀ := by
  have h := riccati_solution_eq P.V P.Z P.S P.deriv_V P.deriv_S P.continuous_Z
    P.initial_V P.invertible 1 (by constructor <;> norm_num)
  simpa only [P.initial_S, P.endpoint] using h

/-- The endpoint conormal is related by invertible congruence and an
explicit nonzero exponential multiplier to the initial conormal. -/
public theorem RiccatiPath.congruence
    {p U G₀ S₀ : Matrix (Fin d) (Fin d) K} (P : RiccatiPath p U G₀ S₀) :
    (1 + S₀ * (U - p)) * P.G 1 * (1 + S₀ * (U - p))ᵀ =
      conormalScale P.a 1 • G₀ := by
  have h := conormal_congruence_const P.V P.Z P.S P.G P.a P.deriv_V P.deriv_S
    P.deriv_G P.continuous_Z P.continuous_a P.symmetric_S P.symmetric_Z
    P.initial_V P.invertible 1 (by constructor <;> norm_num)
  simpa only [P.initial_S, P.initial_G, P.endpoint] using h

/-- The constant block giving the linearization is symplectic. -/
public theorem RiccatiPath.symplectic
    {p U G₀ S₀ : Matrix (Fin d) (Fin d) K} (P : RiccatiPath p U G₀ S₀) :
    Matrix.fromBlocks (1 : Matrix (Fin d) (Fin d) K) S₀ 0 1 ∈
      symplecticGroup (Fin d) K := by
  apply FKNGTCovariance.shear_block_symplectic
  exact P.initial_S ▸ P.symmetric_S 0

/-- Endpoint form of pathwise integration. The same initial matrix `S₀`
linearizes every endpoint with a Riccati path from the base point. -/
public theorem RiccatiPath.linearizes
    {p U G₀ S₀ : Matrix (Fin d) (Fin d) K} (P : RiccatiPath p U G₀ S₀) :
    (G₀ * ((U - p) * (1 + S₀ * (U - p))⁻¹)).trace = 0 := by
  have h := riccati_integration_along_curve P.V P.Z P.S P.G P.a P.deriv_V P.deriv_S
    P.deriv_G P.continuous_Z P.continuous_a P.symmetric_S P.symmetric_Z P.symmetric_V
    P.initial_V P.invertible P.tangent 1 (by constructor <;> norm_num)
  simpa only [P.initial_S, P.initial_G, P.endpoint] using h.2.2.2

/-- Rank constancy along the same path follows from conormal congruence. -/
public theorem RiccatiPath.rank_eq
    {p U G₀ S₀ : Matrix (Fin d) (Fin d) K} (P : RiccatiPath p U G₀ S₀) :
    (P.G 1).rank = G₀.rank := by
  have h := riccati_integration_along_curve P.V P.Z P.S P.G P.a P.deriv_V P.deriv_S
    P.deriv_G P.continuous_Z P.continuous_a P.symmetric_S P.symmetric_Z P.symmetric_V
    P.initial_V P.invertible P.tangent 1 (by constructor <;> norm_num)
  simpa only [P.initial_G] using h.2.2.1

/-- Conditional geometric assembly: supplying reconstructed Riccati paths
to the points of a hypersurface piece gives one constant linearizing shear
and constant symbol rank on that entire piece. -/
public theorem fkn_degenerate_gt_linearizable_of_riccati_paths
    (X : Set (Matrix (Fin d) (Fin d) K))
    (p S₀ : Matrix (Fin d) (Fin d) K)
    (G : Matrix (Fin d) (Fin d) K → Matrix (Fin d) (Fin d) K)
    (hpaths : ∀ U ∈ X, ∃ P : RiccatiPath p U (G p) S₀, P.G 1 = G U) :
    ∀ U ∈ X, (G p * ((U - p) * (1 + S₀ * (U - p))⁻¹)).trace = 0 ∧
      (G U).rank = (G p).rank := by
  intro U hU
  obtain ⟨P, hP⟩ := hpaths U hU
  exact ⟨P.linearizes, hP ▸ P.rank_eq⟩

/-- Relative local rank constancy after the path hypotheses have been
established on a neighborhood of the base point in the hypersurface. -/
public theorem fkn_degenerate_rank_locally_constant_of_riccati_paths
    (X : Set (Matrix (Fin d) (Fin d) K))
    (p S₀ : Matrix (Fin d) (Fin d) K)
    (G : Matrix (Fin d) (Fin d) K → Matrix (Fin d) (Fin d) K)
    (hpaths : ∀ U ∈ X, ∃ P : RiccatiPath p U (G p) S₀, P.G 1 = G U) :
    ∀ U ∈ X, (G U).rank = (G p).rank :=
  fun U hU ↦ (fkn_degenerate_gt_linearizable_of_riccati_paths X p S₀ G hpaths U hU).2

end Paths

section Controls

public section

/-- Rank five without the GT test fails: the exact cleared residual is `-2`. -/
alias rank5_without_gt_fails := FKNSymbolRiccati.rank5_without_gt_fails

/-- The rank-four heavenly cylinders pass the formal test and retain a
nonzero Hessian on an orthogonal null pair. -/
alias rank4_heavenly_cylinder_passes := FKNSymbolRiccati.rank4_heavenly_cylinder_passes

end

end Controls

end IntegrableSystems.HeavenlyLattice.FKNDegenerateGTMain
