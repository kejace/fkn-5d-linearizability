module

public import IntegrableSystems.HeavenlyLattice.FKNNullPairDichotomy
import Mathlib.LinearAlgebra.Projection
import IntegrableSystems.HeavenlyLattice.FKNAnalyticBridge

/-!
# Double poles for symbols with a radical

We use a projection onto a nondegenerate complement. Linear graphs account
for pairs with independent projections; polynomial specialization accounts
for the boundary, including pairs entirely in the radical.
-/

namespace IntegrableSystems.HeavenlyLattice.FKNDegenerateNullPairs

open Matrix FKNGibbonsTsarev FKNNullPairDichotomy
open scoped BigOperators
open LinearMap (BilinForm)

variable {K : Type*} [Field K] [CharZero K] {d r : ℕ}

/-- Coordinate data of a nondegenerate complement to the radical. -/
public structure NondegenerateSplit (G : Matrix (Fin d) (Fin d) K) (r : ℕ) where
  metric : Matrix (Fin r) (Fin r) K
  symmetric : metric.IsSymm
  determinant : metric.det ≠ 0
  project : (Fin d → K) →ₗ[K] (Fin r → K)
  lift : (Fin r → K) →ₗ[K] (Fin d → K)
  retract : ∀ u, project (lift u) = u
  pairing : ∀ x y, gDot G x y = gDot metric (project x) (project y)

private noncomputable def squareMap
    (j : (Fin r → K) →ₗ[K] (Fin d → K)) :
    Matrix (Fin r) (Fin r) K →ₗ[K] Matrix (Fin d) (Fin d) K where
  toFun A := LinearMap.toMatrix' j * A * (LinearMap.toMatrix' j)ᵀ
  map_add' A B := by simp only [Matrix.mul_add, Matrix.add_mul]
  map_smul' t A := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

omit [CharZero K] in
private lemma squareMap_rankOne (j : (Fin r → K) →ₗ[K] (Fin d → K))
    (x : Fin r → K) : squareMap j (rankOne x) = rankOne (j x) := by
  change LinearMap.toMatrix' j * vecMulVec x x * (LinearMap.toMatrix' j)ᵀ = _
  rw [mul_vecMulVec, vecMulVec_mul, vecMul_transpose]
  rw [LinearMap.toMatrix'_mulVec]
  rfl

omit [CharZero K] in
private theorem interpolate_pair (u v : Fin r → K) (hu : u ≠ 0)
    (hv : v ∉ Submodule.span K {u}) (x y : Fin d → K) :
    ∃ L : (Fin r → K) →ₗ[K] (Fin d → K), L u = x ∧ L v = y := by
  obtain ⟨L, _, hL⟩ := LinearMap.exists_extend_of_notMem
    (0 : (⊥ : Submodule K (Fin r → K)) →ₗ[K] (Fin d → K))
    (by simpa using hu) x
  obtain ⟨M, hM, hvM⟩ := LinearMap.exists_extend_of_notMem
    (L.domRestrict (Submodule.span K {u})) hv y
  refine ⟨M, ?_, hvM⟩
  have he := congrArg
    (fun f : (Submodule.span K {u}) →ₗ[K] (Fin d → K) ↦
      f ⟨u, Submodule.mem_span_singleton_self u⟩) hM
  exact he.trans hL

omit [CharZero K] in
private theorem graph_through_pair (G : Matrix (Fin d) (Fin d) K)
    (D : NondegenerateSplit G r) (x y : Fin d → K)
    (hx : D.project x ≠ 0) (hy : D.project y ∉ Submodule.span K {D.project x}) :
    ∃ j : (Fin r → K) →ₗ[K] (Fin d → K),
      (∀ u, D.project (j u) = u) ∧ j (D.project x) = x ∧ j (D.project y) = y := by
  obtain ⟨L, hLx, hLy⟩ := interpolate_pair (D.project x) (D.project y) hx hy x y
  let j := D.lift + L - D.lift.comp (D.project.comp L)
  refine ⟨j, ?_, ?_, ?_⟩
  · intro u
    simp only [j, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
      map_sub, map_add, D.retract]
    abel
  · simp only [j, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, hLx]
    abel
  · simp only [j, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, hLy]
    abel

private theorem independent_projection_vanishing [IsAlgClosed K]
    (G : Matrix (Fin d) (Fin d) K) (D : NondegenerateSplit G r) (hr : 5 ≤ r)
    (H : Matrix (Fin d) (Fin d) K →ₗ[K] Matrix (Fin d) (Fin d) K →ₗ[K] K)
    (hh : DoublePoleHyp G H) (x y : Fin d → K)
    (hxx : gDot G x x = 0) (hyy : gDot G y y = 0) (hxy : gDot G x y = 0)
    (hx : D.project x ≠ 0) (hy : D.project y ∉ Submodule.span K {D.project x}) :
    H (rankOne x) (rankOne y) = 0 := by
  obtain ⟨j, hp, hjx, hjy⟩ := graph_through_pair G D x y hx hy
  let H₀ := (H.comp (squareMap j)).compl₂ (squareMap j)
  have hH₀ (u v : Fin r → K) :
      H₀ (rankOne u) (rankOne v) = H (rankOne (j u)) (rankOne (j v)) := by
    simp only [H₀, LinearMap.compl₂_apply, LinearMap.comp_apply, squareMap_rankOne]
  have hb (u v : Fin r → K) : gDot G (j u) (j v) = gDot D.metric u v := by
    rw [D.pairing, hp, hp]
  have hw (u v w : Fin r → K) :
      j (wVec D.metric u v w) = wVec G (j u) (j v) (j w) := by
    change j (gDot D.metric v w • u - gDot D.metric u w • v) = _
    rw [map_sub, map_smul, map_smul]
    ext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, wVec, hb]
  have hh₀ : DoublePoleHyp D.metric H₀ := by
    intro u v w hu hv hw' huv huw hvw
    rw [hH₀, hH₀, hw]
    exact hh (j u) (j v) (j w) (by rwa [hb]) (by rwa [hb]) (by rwa [hb])
      (by rwa [hb]) (by rwa [hb]) (by rwa [hb])
  have hv := h_vanishes_on_null_pairs hr D.metric D.symmetric D.determinant H₀ hh₀
    (D.project x) (D.project y) (by rwa [← D.pairing])
    (by rwa [← D.pairing]) (by rwa [← D.pairing])
  simpa only [hH₀, hjx, hjy] using hv

private theorem specialize_quadratic
    (L : Matrix (Fin d) (Fin d) K →ₗ[K] K) (x w : Fin d → K)
    (h : ∀ t : K, t ≠ 0 → L (rankOne (x + t • w)) = 0) : L (rankOne x) = 0 := by
  let p := quadPoly L (fun i ↦ Polynomial.C (x i) + Polynomial.X * Polynomial.C (w i))
  have he (t : K) : p.eval t = L (rankOne (x + t • w)) := by
    rw [eval_quadPoly]
    congr 2
    ext i
    simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hz := polynomial_zero_of_eval_nonzero p (fun t ht ↦ (he t).trans (h t ht))
  have hzero : p.eval 0 = 0 := by rw [hz]; simp
  simpa only [he, zero_smul, add_zero] using hzero

private theorem nonzero_projection_vanishing [IsAlgClosed K]
    (G : Matrix (Fin d) (Fin d) K) (D : NondegenerateSplit G r) (hr : 5 ≤ r)
    (H : Matrix (Fin d) (Fin d) K →ₗ[K] Matrix (Fin d) (Fin d) K →ₗ[K] K)
    (hh : DoublePoleHyp G H) (x y : Fin d → K)
    (hxx : gDot G x x = 0) (hyy : gDot G y y = 0) (hxy : gDot G x y = 0)
    (hx : D.project x ≠ 0) : H (rankOne x) (rankOne y) = 0 := by
  classical
  by_cases hy : D.project y ∉ Submodule.span K {D.project x}
  · exact independent_projection_vanishing G D hr H hh x y hxx hyy hxy hx hy
  simp only [not_not] at hy
  let B := D.metric.toBilin'
  have hs : B.IsSymm := Matrix.isSymm_toBilin'_iff_isSymm.mpr D.symmetric
  obtain ⟨w, hw, hxw, hiw⟩ := exists_orthogonal_null_partner B hs
    (BilinForm.nondegenerate_toBilin'_of_det_ne_zero' _ D.determinant)
    (by simpa using (show 4 ≤ r by omega)) (D.project x)
  have hyw : B (D.project y) w = 0 := by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hy
    rw [← hc]
    simp [hxw]
  apply specialize_quadratic (H (rankOne x)) y (D.lift w)
  intro t ht
  have hp : D.project (y + t • D.lift w) = D.project y + t • w := by
    rw [map_add, map_smul, D.retract]
  apply independent_projection_vanishing G D hr H hh x (y + t • D.lift w) hxx
  · rw [D.pairing, hp, gDot_eq_bilin]
    change B (D.project y + t • w) (D.project y + t • w) = 0
    have hyy' : B (D.project y) (D.project y) = 0 := by
      simpa only [D.pairing, gDot_eq_bilin] using hyy
    simp [hyy', hw, hyw, hs.eq w (D.project y)]
  · rw [D.pairing, hp, gDot_eq_bilin]
    change B (D.project x) (D.project y + t • w) = 0
    have hxy' : B (D.project x) (D.project y) = 0 := by
      simpa only [D.pairing, gDot_eq_bilin] using hxy
    simp [hxy', hxw]
  · exact hx
  · rw [hp]
    intro hm
    have htw : t • w ∈ Submodule.span K {D.project x} := by
      convert (Submodule.span K {D.project x}).sub_mem hm hy using 1
      abel
    exact hiw (((Submodule.span K {D.project x}).smul_mem_iff ht).mp htw)

/-- The double-pole equation kills every orthogonal null pair, including pairs
with arbitrary radical parts and pairs entirely in the radical. -/
public theorem degenerate_orthogonal_null_vanishing_of_split [IsAlgClosed K]
    (G : Matrix (Fin d) (Fin d) K) (D : NondegenerateSplit G r) (hr : 5 ≤ r)
    (H : Matrix (Fin d) (Fin d) K →ₗ[K] Matrix (Fin d) (Fin d) K →ₗ[K] K)
    (hh : DoublePoleHyp G H) (x y : Fin d → K)
    (hxx : gDot G x x = 0) (hyy : gDot G y y = 0) (hxy : gDot G x y = 0) :
    H (rankOne x) (rankOne y) = 0 := by
  classical
  by_cases hx : D.project x ≠ 0
  · exact nonzero_projection_vanishing G D hr H hh x y hxx hyy hxy hx
  simp only [ne_eq, not_not] at hx
  let B := D.metric.toBilin'
  have hs : B.IsSymm := Matrix.isSymm_toBilin'_iff_isSymm.mpr D.symmetric
  obtain ⟨w, hw, hyw, hiw⟩ := exists_orthogonal_null_partner B hs
    (BilinForm.nondegenerate_toBilin'_of_det_ne_zero' _ D.determinant)
    (by simpa using (show 4 ≤ r by omega)) (D.project y)
  have hwne : w ≠ 0 := fun he ↦ hiw (he ▸ Submodule.zero_mem _)
  apply specialize_quadratic (H.flip (rankOne y)) x (D.lift w)
  intro t ht
  rw [LinearMap.flip_apply]
  have hp : D.project (x + t • D.lift w) = t • w := by
    simp only [map_add, map_smul, D.retract, hx, zero_add]
  apply nonzero_projection_vanishing G D hr H hh (x + t • D.lift w) y
  · rw [D.pairing, hp, gDot_eq_bilin]
    change B (t • w) (t • w) = 0
    simp [hw]
  · exact hyy
  · rw [D.pairing, hp, gDot_eq_bilin]
    change B (t • w) (D.project y) = 0
    simp [hs.eq w (D.project y), hyw]
  · rw [hp]
    exact smul_ne_zero ht hwne

omit [CharZero K] in
private theorem complement_projection (G : Matrix (Fin d) (Fin d) K) (hG : G.IsSymm) :
    ∃ W : Submodule K (Fin d → K), ∃ π : (Fin d → K) →ₗ[K] W,
      (G.toBilin'.restrict W).Nondegenerate ∧
      (∀ x : W, π x = x) ∧
      (∀ x y, G.toBilin' x y = G.toBilin' (π x) (π y)) := by
  classical
  let B := G.toBilin'
  have hs : B.IsSymm := Matrix.isSymm_toBilin'_iff_isSymm.mpr hG
  obtain ⟨W, hW⟩ := (LinearMap.ker B).exists_isCompl
  let π := W.projectionOnto (LinearMap.ker B) hW.symm
  have hleft (x y : Fin d → K) : B x y = B (π x) y := by
    have hk := W.sub_projection_mem hW.symm x
    have hk' : B (x - (π x : Fin d → K)) = 0 := hk
    have he := congrArg (fun f : (Fin d → K) →ₗ[K] K ↦ f y) hk'
    simpa only [map_sub, LinearMap.sub_apply, LinearMap.zero_apply, sub_eq_zero] using he
  have hpair (x y : Fin d → K) : B x y = B (π x) (π y) := by
    rw [hleft x y, hs.eq (π x) y, hleft y (π x), hs.eq (π y) (π x)]
  refine ⟨W, π, ?_, ?_, hpair⟩
  · apply BilinForm.Nondegenerate.ofSeparatingLeft
    intro x hx
    apply Subtype.ext
    apply (Submodule.disjoint_def.mp hW.symm.disjoint) _ x.property
    change B (x : Fin d → K) = 0
    apply LinearMap.ext
    intro y
    change B x y = 0
    rw [hpair]
    rw [show π x = x from W.projectionOnto_apply_left hW.symm x]
    exact hx (π y)
  · exact W.projectionOnto_apply_left hW.symm

omit [CharZero K] in
/-- Every symmetric symbol admits a nondegenerate complement of dimension at
least its matrix rank. No algebraic closure is needed to choose the complement. -/
public theorem exists_nondegenerate_split (G : Matrix (Fin d) (Fin d) K) (hG : G.IsSymm) :
    ∃ r : ℕ, ∃ _D : NondegenerateSplit G r, G.rank ≤ r := by
  classical
  obtain ⟨W, π, hn, hp, hb⟩ := complement_projection G hG
  let B := G.toBilin'.restrict W
  let b := Module.finBasis K W
  let M := BilinForm.toMatrix b B
  have hs : B.IsSymm := ⟨fun x y ↦
    (Matrix.isSymm_toBilin'_iff_isSymm.mpr hG).eq x y⟩
  let D : NondegenerateSplit G (Module.finrank K W) := {
    metric := M
    symmetric := (BilinForm.isSymm_toMatrix_iff_isSymm b).mpr hs
    determinant := Matrix.nondegenerate_iff_det_ne_zero.mp (hn.toMatrix b)
    project := b.equivFun.toLinearMap.comp π
    lift := W.subtype.comp b.equivFun.symm.toLinearMap
    retract := by
      intro u
      change b.equivFun (π (b.equivFun.symm u : W)) = u
      rw [hp]
      exact b.equivFun.apply_symm_apply u
    pairing := by
      intro x y
      rw [gDot_eq_bilin, hb, gDot_eq_dotProduct]
      exact B.apply_eq_dotProduct_toMatrix_mulVec b (π x) (π y) }
  refine ⟨Module.finrank K W, D, ?_⟩
  have he : G = (LinearMap.toMatrix' D.project)ᵀ * D.metric *
      LinearMap.toMatrix' D.project := by
    apply Matrix.toBilin'.injective
    rw [← Matrix.toBilin'_comp]
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    simpa only [BilinForm.comp_apply, Matrix.toLin'_toMatrix', ← gDot_eq_bilin] using
      D.pairing x y
  rw [he]
  exact ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)).trans
    (by simpa using Matrix.rank_le_card_width D.metric)

/-- Over an algebraically closed field the complement can be given the identity
metric. The ambient symbol remains free to have an arbitrary radical. -/
public theorem exists_normalized_split [IsAlgClosed K]
    (G : Matrix (Fin d) (Fin d) K) (hG : G.IsSymm) (hr : 5 ≤ G.rank) :
    ∃ r : ℕ, ∃ D : NondegenerateSplit G r, 5 ≤ r ∧ D.metric = 1 := by
  obtain ⟨r, D, hdr⟩ := exists_nondegenerate_split G hG
  obtain ⟨A, B, hBA, hAB, hnorm⟩ :=
    FKNAnalyticBridge.exists_symbol_normalization D.metric D.symmetric D.determinant
  have h₁ (u : Fin r → K) : Bᵀ *ᵥ (Aᵀ *ᵥ u) = u := by
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hAB]
    simp
  have h₂ (u : Fin r → K) : Aᵀ *ᵥ (Bᵀ *ᵥ u) = u := by
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hBA]
    simp
  let E : NondegenerateSplit G r := {
    metric := 1
    symmetric := Matrix.isSymm_one
    determinant := by simp
    project := Bᵀ.toLin'.comp D.project
    lift := D.lift.comp Aᵀ.toLin'
    retract := by
      intro u
      change Bᵀ *ᵥ D.project (D.lift (Aᵀ *ᵥ u)) = u
      rw [D.retract, h₁]
    pairing := by
      intro x y
      change gDot G x y = gDot 1 (Bᵀ *ᵥ D.project x) (Bᵀ *ᵥ D.project y)
      rw [D.pairing]
      have he := FKNGTCovariance.congr_pairing A D.metric
        (Bᵀ *ᵥ D.project x) (Bᵀ *ᵥ D.project y)
      simpa only [hnorm, h₂] using he.symm }
  exact ⟨r, E, hr.trans hdr, rfl⟩

/-- Rank at least five suffices for double-pole null-pair vanishing, without
invertibility of the symbol or symmetry assumptions on the Hessian extension. -/
public theorem degenerate_orthogonal_null_vanishing [IsAlgClosed K]
    (G : Matrix (Fin d) (Fin d) K) (hG : G.IsSymm) (hr : 5 ≤ G.rank)
    (H : Matrix (Fin d) (Fin d) K →ₗ[K] Matrix (Fin d) (Fin d) K →ₗ[K] K)
    (hh : DoublePoleHyp G H) (x y : Fin d → K)
    (hxx : gDot G x x = 0) (hyy : gDot G y y = 0) (hxy : gDot G x y = 0) :
    H (rankOne x) (rankOne y) = 0 := by
  obtain ⟨r, D, hdr⟩ := exists_nondegenerate_split G hG
  exact degenerate_orthogonal_null_vanishing_of_split G D (hr.trans hdr) H hh
    x y hxx hyy hxy

/-- A cleared GT identity on null triples supplies the required double pole. -/
public theorem degenerate_orthogonal_null_vanishing_of_gtCleared [IsAlgClosed K]
    (G : Matrix (Fin d) (Fin d) K) (hG : G.IsSymm) (hr : 5 ≤ G.rank)
    (H : Matrix (Fin d) (Fin d) K →ₗ[K] Matrix (Fin d) (Fin d) K →ₗ[K] K)
    (T : Matrix (Fin d) (Fin d) K → Matrix (Fin d) (Fin d) K →
      Matrix (Fin d) (Fin d) K → K)
    (hGT : ∀ x y z, gDot G x x = 0 → gDot G y y = 0 → gDot G z z = 0 →
      gtClearedPoly G H T x y z = 0)
    (x y : Fin d → K) (hxx : gDot G x x = 0) (hyy : gDot G y y = 0)
    (hxy : gDot G x y = 0) : H (rankOne x) (rankOne y) = 0 := by
  apply degenerate_orthogonal_null_vanishing G hG hr H ?_ x y hxx hyy hxy
  intro u v w hu hv hw huv _ _
  have he := hGT u v w hu hv hw
  rw [gtClearedPoly_eq_doublePole_of_orth G H T u v w huv] at he
  have hc : -(1 / 2 : K) ≠ 0 := by norm_num
  exact (mul_eq_zero.mp (by simpa only [mul_assoc] using he)).resolve_left hc

end IntegrableSystems.HeavenlyLattice.FKNDegenerateNullPairs
