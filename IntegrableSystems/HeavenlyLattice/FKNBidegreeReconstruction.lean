module

public import IntegrableSystems.HeavenlyLattice.FKNDegenerateNullPairs
import all IntegrableSystems.HeavenlyLattice.FKNSymbolRiccati
import IntegrableSystems.HeavenlyLattice.FKNHessianReconstruction

/-!
# Hessian reconstruction with a possibly singular symbol

Three orthonormal anchors recover both quadratic parameters by polarization.
The recovery formulas use only the symbol and the Hessian, and commute with
linear embeddings fixing the anchors. Nonsingular graph restrictions and
polynomial specialization therefore give reconstruction on the ambient space.
-/

noncomputable section

namespace IntegrableSystems.HeavenlyLattice.FKNBidegreeReconstruction

open Matrix FKNGibbonsTsarev FKNSymbolRiccati FKNDegenerateNullPairs FKNNullPairDichotomy
open LinearMap (BilinForm)
open scoped BigOperators

variable {K : Type*} [Field K] [CharZero K] {d r : ℕ}

private abbrev Mat := Matrix (Fin d) (Fin d) K
private abbrev Vec := Fin d → K
private abbrev Hess := Mat (K := K) (d := d) →ₗ[K] Mat (K := K) (d := d) →ₗ[K] K

private def symBilin : Vec (K := K) (d := d) →ₗ[K]
    Vec (K := K) (d := d) →ₗ[K] Mat (K := K) (d := d) :=
  (1 / 2 : K) • (vecMulVecBilin K K + (vecMulVecBilin K K).flip)

omit [CharZero K] in
private lemma symBilin_apply (x y : Vec (K := K) (d := d)) :
    symBilin x y = symOuter x y := by ext i j; rfl

private lemma symOuter_symm (x y : Vec (K := K) (d := d)) :
    (symOuter x y).IsSymm := by
  ext i j
  simp only [symOuter, Matrix.of_apply, Matrix.transpose_apply]
  ring

private lemma symOuter_comm (x y : Vec (K := K) (d := d)) :
    symOuter x y = symOuter y x := by
  ext i j
  simp only [symOuter, Matrix.of_apply]
  ring

private lemma rankOne_add (x y : Vec (K := K) (d := d)) :
    rankOne (x + y) = rankOne x + rankOne y + (2 : K) • symOuter x y := by
  ext i j
  simp only [rankOne, symOuter, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
    Pi.add_apply, smul_eq_mul]
  ring

private lemma mixed_right (G S C : Mat (K := K) (d := d))
    (hG : G.IsSymm) (_hS : S.IsSymm) (hC : C.IsSymm)
    (H : Hess (K := K) (d := d))
    (hH : ∀ x y, H (rankOne x) (rankOne y) = hSC G S C x y)
    (x y z : Vec (K := K) (d := d)) :
    H (rankOne x) (symOuter y z) =
      -gDot G x y * gDot S x z - gDot G x z * gDot S x y +
        gDot G x x * gDot C y z + gDot G y z * gDot C x x := by
  have h := hH x (y + z)
  rw [rankOne_add] at h
  simp only [map_add, map_smul, smul_eq_mul, hH, hSC,
    gDot_eq_bilin, map_add, LinearMap.add_apply,
    (Matrix.isSymm_toBilin'_iff_isSymm.mpr hG).eq z y,
    (Matrix.isSymm_toBilin'_iff_isSymm.mpr hC).eq z y] at h ⊢
  linear_combination h / 2

private lemma mixed_pair (G S C : Mat (K := K) (d := d))
    (hG : G.IsSymm) (hS : S.IsSymm) (hC : C.IsSymm)
    (H : Hess (K := K) (d := d))
    (hH : ∀ x y, H (rankOne x) (rankOne y) = hSC G S C x y)
    (a x y : Vec (K := K) (d := d)) :
    H (symOuter a x) (symOuter a y) =
      -(gDot G a a * gDot S x y + gDot G x a * gDot S a y +
        gDot G a y * gDot S x a + gDot G x y * gDot S a a) / 2 +
        gDot G a x * gDot C a y + gDot G a y * gDot C a x := by
  have h := mixed_right G S C hG hS hC H hH (a + x) a y
  rw [rankOne_add] at h
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, mixed_right G S C hG hS hC H hH,
    gDot_eq_bilin, map_add, LinearMap.add_apply,
    (Matrix.isSymm_toBilin'_iff_isSymm.mpr hG).eq x a,
    (Matrix.isSymm_toBilin'_iff_isSymm.mpr hS).eq x a,
    (Matrix.isSymm_toBilin'_iff_isSymm.mpr hC).eq x a] at h ⊢
  linear_combination h / 2

private def anchorC (H : Hess (K := K) (d := d)) (a b c : Vec (K := K) (d := d)) : K :=
  (H (rankOne a) (rankOne b) + H (rankOne a) (rankOne c) -
    H (rankOne b) (rankOne c)) / 2

private def anchorS (H : Hess (K := K) (d := d)) (a b c : Vec (K := K) (d := d)) : K :=
  anchorC H a b c - H (rankOne a) (rankOne a) / 2

private def crossS (H : Hess (K := K) (d := d)) (a b c : Vec (K := K) (d := d)) : K :=
  H (rankOne c) (symOuter b a) - H (rankOne b) (symOuter b a)

private def recoverCa (G : Mat (K := K) (d := d)) (H : Hess (K := K) (d := d))
    (a b c : Vec (K := K) (d := d)) : Vec (K := K) (d := d) →ₗ[K] K :=
  (H (rankOne b)).comp (symBilin a) + crossS H a b c • G.toBilin' b -
    anchorC H b a c • G.toBilin' a

private def recoverSa (G : Mat (K := K) (d := d)) (H : Hess (K := K) (d := d))
    (a b c : Vec (K := K) (d := d)) : Vec (K := K) (d := d) →ₗ[K] K :=
  recoverCa G H a b c + (anchorC H a b c - anchorS H a b c) • G.toBilin' a -
    (H (rankOne a)).comp (symBilin a)

private def recoverC (G : Mat (K := K) (d := d)) (H : Hess (K := K) (d := d))
    (a b c : Vec (K := K) (d := d)) : BilinForm K (Vec (K := K) (d := d)) :=
  symBilin.compr₂ (H (rankOne a)) +
    (G.toBilin' a).smulRight (recoverSa G H a b c) +
    (recoverSa G H a b c).smulRight (G.toBilin' a) -
    anchorC H a b c • G.toBilin'

private def recoverS (G : Mat (K := K) (d := d)) (H : Hess (K := K) (d := d))
    (a b c : Vec (K := K) (d := d)) : BilinForm K (Vec (K := K) (d := d)) :=
  (-2 : K) • ((H.comp (symBilin a)).compl₂ (symBilin a)) -
    (G.toBilin' a).smulRight (recoverSa G H a b c) -
    (recoverSa G H a b c).smulRight (G.toBilin' a) -
    anchorS H a b c • G.toBilin' +
    (2 : K) • ((G.toBilin' a).smulRight (recoverCa G H a b c) +
      (recoverCa G H a b c).smulRight (G.toBilin' a))

private theorem recovery_model (G S C : Mat (K := K) (d := d))
    (hG : G.IsSymm) (hS : S.IsSymm) (hC : C.IsSymm)
    (H : Hess (K := K) (d := d))
    (hH : ∀ x y, H (rankOne x) (rankOne y) = hSC G S C x y)
    (a b c : Vec (K := K) (d := d))
    (ha : gDot G a a = 1) (hb : gDot G b b = 1) (hc : gDot G c c = 1)
    (hab : gDot G a b = 0) (hac : gDot G a c = 0) (hbc : gDot G b c = 0) :
    (∀ x y, recoverC G H a b c x y = gDot C x y) ∧
    (∀ x y, recoverS G H a b c x y = gDot S x y) := by
  have hba : gDot G b a = 0 := by rw [gDot_comm hG, hab]
  have hca : gDot G c a = 0 := by rw [gDot_comm hG, hac]
  have hcb : gDot G c b = 0 := by rw [gDot_comm hG, hbc]
  have hCaa : anchorC H a b c = gDot C a a := by
    simp only [anchorC, hH, hSC, ha, hb, hc, hab, hac, hbc]
    ring
  have hCbb : anchorC H b a c = gDot C b b := by
    simp only [anchorC, hH, hSC, ha, hb, hc, hba, hbc, hac]
    ring
  have hSaa : anchorS H a b c = gDot S a a := by
    simp only [anchorS, hCaa, hH, hSC, ha]
    ring
  have hSba : crossS H a b c = gDot S b a := by
    simp only [crossS, mixed_right G S C hG hS hC H hH,
      hb, hc, hba, hca, hcb]
    ring
  have hCa (x : Vec (K := K) (d := d)) :
      recoverCa G H a b c x = gDot C a x := by
    simp only [recoverCa, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.smul_apply, smul_eq_mul, symBilin_apply, ← gDot_eq_bilin,
      hSba, hCbb, mixed_right G S C hG hS hC H hH, hb, hba]
    ring
  have hSa (x : Vec (K := K) (d := d)) :
      recoverSa G H a b c x = gDot S a x := by
    simp only [recoverSa, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.smul_apply, smul_eq_mul, symBilin_apply, ← gDot_eq_bilin,
      hCa, hCaa, hSaa, mixed_right G S C hG hS hC H hH, ha]
    ring
  constructor
  · intro x y
    simp only [recoverC, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.compr₂_apply,
      LinearMap.smulRight_apply, LinearMap.smul_apply, smul_eq_mul,
      symBilin_apply, ← gDot_eq_bilin, hSa, hCaa,
      mixed_right G S C hG hS hC H hH, ha]
    ring
  · intro x y
    simp only [recoverS, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.compl₂_apply,
      LinearMap.comp_apply, LinearMap.smulRight_apply, LinearMap.smul_apply, smul_eq_mul,
      symBilin_apply, ← gDot_eq_bilin, hSa, hCa, hSaa,
      mixed_pair G S C hG hS hC H hH, ha,
      gDot_comm hG x a, gDot_comm hS x a]
    ring

private theorem recoverC_symmetric (G : Mat (K := K) (d := d)) (hG : G.IsSymm)
    (H : Hess (K := K) (d := d)) (a b c : Vec (K := K) (d := d)) :
    (recoverC G H a b c).IsSymm := by
  constructor
  intro x y
  simp only [recoverC, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.compr₂_apply,
    LinearMap.smulRight_apply, LinearMap.smul_apply, smul_eq_mul, symBilin_apply,
    ← gDot_eq_bilin]
  rw [symOuter_comm y x, gDot_comm hG y x]
  ring

private theorem recoverS_symmetric (G : Mat (K := K) (d := d)) (hG : G.IsSymm)
    (H : Hess (K := K) (d := d))
    (hs : ∀ M N, M.IsSymm → N.IsSymm → H M N = H N M)
    (a b c : Vec (K := K) (d := d)) : (recoverS G H a b c).IsSymm := by
  constructor
  intro x y
  simp only [recoverS, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.compl₂_apply,
    LinearMap.comp_apply, LinearMap.smulRight_apply, LinearMap.smul_apply, smul_eq_mul,
    symBilin_apply, ← gDot_eq_bilin]
  rw [hs _ _ (symOuter_symm a y) (symOuter_symm a x), gDot_comm hG y x]
  ring

private def squareMap (j : (Fin r → K) →ₗ[K] (Fin d → K)) :
    Matrix (Fin r) (Fin r) K →ₗ[K] Mat (K := K) (d := d) where
  toFun M := LinearMap.toMatrix' j * M * (LinearMap.toMatrix' j)ᵀ
  map_add' M N := by simp only [Matrix.mul_add, Matrix.add_mul]
  map_smul' t M := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

omit [CharZero K] in
private lemma squareMap_outer (j : (Fin r → K) →ₗ[K] (Fin d → K)) (x y : Fin r → K) :
    squareMap j (vecMulVec x y) = vecMulVec (j x) (j y) := by
  change LinearMap.toMatrix' j * vecMulVec x y * (LinearMap.toMatrix' j)ᵀ = _
  rw [mul_vecMulVec, vecMulVec_mul, vecMul_transpose, LinearMap.toMatrix'_mulVec,
    LinearMap.toMatrix'_mulVec]

omit [CharZero K] in
private lemma squareMap_symOuter (j : (Fin r → K) →ₗ[K] (Fin d → K)) (x y : Fin r → K) :
    squareMap j (symOuter x y) = symOuter (j x) (j y) := by
  simp only [FKNGTCovariance.symOuter_as_sum, map_smul, map_add, squareMap_outer]

omit [CharZero K] in
private lemma squareMap_symmetric (j : (Fin r → K) →ₗ[K] (Fin d → K))
    (M : Matrix (Fin r) (Fin r) K) (hM : M.IsSymm) : (squareMap j M).IsSymm := by
  change (LinearMap.toMatrix' j * M * (LinearMap.toMatrix' j)ᵀ).IsSymm
  simp only [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose, hM.eq,
    Matrix.mul_assoc]

private theorem nonsingular_reconstruction [IsAlgClosed K]
    (G : Mat (K := K) (d := d)) (hG : G.IsSymm) (hd : G.det ≠ 0) (hn : 5 ≤ d)
    (H : Hess (K := K) (d := d))
    (hs : ∀ M N, M.IsSymm → N.IsSymm → H M N = H N M)
    (hv : ∀ x y, gDot G x x = 0 → gDot G y y = 0 → gDot G x y = 0 →
      H (rankOne x) (rankOne y) = 0) :
    ∃ S C : Mat (K := K) (d := d), S.IsSymm ∧ C.IsSymm ∧
      ∀ x y, H (rankOne x) (rankOne y) = hSC G S C x y := by
  obtain ⟨hq, D, hD, hg⟩ := FKNAnalyticBridge.twoFlat_invariants (by omega) G hG hd H hs hv
  obtain ⟨C, S, hC, hS, he⟩ :=
    FKNHessianReconstruction.hessian_reconstruction G D H hG hD hs hq hg
  refine ⟨-S, C, hS.neg, hC, ?_⟩
  intro x y
  have hr := FKNGTCovariance.conormal_shearC_rankOne S G hS hG x y
  have hx : (rankOne x).IsSymm := by
    ext i j
    simp only [rankOne, Matrix.of_apply, Matrix.transpose_apply]
    ring
  have hy : (rankOne y).IsSymm := by
    ext i j
    simp only [rankOne, Matrix.of_apply, Matrix.transpose_apply]
    ring
  have hr' : FKNProlongation.ricciHessian G S (rankOne x) (rankOne y) =
      2 * gDot G x y * gDot S x y := by
    simpa only [FKNProlongation.ricciHessian, FKNGTCovariance.conormal_apply,
      FKNGTCovariance.shearC, Matrix.mul_add, Matrix.mul_assoc] using hr
  rw [he _ _ hx hy, hr']
  simp only [FKNProlongation.gaugeHessian, ← FKNGTCovariance.conormal_apply,
    FKNGTCovariance.conormal_rankOne, hSC, gDot_eq_bilin, map_neg, LinearMap.neg_apply]
  ring

omit [CharZero K] in
private theorem graph_pivot (G : Mat (K := K) (d := d)) (D : NondegenerateSplit G r)
    (i j : Fin r) (x y : Vec (K := K) (d := d))
    (hδ : D.project x i * D.project y j - D.project x j * D.project y i ≠ 0) :
    ∃ L : (Fin r → K) →ₗ[K] (Fin d → K),
      (∀ u, D.project (L u) = u) ∧ L (D.project x) = x ∧ L (D.project y) = y ∧
      (∀ u, u i = 0 → u j = 0 → L u = D.lift u) := by
  let δ := D.project x i * D.project y j - D.project x j * D.project y i
  let f : (Fin r → K) →ₗ[K] K := δ⁻¹ •
    (D.project y j • LinearMap.proj i - D.project y i • LinearMap.proj j)
  let g : (Fin r → K) →ₗ[K] K := δ⁻¹ •
    (D.project x i • LinearMap.proj j - D.project x j • LinearMap.proj i)
  have hf : f (D.project x) = 1 := by
    simp only [f, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.proj_apply,
      smul_eq_mul]
    have he : D.project y j * D.project x i - D.project y i * D.project x j = δ := by
      dsimp [δ]
      ring
    rw [he, inv_mul_cancel₀ hδ]
  have hg : g (D.project y) = 1 := by
    simp only [g, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.proj_apply,
      smul_eq_mul]
    exact inv_mul_cancel₀ hδ
  have hf' : f (D.project y) = 0 := by
    simp only [f, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.proj_apply,
      smul_eq_mul]
    ring
  have hg' : g (D.project x) = 0 := by
    simp only [g, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.proj_apply,
      smul_eq_mul]
    ring
  let L := D.lift + f.smulRight (x - D.lift (D.project x)) +
    g.smulRight (y - D.lift (D.project y))
  refine ⟨L, ?_, ?_, ?_, ?_⟩
  · intro u
    simp only [L, LinearMap.add_apply, LinearMap.smulRight_apply, map_add, map_smul,
      map_sub, D.retract, sub_self, smul_zero, add_zero]
  · simp only [L, LinearMap.add_apply, LinearMap.smulRight_apply, hf, hg',
      one_smul, zero_smul, add_zero]
    abel
  · simp only [L, LinearMap.add_apply, LinearMap.smulRight_apply, hg, hf',
      one_smul, zero_smul, add_zero]
    abel
  · intro u hi hj
    simp [L, f, g, hi, hj]

omit [CharZero K] in
private theorem recovery_natural (G : Mat (K := K) (d := d))
    (G₀ : Matrix (Fin r) (Fin r) K)
    (j : (Fin r → K) →ₗ[K] (Fin d → K))
    (hp : ∀ u v, gDot G (j u) (j v) = gDot G₀ u v)
    (H : Hess (K := K) (d := d)) (a b c : Fin r → K) :
    let H₀ := (H.comp (squareMap j)).compl₂ (squareMap j)
    (∀ u v, recoverC G H (j a) (j b) (j c) (j u) (j v) = recoverC G₀ H₀ a b c u v) ∧
    (∀ u v, recoverS G H (j a) (j b) (j c) (j u) (j v) = recoverS G₀ H₀ a b c u v) := by
  let H₀ := (H.comp (squareMap j)).compl₂ (squareMap j)
  have hq (u : Fin r → K) : squareMap j (rankOne u) = rankOne (j u) :=
    squareMap_outer j u u
  constructor <;> intro u v
  all_goals
    simp only [recoverC, recoverS, recoverCa, recoverSa, anchorC, anchorS, crossS,
      LinearMap.sub_apply, LinearMap.add_apply, LinearMap.compl₂_apply, LinearMap.comp_apply,
      LinearMap.compr₂_apply, LinearMap.smulRight_apply, LinearMap.smul_apply,
      smul_eq_mul, symBilin_apply, ← gDot_eq_bilin, hp, hq, squareMap_symOuter]

private def polyBiquad (H : Hess (K := K) (d := d))
    (x y : Fin d → Polynomial K) : Polynomial K :=
  ∑ k, ∑ l, ∑ i, ∑ j,
    Polynomial.C (H (Matrix.single i j 1) (Matrix.single k l 1)) * x i * x j * y k * y l

omit [CharZero K] in
private lemma eval_polyBiquad (H : Hess (K := K) (d := d))
    (x y : Fin d → Polynomial K) (t : K) :
    (polyBiquad H x y).eval t =
      H (rankOne (fun i ↦ (x i).eval t)) (rankOne (fun i ↦ (y i).eval t)) := by
  have hx (M : Mat (K := K) (d := d)) :
      H (rankOne (fun i ↦ (x i).eval t)) M =
        ∑ i, ∑ j, (x i).eval t * (x j).eval t * H (Matrix.single i j 1) M :=
    linear_matrix_expansion (H.flip M) _
  rw [linear_matrix_expansion (H (rankOne (fun i ↦ (x i).eval t)))
    (rankOne (fun i ↦ (y i).eval t))]
  simp_rw [hx]
  simp only [polyBiquad, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    rankOne, Matrix.of_apply, Finset.mul_sum]
  congr 1
  funext k
  congr 1
  funext l
  congr 1
  funext i
  congr 1
  funext j
  ring

private def polyDot (G : Mat (K := K) (d := d))
    (x y : Fin d → Polynomial K) : Polynomial K :=
  ∑ i, ∑ j, Polynomial.C (G i j) * x i * y j

omit [CharZero K] in
private lemma eval_polyDot (G : Mat (K := K) (d := d))
    (x y : Fin d → Polynomial K) (t : K) :
    (polyDot G x y).eval t = gDot G (fun i ↦ (x i).eval t) (fun i ↦ (y i).eval t) := by
  simp only [polyDot, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, gDot]
  congr 1
  funext i
  congr 1
  funext j
  ring

private theorem specialize_reconstruction (G S C : Mat (K := K) (d := d))
    (H : Hess (K := K) (d := d)) (x y a b : Vec (K := K) (d := d))
    (q : Polynomial K) (hq : q ≠ 0)
    (h : ∀ t : K, q.eval t ≠ 0 →
      H (rankOne (x + t • a)) (rankOne (y + t • b)) = hSC G S C (x + t • a) (y + t • b)) :
    H (rankOne x) (rankOne y) = hSC G S C x y := by
  let u := fun i ↦ Polynomial.C (x i) + Polynomial.X * Polynomial.C (a i)
  let v := fun i ↦ Polynomial.C (y i) + Polynomial.X * Polynomial.C (b i)
  have hu (t : K) : (fun i ↦ (u i).eval t) = x + t • a := by
    ext i
    simp only [u, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hv (t : K) : (fun i ↦ (v i).eval t) = y + t • b := by
    ext i
    simp only [v, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  let p := polyBiquad H u v + 2 * polyDot G u v * polyDot S u v -
    polyDot G u u * polyDot C v v - polyDot G v v * polyDot C u u
  have he (t : K) : p.eval t =
      H (rankOne (x + t • a)) (rankOne (y + t • b)) - hSC G S C (x + t • a) (y + t • b) := by
    simp only [p, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_ofNat, eval_polyBiquad, eval_polyDot, hu, hv, hSC]
    ring
  have hz : q * p = 0 := Polynomial.zero_of_eval_zero _ (by
    intro t
    rw [Polynomial.eval_mul]
    by_cases ht : q.eval t = 0
    · rw [ht, zero_mul]
    · rw [he, h t ht, sub_self, mul_zero])
  have hp : p = 0 := (mul_eq_zero.mp hz).resolve_left hq
  have hzero : p.eval 0 = 0 := by rw [hp]; simp
  simpa only [he, zero_smul, add_zero, sub_eq_zero] using hzero

private theorem reconstruction_of_identity_split [IsAlgClosed K]
    (G : Mat (K := K) (d := d)) (hG : G.IsSymm)
    (D : NondegenerateSplit G r) (hr : 5 ≤ r) (hm : D.metric = 1)
    (H : Hess (K := K) (d := d))
    (hs : ∀ M N, M.IsSymm → N.IsSymm → H M N = H N M)
    (hv : ∀ x y, gDot G x x = 0 → gDot G y y = 0 → gDot G x y = 0 →
      H (rankOne x) (rankOne y) = 0) :
    ∃! p : Mat (K := K) (d := d) × Mat (K := K) (d := d),
      p.1.IsSymm ∧ p.2.IsSymm ∧ ∀ x y, H (rankOne x) (rankOne y) = hSC G p.1 p.2 x y := by
  classical
  let k₀ : Fin r := ⟨0, by omega⟩
  let k₁ : Fin r := ⟨1, by omega⟩
  let k₂ : Fin r := ⟨2, by omega⟩
  let i : Fin r := ⟨3, by omega⟩
  let j : Fin r := ⟨4, by omega⟩
  let e (k : Fin r) : Fin r → K := Pi.single k 1
  let a := D.lift (e k₀)
  let b := D.lift (e k₁)
  let c := D.lift (e k₂)
  have he (k l : Fin r) : gDot D.metric (e k) (e l) = if k = l then 1 else 0 := by
    rw [hm, gDot_one]
    simp [e, dotProduct, Pi.single_apply, eq_comm]
  have hf (k l : Fin r) :
      gDot G (D.lift (e k)) (D.lift (e l)) = if k = l then 1 else 0 := by
    rw [D.pairing, D.retract, D.retract, he]
  let C := (recoverC G H a b c).toMatrix'
  let S := (recoverS G H a b c).toMatrix'
  have hC : C.IsSymm := BilinForm.isSymm_toMatrix'_iff_isSymm.mpr
    (recoverC_symmetric G hG H a b c)
  have hS : S.IsSymm := BilinForm.isSymm_toMatrix'_iff_isSymm.mpr
    (recoverS_symmetric G hG H hs a b c)
  have evalC (x y : Fin d → K) : gDot C x y = recoverC G H a b c x y := by
    rw [gDot_eq_bilin, Matrix.toBilin'_toMatrix']
  have evalS (x y : Fin d → K) : gDot S x y = recoverS G H a b c x y := by
    rw [gDot_eq_bilin, Matrix.toBilin'_toMatrix']
  have hgraph (x y : Fin d → K)
      (hδ : D.project x i * D.project y j - D.project x j * D.project y i ≠ 0) :
      H (rankOne x) (rankOne y) = hSC G S C x y := by
    obtain ⟨L, hp, hx, hy, hfix⟩ := graph_pivot G D i j x y hδ
    have ha : L (e k₀) = a := hfix _ (by simp [e, k₀, i]) (by simp [e, k₀, j])
    have hb : L (e k₁) = b := hfix _ (by simp [e, k₁, i]) (by simp [e, k₁, j])
    have hc : L (e k₂) = c := hfix _ (by simp [e, k₂, i]) (by simp [e, k₂, j])
    have hpG (u v : Fin r → K) : gDot G (L u) (L v) = gDot D.metric u v := by
      rw [D.pairing, hp, hp]
    let H₀ := (H.comp (squareMap L)).compl₂ (squareMap L)
    have hq (u : Fin r → K) : squareMap L (rankOne u) = rankOne (L u) :=
      squareMap_outer L u u
    have hH₀ (u v : Fin r → K) :
        H₀ (rankOne u) (rankOne v) = H (rankOne (L u)) (rankOne (L v)) := by
      simp only [H₀, LinearMap.compl₂_apply, LinearMap.comp_apply, hq]
    obtain ⟨S₀, C₀, hS₀, hC₀, hmodel⟩ :=
      nonsingular_reconstruction D.metric D.symmetric D.determinant hr H₀
        (fun M N hM hN ↦ hs _ _ (squareMap_symmetric L M hM) (squareMap_symmetric L N hN))
        (by
          intro u v hu hv' huv
          rw [hH₀]
          exact hv (L u) (L v) (by rwa [hpG]) (by rwa [hpG]) (by rwa [hpG]))
    have hR := recovery_model D.metric S₀ C₀ D.symmetric hS₀ hC₀ H₀ hmodel
      (e k₀) (e k₁) (e k₂)
      (by simp [he]) (by simp [he]) (by simp [he])
      (by simp [he, k₀, k₁]) (by simp [he, k₀, k₂]) (by simp [he, k₁, k₂])
    have hN := recovery_natural G D.metric L hpG H (e k₀) (e k₁) (e k₂)
    have hCu (u v : Fin r → K) : gDot C (L u) (L v) = gDot C₀ u v := by
      rw [evalC, ← ha, ← hb, ← hc]
      exact (hN.1 u v).trans (hR.1 u v)
    have hSu (u v : Fin r → K) : gDot S (L u) (L v) = gDot S₀ u v := by
      rw [evalS, ← ha, ← hb, ← hc]
      exact (hN.2 u v).trans (hR.2 u v)
    calc
      H (rankOne x) (rankOne y) = H₀ (rankOne (D.project x)) (rankOne (D.project y)) := by
        rw [hH₀, hx, hy]
      _ = hSC D.metric S₀ C₀ (D.project x) (D.project y) := hmodel _ _
      _ = hSC G S C x y := by
        rw [← hx, ← hy]
        simp only [hSC, hpG, hSu, hCu, hp]
  have hid (x y : Fin d → K) : H (rankOne x) (rankOne y) = hSC G S C x y := by
    let q : Polynomial K := (Polynomial.C (D.project x i) + Polynomial.X) *
      (Polynomial.C (D.project y j) + Polynomial.X) -
      Polynomial.C (D.project x j * D.project y i)
    have hq : q ≠ 0 := by
      intro hzero
      have heq := congrArg (fun p : Polynomial K ↦ p.coeff 2) hzero
      simp [q, add_mul, mul_add] at heq
    apply specialize_reconstruction G S C H x y (D.lift (e i)) (D.lift (e j)) q hq
    intro t ht
    apply hgraph
    have hxt : D.project (x + t • D.lift (e i)) = D.project x + t • e i := by
      rw [map_add, map_smul, D.retract]
    have hyt : D.project (y + t • D.lift (e j)) = D.project y + t • e j := by
      rw [map_add, map_smul, D.retract]
    simpa [q, hxt, hyt, e, i, j] using ht
  refine ⟨(S, C), ⟨hS, hC, hid⟩, ?_⟩
  rintro ⟨S', C'⟩ ⟨hS', hC', hid'⟩
  have hR := recovery_model G S' C' hG hS' hC' H hid' a b c
    (by simp [a, hf]) (by simp [b, hf]) (by simp [c, hf])
    (by simp [a, b, hf, k₀, k₁]) (by simp [a, c, hf, k₀, k₂])
    (by simp [b, c, hf, k₁, k₂])
  apply Prod.ext
  · apply Matrix.toBilin'.injective
    change S'.toBilin' = ((recoverS G H a b c).toMatrix').toBilin'
    rw [Matrix.toBilin'_toMatrix']
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    simpa only [gDot_eq_bilin] using (hR.2 x y).symm
  · apply Matrix.toBilin'.injective
    change C'.toBilin' = ((recoverC G H a b c).toMatrix').toBilin'
    rw [Matrix.toBilin'_toMatrix']
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    simpa only [gDot_eq_bilin] using (hR.1 x y).symm

/-- A symmetric bidegree-(2,2) Hessian vanishing on all orthogonal null pairs
has unique symmetric Riccati and gauge matrices, even when its symbol is singular.
The pair is ordered as `(S, C)`. -/
public theorem degenerate_hessian_reconstruction [IsAlgClosed K]
    (G : Matrix (Fin d) (Fin d) K) (hG : G.IsSymm) (hr : 5 ≤ G.rank)
    (H : Matrix (Fin d) (Fin d) K →ₗ[K] Matrix (Fin d) (Fin d) K →ₗ[K] K)
    (hs : ∀ M N, M.IsSymm → N.IsSymm → H M N = H N M)
    (hv : ∀ x y, gDot G x x = 0 → gDot G y y = 0 → gDot G x y = 0 →
      H (rankOne x) (rankOne y) = 0) :
    ∃! p : Matrix (Fin d) (Fin d) K × Matrix (Fin d) (Fin d) K,
      p.1.IsSymm ∧ p.2.IsSymm ∧ ∀ x y,
        H (rankOne x) (rankOne y) = -2 * gDot G x y * gDot p.1 x y +
          gDot G x x * gDot p.2 y y + gDot G y y * gDot p.2 x x := by
  obtain ⟨r, D, hdr, hm⟩ := exists_normalized_split G hG hr
  simpa only [hSC] using reconstruction_of_identity_split G hG D hdr hm H hs hv

end IntegrableSystems.HeavenlyLattice.FKNBidegreeReconstruction
