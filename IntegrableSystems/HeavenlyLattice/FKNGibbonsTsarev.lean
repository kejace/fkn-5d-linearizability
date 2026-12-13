module

public import Mathlib

/-!
# Algebraic core of the Gibbons–Tsarev double-pole argument

We formalize the cleared residual of Lemma 2, the explicit second-projection
witness of Lemma 3, and the adapted-chart cubic obstruction of Lemma 7 in
`docs/research/rounds/fkn5d-unconditional-gt/draft-0.md`. All identities are
algebraic over characteristic-zero fields and work in arbitrary dimension.

The witness assumes a suitable null dual; it does not assert its existence.
Likewise, the double-pole dichotomy is pointwise: irreducibility and generic
identity extension are separate geometric obligations. Covariance (Lemma 5)
and analytic linearization are not asserted here. The cubic below is the
trace polarization used on null rank-one directions, where it agrees with
the third elementary-symmetric polarization.
-/

@[expose] public section

namespace IntegrableSystems.HeavenlyLattice.FKNGibbonsTsarev

open scoped BigOperators
open Matrix

variable {K : Type*} [Field K] {n : ℕ}

/-- Symmetric outer product, with the half-factor convention of the draft. -/
def symOuter (u v : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j ↦ (1 / 2 : K) * (u i * v j + v i * u j)

/-- The square of a vector, viewed as a symmetric rank-at-most-one matrix. -/
def rankOne (u : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j ↦ u i * u j

/-- The bilinear pairing of the symbol matrix. -/
def gDot (G : Matrix (Fin n) (Fin n) K) (u v : Fin n → K) : K :=
  ∑ i, ∑ j, u i * G i j * v j

/-- The vector `s x - r y`, where `r = g(x,z)` and `s = g(y,z)`. -/
def wVec (G : Matrix (Fin n) (Fin n) K) (x y z : Fin n → K) : Fin n → K :=
  fun i ↦ gDot G y z * x i - gDot G x z * y i

/-- Coordinate and matrix-vector conventions for the pairing agree. -/
lemma gDot_eq_dotProduct (G : Matrix (Fin n) (Fin n) K) (u v : Fin n → K) :
    gDot G u v = u ⬝ᵥ (G *ᵥ v) := by
  simp [gDot, dotProduct, mulVec, Finset.mul_sum, mul_assoc]

/-- Symmetry of the symbol gives symmetry of its pairing. -/
lemma gDot_comm {G : Matrix (Fin n) (Fin n) K} (hG : G.IsSymm)
    (u v : Fin n → K) : gDot G u v = gDot G v u := by
  unfold gDot
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hG.apply]
  ring

/-- Linearity in the first vector, in the form needed for the pole vector. -/
lemma gDot_lin_left (G : Matrix (Fin n) (Fin n) K) (a b : K)
    (u v z : Fin n → K) :
    gDot G (fun i ↦ a * u i - b * v i) z = a * gDot G u z - b * gDot G v z := by
  simp only [gDot, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;>
    apply Finset.sum_congr rfl <;> intro j _ <;> ring

/-- Linearity in the second vector. -/
lemma gDot_lin_right (G : Matrix (Fin n) (Fin n) K) (a b : K)
    (z u v : Fin n → K) :
    gDot G z (fun i ↦ a * u i - b * v i) = a * gDot G z u - b * gDot G z v := by
  simp only [gDot, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;>
    apply Finset.sum_congr rfl <;> intro j _ <;> ring

/-- The pole vector is orthogonal to the third vector. -/
theorem wVec_orthogonal_z (G : Matrix (Fin n) (Fin n) K) (_hG : G.IsSymm)
    (x y z : Fin n → K) : gDot G (wVec G x y z) z = 0 := by
  change gDot G (fun i ↦ gDot G y z * x i - gDot G x z * y i) z = 0
  rw [gDot_lin_left]
  ring

/-- Its norm is `-2rst` when the first two vectors are null. -/
theorem wVec_norm_sq (G : Matrix (Fin n) (Fin n) K) (hG : G.IsSymm)
    (x y z : Fin n → K) (hx : gDot G x x = 0) (hy : gDot G y y = 0) :
    gDot G (wVec G x y z) (wVec G x y z) =
      -2 * gDot G x z * gDot G y z * gDot G x y := by
  unfold wVec
  simp only [gDot_lin_left, gDot_lin_right, hx, hy, gDot_comm hG y x]
  ring

/-- Expansion of a rank-one square in the symmetric outer-product convention. -/
lemma rankOne_sub [CharZero K] (a b : K) (x y : Fin n → K) :
    rankOne (fun i ↦ a * x i - b * y i) =
      a ^ 2 • rankOne x + b ^ 2 • rankOne y - (2 * a * b) • symOuter x y := by
  ext i j
  simp only [rankOne, symOuter, Matrix.of_apply, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul]
  ring

/-- Bilinearity packages the three Hessian terms into the pole-vector square. -/
theorem wVec_rankOne_identity [CharZero K] (G : Matrix (Fin n) (Fin n) K)
    (H : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K →ₗ[K] K)
    (x y z : Fin n → K) :
    2 * gDot G x z * gDot G y z * H (symOuter x y) (rankOne z) -
      (gDot G y z) ^ 2 * H (rankOne x) (rankOne z) -
      (gDot G x z) ^ 2 * H (rankOne y) (rankOne z) =
        -H (rankOne (wVec G x y z)) (rankOne z) := by
  unfold wVec
  simp only [rankOne_sub, map_sub, map_add, map_smul,
    LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- The exact five-term cleared polynomial `2 r s t² E` of Lemma 2.
No symmetry of the Hessian or trilinearity of `T` is needed for its specialization. -/
def gtClearedPoly (G : Matrix (Fin n) (Fin n) K)
    (H : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K →ₗ[K] K)
    (T : Matrix (Fin n) (Fin n) K → Matrix (Fin n) (Fin n) K →
      Matrix (Fin n) (Fin n) K → K) (x y z : Fin n → K) : K :=
  -(1 / 2 : K) * H (rankOne x) (rankOne y) * H (rankOne (wVec G x y z)) (rankOne z) -
    gDot G x y * gDot G x z * gDot G y z * T (rankOne x) (rankOne y) (rankOne z) +
    gDot G x y * gDot G y z * H (rankOne x) (rankOne z) *
      H (symOuter x z) (rankOne y) +
    gDot G x y * gDot G x z * H (rankOne y) (rankOne z) *
      H (rankOne x) (symOuter y z) -
    (1 / 2 : K) * (gDot G x y) ^ 2 * H (rankOne x) (rankOne z) *
      H (rankOne y) (rankOne z)

/-- Restriction to `t = g(x,y) = 0` is precisely the double-pole product. -/
theorem gtClearedPoly_eq_doublePole_of_orth (G : Matrix (Fin n) (Fin n) K)
    (H : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K →ₗ[K] K)
    (T : Matrix (Fin n) (Fin n) K → Matrix (Fin n) (Fin n) K →
      Matrix (Fin n) (Fin n) K → K) (x y z : Fin n → K) (ht : gDot G x y = 0) :
    gtClearedPoly G H T x y z =
      -(1 / 2 : K) * H (rankOne x) (rankOne y) *
        H (rankOne (wVec G x y z)) (rankOne z) := by
  simp [gtClearedPoly, ht]

/-- The `t = 0` specialization, also named for the cleared-polynomial argument. -/
theorem gt_cleared_poly_at_t_zero (G : Matrix (Fin n) (Fin n) K)
    (H : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K →ₗ[K] K)
    (T : Matrix (Fin n) (Fin n) K → Matrix (Fin n) (Fin n) K →
      Matrix (Fin n) (Fin n) K → K) (x y z : Fin n → K) (ht : gDot G x y = 0) :
    gtClearedPoly G H T x y z =
      -(1 / 2 : K) * H (rankOne x) (rankOne y) *
        H (rankOne (wVec G x y z)) (rankOne z) :=
  gtClearedPoly_eq_doublePole_of_orth G H T x y z ht

/-- A zero cleared residual gives the pointwise vanishing dichotomy. -/
theorem gt_doublePole_forces_vanishing_dichotomy [CharZero K] (G : Matrix (Fin n) (Fin n) K)
    (H : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K →ₗ[K] K)
    (T : Matrix (Fin n) (Fin n) K → Matrix (Fin n) (Fin n) K →
      Matrix (Fin n) (Fin n) K → K) (x y z : Fin n → K)
    (hE : gtClearedPoly G H T x y z = 0) (ht : gDot G x y = 0) :
    H (rankOne x) (rankOne y) = 0 ∨
      H (rankOne (wVec G x y z)) (rankOne z) = 0 := by
  rw [gtClearedPoly_eq_doublePole_of_orth G H T x y z ht] at hE
  rcases mul_eq_zero.mp hE with h | h
  · exact Or.inl ((mul_eq_zero.mp h).resolve_left (by norm_num))
  · exact Or.inr h

/-- The second projection has the explicit witness `y = x - u`, `z = v`,
provided a null dual `x` orthogonal to `u` has been supplied. -/
theorem wVec_surjective_witness (G : Matrix (Fin n) (Fin n) K) (hG : G.IsSymm)
    (u v x : Fin n → K) (hu : gDot G u u = 0) (_hv : gDot G v v = 0)
    (huv : gDot G u v = 0) (hx : gDot G x x = 0)
    (hxu : gDot G x u = 0) (hxv : gDot G x v = 1) :
    let y := fun i ↦ x i - u i
    let z := v
    gDot G y y = 0 ∧ gDot G x y = 0 ∧ gDot G x z = 1 ∧
      gDot G y z = 1 ∧ wVec G x y z = u := by
  dsimp
  have hl (b : Fin n → K) :
      gDot G (fun i ↦ x i - u i) b = gDot G x b - gDot G u b := by
    simpa using gDot_lin_left G 1 1 x u b
  have hr (a : Fin n → K) :
      gDot G a (fun i ↦ x i - u i) = gDot G a x - gDot G a u := by
    simpa using gDot_lin_right G 1 1 a x u
  have hyz : gDot G (fun i ↦ x i - u i) v = 1 := by rw [hl, hxv, huv]; ring
  refine ⟨?_, ?_, hxv, hyz, ?_⟩
  · rw [hl, hr, hr, hx, hu, hxu, gDot_comm hG u x, hxu]; ring
  · rw [hr, hx, hxu]; ring
  · ext i
    simp only [wVec, hyz, hxv, one_mul]
    ring

/-- Trace polarization of the cubic on an adapted chart. On null rank-one
arguments this is the `e₃` polarization appearing in Lemma 7. -/
def e3Polar (J : Matrix (Fin n) (Fin n) K)
    (A B C : Matrix (Fin n) (Fin n) K) : K :=
  (J * A * J * B * J * C + J * A * J * C * J * B).trace

private lemma trace_rankOne_triple (J : Matrix (Fin n) (Fin n) K)
    (x y z : Fin n → K) :
    (J * rankOne x * J * rankOne y * J * rankOne z).trace =
      gDot J x y * gDot J y z * gDot J z x := by
  change (J * vecMulVec x x * J * vecMulVec y y * J * vecMulVec z z).trace = _
  simp only [mul_vecMulVec, vecMulVec_mul, trace_vecMulVec]
  simp only [vecMulVec_mulVec, op_smul_eq_smul, smul_dotProduct, smul_eq_mul,
    ← dotProduct_mulVec, ← gDot_eq_dotProduct]
  rw [dotProduct_comm (J *ᵥ x) z, ← gDot_eq_dotProduct]
  ring

/-- The cubic on three rank-one arguments is twice the product of pairings. -/
theorem e3Polar_rankOne (J : Matrix (Fin n) (Fin n) K) (hJ : J.IsSymm)
    (x y z : Fin n → K) :
    e3Polar J (rankOne x) (rankOne y) (rankOne z) =
      2 * gDot J x y * gDot J y z * gDot J x z := by
  rw [e3Polar, Matrix.trace_add, trace_rankOne_triple, trace_rankOne_triple,
    gDot_comm hJ z x, gDot_comm hJ z y, gDot_comm hJ y x]
  ring

/-- At a chart with zero Hessian the cleared residual is the cubic obstruction. -/
theorem adapted_chart_gt_residual (J : Matrix (Fin n) (Fin n) K) (hJ : J.IsSymm)
    (c : K) (x y z : Fin n → K) :
    gtClearedPoly J 0 (fun A B C ↦ c * e3Polar J A B C) x y z =
      -2 * c * (gDot J x y) ^ 2 * (gDot J x z) ^ 2 * (gDot J y z) ^ 2 := by
  simp only [gtClearedPoly, LinearMap.zero_apply, mul_zero, sub_zero,
    zero_sub, add_zero, e3Polar_rankOne J hJ]
  ring

/-- A regular triple annihilating the adapted-chart residual forces `c = 0`. -/
theorem adapted_chart_gt_forces_c_zero [CharZero K] (J : Matrix (Fin n) (Fin n) K) (hJ : J.IsSymm)
    (c : K) (x y z : Fin n → K)
    (hE : gtClearedPoly J 0 (fun A B C ↦ c * e3Polar J A B C) x y z = 0)
    (hxy : gDot J x y ≠ 0) (hxz : gDot J x z ≠ 0) (hyz : gDot J y z ≠ 0) : c = 0 := by
  rw [adapted_chart_gt_residual J hJ] at hE
  rcases mul_eq_zero.mp hE with h | h
  · rcases mul_eq_zero.mp h with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact (mul_eq_zero.mp h).resolve_left (by norm_num)
      · exact False.elim (pow_ne_zero _ hxy h)
    · exact False.elim (pow_ne_zero _ hxz h)
  · exact False.elim (pow_ne_zero _ hyz h)

/-- At the identity symbol the pairing is the ordinary algebraic dot product. -/
lemma gDot_one (u v : Fin n → K) : gDot (1 : Matrix (Fin n) (Fin n) K) u v = u ⬝ᵥ v := by
  rw [gDot_eq_dotProduct, Matrix.one_mulVec]

/-- An explicit null triple: `e₀ + I e₁`, `e₀ - I e₁`, `e₀ + I e₂`.
Its pairings are respectively `2`, `1`, `1`; only three coordinates are used. -/
theorem explicit_null_triple_pairings (hn : 4 ≤ n) (I : K) (hI : I ^ 2 = -1) :
    let e (i : Fin n) (a : K) : Fin n → K := Pi.single i a
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, by omega⟩
    let i₂ : Fin n := ⟨2, by omega⟩
    let x := e i₀ 1 + e i₁ I
    let y := e i₀ 1 - e i₁ I
    let z := e i₀ 1 + e i₂ I
    gDot 1 x x = 0 ∧ gDot 1 y y = 0 ∧ gDot 1 z z = 0 ∧
      gDot 1 x y = 2 ∧ gDot 1 x z = 1 ∧ gDot 1 y z = 1 := by
  dsimp
  simp only [gDot_one, add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub,
    single_dotProduct]
  norm_num [Pi.single_apply, Fin.ext_iff, ← sq, hI]

/-- Thus the regular null-triple locus at the identity symbol is nonempty
in every dimension at least four over any field containing a square root of `-1`. -/
theorem exists_regular_null_triple [CharZero K] (hn : 4 ≤ n) (I : K) (hI : I ^ 2 = -1) :
    ∃ x y z : Fin n → K, gDot 1 x x = 0 ∧ gDot 1 y y = 0 ∧ gDot 1 z z = 0 ∧
      gDot 1 x y ≠ 0 ∧ gDot 1 x z ≠ 0 ∧ gDot 1 y z ≠ 0 := by
  have h := explicit_null_triple_pairings hn I hI
  dsimp only at h
  obtain ⟨hx, hy, hz, hxy, hxz, hyz⟩ := h
  refine ⟨_, _, _, hx, hy, hz, ?_, ?_, ?_⟩
  · rw [hxy]; norm_num
  · rw [hxz]; exact one_ne_zero
  · rw [hyz]; exact one_ne_zero

end IntegrableSystems.HeavenlyLattice.FKNGibbonsTsarev
