module

public import IntegrableSystems.HeavenlyLattice.FKNGibbonsTsarev
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# Quadratic forms on a possibly singular isotropic cone

A normalized hyperbolic pair is sufficient for these results over a
characteristic-zero field. In particular, degeneracy away from that pair
is unrestricted. Every vector in the radical is included in the cone.
Cone rigidity follows from elementary hyperbolic-pair calculations, with
polynomial specialization also controlling a single affine null chart.
Over an algebraically closed field an orthogonal basis constructs the
required frame from the matrix rank.
-/

namespace IntegrableSystems.HeavenlyLattice.FKNQuadricVanishing

open scoped BigOperators
open Matrix
open LinearMap (BilinForm)
open FKNGibbonsTsarev

variable {K : Type*} [Field K] [CharZero K] {d : ℕ}

/-- Two isotropic vectors with normalized nonzero mutual pairing. -/
public structure HyperbolicPair (G : Matrix (Fin d) (Fin d) K) where
  u : Fin d → K
  v : Fin d → K
  left_null : gDot G u u = 0
  right_null : gDot G v v = 0
  pairing : gDot G u v = 1

private theorem orthogonal_coefficients
    {V : Type*} [AddCommGroup V] [Module K V]
    (B A : BilinForm K V) (hB : B.IsSymm) (hA : A.IsSymm)
    (u v : V) (hu : B u u = 0) (hv : B v v = 0) (huv : B u v = 1)
    (h : ∀ x, B x x = 0 → A x x = 0)
    (w : V) (huw : B u w = 0) (hvw : B v w = 0) :
    A u w = 0 ∧ A v w = 0 ∧ A w w = A u v * B w w := by
  have hau := h u hu
  have hav := h v hv
  have curve (a b : V) (haa : B a a = 0) (hbb : B b b = 0)
      (hab : B a b = 1) (haw : B a w = 0) (hbw : B b w = 0) (t : K) :
      2 * t * A a w + t ^ 2 * (A w w - B w w * A a b) -
        t ^ 3 * B w w * A b w = 0 := by
    have hn : B (a + t • w - (t ^ 2 * B w w / 2) • b)
        (a + t • w - (t ^ 2 * B w w / 2) • b) = 0 := by
      simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
        LinearMap.smul_apply, smul_eq_mul, haa, hbb, hab, haw, hbw,
        hB.eq w a, hB.eq w b, hB.eq b a]
      ring
    have hm := h _ hn
    have haa' := h a haa
    have hbb' := h b hbb
    simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul, haa', hbb', hA.eq w a, hA.eq w b,
      hA.eq b a] at hm
    linear_combination hm
  have f₁ := curve u v hu hv huv huw hvw 1
  have f₂ := curve u v hu hv huv huw hvw (-1)
  have f₃ := curve u v hu hv huv huw hvw 2
  have f₄ := curve u v hu hv huv huw hvw (-2)
  have g₁ := curve v u hv hu (by rw [hB.eq, huv]) hvw huw 1
  have g₂ := curve v u hv hu (by rw [hB.eq, huv]) hvw huw (-1)
  have g₃ := curve v u hv hu (by rw [hB.eq, huv]) hvw huw 2
  have g₄ := curve v u hv hu (by rw [hB.eq, huv]) hvw huw (-2)
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (8 * f₁ - 8 * f₂ - f₃ + f₄) / 24
  · linear_combination (8 * g₁ - 8 * g₂ - g₃ + g₄) / 24
  · linear_combination (f₁ + f₂) / 2

private theorem bilinear_quadric_vanishing
    {V : Type*} [AddCommGroup V] [Module K V]
    (B A : BilinForm K V) (hB : B.IsSymm) (hA : A.IsSymm)
    (u v : V) (hu : B u u = 0) (hv : B v v = 0) (huv : B u v = 1)
    (h : ∀ x, B x x = 0 → A x x = 0) :
    A = A u v • B := by
  have hau := h u hu
  have hav := h v hv
  have hdiag (x : V) : A x x = A u v * B x x := by
    let w := x - B v x • u - B u x • v
    have huw : B u w = 0 := by
      simp [w, hu, huv]
    have hvw : B v w = 0 := by
      simp [w, hv, hB.eq v u, huv]
    obtain ⟨ha, hb, hc⟩ := orthogonal_coefficients B A hB hA u v hu hv huv h w huw hvw
    dsimp [w] at ha hb hc
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hau, hav, hu, hv, huv, hB.eq v u, hA.eq v u, hA.eq x u, hA.eq x v,
      hB.eq x u, hB.eq x v] at ha hb hc
    linear_combination hc + 2 * B v x * ha + 2 * B u x * hb
  ext x y
  have hp := hdiag (x + y)
  simp only [map_add, LinearMap.add_apply, hA.eq y x, hB.eq y x] at hp
  change A x y = A u v * B x y
  linear_combination (hp - hdiag x - hdiag y) / 2

/-- A symmetric quadratic form vanishing on the null cone is proportional to
its symbol. The symbol can have an arbitrary radical. -/
public theorem quadric_vanishing_eq_smul
    (G M : Matrix (Fin d) (Fin d) K) (hG : G.IsSymm) (hM : M.IsSymm)
    (p : HyperbolicPair G)
    (h : ∀ x, gDot G x x = 0 → gDot M x x = 0) :
    ∃ c : K, M = c • G := by
  have hb := bilinear_quadric_vanishing G.toBilin' M.toBilin'
    (Matrix.isSymm_toBilin'_iff_isSymm.mpr hG)
    (Matrix.isSymm_toBilin'_iff_isSymm.mpr hM)
    p.u p.v
    (by simpa only [Matrix.toBilin'_apply, gDot] using p.left_null)
    (by simpa only [Matrix.toBilin'_apply, gDot] using p.right_null)
    (by simpa only [Matrix.toBilin'_apply, gDot] using p.pairing)
    (by simpa only [Matrix.toBilin'_apply, gDot] using h)
  refine ⟨gDot M p.u p.v, ?_⟩
  apply Matrix.toBilin'.injective
  rw [map_smul]
  simpa only [Matrix.toBilin'_apply, gDot] using hb


private theorem bilinear_nullCone_span
    {V : Type*} [AddCommGroup V] [Module K V]
    (B : BilinForm K V) (hB : B.IsSymm)
    (u v : V) (hu : B u u = 0) (hv : B v v = 0) (huv : B u v = 1) :
    Submodule.span K {x : V | B x x = 0} = ⊤ := by
  let T := Submodule.span K {x : V | B x x = 0}
  have hum : u ∈ T := Submodule.subset_span hu
  have hvm : v ∈ T := Submodule.subset_span hv
  apply top_unique
  intro x _
  let w := x - B v x • u - B u x • v
  have huw : B u w = 0 := by simp [w, hu, huv]
  have hvw : B v w = 0 := by simp [w, hv, hB.eq v u, huv]
  have hn : B (u + w - (B w w / 2) • v) (u + w - (B w w / 2) • v) = 0 := by
    simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul, hu, hv, huv, huw, hvw,
      hB.eq w u, hB.eq w v, hB.eq v u]
    ring
  have hwm : w ∈ T := by
    have hm := T.add_mem (T.sub_mem (Submodule.subset_span hn) hum)
      (T.smul_mem (B w w / 2) hvm)
    convert hm using 1
    module
  have hm := T.add_mem (T.add_mem hwm (T.smul_mem (B v x) hum))
    (T.smul_mem (B u x) hvm)
  convert hm using 1
  dsimp [w]
  module

/-- Null vectors span the whole vector space, including the radical. -/
public theorem nullCone_span_eq_top (G : Matrix (Fin d) (Fin d) K)
    (hG : G.IsSymm) (p : HyperbolicPair G) :
    Submodule.span K {x : Fin d → K | gDot G x x = 0} = ⊤ := by
  simpa only [Matrix.toBilin'_apply, gDot] using
    bilinear_nullCone_span G.toBilin' (Matrix.isSymm_toBilin'_iff_isSymm.mpr hG)
      p.u p.v
      (by simpa only [Matrix.toBilin'_apply, gDot] using p.left_null)
      (by simpa only [Matrix.toBilin'_apply, gDot] using p.right_null)
      (by simpa only [Matrix.toBilin'_apply, gDot] using p.pairing)

/-- A linear form vanishing on the null cone vanishes everywhere. -/
public theorem linear_vanishing_on_nullCone (G : Matrix (Fin d) (Fin d) K)
    (hG : G.IsSymm) (p : HyperbolicPair G) (ℓ : (Fin d → K) →ₗ[K] K)
    (h : ∀ x, gDot G x x = 0 → ℓ x = 0) : ℓ = 0 := by
  apply (Submodule.linearMap_eq_zero_iff_of_span_eq_top ℓ
    (nullCone_span_eq_top G hG p)).mpr
  exact fun x ↦ h x x.property

private def symBilin : (Fin d → K) →ₗ[K] (Fin d → K) →ₗ[K] Matrix (Fin d) (Fin d) K :=
  (1 / 2 : K) • (vecMulVecBilin K K + (vecMulVecBilin K K).flip)

omit [CharZero K] in
private lemma symBilin_apply (x y : Fin d → K) :
    symBilin x y = symOuter x y := by
  ext i j
  rfl

private lemma symOuter_self (x : Fin d → K) : symOuter x x = rankOne x := by
  ext i j
  simp only [symOuter, rankOne, Matrix.of_apply]
  ring

private lemma symOuter_comm (x y : Fin d → K) : symOuter x y = symOuter y x := by
  ext i j
  simp only [symOuter, Matrix.of_apply]
  ring

private lemma symmetric_expansion (Z : Matrix (Fin d) (Fin d) K) (hZ : Z.IsSymm) :
    Z = ∑ i, ∑ j, Z i j • symOuter (Pi.single i 1) (Pi.single j 1) := by
  classical
  ext a b
  simp [symOuter, Matrix.of_apply, smul_eq_mul, Matrix.sum_apply, mul_add,
    Pi.single_apply, mul_ite, Finset.sum_add_distrib,
    Finset.sum_ite_irrel, hZ.apply]
  ring

private theorem trace_factorization
    (G : Matrix (Fin d) (Fin d) K)
    (ℓ : Matrix (Fin d) (Fin d) K →ₗ[K] K) (c : K)
    (h : symBilin.compr₂ ℓ = c • G.toBilin')
    (Z : Matrix (Fin d) (Fin d) K) (hZ : Z.IsSymm) :
    ℓ Z = c * (G * Z).trace := by
  have hp (i j : Fin d) :
      ℓ (symOuter (Pi.single i 1) (Pi.single j 1)) = c * G i j := by
    have he := congrArg
      (fun B : BilinForm K (Fin d → K) ↦ B (Pi.single i 1) (Pi.single j 1)) h
    simpa only [LinearMap.compr₂_apply, symBilin_apply, LinearMap.smul_apply, smul_eq_mul,
      Matrix.toBilin'_single] using he
  conv_lhs => rw [symmetric_expansion Z hZ]
  rw [map_sum]
  simp only [map_sum, map_smul, smul_eq_mul, hp]
  change (∑ i, ∑ j, Z i j * (c * G i j)) = c * ∑ i, ∑ j, G i j * Z j i
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hZ.apply j i]
  ring

/-- The symmetric matrices annihilated by the Frobenius pairing with `G`. -/
@[expose] public def symmetricTraceKernel (G : Matrix (Fin d) (Fin d) K) :
    Submodule K (Matrix (Fin d) (Fin d) K) where
  carrier := {Z | Z.IsSymm ∧ (G * Z).trace = 0}
  zero_mem' := ⟨Matrix.isSymm_zero, by simp⟩
  add_mem' := by
    intro A B hA hB
    exact ⟨hA.1.add hB.1, by simp [Matrix.mul_add, hA.2, hB.2]⟩
  smul_mem' := by
    intro c A hA
    exact ⟨hA.1.smul c, by simp [hA.2]⟩

omit [CharZero K] in
private lemma rankOne_mem_traceKernel (G : Matrix (Fin d) (Fin d) K)
    (x : Fin d → K) (hx : gDot G x x = 0) : rankOne x ∈ symmetricTraceKernel G := by
  refine ⟨?_, ?_⟩
  · ext i j
    simp only [rankOne, Matrix.of_apply, Matrix.transpose_apply]
    ring
  · change (G * vecMulVec x x).trace = 0
    rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm, ← gDot_eq_dotProduct]
    exact hx

/-- Null rank-one squares span precisely the symmetric trace kernel. -/
public theorem nullRankOne_span_ker_trace
    (G : Matrix (Fin d) (Fin d) K) (hG : G.IsSymm) (p : HyperbolicPair G) :
    Submodule.span K (rankOne '' {x : Fin d → K | gDot G x x = 0}) =
      symmetricTraceKernel G := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, rfl⟩
    exact rankOne_mem_traceKernel G x hx
  · intro Z hZ
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ Z).mp
    intro ℓ hℓ
    rw [Submodule.mem_dualAnnihilator] at hℓ
    let A : BilinForm K (Fin d → K) := symBilin.compr₂ ℓ
    have hs : A.IsSymm := by
      constructor
      intro x y
      change ℓ (symBilin x y) = ℓ (symBilin y x)
      rw [symBilin_apply, symBilin_apply, symOuter_comm]
    have hn (x : Fin d → K) (hx : G.toBilin' x x = 0) : A x x = 0 := by
      change ℓ (symBilin x x) = 0
      rw [symBilin_apply, symOuter_self]
      apply hℓ
      apply Submodule.subset_span
      exact ⟨x, by
        change gDot G x x = 0
        simpa only [Matrix.toBilin'_apply, gDot] using hx, rfl⟩
    have he := bilinear_quadric_vanishing G.toBilin' A
      (Matrix.isSymm_toBilin'_iff_isSymm.mpr hG) hs p.u p.v
      (by simpa only [Matrix.toBilin'_apply, gDot] using p.left_null)
      (by simpa only [Matrix.toBilin'_apply, gDot] using p.right_null)
      (by simpa only [Matrix.toBilin'_apply, gDot] using p.pairing) hn
    rw [trace_factorization G ℓ (A p.u p.v) he Z hZ.1, hZ.2, mul_zero]

/-- The standard affine chart on the null cone determined by a hyperbolic pair. -/
@[expose] public def nullChart (G : Matrix (Fin d) (Fin d) K) (p : HyperbolicPair G)
    (w : Fin d → K) : Fin d → K :=
  p.u + w - (gDot G w w / 2) • p.v

/-- The chart parameters are vectors orthogonal to both members of the pair. -/
@[expose] public def chartSet (G : Matrix (Fin d) (Fin d) K) (p : HyperbolicPair G) :
    Set (Fin d → K) :=
  {x | ∃ w, gDot G p.u w = 0 ∧ gDot G p.v w = 0 ∧ x = nullChart G p w}

omit [CharZero K] in
private lemma gDot_as_bilin (G : Matrix (Fin d) (Fin d) K) (x y : Fin d → K) :
    gDot G x y = G.toBilin' x y := by
  rw [Matrix.toBilin'_apply]
  rfl

/-- Every point of the affine chart is null. -/
public theorem nullChart_null (G : Matrix (Fin d) (Fin d) K)
    (hG : G.IsSymm) (p : HyperbolicPair G) (w : Fin d → K)
    (huw : gDot G p.u w = 0) (hvw : gDot G p.v w = 0) :
    gDot G (nullChart G p w) (nullChart G p w) = 0 := by
  let B := G.toBilin'
  have hs : B.IsSymm := Matrix.isSymm_toBilin'_iff_isSymm.mpr hG
  have hu : B p.u p.u = 0 := by simpa only [gDot_as_bilin] using p.left_null
  have hv : B p.v p.v = 0 := by simpa only [gDot_as_bilin] using p.right_null
  have huv : B p.u p.v = 1 := by simpa only [gDot_as_bilin] using p.pairing
  have huw' : B p.u w = 0 := by simpa only [gDot_as_bilin] using huw
  have hvw' : B p.v w = 0 := by simpa only [gDot_as_bilin] using hvw
  change gDot G (p.u + w - (gDot G w w / 2) • p.v)
    (p.u + w - (gDot G w w / 2) • p.v) = 0
  simp only [gDot_as_bilin]
  change B (p.u + w - (B w w / 2) • p.v) (p.u + w - (B w w / 2) • p.v) = 0
  simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul, hu, hv, huv, huw', hvw',
    hs.eq w p.u, hs.eq w p.v, hs.eq p.v p.u]
  ring

/-- A single null chart spans the entire space as soon as the orthogonal
complement of the pair contains a nonisotropic vector. -/
public theorem chart_span_eq_top (G : Matrix (Fin d) (Fin d) K)
    (hG : G.IsSymm) (p : HyperbolicPair G) (w₀ : Fin d → K)
    (huw₀ : gDot G p.u w₀ = 0) (hvw₀ : gDot G p.v w₀ = 0)
    (hw₀ : gDot G w₀ w₀ ≠ 0) :
    Submodule.span K (chartSet G p) = ⊤ := by
  let T := Submodule.span K (chartSet G p)
  have hn (w : Fin d → K) (hu : gDot G p.u w = 0) (hv : gDot G p.v w = 0) :
      nullChart G p w ∈ T := Submodule.subset_span ⟨w, hu, hv, rfl⟩
  have hum : p.u ∈ T := by
    simpa [nullChart, gDot] using hn 0 (by simp [gDot]) (by simp [gDot])
  have orthmem (w : Fin d → K) (hu : gDot G p.u w = 0) (hv : gDot G p.v w = 0) :
      w ∈ T := by
    have hun : gDot G p.u (-w) = 0 := by
      rw [gDot_as_bilin, map_neg, ← gDot_as_bilin, hu, neg_zero]
    have hvn : gDot G p.v (-w) = 0 := by
      rw [gDot_as_bilin, map_neg, ← gDot_as_bilin, hv, neg_zero]
    have hq : gDot G (-w) (-w) = gDot G w w := by
      simp only [gDot_as_bilin, map_neg, LinearMap.neg_apply, neg_neg]
    have hm := T.smul_mem (1 / 2 : K) (T.sub_mem (hn w hu hv) (hn (-w) hun hvn))
    convert hm using 1
    simp only [nullChart, hq]
    module
  have hw₀m := orthmem w₀ huw₀ hvw₀
  have hvm : p.v ∈ T := by
    have hm : (gDot G w₀ w₀ / 2) • p.v ∈ T := by
      convert T.sub_mem (T.add_mem hum hw₀m) (hn w₀ huw₀ hvw₀) using 1
      simp only [nullChart]
      module
    have hq : gDot G w₀ w₀ / 2 ≠ 0 := div_ne_zero hw₀ (by norm_num)
    simpa only [smul_smul, inv_mul_cancel₀ hq, one_smul] using
      T.smul_mem (gDot G w₀ w₀ / 2)⁻¹ hm
  apply top_unique
  intro x _
  let w := x - gDot G p.v x • p.u - gDot G p.u x • p.v
  have huw : gDot G p.u w = 0 := by
    simp only [w, gDot_as_bilin, map_sub, map_smul, smul_eq_mul]
    simp only [← gDot_as_bilin, p.left_null, p.pairing]
    ring
  have hvw : gDot G p.v w = 0 := by
    simp only [w, gDot_as_bilin, map_sub, map_smul, smul_eq_mul]
    simp only [← gDot_as_bilin, p.right_null, gDot_comm hG p.v p.u, p.pairing]
    ring
  have hm := T.add_mem (T.add_mem (orthmem w huw hvw) (T.smul_mem (gDot G p.v x) hum))
    (T.smul_mem (gDot G p.u x) hvm)
  convert hm using 1
  dsimp [w]
  module


private theorem bilinear_chart_vanishing
    {V : Type*} [AddCommGroup V] [Module K V]
    (B A : BilinForm K V) (hB : B.IsSymm) (hA : A.IsSymm)
    (u v w₀ : V) (hu : B u u = 0) (hv : B v v = 0) (huv : B u v = 1)
    (huw₀ : B u w₀ = 0) (hvw₀ : B v w₀ = 0) (hw₀ : B w₀ w₀ ≠ 0)
    (h : ∀ w, B u w = 0 → B v w = 0 →
      A (u + w - (B w w / 2) • v) (u + w - (B w w / 2) • v) = 0) :
    A = A u v • B := by
  have hau : A u u = 0 := by simpa using h 0 (by simp) (by simp)
  have coeff (w : V) (huw : B u w = 0) (hvw : B v w = 0) :
      A u w = 0 ∧ A w w = A u v * B w w ∧
      B w w * A v w = 0 ∧ (B w w) ^ 2 * A v v = 0 := by
    have f (t : K) :
        2 * t * A u w + t ^ 2 * (A w w - B w w * A u v) -
          t ^ 3 * B w w * A v w + t ^ 4 * (B w w) ^ 2 * A v v / 4 = 0 := by
      have hn := h (t • w) (by simp [huw]) (by simp [hvw])
      simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
        LinearMap.smul_apply, smul_eq_mul, hau, hA.eq w u, hA.eq v u, hA.eq w v] at hn
      linear_combination hn
    have f₁ := f 1
    have f₂ := f (-1)
    have f₃ := f 2
    have f₄ := f (-2)
    refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination (8 * f₁ - 8 * f₂ - f₃ + f₄) / 24
    · linear_combination (16 * f₁ + 16 * f₂ - f₃ - f₄) / 24
    · linear_combination (2 * f₁ - 2 * f₂ - f₃ + f₄) / 12
    · linear_combination (-4 * f₁ - 4 * f₂ + f₃ + f₄) / 6
  have hav : A v v = 0 :=
    (mul_eq_zero.mp (coeff w₀ huw₀ hvw₀).2.2.2).resolve_left (pow_ne_zero _ hw₀)
  have havw₀ : A v w₀ = 0 :=
    (mul_eq_zero.mp (coeff w₀ huw₀ hvw₀).2.2.1).resolve_left hw₀
  have orth (w : V) (huw : B u w = 0) (hvw : B v w = 0) :
      A u w = 0 ∧ A v w = 0 ∧ A w w = A u v * B w w := by
    obtain ⟨ha, hc, hd, _⟩ := coeff w huw hvw
    refine ⟨ha, ?_, hc⟩
    by_cases hww : B w w = 0
    · by_cases hp : B (w + w₀) (w + w₀) = 0
      · have hm : B (w - w₀) (w - w₀) ≠ 0 := by
          intro hm
          apply hw₀
          simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, hww] at hp hm
          linear_combination (hp + hm) / 2
        have he := (coeff (w - w₀) (by simp [huw, huw₀]) (by simp [hvw, hvw₀])).2.2.1
        have hz := (mul_eq_zero.mp he).resolve_left hm
        simpa only [map_sub, havw₀, sub_zero] using hz
      · have he := (coeff (w + w₀) (by simp [huw, huw₀]) (by simp [hvw, hvw₀])).2.2.1
        have hz := (mul_eq_zero.mp he).resolve_left hp
        simpa only [map_add, havw₀, add_zero] using hz
    · exact (mul_eq_zero.mp hd).resolve_left hww
  have hdiag (x : V) : A x x = A u v * B x x := by
    let w := x - B v x • u - B u x • v
    have huw : B u w = 0 := by simp [w, hu, huv]
    have hvw : B v w = 0 := by simp [w, hv, hB.eq v u, huv]
    obtain ⟨ha, hb, hc⟩ := orth w huw hvw
    dsimp [w] at ha hb hc
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hau, hav, hu, hv, huv, hB.eq v u, hA.eq v u, hA.eq x u, hA.eq x v,
      hB.eq x u, hB.eq x v] at ha hb hc
    linear_combination hc + 2 * B v x * ha + 2 * B u x * hb
  ext x y
  have hp := hdiag (x + y)
  simp only [map_add, LinearMap.add_apply, hA.eq y x, hB.eq y x] at hp
  change A x y = A u v * B x y
  linear_combination (hp - hdiag x - hdiag y) / 2

/-- The affine chart already determines every symmetric quadratic form. -/
public theorem chart_vanishing_eq_smul
    (G M : Matrix (Fin d) (Fin d) K) (hG : G.IsSymm) (hM : M.IsSymm)
    (p : HyperbolicPair G) (w₀ : Fin d → K)
    (huw₀ : gDot G p.u w₀ = 0) (hvw₀ : gDot G p.v w₀ = 0)
    (hw₀ : gDot G w₀ w₀ ≠ 0)
    (h : ∀ x ∈ chartSet G p, gDot M x x = 0) :
    ∃ c : K, M = c • G := by
  have he := bilinear_chart_vanishing G.toBilin' M.toBilin'
    (Matrix.isSymm_toBilin'_iff_isSymm.mpr hG)
    (Matrix.isSymm_toBilin'_iff_isSymm.mpr hM) p.u p.v w₀
    (by simpa only [gDot_as_bilin] using p.left_null)
    (by simpa only [gDot_as_bilin] using p.right_null)
    (by simpa only [gDot_as_bilin] using p.pairing)
    (by simpa only [gDot_as_bilin] using huw₀)
    (by simpa only [gDot_as_bilin] using hvw₀)
    (by simpa only [gDot_as_bilin] using hw₀)
    (by
      intro w huw hvw
      have hn := h (nullChart G p w) ⟨w,
        by simpa only [gDot_as_bilin] using huw,
        by simpa only [gDot_as_bilin] using hvw, rfl⟩
      simpa only [nullChart, gDot_as_bilin] using hn)
  refine ⟨gDot M p.u p.v, ?_⟩
  apply Matrix.toBilin'.injective
  rw [map_smul]
  simpa only [gDot_as_bilin] using he

/-- Squares from the single affine chart span the entire symmetric trace kernel. -/
public theorem chartRankOne_span_ker_trace
    (G : Matrix (Fin d) (Fin d) K) (hG : G.IsSymm) (p : HyperbolicPair G)
    (w₀ : Fin d → K) (huw₀ : gDot G p.u w₀ = 0) (hvw₀ : gDot G p.v w₀ = 0)
    (hw₀ : gDot G w₀ w₀ ≠ 0) :
    Submodule.span K (rankOne '' chartSet G p) = symmetricTraceKernel G := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x, ⟨w, huw, hvw, rfl⟩, rfl⟩
    exact rankOne_mem_traceKernel G _ (nullChart_null G hG p w huw hvw)
  · intro Z hZ
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ Z).mp
    intro ℓ hℓ
    rw [Submodule.mem_dualAnnihilator] at hℓ
    let A : BilinForm K (Fin d → K) := symBilin.compr₂ ℓ
    have hs : A.IsSymm := by
      constructor
      intro x y
      change ℓ (symBilin x y) = ℓ (symBilin y x)
      rw [symBilin_apply, symBilin_apply, symOuter_comm]
    have hn (w : Fin d → K) (hu : G.toBilin' p.u w = 0) (hv : G.toBilin' p.v w = 0) :
        A (p.u + w - (G.toBilin' w w / 2) • p.v)
          (p.u + w - (G.toBilin' w w / 2) • p.v) = 0 := by
      change ℓ (symBilin _ _) = 0
      rw [symBilin_apply, symOuter_self]
      apply hℓ
      apply Submodule.subset_span
      refine ⟨nullChart G p w, ⟨w, ?_, ?_, rfl⟩, ?_⟩
      · simpa only [gDot_as_bilin] using hu
      · simpa only [gDot_as_bilin] using hv
      · simp only [nullChart, gDot_as_bilin]
    have he := bilinear_chart_vanishing G.toBilin' A
      (Matrix.isSymm_toBilin'_iff_isSymm.mpr hG) hs p.u p.v w₀
      (by simpa only [gDot_as_bilin] using p.left_null)
      (by simpa only [gDot_as_bilin] using p.right_null)
      (by simpa only [gDot_as_bilin] using p.pairing)
      (by simpa only [gDot_as_bilin] using huw₀)
      (by simpa only [gDot_as_bilin] using hvw₀)
      (by simpa only [gDot_as_bilin] using hw₀) hn
    rw [trace_factorization G ℓ (A p.u p.v) he Z hZ.1, hZ.2, mul_zero]


private theorem exists_orthogonal_anisotropic_triple
    (G : Matrix (Fin d) (Fin d) K) (hG : G.IsSymm) (hr : 3 ≤ G.rank) :
    ∃ a b w : Fin d → K,
      G.toBilin' a a ≠ 0 ∧ G.toBilin' b b ≠ 0 ∧ G.toBilin' w w ≠ 0 ∧
      G.toBilin' a b = 0 ∧ G.toBilin' a w = 0 ∧ G.toBilin' b w = 0 := by
  classical
  let : Invertible (2 : K) := invertibleOfNonzero (by norm_num)
  let B := G.toBilin'
  have hB : B.IsSymm := Matrix.isSymm_toBilin'_iff_isSymm.mpr hG
  obtain ⟨b, hb⟩ : ∃ b : Module.Basis (Fin d) K (Fin d → K), B.IsOrthoᵢ b := by
    have h := BilinForm.exists_orthogonal_basis (BilinForm.isSymm_iff.mp hB)
    have hd : Module.finrank K (Fin d → K) = d := by rw [Module.finrank_pi, Fintype.card_fin]
    rw [hd] at h
    exact h
  let weights : Fin d → K := fun i ↦ B (b i) (b i)
  have he : BilinForm.toMatrix b B = diagonal weights := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [weights]
    · simp [diagonal_apply_ne _ hij, hb hij]
  have hg : (b.toMatrix (Pi.basisFun K (Fin d)))ᵀ * diagonal weights *
      b.toMatrix (Pi.basisFun K (Fin d)) = G := by
    rw [← he, B.toMatrix_mul_basis_toMatrix]
    simp [B, BilinForm.toMatrix_basisFun]
  have hh : G.rank ≤ (diagonal weights).rank := by
    rw [← hg]
    exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  have hc : 2 < Fintype.card {i // weights i ≠ 0} := by
    rw [← rank_diagonal weights]
    omega
  obtain ⟨i, j, l, hij, hil, hjl⟩ := Fintype.two_lt_card_iff.mp hc
  refine ⟨b i, b j, b l, i.property, j.property, l.property, ?_, ?_, ?_⟩
  · exact hb (fun h ↦ hij (Subtype.ext h))
  · exact hb (fun h ↦ hil (Subtype.ext h))
  · exact hb (fun h ↦ hjl (Subtype.ext h))

private theorem normalize_orthogonal_triple [IsAlgClosed K]
    {V : Type*} [AddCommGroup V] [Module K V]
    (B : BilinForm K V) (hB : B.IsSymm) (a b w : V)
    (ha : B a a ≠ 0) (hb : B b b ≠ 0)
    (hab : B a b = 0) (haw : B a w = 0) (hbw : B b w = 0) :
    ∃ u v : V, B u u = 0 ∧ B v v = 0 ∧ B u v = 1 ∧ B u w = 0 ∧ B v w = 0 := by
  obtain ⟨s, hs⟩ := IsAlgClosed.isSquare (-B a a / B b b)
  have hs' : s * s * B b b = -B a a := by
    rw [← hs, div_mul_cancel₀ _ hb]
  let u := a + s • b
  let v := (2 * B a a)⁻¹ • (a - s • b)
  have hu : B u u = 0 := by
    dsimp [u]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, hab, hB.eq b a]
    linear_combination hs'
  have hv₀ : B (a - s • b) (a - s • b) = 0 := by
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      smul_eq_mul, hab, hB.eq b a]
    linear_combination hs'
  have hv : B v v = 0 := by
    simp only [v, map_smul, LinearMap.smul_apply, smul_eq_mul, hv₀, mul_zero]
  have huv₀ : B u (a - s • b) = 2 * B a a := by
    dsimp [u]
    simp only [map_add, map_sub, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul, hab, hB.eq b a]
    linear_combination -hs'
  have huv : B u v = 1 := by
    simp only [v, map_smul, smul_eq_mul, huv₀]
    exact inv_mul_cancel₀ (mul_ne_zero (by norm_num) ha)
  refine ⟨u, v, hu, hv, huv, ?_, ?_⟩
  · simp [u, haw, hbw]
  · simp [v, haw, hbw]

/-- Every symmetric form of rank at least three over an algebraically closed
field has a normalized hyperbolic pair and an orthogonal anisotropic vector. -/
public theorem exists_hyperbolic_frame_of_rank_ge_three [IsAlgClosed K]
    (G : Matrix (Fin d) (Fin d) K) (hG : G.IsSymm) (hr : 3 ≤ G.rank) :
    ∃ p : HyperbolicPair G, ∃ w,
      gDot G p.u w = 0 ∧ gDot G p.v w = 0 ∧ gDot G w w ≠ 0 := by
  obtain ⟨a, b, w, ha, hb, hw, hab, haw, hbw⟩ :=
    exists_orthogonal_anisotropic_triple G hG hr
  obtain ⟨u, v, hu, hv, huv, huw, hvw⟩ := normalize_orthogonal_triple G.toBilin'
    (Matrix.isSymm_toBilin'_iff_isSymm.mpr hG) a b w ha hb hab haw hbw
  refine ⟨⟨u, v, ?_, ?_, ?_⟩, w, ?_, ?_, ?_⟩
  · simpa only [Matrix.toBilin'_apply, gDot] using hu
  · simpa only [Matrix.toBilin'_apply, gDot] using hv
  · simpa only [Matrix.toBilin'_apply, gDot] using huv
  · simpa only [Matrix.toBilin'_apply, gDot] using huw
  · simpa only [Matrix.toBilin'_apply, gDot] using hvw
  · simpa only [Matrix.toBilin'_apply, gDot] using hw

end IntegrableSystems.HeavenlyLattice.FKNQuadricVanishing
