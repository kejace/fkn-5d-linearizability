module

public import Mathlib
public import IntegrableSystems.HeavenlyLattice.FKNProlongation
public import IntegrableSystems.HeavenlyLattice.FKNThirdJetObstruction

@[expose] public section

/-!
# Null orthogonal pairs and the intrinsic two-flat invariants

All geometric statements here concern the identity metric over a characteristic-zero
field containing an element `i` with `i² = -1`. The hypothesis is vanishing of the
actual bilinear Hessian on every orthogonal null pair, including dependent pairs.
Bilinearity is supplied by linear maps; no quartic or curvature conclusion is assumed.

Main results and their exact audit scope:

* `quartic_dvd_of_null_vanishing`: for `n ≥ 3`, the polynomial represented by any
  four-index tensor and vanishing on the null cone is divisible by `∑ X_a²`.
  This proves the null-cone division step of Astra M2, Lemma 4.1(ii).
* `quartic_divisible_of_null_pair_vanishing`: the preceding divisibility holds
  for the actual polynomial `H(xxᵀ,xxᵀ)`. Its evaluation is verified by
  `eval_hessianQuartic`. This removes the quartic-divisibility premise in the
  identity-metric algebraic part of M2/L7; it makes no assertion over a real
  definite form tested only on real vectors.
* `curvature_zero_on_null_pair`: the Gauss sectional expression vanishes on
  every orthogonal null pair. It uses only vectors in that null plane (M2).
* `gauss_null_sign_identities`: the four independent sign tests give sectional
  balance, equality of the shared-index entries, and the disjoint-index identity.
  `traceFree_curvature_zero_of_null_signs` proves that these identities kill an
  entire trace-free algebraic curvature tensor. These include the mixed entries
  omitted by a standard-frame sectional argument (M2, algebraic part of L4).
* `weyl_gauss_zero_of_null_pair_vanishing`: for `n ≥ 4`, the full Weyl residual
  of the actual Gauss tensor is zero, with the standard Schouten tensor explicitly
  constructed from its Ricci contraction (M2).
* `twoFlat_invariants_of_null_pair_vanishing_on_symm`: for `n ≥ 4`, symmetry of
  `H` is needed only on symmetric matrix arguments. Both quartic divisibility
  and zero Weyl tensor follow, and a symmetric parameter `S` with
  `Gauss(H) = 1 ⋏ S` is supplied. This is the joint intrinsic result requested
  in the fallback scope of F1d.

Remaining gaps: extracting a symmetric quadratic factor and reconstructing the
full Hessian from its quartic and Gauss tensor to produce the requested pair
`B,S` in the matrix quadratic identity are not formalized here. Neither is the
congruence transfer to an arbitrary symmetric metric `G = Pᵀ P`. Thus this
module proves the two intrinsic identity-metric invariants, and does not claim
the full `twoFlat_of_null_pair_vanishing` matrix decomposition.
-/

namespace IntegrableSystems.HeavenlyLattice.FKNNullPairToTwoFlat

open scoped BigOperators
open Finset Matrix

variable {K : Type*} [Field K] {n : ℕ}

/-- The identity-metric pairing (bilinear, without conjugation). -/
def dot (x y : Fin n → K) : K := ∑ a, x a * y a

/-- Evaluation of a four-index tensor on the fourth power of a vector. -/
def tensorQuartic {R : Type*} [CommRing R]
    (T : Fin n → Fin n → Fin n → Fin n → R) (x : Fin n → R) : R :=
  ∑ a, ∑ b, ∑ c, ∑ d, T a b c d * x a * x b * x c * x d

/-- The polynomial represented by a four-index tensor. No symmetry is needed. -/
noncomputable def quarticPolynomial
    (T : Fin n → Fin n → Fin n → Fin n → K) : MvPolynomial (Fin n) K :=
  tensorQuartic (fun a b c d ↦ MvPolynomial.C (T a b c d)) MvPolynomial.X

/-- The defining polynomial of the identity-metric null cone. -/
noncomputable def normPolynomial : MvPolynomial (Fin n) K :=
  ∑ a, MvPolynomial.X a ^ 2

lemma eval_quarticPolynomial (T : Fin n → Fin n → Fin n → Fin n → K)
    (x : Fin n → K) :
    MvPolynomial.eval x (quarticPolynomial T) = tensorQuartic T x := by
  simp [quarticPolynomial, tensorQuartic]

lemma eval_normPolynomial (x : Fin n → K) :
    MvPolynomial.eval x (normPolynomial (K := K)) = dot x x := by
  simp [normPolynomial, dot, pow_two]

lemma tensorQuartic_smul {R : Type*} [CommRing R]
    (T : Fin n → Fin n → Fin n → Fin n → R) (s : R) (x : Fin n → R) :
    tensorQuartic T (fun a ↦ s * x a) = s ^ 4 * tensorQuartic T x := by
  simp only [tensorQuartic, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro d _
  ring

lemma map_tensorQuartic {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (T : Fin n → Fin n → Fin n → Fin n → R) (x : Fin n → R) :
    f (tensorQuartic T x) =
      tensorQuartic (fun a b c d ↦ f (T a b c d)) (fun a ↦ f (x a)) := by
  simp [tensorQuartic]

lemma dot_comm (x y : Fin n → K) : dot x y = dot y x := by
  simp only [dot, mul_comm]

/-- Projection along a null vector gives a polynomial family of null vectors. -/
lemma null_projection [CharZero K] (e x : Fin n → K) (he : dot e e = 0) :
    dot (fun a ↦ dot e x * x a - dot x x / 2 * e a)
      (fun a ↦ dot e x * x a - dot x x / 2 * e a) = 0 := by
  have hexp (s t : K) :
      dot (fun a ↦ s * x a - t * e a) (fun a ↦ s * x a - t * e a) =
        s ^ 2 * dot x x - (2 * s * t) * dot e x + t ^ 2 * dot e e := by
    unfold dot
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [hexp, he]
  ring

/-- A linear polynomial associated to the standard null vector `e_a + i e_b`. -/
noncomputable def nullLinear (i : K) (a b : Fin n) : MvPolynomial (Fin n) K :=
  MvPolynomial.X a + MvPolynomial.C i * MvPolynomial.X b

lemma nullLinear_irreducible (i : K) {a b : Fin n} (hab : a ≠ b) :
    Irreducible (nullLinear i a b) := by
  apply MvPolynomial.irreducible_of_totalDegree_eq_one
  · apply le_antisymm
    · unfold nullLinear
      apply (MvPolynomial.totalDegree_add _ _).trans
      simp only [MvPolynomial.totalDegree_X]
      exact max_le (by omega) ((MvPolynomial.totalDegree_mul _ _).trans (by simp))
    · have hc : (nullLinear i a b).coeff (Finsupp.single a 1) = 1 := by
        simp [nullLinear, MvPolynomial.coeff_X, (Ne.symm hab), Finsupp.single_left_inj]
      have h := MvPolynomial.le_totalDegree (show
        (Finsupp.single a 1) ∈ (nullLinear i a b).support by simp [hc])
      simpa using h
  · intro r hr
    have hc : (nullLinear i a b).coeff (Finsupp.single a 1) = 1 := by
      simp [nullLinear, MvPolynomial.coeff_X, (Ne.symm hab), Finsupp.single_left_inj]
    exact isUnit_of_dvd_one (hc ▸ hr _)

lemma nullLinear_not_dvd_norm (i : K) {a b c : Fin n}
    (hca : c ≠ a) (hcb : c ≠ b) :
    ¬ nullLinear i a b ∣ normPolynomial (K := K) := by
  intro h
  have h' := MvPolynomial.eval₂_dvd (RingHom.id K) (Pi.single c 1) h
  have hl : MvPolynomial.eval (Pi.single c 1) (nullLinear i a b) = 0 := by
    simp [nullLinear, hca.symm, hcb.symm]
  have hq : MvPolynomial.eval (Pi.single c 1) (normPolynomial (K := K)) = 1 := by
    simp [normPolynomial, Pi.single_apply]
  change MvPolynomial.eval (Pi.single c 1) (nullLinear i a b) ∣
    MvPolynomial.eval (Pi.single c 1) (normPolynomial (K := K)) at h'
  rw [hl, hq] at h'
  exact one_ne_zero (zero_dvd_iff.mp h')

/-- A quartic vanishing on the null cone is divisible by its quadratic equation.
The proof is over the field itself; algebraic closedness is unnecessary. -/
theorem quartic_dvd_of_null_vanishing [CharZero K] (hn : 3 ≤ n) (i : K) (hi : i ^ 2 = -1)
    (T : Fin n → Fin n → Fin n → Fin n → K)
    (hT : ∀ x : Fin n → K, dot x x = 0 → tensorQuartic T x = 0) :
    normPolynomial (K := K) ∣ quarticPolynomial T := by
  classical
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  let c : Fin n := ⟨2, by omega⟩
  let e : Fin n → K := Pi.single a 1 + Pi.single b i
  let L := nullLinear i a b
  let q := normPolynomial (K := K) (n := n)
  let p := quarticPolynomial T
  let f : Fin n → MvPolynomial (Fin n) K :=
    fun j ↦ L * MvPolynomial.X j - q * MvPolynomial.C (e j / 2)
  have he : dot e e = 0 := by
    change dotProduct e e = 0
    simp only [e, add_dotProduct, dotProduct_add]
    simp [dotProduct, Pi.single_apply, show a ≠ b by simp [a, b],
      show b ≠ a by simp [a, b], ← pow_two, hi]
  have hL (x : Fin n → K) : MvPolynomial.eval x L = dot e x := by
    simp [L, nullLinear, dot, e, Pi.add_apply, add_mul, Finset.sum_add_distrib,
      Pi.single_apply]
  have hf (x : Fin n → K) (j : Fin n) :
      MvPolynomial.eval x (f j) = dot e x * x j - dot x x / 2 * e j := by
    simp [f, hL, q, eval_normPolynomial]
    ring
  have hz : tensorQuartic (fun a b c d ↦ MvPolynomial.C (T a b c d)) f = 0 := by
    apply MvPolynomial.funext
    intro x
    rw [map_tensorQuartic]
    simpa only [MvPolynomial.eval_C, hf, map_zero] using
      hT _ (null_projection e x he)
  let I : Ideal (MvPolynomial (Fin n) K) := Ideal.span {q}
  let π := Ideal.Quotient.mk I
  have hq : π q = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hφ (j : Fin n) : π (f j) = π (L * MvPolynomial.X j) := by
    simp [f, hq]
  have hd : q ∣ L ^ 4 * p := by
    apply Ideal.mem_span_singleton.mp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change π (L ^ 4 * p) = 0
    calc
      _ = tensorQuartic (fun a b c d ↦ π (MvPolynomial.C (T a b c d)))
          (fun j ↦ π (L * MvPolynomial.X j)) := by
        rw [map_mul, map_pow]
        change π L ^ 4 * π (quarticPolynomial T) = _
        rw [quarticPolynomial, map_tensorQuartic]
        simp only [map_mul]
        exact (tensorQuartic_smul _ _ _).symm
      _ = π (tensorQuartic (fun a b c d ↦ MvPolynomial.C (T a b c d)) f) := by
        rw [map_tensorQuartic]
        simp only [hφ]
      _ = 0 := by rw [hz, map_zero]
  have hp : IsRelPrime L q :=
    (nullLinear_irreducible i (show a ≠ b by simp [a, b])).isRelPrime_iff_not_dvd.mpr
      (nullLinear_not_dvd_norm i (show c ≠ a by simp [a, c]) (show c ≠ b by simp [b, c]))
  exact (hp.pow_left (m := 4)).symm.dvd_of_dvd_mul_left hd


/-- The rank-one symmetric matrix associated to a vector. -/
def rankOne (x : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  fun a b ↦ x a * x b

/-- Symmetric product of two vectors, with the same half convention as `symPair`. -/
def symProduct (x y : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  fun a b ↦ (x a * y b + y a * x b) / 2

/-- The hypothesis tests every orthogonal null pair, including dependent pairs. -/
def NullPairVanishing
    (H : (Matrix (Fin n) (Fin n) K) →ₗ[K] (Matrix (Fin n) (Fin n) K) →ₗ[K] K) : Prop :=
  ∀ x y, dot x x = 0 → dot y y = 0 → dot x y = 0 → H (rankOne x) (rankOne y) = 0

lemma rankOne_isSymm (x : Fin n → K) : (rankOne x).IsSymm := by
  ext a b
  exact mul_comm _ _

lemma symProduct_isSymm (x y : Fin n → K) : (symProduct x y).IsSymm := by
  ext a b
  dsimp [symProduct, Matrix.transpose]
  ring

lemma rankOne_expansion (x : Fin n → K) :
    rankOne x = ∑ a, ∑ b, (x a * x b) • Matrix.single a b (1 : K) := by
  ext a b
  simp [rankOne, Matrix.single_apply, Matrix.sum_apply, ite_and]

/-- Coordinates of the actual characteristic quartic of a bilinear Hessian. -/
noncomputable def hessianQuartic
    (H : (Matrix (Fin n) (Fin n) K) →ₗ[K] (Matrix (Fin n) (Fin n) K) →ₗ[K] K) :
    MvPolynomial (Fin n) K :=
  quarticPolynomial (fun a b c d ↦ H (Matrix.single c d 1) (Matrix.single a b 1))

lemma eval_hessianQuartic
    (H : (Matrix (Fin n) (Fin n) K) →ₗ[K] (Matrix (Fin n) (Fin n) K) →ₗ[K] K)
    (x : Fin n → K) :
    MvPolynomial.eval x (hessianQuartic H) = H (rankOne x) (rankOne x) := by
  rw [hessianQuartic, eval_quarticPolynomial]
  conv_rhs => rw [rankOne_expansion x]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    tensorQuartic, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro d _
  ring

/-- The diagonal specialization is derived from the null-pair hypothesis. -/
theorem quartic_zero_on_null
    (H : (Matrix (Fin n) (Fin n) K) →ₗ[K] (Matrix (Fin n) (Fin n) K) →ₗ[K] K)
    (hH : NullPairVanishing H) (x : Fin n → K) (hx : dot x x = 0) :
    H (rankOne x) (rankOne x) = 0 :=
  hH x x hx hx hx

/-- Null-pair vanishing implies genuine polynomial divisibility of the quartic.
This closes the quartic-divisibility part of Astra M2/L7 over fields containing `i`. -/
theorem quartic_divisible_of_null_pair_vanishing [CharZero K]
    (hn : 3 ≤ n) (i : K) (hi : i ^ 2 = -1)
    (H : (Matrix (Fin n) (Fin n) K) →ₗ[K] (Matrix (Fin n) (Fin n) K) →ₗ[K] K)
    (hH : NullPairVanishing H) :
    normPolynomial (K := K) ∣ hessianQuartic H := by
  apply quartic_dvd_of_null_vanishing hn i hi
  intro x hx
  rw [← eval_quarticPolynomial]
  exact (eval_hessianQuartic H x).trans (quartic_zero_on_null H hH x hx)


section Curvature

variable [CharZero K]
variable (H : (Matrix (Fin n) (Fin n) K) →ₗ[K] (Matrix (Fin n) (Fin n) K) →ₗ[K] K)

lemma symProduct_comm (x y : (Fin n → K)) : symProduct x y = symProduct y x := by
  ext a b
  dsimp [symProduct]
  ring

lemma symProduct_self (x : (Fin n → K)) : symProduct x x = rankOne x := by
  ext a b
  dsimp [symProduct, rankOne]
  ring

lemma symProduct_line_left (x y z : (Fin n → K)) (t : K) :
    symProduct (x + t • y) z = symProduct x z + t • symProduct y z := by
  ext a b
  simp only [symProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.add_apply, Matrix.smul_apply]
  ring

lemma symProduct_line_right (x y z : (Fin n → K)) (t : K) :
    symProduct x (y + t • z) = symProduct x y + t • symProduct x z := by
  rw [symProduct_comm, symProduct_line_left, symProduct_comm y x, symProduct_comm z x]

lemma rankOne_line (x y : (Fin n → K)) (t : K) :
    rankOne (x + t • y) = rankOne x + (2 * t) • symProduct x y + t ^ 2 • rankOne y := by
  ext a b
  simp only [rankOne, symProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.add_apply, Matrix.smul_apply]
  ring

omit [CharZero K] in
lemma dot_lines (x y z w : (Fin n → K)) (s t : K) :
    dot (x + s • y) (z + t • w) =
      dot x z + t * dot x w + s * dot y z + s * t * dot y w := by
  simp only [dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- The vector-valued version of the imported Gauss tensor. -/
def curvature (H : (Matrix (Fin n) (Fin n) K) →ₗ[K] (Matrix (Fin n) (Fin n) K) →ₗ[K] K) (x y z w : (Fin n → K)) : K :=
  H (symProduct x z) (symProduct y w) - H (symProduct x w) (symProduct y z)

lemma curvature_line_first (x x' y z w : (Fin n → K)) (t : K) :
    curvature H (x + t • x') y z w =
      curvature H x y z w + t * curvature H x' y z w := by
  simp only [curvature, symProduct_line_left, map_add, map_smul,
    LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

lemma curvature_line_second (x y y' z w : (Fin n → K)) (t : K) :
    curvature H x (y + t • y') z w =
      curvature H x y z w + t * curvature H x y' z w := by
  simp only [curvature, symProduct_line_left, map_add, map_smul, smul_eq_mul]
  ring

lemma curvature_line_third (x y z z' w : (Fin n → K)) (t : K) :
    curvature H x y (z + t • z') w =
      curvature H x y z w + t * curvature H x y z' w := by
  simp only [curvature, symProduct_line_right, map_add, map_smul,
    LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

lemma curvature_line_fourth (x y z w w' : (Fin n → K)) (t : K) :
    curvature H x y z (w + t • w') =
      curvature H x y z w + t * curvature H x y z w' := by
  simp only [curvature, symProduct_line_right, map_add, map_smul,
    LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

lemma curvature_pair_swap (hs : ∀ M N, H M N = H N M) (x y z w : (Fin n → K)) :
    curvature H x y z w = curvature H z w x y := by
  simp only [curvature, symProduct_comm, hs]

/-- The full sign expansion retains the mixed entries discarded by averaging. -/
lemma curvature_sectional_lines (hs : ∀ M N, H M N = H N M)
    (x x' y y' : (Fin n → K)) (s t : K) :
    curvature H (x + s • x') (y + t • y') (x + s • x') (y + t • y') =
      curvature H x y x y + t ^ 2 * curvature H x y' x y' +
      s ^ 2 * curvature H x' y x' y + s ^ 2 * t ^ 2 * curvature H x' y' x' y' +
      2 * s * (curvature H x y x' y + t ^ 2 * curvature H x y' x' y') +
      2 * t * (curvature H x y x y' + s ^ 2 * curvature H x' y x' y') +
      2 * s * t * (curvature H x y x' y' + curvature H x y' x' y) := by
  simp only [curvature_line_first, curvature_line_second,
    curvature_line_third, curvature_line_fourth]
  simp only [curvature, symProduct_comm, hs]
  ring

/-- Null-pair vanishing forces the Gauss sectional expression to vanish on the
same null plane. This uses only null vectors in that plane, without a gauge choice. -/
theorem curvature_zero_on_null_pair (hs : ∀ M N, H M N = H N M)
    (hH : NullPairVanishing H) (x y : (Fin n → K))
    (hx : dot x x = 0) (hy : dot y y = 0) (hxy : dot x y = 0) :
    curvature H x y x y = 0 := by
  have hyx : dot y x = 0 := (dot_comm y x).trans hxy
  have hn (s t : K) : dot (x + s • y) (x + t • y) = 0 := by
    rw [dot_lines, hx, hy, hxy, hyx]
    ring
  have h := hH (x + (1 : K) • y) (x + (-1 : K) • y) (hn 1 1) (hn (-1) (-1)) (hn 1 (-1))
  rw [rankOne_line, rankOne_line] at h
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul] at h
  have hxx := hH x x hx hx hx
  have hyy := hH y y hy hy hy
  have hxy' := hH x y hx hy hxy
  rw [hs (symProduct x y) (rankOne x), hs (symProduct x y) (rankOne y),
    hs (rankOne y) (rankOne x), hxx, hyy, hxy'] at h
  have hsp : H (symProduct x y) (symProduct x y) = 0 := by
    linear_combination -h / 4
  simp only [curvature, symProduct_self, symProduct_comm y x, hxy', hsp, sub_self]

/-- Evaluation on coordinate vectors agrees with `FKNProlongation.gaussTensor`. -/
lemma symProduct_basis (a b : Fin n) :
    symProduct (Pi.single a (1 : K)) (Pi.single b 1) = FKNProlongation.symPair a b := by
  ext c d
  simp only [symProduct, FKNProlongation.symPair, Pi.single_apply,
    Matrix.smul_apply, Matrix.add_apply, Matrix.single_apply, smul_eq_mul]
  split_ifs <;> norm_num <;> grind

lemma curvature_basis (a b c d : Fin n) :
    curvature H (Pi.single a 1) (Pi.single b 1) (Pi.single c 1) (Pi.single d 1) =
      FKNProlongation.gaussTensor (fun M N ↦ H M N) a b c d := by
  simp only [curvature, symProduct_basis, FKNProlongation.gaussTensor]


omit [CharZero K] in
lemma dot_basis (a b : Fin n) :
    dot (Pi.single a (1 : K)) (Pi.single b 1) = if a = b then 1 else 0 := by
  simp [dot, Pi.single_apply, eq_comm]

/-- The three independent coefficients of the null-plane sign test. -/
theorem gauss_null_sign_identities (hs : ∀ M N, H M N = H N M)
    (hH : NullPairVanishing H) (i : K) (hi : i ^ 2 = -1)
    (a b c d : Fin n) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    let R := FKNProlongation.gaussTensor (fun M N ↦ H M N)
    R a c a c - R a d a d - R b c b c + R b d b d = 0 ∧
    R a c b c = R a d b d ∧
    R a c b d + R a d b c = 0 := by
  let v (j : Fin n) : (Fin n → K) := Pi.single j 1
  let R := FKNProlongation.gaussTensor (fun M N ↦ H M N)
  have hf (s t : K) (hsq : s ^ 2 = -1) (htq : t ^ 2 = -1) :
      R a c a c - R a d a d - R b c b c + R b d b d +
      2 * s * (R a c b c - R a d b d) +
      2 * t * (R a c a d - R b c b d) +
      2 * s * t * (R a c b d + R a d b c) = 0 := by
    have hx : dot (v a + s • v b) (v a + s • v b) = 0 := by
      rw [dot_lines]
      simp [v, dot_basis, hab, (Ne.symm hab), ← pow_two, hsq]
    have hy : dot (v c + t • v d) (v c + t • v d) = 0 := by
      rw [dot_lines]
      simp [v, dot_basis, hcd, (Ne.symm hcd), ← pow_two, htq]
    have hxy : dot (v a + s • v b) (v c + t • v d) = 0 := by
      rw [dot_lines]
      simp [v, dot_basis, hac, had, hbc, hbd]
    have h := curvature_zero_on_null_pair H hs hH _ _ hx hy hxy
    rw [curvature_sectional_lines H hs] at h
    simp only [v, curvature_basis, hsq, htq] at h
    dsimp [R]
    linear_combination h
  have hn : (-i) ^ 2 = -1 := by rw [neg_sq, hi]
  have hpp := hf i i hi hi
  have hpm := hf i (-i) hi hn
  have hmp := hf (-i) i hn hi
  have hmm := hf (-i) (-i) hn hn
  have hi0 : i ≠ 0 := by intro h; simp [h] at hi
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (hpp + hpm + hmp + hmm) / 4
  · have h : (8 * i) * (R a c b c - R a d b d) = 0 := by
      linear_combination hpp + hpm - hmp - hmm
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (mul_ne_zero (by norm_num) hi0))
  · have h : (8 * i ^ 2) * (R a c b d + R a d b c) = 0 := by
      linear_combination hpp - hpm - hmp + hmm
    rw [hi] at h
    linear_combination -h / 8

end Curvature


/-- The usual algebraic curvature symmetries, in coordinates. -/
structure CurvatureSymmetries
    (R : Fin n → Fin n → Fin n → Fin n → K) : Prop where
  skew_first : ∀ a b c d, R a b c d = -R b a c d
  skew_last : ∀ a b c d, R a b c d = -R a b d c
  pair_swap : ∀ a b c d, R a b c d = R c d a b
  bianchi : ∀ a b c d, R a b c d + R a c d b + R a d b c = 0

lemma symPair_comm [CharZero K] (a b : Fin n) :
    FKNProlongation.symPair (K := K) a b = FKNProlongation.symPair b a := by
  simp only [FKNProlongation.symPair, add_comm]

lemma gauss_symmetries [CharZero K]
    (H : (Matrix (Fin n) (Fin n) K) →ₗ[K] (Matrix (Fin n) (Fin n) K) →ₗ[K] K)
    (hs : ∀ M N, H M N = H N M) :
    CurvatureSymmetries (FKNProlongation.gaussTensor (fun M N ↦ H M N)) := by
  constructor <;> intro a b c d <;>
    simp only [FKNProlongation.gaussTensor, symPair_comm, hs] <;> ring

lemma kulkarni_symmetries [CharZero K] (S : Matrix (Fin n) (Fin n) K) (hs : S.IsSymm) :
    CurvatureSymmetries (FKNProlongation.kulkarniNomizu 1 S) := by
  constructor <;> intro a b c d <;>
    simp only [FKNProlongation.kulkarniNomizu, Matrix.one_apply, hs.apply, eq_comm] <;> ring

namespace CurvatureSymmetries

lemma sub
    {R T : Fin n → Fin n → Fin n → Fin n → K}
    (hR : CurvatureSymmetries R) (hT : CurvatureSymmetries T) :
    CurvatureSymmetries (fun a b c d ↦ R a b c d - T a b c d) := by
  constructor
  · intro a b c d; rw [hR.skew_first a b, hT.skew_first a b]; ring
  · intro a b c d; rw [hR.skew_last a b, hT.skew_last a b]; ring
  · intro a b c d; rw [hR.pair_swap a b, hT.pair_swap a b]
  · intro a b c d; linear_combination hR.bianchi a b c d - hT.bianchi a b c d

lemma diag_first [CharZero K]
    {R : Fin n → Fin n → Fin n → Fin n → K} (hR : CurvatureSymmetries R)
    (a c d : Fin n) : R a a c d = 0 := by
  linear_combination hR.skew_first a a c d / 2

lemma diag_last [CharZero K]
    {R : Fin n → Fin n → Fin n → Fin n → K} (hR : CurvatureSymmetries R)
    (a b c : Fin n) : R a b c c = 0 := by
  linear_combination hR.skew_last a b c c / 2

lemma swap_both
    {R : Fin n → Fin n → Fin n → Fin n → K} (hR : CurvatureSymmetries R)
    (a b c d : Fin n) : R a b c d = R b a d c := by
  rw [hR.skew_first a b, hR.skew_last b a, neg_neg]


end CurvatureSymmetries

/-- The full sign identities, together with zero Ricci contraction, kill every
curvature entry. Mixed and disjoint entries are included explicitly. -/
theorem traceFree_curvature_zero_of_null_signs [CharZero K] (hn : 4 ≤ n)
    (R : Fin n → Fin n → Fin n → Fin n → K) (hR : CurvatureSymmetries R)
    (ht : ∀ b d, ∑ a, R a b a d = 0)
    (hb : ∀ a b c d, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      R a c a c - R a d a d - R b c b c + R b d b d = 0)
    (hm : ∀ a b c d, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      R a c b c = R a d b d)
    (hz : ∀ a b c d, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      R a c b d + R a d b c = 0) :
    ∀ a b c d, R a b c d = 0 := by
  have hsec : ∀ a b, R a b a b = 0 := by
    apply FKNThirdJetObstruction.sectional_zero_of_balance hn
    · intro a b; exact hR.swap_both a b a b
    · intro a; exact hR.diag_first a a a
    · intro a
      calc
        _ = ∑ b, R b a b a := Finset.sum_congr rfl (fun b _ ↦ hR.swap_both a b a b)
        _ = 0 := ht a a
    · exact hb
  have hmix : ∀ a b c, R a c b c = 0 := by
    intro a b c
    by_cases hab : a = b
    · subst b; exact hsec a c
    by_cases hac : a = c
    · subst c; exact hR.diag_first a b a
    by_cases hbc : b = c
    · subst c; exact hR.diag_last a b b
    let s := (univ.erase a).erase b
    have hbmem : b ∈ univ.erase a := by simp [(Ne.symm hab)]
    have hcard : s.card = n - 2 := by
      simp [s, card_erase_of_mem hbmem, Nat.sub_sub]
    have hall : (∑ k, R a k b k) = 0 := by
      calc
        _ = ∑ k, R k a k b := Finset.sum_congr rfl (fun k _ ↦ hR.swap_both a k b k)
        _ = 0 := ht a b
    have ha := Finset.sum_erase_add univ (fun k ↦ R a k b k) (mem_univ a)
    rw [hR.diag_first a b a, add_zero, hall] at ha
    have hs := Finset.sum_erase_add (univ.erase a) (fun k ↦ R a k b k) hbmem
    rw [hR.diag_last a b b, add_zero, ha] at hs
    have heq : (∑ k ∈ s, R a k b k) = ((n - 2 : ℕ) : K) * R a c b c := by
      calc
        _ = ∑ _k ∈ s, R a c b c := by
          apply Finset.sum_congr rfl
          intro k hk
          have hka : k ≠ a := (mem_erase.mp (mem_erase.mp hk).2).1
          have hkb : k ≠ b := (mem_erase.mp hk).1
          by_cases hck : c = k
          · subst k; rfl
          · exact (hm a b c k hab hac (Ne.symm hka) hbc (Ne.symm hkb) hck).symm
        _ = _ := by simp [hcard, nsmul_eq_mul]
    have hn0 : ((n - 2 : ℕ) : K) ≠ 0 := by exact_mod_cast (show n - 2 ≠ 0 by omega)
    rw [heq] at hs
    exact (mul_eq_zero.mp hs).resolve_left hn0
  intro a b c d
  by_cases hab : a = b
  · subst b; exact hR.diag_first a c d
  by_cases hcd : c = d
  · subst d; exact hR.diag_last a b c
  by_cases hac : a = c
  · subst c
    rw [hR.swap_both a b a d]
    exact hmix b d a
  by_cases had : a = d
  · subst d
    rw [hR.skew_last a b c a, hR.swap_both a b a c, hmix b c a, neg_zero]
  by_cases hbc : b = c
  · subst c
    rw [hR.skew_first a b b d, hR.swap_both b a b d, hmix a d b, neg_zero]
  by_cases hbd : b = d
  · subst d; exact hmix a c b
  have h₁ := hz a b c d hab hac had hbc hbd hcd
  have h₂ := hz a c b d hac hab had (Ne.symm hbc) hcd hbd
  rw [hR.skew_last a c b d] at h₁
  rw [hR.skew_last a d c b] at h₂
  linear_combination (hR.bianchi a b c d + h₁ + 2 * h₂) / 3

/-- Ricci contraction for the identity metric. -/
def ricciMatrix (R : Fin n → Fin n → Fin n → Fin n → K) : Matrix (Fin n) (Fin n) K :=
  fun b d ↦ ∑ a, R a b a d

/-- The standard Schouten tensor of an algebraic curvature tensor. -/
noncomputable def schouten (R : Fin n → Fin n → Fin n → Fin n → K) :
    Matrix (Fin n) (Fin n) K :=
  ((n : K) - 2)⁻¹ •
    (ricciMatrix R - ((ricciMatrix R).trace / (2 * ((n : K) - 1))) • 1)

lemma ricciMatrix_isSymm {R : Fin n → Fin n → Fin n → Fin n → K}
    (hR : CurvatureSymmetries R) : (ricciMatrix R).IsSymm := by
  ext b d
  change (∑ a, R a d a b) = ∑ a, R a b a d
  exact Finset.sum_congr rfl (fun a _ ↦ hR.pair_swap a d a b)

lemma schouten_isSymm {R : Fin n → Fin n → Fin n → Fin n → K}
    (hR : CurvatureSymmetries R) : (schouten R).IsSymm := by
  exact ((ricciMatrix_isSymm hR).sub (Matrix.isSymm_one.smul _)).smul _

lemma schouten_contraction [CharZero K] (hn : 3 ≤ n)
    (R : Fin n → Fin n → Fin n → Fin n → K) (b d : Fin n) :
    ((n : K) - 2) * schouten R b d + (schouten R).trace * (1 : Matrix _ _ K) b d =
      ricciMatrix R b d := by
  have hn1 : (n : K) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show n ≠ 1 by omega))
  have hn2 : (n : K) - 2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show n ≠ 2 by omega))
  have htr : (schouten R).trace = (ricciMatrix R).trace / (2 * ((n : K) - 1)) := by
    simp only [schouten, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    field_simp [hn1, hn2]
    ring
  rw [htr]
  simp only [schouten, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  field_simp [hn1, hn2]
  ring

/-- Standard Weyl residual, with an explicitly constructed Schouten tensor. -/
noncomputable def weyl (R : Fin n → Fin n → Fin n → Fin n → K)
    (a b c d : Fin n) : K :=
  R a b c d - FKNProlongation.kulkarniNomizu 1 (schouten R) a b c d

lemma weyl_trace [CharZero K] (hn : 3 ≤ n)
    {R : Fin n → Fin n → Fin n → Fin n → K} (hR : CurvatureSymmetries R) (b d : Fin n) :
    ∑ a, weyl R a b a d = 0 := by
  have h := FKNProlongation.ricciTrace_kulkarniNomizu
    (1 : Matrix (Fin n) (Fin n) K) 1 (schouten R) (by simp)
    Matrix.isSymm_one (schouten_isSymm hR) b d
  simp [FKNProlongation.ricciTrace, Matrix.one_apply] at h
  simp only [weyl, Finset.sum_sub_distrib]
  rw [h]
  apply sub_eq_zero.mpr
  simpa only [ricciMatrix, Matrix.one_apply, mul_ite, mul_one, mul_zero] using
    (schouten_contraction hn R b d).symm


/-- The actual Gauss tensor has zero Weyl residual under the null-pair test.
All components vanish; this is stronger than standard-frame sectional vanishing. -/
theorem weyl_gauss_zero_of_null_pair_vanishing [CharZero K] (hn : 4 ≤ n)
    (i : K) (hi : i ^ 2 = -1)
    (H : (Matrix (Fin n) (Fin n) K) →ₗ[K] (Matrix (Fin n) (Fin n) K) →ₗ[K] K)
    (hs : ∀ M N, H M N = H N M) (hH : NullPairVanishing H) :
    weyl (FKNProlongation.gaussTensor (fun M N ↦ H M N)) = 0 := by
  let R := FKNProlongation.gaussTensor (fun M N ↦ H M N)
  have hR : CurvatureSymmetries R := gauss_symmetries H hs
  have hW : CurvatureSymmetries (weyl R) :=
    hR.sub (kulkarni_symmetries (schouten R) (schouten_isSymm hR))
  have hsign := gauss_null_sign_identities H hs hH i hi
  have hb : ∀ a b c d, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      weyl R a c a c - weyl R a d a d - weyl R b c b c + weyl R b d b d = 0 := by
    intro a b c d hab hac had hbc hbd hcd
    have h := (hsign a b c d hab hac had hbc hbd hcd).1
    dsimp [weyl]
    simp only [FKNProlongation.kulkarniNomizu, Matrix.one_apply,
      hac, had, hbc, hbd, (Ne.symm hac), (Ne.symm had), (Ne.symm hbc), (Ne.symm hbd),
      ite_true, ite_false, one_mul, zero_mul, sub_zero]
    dsimp [R]
    linear_combination h
  have hm : ∀ a b c d, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      weyl R a c b c = weyl R a d b d := by
    intro a b c d hab hac had hbc hbd hcd
    have h := (hsign a b c d hab hac had hbc hbd hcd).2.1
    dsimp [weyl]
    simp only [FKNProlongation.kulkarniNomizu, Matrix.one_apply,
      hab, hac, had, (Ne.symm hbc), (Ne.symm hbd),
      ite_true, ite_false, one_mul, zero_mul, zero_add, sub_zero]
    exact congrArg (fun x ↦ x - schouten R a b) h
  have hz : ∀ a b c d, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      weyl R a c b d + weyl R a d b c = 0 := by
    intro a b c d hab hac had hbc hbd hcd
    have h := (hsign a b c d hab hac had hbc hbd hcd).2.2
    simpa only [weyl, FKNProlongation.kulkarniNomizu, Matrix.one_apply,
      hab, hac, had, (Ne.symm hbc), (Ne.symm hbd), hcd, (Ne.symm hcd),
      ite_false, zero_mul, zero_add, sub_zero] using h
  funext a b c d
  exact traceFree_curvature_zero_of_null_signs hn (weyl R) hW
    (weyl_trace (by omega) hR) hb hm hz a b c d

/-- Both intrinsic two-flat invariants follow from the null-pair hypothesis:
polynomial divisibility and an explicitly constructed symmetric Ricci parameter. -/
theorem twoFlat_invariants_of_null_pair_vanishing [CharZero K] (hn : 4 ≤ n)
    (i : K) (hi : i ^ 2 = -1)
    (H : (Matrix (Fin n) (Fin n) K) →ₗ[K] (Matrix (Fin n) (Fin n) K) →ₗ[K] K)
    (hs : ∀ M N, H M N = H N M) (hH : NullPairVanishing H) :
    normPolynomial (K := K) ∣ hessianQuartic H ∧
    ∃ S : Matrix (Fin n) (Fin n) K, S.IsSymm ∧
      FKNProlongation.gaussTensor (fun M N ↦ H M N) = FKNProlongation.kulkarniNomizu 1 S := by
  refine ⟨quartic_divisible_of_null_pair_vanishing (by omega) i hi H hH,
    schouten _, schouten_isSymm (gauss_symmetries H hs), ?_⟩
  have h := weyl_gauss_zero_of_null_pair_vanishing hn i hi H hs hH
  funext a b c d
  exact sub_eq_zero.mp (congrFun (congrFun (congrFun (congrFun h a) b) c) d)


/-- Canonical projection from matrices onto symmetric matrices. -/
def symmetrizeLinear [CharZero K] :
    Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K where
  toFun M := (1 / 2 : K) • (M + M.transpose)
  map_add' M N := by ext a b; simp; ring
  map_smul' t M := by ext a b; simp; ring

lemma symmetrizeLinear_isSymm [CharZero K] (M : Matrix (Fin n) (Fin n) K) :
    (symmetrizeLinear M).IsSymm := by
  ext a b
  simp only [symmetrizeLinear, LinearMap.coe_mk, AddHom.coe_mk, Matrix.smul_apply,
    Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
  ring

lemma symmetrizeLinear_eq [CharZero K] {M : Matrix (Fin n) (Fin n) K} (hM : M.IsSymm) :
    symmetrizeLinear M = M := by
  ext a b
  simp only [symmetrizeLinear, LinearMap.coe_mk, AddHom.coe_mk, Matrix.smul_apply,
    Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul, hM.apply]
  ring

/-- Canonical extension of the restriction of a bilinear form to symmetric matrices. -/
def symmetricExtension [CharZero K]
    (H : (Matrix (Fin n) (Fin n) K) →ₗ[K] (Matrix (Fin n) (Fin n) K) →ₗ[K] K) :
    (Matrix (Fin n) (Fin n) K) →ₗ[K] (Matrix (Fin n) (Fin n) K) →ₗ[K] K where
  toFun M := (H (symmetrizeLinear M)).comp symmetrizeLinear
  map_add' M N := by ext X; simp
  map_smul' t M := by ext X; simp

lemma symmetricExtension_apply [CharZero K]
    (H : (Matrix (Fin n) (Fin n) K) →ₗ[K] (Matrix (Fin n) (Fin n) K) →ₗ[K] K)
    (M N : Matrix (Fin n) (Fin n) K) :
    symmetricExtension H M N = H (symmetrizeLinear M) (symmetrizeLinear N) := rfl

/-- The intrinsic result needs symmetry only on symmetric arguments. No condition
is imposed on the irrelevant alternating-matrix directions of the supplied extension. -/
theorem twoFlat_invariants_of_null_pair_vanishing_on_symm [CharZero K] (hn : 4 ≤ n)
    (i : K) (hi : i ^ 2 = -1)
    (H : (Matrix (Fin n) (Fin n) K) →ₗ[K] (Matrix (Fin n) (Fin n) K) →ₗ[K] K)
    (hs : ∀ M N : Matrix (Fin n) (Fin n) K, M.IsSymm → N.IsSymm → H M N = H N M) (hH : NullPairVanishing H) :
    normPolynomial (K := K) ∣ hessianQuartic H ∧
    weyl (FKNProlongation.gaussTensor (fun M N ↦ H M N)) = 0 ∧
    ∃ S : Matrix (Fin n) (Fin n) K, S.IsSymm ∧
      FKNProlongation.gaussTensor (fun M N ↦ H M N) = FKNProlongation.kulkarniNomizu 1 S := by
  let E := symmetricExtension H
  have hsE : ∀ M N, E M N = E N M := by
    intro M N
    exact hs _ _ (symmetrizeLinear_isSymm M) (symmetrizeLinear_isSymm N)
  have hHE : NullPairVanishing E := by
    intro x y hx hy hxy
    simpa only [E, symmetricExtension_apply, symmetrizeLinear_eq (rankOne_isSymm x),
      symmetrizeLinear_eq (rankOne_isSymm y)] using hH x y hx hy hxy
  have hq : hessianQuartic E = hessianQuartic H := by
    apply MvPolynomial.funext
    intro x
    simp only [eval_hessianQuartic, E, symmetricExtension_apply,
      symmetrizeLinear_eq (rankOne_isSymm x)]
  have hg : FKNProlongation.gaussTensor (fun M N ↦ E M N) =
      FKNProlongation.gaussTensor (fun M N ↦ H M N) := by
    have hsP (a b : Fin n) : (FKNProlongation.symPair (K := K) a b).IsSymm := by
      rw [← symProduct_basis a b]
      exact symProduct_isSymm _ _
    funext a b c d
    simp only [FKNProlongation.gaussTensor, E, symmetricExtension_apply,
      symmetrizeLinear_eq (hsP a c), symmetrizeLinear_eq (hsP b d),
      symmetrizeLinear_eq (hsP a d), symmetrizeLinear_eq (hsP b c)]
  have hInv := twoFlat_invariants_of_null_pair_vanishing hn i hi E hsE hHE
  have hW := weyl_gauss_zero_of_null_pair_vanishing hn i hi E hsE hHE
  refine ⟨?_, ?_, ?_⟩
  · simpa only [hq] using hInv.1
  · simpa only [hg] using hW
  · simpa only [hg] using hInv.2

end IntegrableSystems.HeavenlyLattice.FKNNullPairToTwoFlat
