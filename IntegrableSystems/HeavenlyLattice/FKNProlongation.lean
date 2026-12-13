module

public import Mathlib

/-!
# Algebraic prolongations of the FKN quadratic symbol

The Gauss contraction identifies the symmetric parameter of the quadratic symbol.
The first prolongation on trace-free symmetric matrices is the trace cubic, and
its second prolongation vanishes. All statements are over characteristic-zero fields.
The coordinate arguments use symmetric matrix units and trace-free diagonals,
as in Lemma 3 of `docs/research/rounds/fkn5d-m2a1-theorems-abc/draft-1.md`.
-/

@[expose] public section

open scoped BigOperators
open Matrix Finset

namespace IntegrableSystems.HeavenlyLattice.FKNProlongation

variable {K : Type*} [Field K] [CharZero K] {n : ℕ}
/-- Kulkarni–Nomizu product of two symmetric forms, in coordinates. -/
def kulkarniNomizu (G S : Matrix (Fin n) (Fin n) K) (a b c d : Fin n) : K :=
  G a c * S b d + G b d * S a c - G a d * S b c - G b c * S a d
/-- Contraction in the first and third tensor slots against an inverse metric. -/
def ricciTrace (Ginv : Matrix (Fin n) (Fin n) K)
    (R : Fin n → Fin n → Fin n → Fin n → K) (b d : Fin n) : K :=
  ∑ a, ∑ c, Ginv a c * R a b c d
omit [CharZero K] in
lemma ricciTrace_kulkarniNomizu (G Ginv S : Matrix (Fin n) (Fin n) K)
    (h : G * Ginv = 1) (hG : G.IsSymm) (hS : S.IsSymm) (b d : Fin n) :
    ricciTrace Ginv (kulkarniNomizu G S) b d =
      ((n : K) - 2) * S b d + (Ginv * S).trace * G b d := by
  have h' : Ginv * G = 1 := mul_eq_one_comm.mp h
  have t : (∑ a, ∑ c, Ginv a c * G a c) = (n : K) := by
    have := congrArg Matrix.trace h'
    simpa [Matrix.trace, Matrix.mul_apply, hG.apply] using this
  have hi : Ginv.IsSymm := Matrix.inv_eq_right_inv h ▸ hG.inv
  have u : (∑ a, ∑ c, Ginv a c * S a c) = (Ginv * S).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, hS.apply]
  have v : (∑ a, ∑ c, Ginv a c * G a d * S b c) = S b d := by
    calc
      _ = ∑ c, (∑ a, Ginv c a * G a d) * S b c := by
        rw [Finset.sum_comm]
        congr 1; ext c
        rw [Finset.sum_mul]
        congr 1; ext a
        rw [hi.apply c a]
      _ = S b d := by
        change ∑ c, (Ginv * G) c d * S b c = _
        rw [h']
        simp [Matrix.one_apply]
  have w : (∑ a, ∑ c, Ginv a c * G b c * S a d) = S b d := by
    calc
      _ = ∑ a, (∑ c, G b c * Ginv c a) * S a d := by
        congr 1; ext a
        rw [Finset.sum_mul]
        congr 1; ext c
        rw [hi.apply a c]
        ring
      _ = S b d := by
        change ∑ a, (G * Ginv) b a * S a d = _
        rw [h]
        simp [Matrix.one_apply]
  unfold ricciTrace kulkarniNomizu
  simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have t' : (∑ a, ∑ c, Ginv a c * (G a c * S b d)) = (n : K) * S b d := by
    simp_rw [← mul_assoc, ← Finset.sum_mul]
    rw [t]
  have u' : (∑ a, ∑ c, Ginv a c * (G b d * S a c)) = (Ginv * S).trace * G b d := by
    calc
      _ = (∑ a, ∑ c, Ginv a c * S a c) * G b d := by
        simp_rw [Finset.sum_mul]
        congr 1; ext a; congr 1; ext c; ring
      _ = _ := by rw [u]
  rw [t', u']
  have v' : (∑ a, ∑ c, Ginv a c * (G a d * S b c)) = S b d := by
    simpa only [mul_assoc] using v
  have w' : (∑ a, ∑ c, Ginv a c * (G b c * S a d)) = S b d := by
    simpa only [mul_assoc] using w
  rw [v', w']
  ring
lemma kulkarniNomizu_eq_zero_iff (hn : 3 ≤ n) (G Ginv S : Matrix (Fin n) (Fin n) K)
    (h : G * Ginv = 1) (hG : G.IsSymm) (hS : S.IsSymm) :
    kulkarniNomizu G S = 0 ↔ S = 0 := by
  constructor
  · intro hz
    have e (b d : Fin n) : ((n : K) - 2) * S b d +
        (Ginv * S).trace * G b d = 0 := by
      rw [← ricciTrace_kulkarniNomizu G Ginv S h hG hS b d, hz]
      simp [ricciTrace]
    have t : (∑ a, ∑ c, Ginv a c * G a c) = (n : K) := by
      have := congrArg Matrix.trace (mul_eq_one_comm.mp h)
      simpa [Matrix.trace, Matrix.mul_apply, hG.apply] using this
    have u : (∑ a, ∑ c, Ginv a c * S a c) = (Ginv * S).trace := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, hS.apply]
    have z : (∑ a, ∑ c, Ginv a c *
        (((n : K) - 2) * S a c + (Ginv * S).trace * G a c)) = 0 := by
      simp_rw [e, mul_zero, Finset.sum_const_zero]
    have z' : (((n : K) - 2) + (n : K)) * (Ginv * S).trace = 0 := by
      calc
        _ = ((n : K) - 2) * (∑ a, ∑ c, Ginv a c * S a c) +
            (Ginv * S).trace * (∑ a, ∑ c, Ginv a c * G a c) := by rw [t, u]; ring
        _ = _ := by
          simp_rw [Finset.mul_sum, mul_add, Finset.sum_add_distrib]
          congr 1 <;> apply Finset.sum_congr rfl <;> intro a ha <;>
            apply Finset.sum_congr rfl <;> intro c hc <;> ring
        _ = 0 := z
    have hnz : ((n : K) - 2) + (n : K) ≠ 0 := by
      have hn1 : (n : K) - 1 ≠ 0 :=
        sub_ne_zero.mpr (by exact_mod_cast (show n ≠ 1 by omega))
      have : (2 : K) * ((n : K) - 1) ≠ 0 := mul_ne_zero (by norm_num) hn1
      convert this using 1; ring
    have tr : (Ginv * S).trace = 0 := (mul_eq_zero.mp z').resolve_left hnz
    ext b d
    have := e b d
    rw [tr, zero_mul, add_zero] at this
    have hn2 : (n : K) - 2 ≠ 0 := by
      exact sub_ne_zero.mpr (by exact_mod_cast (show n ≠ 2 by omega))
    exact (mul_eq_zero.mp this).resolve_left hn2
  · rintro rfl
    funext a b c d
    simp [kulkarniNomizu]
/-- The symmetric product of two coordinate vectors. -/
def symPair (a b : Fin n) : Matrix (Fin n) (Fin n) K :=
  (1 / 2 : K) • (Matrix.single a b 1 + Matrix.single b a 1)
/-- The Gauss tensor of a bilinear Hessian on symmetric matrices. -/
def gaussTensor (H : Matrix (Fin n) (Fin n) K → Matrix (Fin n) (Fin n) K → K)
    (a b c d : Fin n) : K :=
  H (symPair a c) (symPair b d) - H (symPair a d) (symPair b c)
/-- Bilinear Hessian of `U ↦ trace (G * U) * trace (B * U)`. -/
def gaugeHessian (G B : Matrix (Fin n) (Fin n) K)
    (M N : Matrix (Fin n) (Fin n) K) : K :=
  (G * M).trace * (B * N).trace + (G * N).trace * (B * M).trace
/-- Bilinear Hessian of `U ↦ trace (G * U * S * U)`. -/
def ricciHessian (G S : Matrix (Fin n) (Fin n) K)
    (M N : Matrix (Fin n) (Fin n) K) : K :=
  (G * M * S * N + G * N * S * M).trace
private lemma trace_mul_symPair (G : Matrix (Fin n) (Fin n) K) (hG : G.IsSymm) (a b : Fin n) :
    (G * symPair a b).trace = G a b := by
  simp [symPair, Matrix.mul_add, Matrix.trace_mul_single, hG.apply]
  ring
lemma gauss_gauge (G B : Matrix (Fin n) (Fin n) K) (hG : G.IsSymm) (hB : B.IsSymm) :
    gaussTensor (gaugeHessian G B) = kulkarniNomizu G B := by
  funext a b c d
  simp only [gaussTensor, gaugeHessian, trace_mul_symPair G hG,
    trace_mul_symPair B hB, kulkarniNomizu]
  ring
omit [CharZero K] in
private lemma trace_four_single (G S : Matrix (Fin n) (Fin n) K) (a b c d : Fin n) :
    (G * Matrix.single a b 1 * S * Matrix.single c d 1).trace = G d a * S b c := by
  calc
    _ = (G * (Matrix.single a b 1 * S * Matrix.single c d 1)).trace := by
      simp only [Matrix.mul_assoc]
    _ = _ := by simp [Matrix.single_mul_mul_single, Matrix.trace_mul_single, mul_comm]
lemma gauss_ricci (G S : Matrix (Fin n) (Fin n) K) (hG : G.IsSymm) (hS : S.IsSymm) :
    gaussTensor (ricciHessian G S) = -(1 / 2 : K) • kulkarniNomizu G S := by
  funext a b c d
  simp only [gaussTensor, ricciHessian, symPair, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, Matrix.trace_smul,
    trace_four_single, Pi.smul_apply, smul_eq_mul, kulkarniNomizu]
  simp only [hG.apply, hS.apply]
  ring

/-- Symmetric matrices with vanishing trace. -/
def IsTraceFreeSymm (X : Matrix (Fin n) (Fin n) K) : Prop := X.IsSymm ∧ X.trace = 0
local notation "M" => Matrix (Fin n) (Fin n) K

/-- The scalar-annihilator form of symmetry of a first prolongation. -/
def FirstCondition (B : M → M) : Prop :=
  ∀ X Z, IsTraceFreeSymm X → IsTraceFreeSymm Z →
    ∃ c : K, X * B Z + B Z * X - Z * B X - B X * Z = c • (1 : M)

private def ff (i j : Fin n) : M := Matrix.single i j 1 + Matrix.single j i 1

private def dd (i j : Fin n) : Fin n → K :=
  fun a ↦ (if a = i then 1 else 0) - (if a = j then 1 else 0)

omit [CharZero K] in
private lemma diag_tf (x : Fin n → K) (hx : ∑ a, x a = 0) :
    IsTraceFreeSymm (diagonal x) := by
  exact ⟨Matrix.isSymm_diagonal x, by simpa using hx⟩

omit [CharZero K] in
private lemma ff_tf {i j : Fin n} (hij : i ≠ j) : IsTraceFreeSymm (ff (K := K) i j) := by
  constructor
  · unfold ff Matrix.IsSymm
    simp [transpose_add, transpose_single, add_comm]
  · simp [ff, trace_add, trace_single_eq_of_ne, hij, hij.symm]

omit [CharZero K] in
private lemma dd_sum {i j : Fin n} (_hij : i ≠ j) : ∑ a, dd (K := K) i j a = 0 := by
  classical
  simp [dd, Finset.sum_sub_distrib]

omit [CharZero K] in
private lemma single_left (X : M) (i j a b : Fin n) :
    (Matrix.single i j (1 : K) * X) a b = if a = i then X j b else 0 := by
  by_cases h : a = i
  · subst a; simp [single_mul_apply_same]
  · simp [single_mul_apply_of_ne, h]

omit [CharZero K] in
private lemma single_right (X : M) (i j a b : Fin n) :
    (X * Matrix.single i j (1 : K)) a b = if b = j then X a i else 0 := by
  by_cases h : b = j
  · subst b; simp [mul_single_apply_same]
  · simp [mul_single_apply_of_ne, h]

omit [CharZero K] in
private lemma ff_mul (X : M) (i j a b : Fin n) :
    (ff (K := K) i j * X) a b = (if a = i then X j b else 0) +
      (if a = j then X i b else 0) := by
  simp only [ff, add_mul, Matrix.add_apply, single_left]

omit [CharZero K] in
private lemma mul_ff (X : M) (i j a b : Fin n) :
    (X * ff (K := K) i j) a b = (if b = j then X a i else 0) +
      (if b = i then X a j else 0) := by
  simp only [ff, mul_add, Matrix.add_apply, single_right]

omit [CharZero K] in
private lemma diag_ff_entry {B : M → M} (hB : FirstCondition B)
    (x : Fin n → K) (hx : ∑ a, x a = 0) {i j k : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    B (diagonal x) j k = (x i + x k) * B (ff i j) i k := by
  obtain ⟨c, hc⟩ := hB _ _ (diag_tf x hx) (ff_tf hij)
  have h := congrArg (fun A : M ↦ A i k) hc
  simp [Matrix.add_apply, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    ff_mul, mul_ff, hij, hik, hik.symm, hjk.symm,
    Matrix.smul_apply] at h
  linear_combination -h
private lemma exists_fourth (hn : 4 ≤ n) (i j k : Fin n) :
    ∃ l : Fin n, l ≠ i ∧ l ≠ j ∧ l ≠ k := by
  have hc : ({i,j,k} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
    have : ({i,j,k} : Finset (Fin n)).card ≤ 3 := by
      have h₂ : ({j,k} : Finset (Fin n)).card ≤ 2 := by
        simpa using Finset.card_insert_le j ({k} : Finset (Fin n))
      have h₃ := Finset.card_insert_le i ({j,k} : Finset (Fin n))
      omega
    simpa using lt_of_le_of_lt this (show 3 < n by omega)
  obtain ⟨l, _, hl⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  exact ⟨l, by simpa using hl⟩

omit [CharZero K] in
private lemma diagonal_image_offdiag {B : M → M} (hn : 4 ≤ n) (hB : FirstCondition B)
    (x : Fin n → K) (hx : ∑ a, x a = 0) {j k : Fin n} (hjk : j ≠ k) :
    B (diagonal x) j k = 0 := by
  classical
  -- Two indices outside the pair are exactly where dimension four is needed.
  obtain ⟨i, hij, hik⟩ := Fin.exists_ne_and_ne_of_two_lt j k (by omega)
  obtain ⟨l, hli, hlj, hlk⟩ := exists_fourth hn i j k
  have h₁ := diag_ff_entry hB (dd i j) (dd_sum hij) hij hik hjk
  have h₂ := diag_ff_entry hB (dd i j) (dd_sum hij) hlj hlk hjk
  have hz : B (ff i j) i k = 0 := by
    simp [dd, hij, hik.symm, hjk.symm, hli, hlj] at h₁ h₂
    linear_combination h₂ - h₁
  rw [diag_ff_entry hB x hx hij hik hjk, hz, mul_zero]

omit [CharZero K] in
private lemma diag_ff_all {B : M → M} (hB : FirstCondition B)
    (x : Fin n → K) (hx : ∑ a, x a = 0) {i j : Fin n} (hij : i ≠ j) :
    ∃ c : K, ∀ a b,
      (x a + x b) * B (ff i j) a b -
      ((if a = i then B (diagonal x) j b else 0) +
       (if a = j then B (diagonal x) i b else 0)) -
      ((if b = j then B (diagonal x) a i else 0) +
       (if b = i then B (diagonal x) a j else 0)) =
      if a = b then c else 0 := by
  obtain ⟨c, hc⟩ := hB _ _ (diag_tf x hx) (ff_tf hij)
  refine ⟨c, fun a b ↦ ?_⟩
  have h := congrArg (fun A : M ↦ A a b) hc
  simpa [Matrix.add_apply, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    ff_mul, mul_ff, Matrix.smul_apply, Matrix.one_apply, mul_add, add_mul,
    mul_comm, mul_left_comm, mul_assoc] using h

private lemma ff_image_diag {B : M → M} (hn : 4 ≤ n) (hB : FirstCondition B)
    {i j : Fin n} (hij : i ≠ j) (a : Fin n) : B (ff i j) a a = 0 := by
  classical
  obtain ⟨k, hka, _⟩ := Fin.exists_ne_and_ne_of_two_lt a a (by omega)
  obtain ⟨r, hra, hrk⟩ := Fin.exists_ne_and_ne_of_two_lt a k (by omega)
  let x := dd (K := K) a k
  have hx := dd_sum (K := K) hka.symm
  obtain ⟨c, hc⟩ := diag_ff_all hB x hx hij
  have hd : ∀ {a b}, a ≠ b → B (diagonal x) a b = 0 :=
    fun {_ _} h ↦ diagonal_image_offdiag hn hB x hx h
  have ha := hc a a
  have hr := hc r r
  have hz : c = 0 := by
    have hrx : x r = 0 := by simp [x, dd, hra, hrk]
    rw [hrx] at hr
    split_ifs at hr <;> grind
  have haa : x a = 1 := by simp [x, dd, hka.symm]
  rw [haa, hz] at ha
  have hz₁ : (if a = i then B (diagonal x) j a else 0) = 0 := by
    split_ifs with h
    · subst a; exact hd hij.symm
    · rfl
  have hz₂ : (if a = j then B (diagonal x) i a else 0) = 0 := by
    split_ifs with h
    · subst a; exact hd hij
    · rfl
  rw [hz₁, hz₂] at ha
  split_ifs at ha <;> simp_all

omit [CharZero K] in
private lemma ff_image_offdiag {B : M → M} (hn : 4 ≤ n) (hB : FirstCondition B)
    {i j a b : Fin n} (hij : i ≠ j) (hab : a ≠ b)
    (h₁ : ¬ (a = i ∧ b = j)) (h₂ : ¬ (a = j ∧ b = i)) :
    B (ff i j) a b = 0 := by
  classical
  obtain ⟨k, hka, hkb⟩ := Fin.exists_ne_and_ne_of_two_lt a b (by omega)
  let x := dd (K := K) a k
  have hx := dd_sum (K := K) hka.symm
  obtain ⟨c, hc⟩ := diag_ff_all hB x hx hij
  have hd : ∀ {a b}, a ≠ b → B (diagonal x) a b = 0 :=
    fun {_ _} h ↦ diagonal_image_offdiag hn hB x hx h
  have h := hc a b
  have ha : x a = 1 := by simp [x, dd, hka.symm]
  have hb : x b = 0 := by simp [x, dd, hab.symm, hkb.symm]
  rw [ha, hb] at h
  simp only [add_zero, one_mul, ite_eq_right hab] at h
  split_ifs at h <;> grind

private lemma ff_image {B : M → M} (hn : 4 ≤ n) (hB : FirstCondition B)
    (hs : ∀ X, IsTraceFreeSymm X → (B X).IsSymm)
    {i j : Fin n} (hij : i ≠ j) :
    B (ff i j) = B (ff i j) i j • ff i j := by
  have hsym := hs _ (ff_tf hij)
  ext a b
  by_cases hab : a = b
  · subst b
    rw [ff_image_diag hn hB hij]
    simp only [Matrix.smul_apply, smul_eq_mul, ff, Matrix.add_apply, single_apply]
    split_ifs <;> simp_all
  · by_cases h₁ : a = i ∧ b = j
    · obtain ⟨rfl,rfl⟩ := h₁; simp [ff, hij.symm]
    · by_cases h₂ : a = j ∧ b = i
      · obtain ⟨rfl,rfl⟩ := h₂
        simpa [ff, Matrix.single_apply, hij] using hsym.apply _ _
      · rw [ff_image_offdiag hn hB hij hab h₁ h₂]
        simp only [Matrix.smul_apply, smul_eq_mul, ff, Matrix.add_apply, single_apply]
        split_ifs <;> simp_all

omit [CharZero K] in
private lemma ff_swap (i j : Fin n) : ff (K := K) i j = ff j i := by simp [ff, add_comm]

omit [CharZero K] in
private lemma coeff_swap {B : M → M} (hs : ∀ X, IsTraceFreeSymm X → (B X).IsSymm)
    {i j : Fin n} (hij : i ≠ j) : B (ff i j) i j = B (ff j i) j i := by
  rw [ff_swap j i]
  exact (hs _ (ff_tf hij)).apply _ _

omit [CharZero K] in
private lemma ff_apply (i j a b : Fin n) : ff (K := K) i j a b =
    (if a = i ∧ b = j then 1 else 0) + (if a = j ∧ b = i then 1 else 0) := by
  simp [ff, single_apply, eq_comm]

private lemma coeff_adjacent {B : M → M} (hn : 4 ≤ n) (hB : FirstCondition B)
    (hs : ∀ X, IsTraceFreeSymm X → (B X).IsSymm)
    {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    B (ff i j) i j = B (ff j k) j k := by
  obtain ⟨c, hc⟩ := hB _ _ (ff_tf hij) (ff_tf hjk)
  rw [ff_image hn hB hs hij, ff_image hn hB hs hjk] at hc
  simp only [Matrix.mul_smul, Matrix.smul_mul] at hc
  have h := congrArg (fun A : M ↦ A i k) hc
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    ff_mul, ff_apply, Matrix.one_apply] at h
  simp [hij, hik, hjk, hjk.symm] at h
  linear_combination -h

private lemma coeff_row {B : M → M} (hn : 4 ≤ n) (hB : FirstCondition B)
    (hs : ∀ X, IsTraceFreeSymm X → (B X).IsSymm)
    {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) :
    B (ff i j) i j = B (ff i k) i k := by
  by_cases hjk : j = k
  · subst k; rfl
  · rw [coeff_swap hs hij]
    exact coeff_adjacent hn hB hs hij.symm hjk hik

private lemma ff_image_common {B : M → M} (hn : 4 ≤ n) (hB : FirstCondition B)
    (hs : ∀ X, IsTraceFreeSymm X → (B X).IsSymm) :
    ∃ b : K, ∀ i j, i ≠ j → B (ff i j) = b • ff i j := by
  let p : Fin n := ⟨0, by omega⟩
  let q : Fin n := ⟨1, by omega⟩
  have hpq : p ≠ q := by simp [p,q]
  refine ⟨B (ff p q) p q, fun i j hij ↦ ?_⟩
  rw [ff_image hn hB hs hij]
  suffices B (ff i j) i j = B (ff p q) p q by rw [this]
  by_cases hi : i = p
  · subst i; exact coeff_row hn hB hs hij hpq
  · by_cases hj : j = p
    · subst j
      rw [coeff_swap hs hij]
      exact coeff_row hn hB hs hij.symm hpq
    · rw [coeff_row hn hB hs hij hi, coeff_swap hs hi]
      exact coeff_row hn hB hs (Ne.symm hi) hpq

private lemma anticommutator_scalar_eq_zero (hn : 4 ≤ n) (C : M)
    (hC : ∀ i j : Fin n, i ≠ j → ∃ c : K,
      ff i j * C + C * ff i j = c • (1 : M)) : C = 0 := by
  have hoff : ∀ j k : Fin n, j ≠ k → C j k = 0 := by
    intro j k hjk
    obtain ⟨i, hij, hik⟩ := Fin.exists_ne_and_ne_of_two_lt j k (by omega)
    obtain ⟨c, hc⟩ := hC i j hij
    have e := congrArg (fun A : M ↦ A i k) hc
    simpa [Matrix.add_apply, ff_mul, mul_ff, hij, hik, hik.symm, hjk.symm,
      Matrix.smul_apply, Matrix.one_apply] using e
  have hdiag : ∀ i j : Fin n, i ≠ j → C i i + C j j = 0 := by
    intro i j hij
    obtain ⟨c, hc⟩ := hC i j hij
    have e := congrArg (fun A : M ↦ A i j) hc
    simpa [Matrix.add_apply, ff_mul, mul_ff, hij, hij.symm,
      Matrix.smul_apply, Matrix.one_apply, add_comm] using e
  ext i j
  by_cases hij : i = j
  · subst j
    obtain ⟨j, hji, _⟩ := Fin.exists_ne_and_ne_of_two_lt i i (by omega)
    obtain ⟨k, hki, hkj⟩ := Fin.exists_ne_and_ne_of_two_lt i j (by omega)
    have e₁ := hdiag i j hji.symm
    have e₂ := hdiag i k hki.symm
    have e₃ := hdiag j k hkj.symm
    dsimp
    linear_combination (e₁ + e₂ - e₃) / 2
  · exact hoff i j hij
/-- For every dimension at least four, the first prolongation consists of scalar multiples. -/
theorem firstProlongation_eq_smul (hn : 4 ≤ n) (B : M →ₗ[K] M)
    (hs : ∀ X, IsTraceFreeSymm X → (B X).IsSymm) (hB : FirstCondition B) :
    ∃ b : K, ∀ X, IsTraceFreeSymm X → B X = b • X := by
  obtain ⟨b, hb⟩ := ff_image_common hn hB hs
  refine ⟨b, fun X hX ↦ ?_⟩
  apply sub_eq_zero.mp
  apply anticommutator_scalar_eq_zero hn
  intro i j hij
  obtain ⟨c, hc⟩ := hB X _ hX (ff_tf hij)
  rw [hb i j hij] at hc
  refine ⟨-c, ?_⟩
  calc
    _ = -(X * (b • ff i j) + (b • ff i j) * X - ff i j * B X - B X * ff i j) := by
      simp only [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul]
      module
    _ = _ := by rw [hc]; simp

omit [CharZero K] in
/-- Scalar multiplication satisfies the prolongation condition with scalar remainder zero. -/
theorem smul_in_firstProlongation (b : K) : FirstCondition (fun X : M ↦ b • X) := by
  intro X Z _ _
  refine ⟨0, ?_⟩
  simp only [Matrix.mul_smul, Matrix.smul_mul, zero_smul]
  module

/-- Polarization of the trace cubic, with its unnormalized Jordan product. -/
def traceCubePolar (X Y Z : Matrix (Fin n) (Fin n) K) : K :=
  (Z * (X * Y + Y * X)).trace
private def diagonalUnit (i j : Fin n) : Matrix (Fin n) (Fin n) K :=
  single i i 1 - single j j 1
omit [CharZero K] in
private lemma diagonalUnit_tf (i j : Fin n) : IsTraceFreeSymm (diagonalUnit (K := K) i j) := by
  constructor
  · ext a b
    simp [diagonalUnit, transpose_apply, single, and_comm]
  · simp [diagonalUnit, trace_sub]
omit [CharZero K] in
private lemma polar_ff_dd (Z : Matrix (Fin n) (Fin n) K) (hZ : Z.IsSymm)
    (i j k : Fin n) (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) :
    traceCubePolar (ff i j) (diagonalUnit i k) Z = 2 * Z i j := by
  simp [traceCubePolar, ff, diagonalUnit, mul_add, add_mul, mul_sub, sub_mul,
    hij, hij.symm, hki, hki.symm,
    hkj, hkj.symm, trace_add, trace_mul_single]
  rw [hZ.apply]
  ring
omit [CharZero K] in
private lemma polar_ff_ff (Z : Matrix (Fin n) (Fin n) K)
    (i j : Fin n) (hij : i ≠ j) :
    traceCubePolar (ff i j) (ff i j) Z = 2 * (Z i i + Z j j) := by
  simp [traceCubePolar, ff, mul_add, add_mul,
    hij, hij.symm,
    trace_add, trace_mul_single]
  ring
/-- The trace cubic detects every nonzero trace-free symmetric matrix. -/
theorem traceCubePolar_nondegenerate (hn : 4 ≤ n)
    (Z : Matrix (Fin n) (Fin n) K) (hZ : IsTraceFreeSymm Z) (h0 : Z ≠ 0) :
    ∃ X Y, IsTraceFreeSymm X ∧ IsTraceFreeSymm Y ∧ traceCubePolar X Y Z ≠ 0 := by
  by_contra! h
  have hoff : ∀ i j, i ≠ j → Z i j = 0 := by
    intro i j hij
    obtain ⟨k, hki, hkj⟩ := Fin.exists_ne_and_ne_of_two_lt i j (by omega)
    have e := h (ff i j) (diagonalUnit i k) (ff_tf hij) (diagonalUnit_tf i k)
    rw [polar_ff_dd Z hZ.1 i j k hij hki hkj] at e
    exact (mul_eq_zero.mp e).resolve_left (by norm_num)
  have hd : ∀ i j, i ≠ j → Z i i + Z j j = 0 := by
    intro i j hij
    have e := h (ff i j) (ff i j) (ff_tf hij) (ff_tf hij)
    rw [polar_ff_ff Z i j hij] at e
    exact (mul_eq_zero.mp e).resolve_left (by norm_num)
  apply h0
  ext i j
  by_cases hij : i = j
  · subst j
    obtain ⟨j, hji⟩ : ∃ j : Fin n, j ≠ i := by
      obtain ⟨j, hji, _⟩ := Fin.exists_ne_and_ne_of_two_lt i i (by omega)
      exact ⟨j, hji⟩
    obtain ⟨k, hki, hkj⟩ := Fin.exists_ne_and_ne_of_two_lt i j (by omega)
    have e₁ := hd i j hji.symm
    have e₂ := hd i k hki.symm
    have e₃ := hd j k hkj.symm
    dsimp
    linear_combination (e₁ + e₂ - e₃) / 2
  · exact hoff i j hij
/-- Symmetry in the fourth slot forces the second prolongation to vanish. -/
theorem secondProlongation_eq_zero (hn : 4 ≤ n)
    (ℓ : Matrix (Fin n) (Fin n) K →ₗ[K] K)
    (hs : ∀ W X Y Z, IsTraceFreeSymm W → IsTraceFreeSymm X →
      IsTraceFreeSymm Y → IsTraceFreeSymm Z →
      ℓ W * traceCubePolar X Y Z = ℓ Z * traceCubePolar X Y W) :
    ∀ W, IsTraceFreeSymm W → ℓ W = 0 := by
  intro W hW
  by_contra hW0
  have hker : ∀ Z, IsTraceFreeSymm Z → ℓ Z = 0 → Z = 0 := by
    intro Z hZ he
    by_contra hZ0
    obtain ⟨X, Y, hX, hY, hT⟩ := traceCubePolar_nondegenerate hn Z hZ hZ0
    have e := hs W X Y Z hW hX hY hZ
    rw [he, zero_mul] at e
    exact hT ((mul_eq_zero.mp e).resolve_left hW0)
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j, Fin.ext_iff]
  have hF := ff_tf (K := K) hij
  have hD := diagonalUnit_tf (K := K) i j
  let A : Matrix (Fin n) (Fin n) K := ℓ (diagonalUnit i j) • ff i j - ℓ (ff i j) • diagonalUnit i j
  have hA : IsTraceFreeSymm A := by
    refine ⟨(hF.1.smul _).sub (hD.1.smul _), ?_⟩
    simp [A, trace_sub, trace_smul, hF.2, hD.2]
  have hℓA : ℓ A = 0 := by simp [A, mul_comm]
  have hA0 := hker A hA hℓA
  have hℓD : ℓ (diagonalUnit i j) = 0 := by
    have e := congrArg (fun A' ↦ A' i j) hA0
    simpa [A, ff, diagonalUnit, single, hij, hij.symm] using e
  have hD0 := hker (diagonalUnit i j) hD hℓD
  have e := congrArg (fun A' ↦ A' i i) hD0
  simp [diagonalUnit, single, hij.symm] at e

end IntegrableSystems.HeavenlyLattice.FKNProlongation
