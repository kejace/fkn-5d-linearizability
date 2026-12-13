module

public import Mathlib

@[expose] public section

/-!
# Algebraic third-jet obstruction for the determinant orbit

The finite sectional argument of Draft 1, Lemma 4, and the explicit cubic tensor
of Lemma 5 work in every dimension at least four. We also record the two-sheet
polynomial example and the prime multiplicity argument of Lemma 6. These are
algebraic statements: analytic jet realization and geometric covariance are
separate obligations.
-/

namespace IntegrableSystems.HeavenlyLattice.FKNThirdJetObstruction

open scoped BigOperators
open Finset Matrix

section Sectional

variable {K : Type*} [Field K] {n : ℕ}

/-- The metric product, with the convention used in the draft. -/
def kulkarniNomizu (G S : Matrix (Fin n) (Fin n) K)
    (a b c d : Fin n) : K :=
  G a c * S b d + G b d * S a c - G a d * S b c - G b c * S a d

/-- Four distinct orthonormal directions obey the Ricci-type sectional identity.
Symmetry of `S` is unnecessary for this particular identity. -/
theorem ricciType_sectional_balance
    (R : Fin n → Fin n → Fin n → Fin n → K)
    (S : Matrix (Fin n) (Fin n) K)
    (hR : ∀ a b c d, R a b c d = kulkarniNomizu 1 S a b c d)
    (i j k l : Fin n) (hij : i ≠ j) (hik : i ≠ k) (_hil : i ≠ l)
    (_hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    R i j i j + R k l k l = R i k i k + R j l j l := by
  simp only [hR, kulkarniNomizu, Matrix.one_apply, hij, hik, hjl, hkl,
    Ne.symm hij, Ne.symm hik, Ne.symm hjl, Ne.symm hkl, ite_false, ite_true,
    one_mul, zero_mul, sub_zero]
  ring

/-- Equation (8), symmetry, and zero row traces force all sectional entries to vanish. -/
theorem sectional_zero_of_balance [CharZero K] (hn : 4 ≤ n) (A : Fin n → Fin n → K)
    (hs : ∀ i j, A i j = A j i) (hd : ∀ i, A i i = 0)
    (ht : ∀ i, ∑ j, A i j = 0)
    (hb : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      A i k - A i l - A j k + A j l = 0) :
    ∀ i j, A i j = 0 := by
  have rows : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → A i k = A j k := by
    intro i j k hij hik hjk
    let s := (univ.erase i).erase j
    have hjmem : j ∈ univ.erase i := by simp [hij.symm]
    have hsum : ∑ t ∈ s, (A i t - A j t) = 0 := by
      have h := Finset.sum_erase_add (univ.erase i) (fun t => A i t - A j t) hjmem
      have h' := Finset.sum_erase_add univ (fun t => A i t - A j t) (mem_univ i)
      have ht' : (∑ t, (A i t - A j t)) = 0 := by
        rw [sum_sub_distrib, ht i, ht j, sub_self]
      rw [ht'] at h'
      dsimp [s]
      rw [hd i, hs j i] at h'
      rw [hd j] at h
      linear_combination h' + h
    have heq : ∑ t ∈ s, (A i t - A j t) = (n - 2 : ℕ) • (A i k - A j k) := by
      have hc : s.card = n - 2 := by
        simp [s, card_erase_of_mem hjmem, Nat.sub_sub]
      rw [← hc, ← sum_const]
      apply sum_congr rfl
      intro t hts
      have hti : t ≠ i := (mem_erase.mp (mem_erase.mp hts).2).1
      have htj : t ≠ j := (mem_erase.mp hts).1
      by_cases hkt : k = t
      · subst t; rfl
      · linear_combination -hb i j k t hij hik hti.symm hjk htj.symm hkt
    rw [heq, nsmul_eq_mul] at hsum
    have hc : ((n - 2 : ℕ) : K) ≠ 0 := by exact_mod_cast (show n - 2 ≠ 0 by omega)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsum).resolve_left hc)
  intro i j
  by_cases hij : i = j
  · subst j; exact hd i
  have heq : ∑ t ∈ univ.erase i, A i t = (n - 1 : ℕ) • A i j := by
    have hc : (univ.erase i).card = n - 1 := by simp
    rw [← hc, ← sum_const]
    apply sum_congr rfl
    intro t hts
    have hti : t ≠ i := (mem_erase.mp hts).1
    by_cases htj : t = j
    · subst t; rfl
    · rw [hs i t, hs i j]
      exact rows t j i htj hti (Ne.symm hij)
  have hsum := Finset.sum_erase_add univ (A i) (mem_univ i)
  rw [heq, hd i, ht i, add_zero, nsmul_eq_mul] at hsum
  have hc : ((n - 1 : ℕ) : K) ≠ 0 := by exact_mod_cast (show n - 1 ≠ 0 by omega)
  exact (mul_eq_zero.mp hsum).resolve_left hc

end Sectional

section Witness

variable {K : Type*} [Field K]

/-- The cubic with `T₀₀₀ = 1`, `T₀₁₁ = T₁₀₁ = T₁₁₀ = -1`, and no other entries. -/
def witnessT (n : ℕ) (a b c : Fin n) : K :=
  if a.val = 0 ∧ b.val = 0 ∧ c.val = 0 then 1
  else if (a.val = 0 ∧ b.val = 1 ∧ c.val = 1) ∨
      (a.val = 1 ∧ b.val = 0 ∧ c.val = 1) ∨
      (a.val = 1 ∧ b.val = 1 ∧ c.val = 0) then -1 else 0

/-- Invariance under the two adjacent transpositions, which generate all permutations. -/
theorem witnessT_symm (n : ℕ) (a b c : Fin n) :
    witnessT (K := K) n a b c = witnessT n b a c ∧
    witnessT (K := K) n a b c = witnessT n a c b := by
  constructor <;> unfold witnessT <;> split_ifs <;> grind

/-- The cubic satisfies the linearized determinant constraint at the identity. -/
theorem witnessT_traceFree (n : ℕ) (hn : 2 ≤ n) (c : Fin n) :
    ∑ a : Fin n, witnessT (K := K) n a a c = 0 := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm] at hm
  subst n
  simp [Fin.sum_univ_succ, witnessT]
  split_ifs <;> simp_all

/-- Hessian curvature at the identity, omitting the harmless factor `1/4`. -/
def hessianCurv {n : ℕ} (T : Fin n → Fin n → Fin n → K)
    (a b c d : Fin n) : K :=
  ∑ p : Fin n, (T a c p * T b d p - T a d p * T b c p)

/-- The only active sectional plane has curvature `-2`. -/
theorem hessianCurv_witnessT_0101 (n : ℕ) (hn : 4 ≤ n) :
    hessianCurv (witnessT (K := K) n)
      ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩ = -2 := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm] at hm
  subst n
  norm_num [hessianCurv, Fin.sum_univ_succ, witnessT]

/-- The three complementary sectional entries vanish in every dimension at least four. -/
theorem hessianCurv_witnessT_other (n : ℕ) (hn : 4 ≤ n) :
    hessianCurv (witnessT (K := K) n)
      ⟨2, by omega⟩ ⟨3, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ = 0 ∧
    hessianCurv (witnessT (K := K) n)
      ⟨0, by omega⟩ ⟨2, by omega⟩ ⟨0, by omega⟩ ⟨2, by omega⟩ = 0 ∧
    hessianCurv (witnessT (K := K) n)
      ⟨1, by omega⟩ ⟨3, by omega⟩ ⟨1, by omega⟩ ⟨3, by omega⟩ = 0 := by
  simp [hessianCurv, witnessT]

/-- The explicit cubic curvature is not of Ricci type in any dimension `n ≥ 4`. -/
theorem det_orbit_not_ricciType [CharZero K] (n : ℕ) (hn : 4 ≤ n) :
    ¬ ∃ S : Matrix (Fin n) (Fin n) K, S.IsSymm ∧
      hessianCurv (witnessT (K := K) n) = kulkarniNomizu 1 S := by
  rintro ⟨S, _, hS⟩
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  let k : Fin n := ⟨2, by omega⟩
  let l : Fin n := ⟨3, by omega⟩
  have hb := ricciType_sectional_balance (hessianCurv (witnessT (K := K) n)) S
    (fun a b c d => congrFun (congrFun (congrFun (congrFun hS a) b) c) d)
    i j k l (by simp [i, j]) (by simp [i, k]) (by simp [i, l])
    (by simp [j, k]) (by simp [j, l]) (by simp [k, l])
  have ho := hessianCurv_witnessT_other (K := K) n hn
  rw [hessianCurv_witnessT_0101 n hn, ho.1, ho.2.1, ho.2.2] at hb
  norm_num at hb

/-- At the determinant-one base Hessian, the symmetric trace-free cubic has
curvature outside the Ricci-type subspace. No analytic realization is asserted. -/
theorem det_orbit_third_jet_obstruction [CharZero K] (n : ℕ) (hn : 4 ≤ n) :
    (1 : Matrix (Fin n) (Fin n) K).det = 1 ∧
    (∀ a b c, witnessT (K := K) n a b c = witnessT n b a c ∧
      witnessT (K := K) n a b c = witnessT n a c b) ∧
    (∀ c, ∑ a, witnessT (K := K) n a a c = 0) ∧
    ¬ ∃ S : Matrix (Fin n) (Fin n) K, S.IsSymm ∧
      hessianCurv (witnessT (K := K) n) = kulkarniNomizu 1 S := by
  exact ⟨Matrix.det_one, witnessT_symm n,
    witnessT_traceFree n (by omega), det_orbit_not_ricciType n hn⟩

end Witness

section Disconnected

variable {K : Type*} [Field K] {n : ℕ}

/-- A polynomial with two affine trace sheets. -/
def disconnectedPolynomial (U : Matrix (Fin n) (Fin n) K) : K :=
  U.trace * (U.trace - 1)

/-- The symbol, as justified by the exact first-order expansion below. -/
def disconnectedSymbol (U : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  (2 * U.trace - 1) • 1

/-- The coefficient of the first-order term is contraction with the stated symbol. -/
theorem disconnected_symbol_expansion (U V : Matrix (Fin n) (Fin n) K) (t : K) :
    disconnectedPolynomial (U + t • V) = disconnectedPolynomial U +
      t * (disconnectedSymbol U * V).trace + t ^ 2 * V.trace ^ 2 := by
  simp only [disconnectedPolynomial, disconnectedSymbol, Matrix.trace_add,
    Matrix.trace_smul, smul_mul_assoc, one_mul, smul_eq_mul]
  ring

/-- The zero set consists precisely of the two trace sheets. -/
theorem disconnected_zero_iff (U : Matrix (Fin n) (Fin n) K) :
    disconnectedPolynomial U = 0 ↔ U.trace = 0 ∨ U.trace = 1 := by
  simp [disconnectedPolynomial, mul_eq_zero, sub_eq_zero]

/-- The symbol is nondegenerate everywhere on the zero set; both sheets exist
and are disjoint. The statement is algebraic, without a topology on `K`. -/
theorem disconnected_flat_counterexample (hn : 4 ≤ n) :
    (∀ U : Matrix (Fin n) (Fin n) K, disconnectedPolynomial U = 0 →
      ((2 * U.trace - 1) • (1 : Matrix (Fin n) (Fin n) K)).det ≠ 0) ∧
    ({U : Matrix (Fin n) (Fin n) K | U.trace = 0} : Set _).Nonempty ∧
    ({U : Matrix (Fin n) (Fin n) K | U.trace = 1} : Set _).Nonempty ∧
    Disjoint {U : Matrix (Fin n) (Fin n) K | U.trace = 0}
      {U : Matrix (Fin n) (Fin n) K | U.trace = 1} := by
  refine ⟨?_, ⟨0, by simp⟩, ?_, ?_⟩
  · intro U hU
    rw [Matrix.det_smul, Matrix.det_one, mul_one]
    apply pow_ne_zero
    rcases (disconnected_zero_iff U).mp hU with h | h <;> norm_num [h]
  · exact ⟨Matrix.single (⟨0, by omega⟩ : Fin n) ⟨0, by omega⟩ 1,
      Matrix.trace_single_eq_same _ _⟩
  · rw [Set.disjoint_left]
    intro U h0 h1
    exact zero_ne_one (h0.symm.trans h1)

end Disconnected

section PrimeMultiplicity

variable {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]

/-- The multiplicity of a prime in a nonzero square is even, whereas its
multiplicity in a prime times a nonzero square is odd. -/
theorem eq_zero_of_sq_eq_prime_mul_sq {Δ N W : R} (hΔ : Prime Δ)
    (h : N ^ 2 = Δ * W ^ 2) : W = 0 ∧ N = 0 := by
  classical
  let _ := UniqueFactorizationMonoid.strongNormalizationMonoid (α := R)
  have hw : W = 0 := by
    by_contra hw
    have hm := congrArg (fun x : R => factorization x (normalize Δ)) h
    rw [factorization_pow, factorization_mul hΔ.ne_zero (pow_ne_zero 2 hw),
      factorization_pow] at hm
    have hp : factorization Δ (normalize Δ) = 1 := by
      simp [factorization_eq_count, UniqueFactorizationMonoid.normalizedFactors_irreducible
        hΔ.irreducible]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hp] at hm
    omega
  refine ⟨hw, ?_⟩
  simpa [hw] using h

/-- Clearing a denominator reduces the fraction-field assertion to the same
prime multiplicity contradiction in the UFD. Poles are therefore allowed. -/
theorem eq_zero_of_sq_eq_prime_mul_sq_fractionRing {Δ : R} (hΔ : Prime Δ)
    {N W : FractionRing R}
    (h : N ^ 2 = algebraMap R (FractionRing R) Δ * W ^ 2) : W = 0 ∧ N = 0 := by
  have hw : W = 0 := by
    by_contra hw
    have hq : (N / W) ^ 2 = algebraMap R (FractionRing R) Δ := by
      rw [div_pow, h, mul_div_cancel_right₀ _ (pow_ne_zero 2 hw)]
    obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective R (N / W)
    have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
    have hbm : algebraMap R (FractionRing R) b ≠ 0 := by
      intro h0
      apply hb0
      apply IsFractionRing.injective R (FractionRing R)
      simpa using h0
    rw [← hab, div_pow] at hq
    have heq : a ^ 2 = Δ * b ^ 2 := by
      apply IsFractionRing.injective R (FractionRing R)
      simpa only [map_pow, map_mul] using (div_eq_iff (pow_ne_zero 2 hbm)).mp hq
    exact hb0 (eq_zero_of_sq_eq_prime_mul_sq hΔ heq).1
  refine ⟨hw, ?_⟩
  simpa [hw] using h

end PrimeMultiplicity

end IntegrableSystems.HeavenlyLattice.FKNThirdJetObstruction
