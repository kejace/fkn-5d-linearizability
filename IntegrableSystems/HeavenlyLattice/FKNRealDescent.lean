module

public import Mathlib

/-!
# Algebraic real descent for the FKN determinant and linear sections

These are algebraic statements on symmetric matrices, not the global geometric bridge
from multiplicity to all charts of the Lagrangian Grassmannian. The directional derivative
below is the exact linear coefficient of the adjugate-trace polynomial.
-/

public section

namespace IntegrableSystems.HeavenlyLattice.FKNRealDescent

open Matrix Polynomial

noncomputable section

section Algebra

variable {n : ℕ} {K : Type*} [Field K]

/-- The elementary symmetric polynomial of degree `n - 1`, on arbitrary matrices. -/
def enm1 (V : Matrix (Fin n) (Fin n) K) : K := V.adjugate.trace

/-- The exact directional derivative of `enm1` at `V` in direction `B`. -/
def deriv_tr_adj (V B : Matrix (Fin n) (Fin n) K) : K :=
  ((V.map C + (X : K[X]) • B.map C).adjugate.trace).coeff 1

private lemma coeff_one_mul (p q : K[X]) :
    (p * q).coeff 1 = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 := by
  simp [Polynomial.coeff_mul, Finset.Nat.antidiagonal_succ]

private lemma matrix_coeff_one_mul (P Q : Matrix (Fin n) (Fin n) K[X]) :
    (P * Q).map (fun p ↦ p.coeff 1) =
      P.map (fun p ↦ p.coeff 0) * Q.map (fun p ↦ p.coeff 1) +
      P.map (fun p ↦ p.coeff 1) * Q.map (fun p ↦ p.coeff 0) := by
  ext i j
  simp [Matrix.mul_apply, coeff_one_mul, Finset.sum_add_distrib]

private lemma adjugate_involution (V : Matrix (Fin n) (Fin n) K) (hV : V * V = 1) :
    V.adjugate = V.det • V := by
  have h := congrArg (fun M ↦ M * V) (Matrix.adjugate_mul V)
  simpa [Matrix.mul_assoc, hV, Matrix.smul_mul] using h

/-- An exact derivative identity at a matrix whose square is the identity. -/
lemma deriv_tr_adj_involution (V B : Matrix (Fin n) (Fin n) K) (hV : V * V = 1) :
    deriv_tr_adj V B = V.det * (V.trace * (V * B).trace - B.trace) := by
  let P := V.map C + (X : K[X]) • B.map C
  have hP : P = V.map C * (1 + (X : K[X]) • (V * B).map C) := by
    simp [P, Matrix.mul_add, ← Matrix.map_mul, ← Matrix.mul_assoc, hV]
  have hd : P.det.coeff 1 = V.det * (V * B).trace := by
    rw [hP, Matrix.det_mul, ← show C V.det = (V.map C).det from C.map_det V, coeff_C_mul,
      Matrix.coeff_det_one_add_X_smul_one]
  have h0 : P.adjugate.map (fun p ↦ p.coeff 0) = V.adjugate := by
    have he : P.map (Polynomial.evalRingHom (0 : K)) = V := by
      ext i j; simp [P]
    have hm := (Polynomial.evalRingHom (0 : K)).map_adjugate P
    change P.adjugate.map (fun p ↦ p.eval 0) =
      (P.map (Polynomial.evalRingHom (0 : K))).adjugate at hm
    rw [he] at hm
    simpa only [coeff_zero_eq_eval_zero] using hm
  have h := congrArg (fun M : Matrix (Fin n) (Fin n) K[X] ↦
    M.map (fun p ↦ p.coeff 1)) (Matrix.adjugate_mul P)
  rw [matrix_coeff_one_mul, h0] at h
  have hp0 : P.map (fun p ↦ p.coeff 0) = V := by ext i j; simp [P]
  have hp1 : P.map (fun p ↦ p.coeff 1) = B := by ext i j; simp [P]
  rw [hp0, hp1] at h
  have hr : (P.det • (1 : Matrix (Fin n) (Fin n) K[X])).map
      (fun p ↦ p.coeff 1) = P.det.coeff 1 • (1 : Matrix (Fin n) (Fin n) K) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hr] at h
  have ht := congrArg (fun M ↦ (M * V).trace) h
  simp only [Matrix.add_mul, Matrix.mul_assoc, hV, Matrix.mul_one,
    Matrix.trace_add, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul,
    adjugate_involution V hV] at ht
  have hc : (P.adjugate.map (fun p ↦ p.coeff 1)).trace = deriv_tr_adj V B := by
    simp [deriv_tr_adj, P, Matrix.trace]
  rw [hc, hd] at ht
  have hcy : (V * (B * V)).trace = B.trace := by
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc, hV, Matrix.mul_one]
  rw [hcy] at ht
  linear_combination ht

private lemma reflection_properties (v : Fin n → K) (d : K) (hd : d * (v ⬝ᵥ v) = 2) :
    let V := 1 - d • vecMulVec v v
    V.IsSymm ∧ V * V = 1 ∧ V.trace = (n : K) - 2 := by
  dsimp
  have hv : (vecMulVec v v).IsSymm := by ext i j; simp [vecMulVec, mul_comm]
  refine ⟨Matrix.isSymm_one.sub (hv.smul d), ?_, ?_⟩
  · rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul,
      Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
      vecMulVec_mul_vecMulVec, vecMulVec_smul]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination (d * (vecMulVec v v) i j) * hd
  · simp [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_vecMulVec, hd]

variable [CharZero K]

/-- Symmetric involutions detect every symmetric matrix under the trace pairing. -/
lemma involution_trace_pairing_zero_imp_zero (B : Matrix (Fin n) (Fin n) K)
    (hB : B.IsSymm) (ht : B.trace = 0)
    (h : ∀ V : Matrix (Fin n) (Fin n) K, V.IsSymm → V * V = 1 →
      V.trace = (n : K) - 2 → (V * B).trace = 0) :
    B = 0 := by
  have hv (v : Fin n → K) (d : K) (hd : d * (v ⬝ᵥ v) = 2) :
      d * (vecMulVec v v * B).trace = 0 := by
    obtain ⟨hs, hi, htr⟩ := reflection_properties v d hd
    have hh := h _ hs hi htr
    simpa [Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul, ht] using hh
  have hii (i : Fin n) : B i i = 0 := by
    have hh := hv (Pi.single i 1) 2 (by simp)
    simpa [vecMulVec, Matrix.mul_apply, Matrix.trace, Pi.single_apply] using hh
  ext i j
  by_cases hij : i = j
  · subst j; exact hii i
  · have hh := hv (Pi.single i 1 + Pi.single j 1) 1 (by
      simp [dotProduct_add, hij, Ne.symm hij]; norm_num)
    have he : vecMulVec (Pi.single i (1 : K) + Pi.single j (1 : K))
        (Pi.single i (1 : K) + Pi.single j (1 : K)) =
        Matrix.single i i (1 : K) + Matrix.single i j 1 + Matrix.single j i 1 +
          Matrix.single j j 1 := by
      simp only [add_vecMulVec, vecMulVec_add, ← Matrix.single_eq_single_vecMulVec_single]
      abel
    rw [he] at hh
    simp [Matrix.add_mul, Matrix.trace_add, Matrix.trace_single_mul, hii,
      hB.apply j i] at hh
    simpa only [hB.apply j i, Matrix.zero_apply] using hh

/-- The algebraic uniqueness step for the multiplicity-`(n - 1)` point, for `n ≥ 3`. -/
theorem directional_deriv_enm1_zero_imp_zero (hn : 3 ≤ n)
    (B : Matrix (Fin n) (Fin n) K) (hB : B.IsSymm)
    (h : ∀ V : Matrix (Fin n) (Fin n) K, V.IsSymm → deriv_tr_adj V B = 0) : B = 0 := by
  have ht : B.trace = 0 := by
    have hh := h 1 Matrix.isSymm_one
    rw [deriv_tr_adj_involution _ _ (by simp)] at hh
    simp only [Matrix.det_one, Matrix.trace_one, Fintype.card_fin,
      one_mul] at hh
    have hn1 : (n : K) - 1 ≠ 0 := by exact_mod_cast (show (n : ℤ) - 1 ≠ 0 by omega)
    exact (mul_eq_zero.mp (show ((n : K) - 1) * B.trace = 0 by
      linear_combination hh)).resolve_left hn1
  apply involution_trace_pairing_zero_imp_zero B hB ht
  intro V hs hi htr
  have hh := h V hs
  rw [deriv_tr_adj_involution _ _ hi, ht, sub_zero, htr] at hh
  have hd := Matrix.det_ne_zero_of_left_inverse hi
  have hn2 : (n : K) - 2 ≠ 0 := by exact_mod_cast (show (n : ℤ) - 2 ≠ 0 by omega)
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hd)).resolve_left hn2

/-- The infinitesimal projective symplectic stabilizer has precisely the trace-zero
`a` block; both symmetric off-diagonal blocks and the projective multiplier vanish. -/
theorem det_infinitesimal_stabilizer (hn : 3 ≤ n)
    (a b c : Matrix (Fin n) (Fin n) K) (hb : b.IsSymm) (hc : c.IsSymm) (μ : K)
    (h : ∀ U : Matrix (Fin n) (Fin n) K, U.IsSymm →
      (U.adjugate * c).trace - a.trace * U.det - a.trace - (b * U).trace =
        μ * (U.det - 1)) :
    b = 0 ∧ c = 0 ∧ a.trace = 0 ∧ μ = 0 := by
  have hn0 : n ≠ 0 := by omega
  have hn1 : n ≠ 1 := by omega
  have hm0 : n - 1 ≠ 0 := by omega
  have hm1 : n - 1 ≠ 1 := by omega
  have hmn : n - 1 ≠ n := by omega
  have hp (U : Matrix (Fin n) (Fin n) K) (hs : U.IsSymm) :
      C (U.adjugate * c).trace * X ^ (n - 1) - C (a.trace * U.det) * X ^ n -
        C a.trace - C (b * U).trace * X =
      (C μ * (C U.det * X ^ n - 1) : K[X]) := by
    apply Polynomial.funext
    intro t
    simp only [eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one]
    have hh := h (t • U) (hs.smul t)
    simp only [Matrix.adjugate_smul, Matrix.det_smul, Fintype.card_fin,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at hh
    convert hh using 1 <;> ring
  have hzero := congrArg (fun p : K[X] ↦ p.coeff 0) (hp 1 Matrix.isSymm_one)
  have htop := congrArg (fun p : K[X] ↦ p.coeff n) (hp 1 Matrix.isSymm_one)
  simp [coeff_C, coeff_X, Ne.symm hn0, Ne.symm hm0] at hzero
  simp [coeff_C, coeff_X, coeff_one, hn0, Ne.symm hn1, Ne.symm hmn] at htop
  have ha : a.trace = 0 := by linear_combination (hzero - htop) / 2
  have hμ : μ = 0 := by linear_combination ha - hzero
  have hbU (U : Matrix (Fin n) (Fin n) K) (hs : U.IsSymm) : (b * U).trace = 0 := by
    have hh := congrArg (fun p : K[X] ↦ p.coeff 1) (hp U hs)
    simpa [ha, hμ, hn1, hm1, Ne.symm hm1] using hh
  have hcU (U : Matrix (Fin n) (Fin n) K) (hs : U.IsSymm) :
      (U.adjugate * c).trace = 0 := by
    have hh := congrArg (fun p : K[X] ↦ p.coeff (n - 1)) (hp U hs)
    simpa [ha, hμ, coeff_X, hm0, hm1, Ne.symm hm1] using hh
  refine ⟨?_, ?_, ha, hμ⟩
  · apply involution_trace_pairing_zero_imp_zero b hb
    · simpa using hbU 1 Matrix.isSymm_one
    · intro V hs _ _
      rw [Matrix.trace_mul_comm]
      exact hbU V hs
  · apply involution_trace_pairing_zero_imp_zero c hc
    · simpa using hcU 1 Matrix.isSymm_one
    · intro V hs hi _
      have hh := hcU V hs
      rw [adjugate_involution V hi, Matrix.smul_mul, Matrix.trace_smul] at hh
      exact (mul_eq_zero.mp hh).resolve_left (Matrix.det_ne_zero_of_left_inverse hi)

omit [CharZero K] in
/-- Conversely, every trace-zero `a` block satisfies the infinitesimal stabilizer identity. -/
lemma det_infinitesimal_stabilizer_converse (a : Matrix (Fin n) (Fin n) K)
    (ha : a.trace = 0) (U : Matrix (Fin n) (Fin n) K) :
    (U.adjugate * (0 : Matrix (Fin n) (Fin n) K)).trace - a.trace * U.det -
      a.trace - ((0 : Matrix (Fin n) (Fin n) K) * U).trace = (0 : K) * (U.det - 1) := by
  simp [ha]

end Algebra

section RealForms

/-- A real signature matrix (the first `q` diagonal entries are negative). -/
def sigMatrix (n q : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun i ↦ if i.val < q then (-1 : ℝ) else 1)

lemma sigMatrix_sq_eq_one (n q : ℕ) : sigMatrix n q * sigMatrix n q = 1 := by
  rw [sigMatrix, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst j; by_cases hi : i.val < q <;> simp [hi]
  · simp [hij]

lemma sigMatrix_det_ne_zero (n q : ℕ) : (sigMatrix n q).det ≠ 0 :=
  Matrix.det_ne_zero_of_left_inverse (sigMatrix_sq_eq_one n q)

/-- The real defining polynomial for a conjugate pair of incidence sections. -/
def conjForm (n q : ℕ) (U : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Complex.im (Matrix.det ((sigMatrix n q).map Complex.ofReal +
    Complex.I • U.map Complex.ofReal))

lemma conjForm_zero (n q : ℕ) : conjForm n q 0 = 0 := by
  have hd := Complex.ofRealHom.map_det (sigMatrix n q)
  change ((sigMatrix n q).det : ℂ) = ((sigMatrix n q).map Complex.ofReal).det at hd
  simp [conjForm, ← hd]

/-- Factoring the signature matrix gives the Cayley determinant. -/
lemma conjForm_det_factor (n q : ℕ) (U : Matrix (Fin n) (Fin n) ℝ) :
    ((sigMatrix n q).map Complex.ofReal + Complex.I • U.map Complex.ofReal).det =
      ((sigMatrix n q).map Complex.ofReal).det *
        (1 + Complex.I • ((sigMatrix n q).map Complex.ofReal * U.map Complex.ofReal)).det := by
  have hj : (sigMatrix n q).map Complex.ofReal * (sigMatrix n q).map Complex.ofReal = 1 := by
    change (sigMatrix n q).map Complex.ofRealHom * (sigMatrix n q).map Complex.ofRealHom = 1
    rw [← Matrix.map_mul, sigMatrix_sq_eq_one]
    simp
  rw [← Matrix.det_mul]
  congr 1
  simp [Matrix.mul_add, ← Matrix.mul_assoc, hj]

/-- The generating polynomial for the elementary symmetric Cayley coefficients. -/
def cayleyPolynomial {n : ℕ} (V : Matrix (Fin n) (Fin n) ℝ) : ℝ[X] :=
  (1 + (X : ℝ[X]) • V.map C).det

/-- The degree-one Cayley coefficient is the trace. -/
lemma cayleyPolynomial_coeff_one {n : ℕ} (V : Matrix (Fin n) (Fin n) ℝ) :
    (cayleyPolynomial V).coeff 1 = V.trace := Matrix.coeff_det_one_add_X_smul_one V

private lemma cayley_eval {n : ℕ} (V : Matrix (Fin n) (Fin n) ℝ) (z : ℂ) :
    (cayleyPolynomial V).eval₂ Complex.ofRealHom z = (1 + z • V.map Complex.ofReal).det := by
  have h := (Polynomial.eval₂RingHom Complex.ofRealHom z).map_det
    (1 + (X : ℝ[X]) • V.map C)
  change _ = ((1 + (X : ℝ[X]) • V.map C).map
    (Polynomial.eval₂RingHom Complex.ofRealHom z)).det at h
  change (Polynomial.eval₂RingHom Complex.ofRealHom z)
    (1 + (X : ℝ[X]) • V.map C).det = _
  rw [h]
  congr 1
  ext i j
  by_cases hij : i = j <;> simp [hij] <;> ring

/-- The complex determinant is obtained by evaluating the real Cayley polynomial at `i`. -/
lemma conjForm_cayley_eval (n q : ℕ) (U : Matrix (Fin n) (Fin n) ℝ) :
    ((sigMatrix n q).map Complex.ofReal + Complex.I • U.map Complex.ofReal).det =
      ((sigMatrix n q).det : ℂ) *
        (cayleyPolynomial (sigMatrix n q * U)).eval₂ Complex.ofRealHom Complex.I := by
  rw [conjForm_det_factor, cayley_eval]
  have hd := Complex.ofRealHom.map_det (sigMatrix n q)
  change ((sigMatrix n q).det : ℂ) = ((sigMatrix n q).map Complex.ofReal).det at hd
  have hm : (sigMatrix n q * U).map Complex.ofReal =
      (sigMatrix n q).map Complex.ofReal * U.map Complex.ofReal :=
    Matrix.map_mul (f := Complex.ofRealHom)
  rw [hm, hd]

private lemma im_I_pow (k : ℕ) :
    (Complex.I ^ k).im = if k % 2 = 0 then 0 else (-1 : ℝ) ^ (k / 2) := by
  have hp (m : ℕ) : (-1 : ℂ) ^ m = Complex.ofReal ((-1 : ℝ) ^ m) := by simp
  by_cases hk : k % 2 = 0
  · rw [ite_eq_left hk]
    have he : k = 2 * (k / 2) := by omega
    conv_lhs => rw [he, pow_mul, Complex.I_sq, hp]
    simp only [Complex.ofReal_im]
  · rw [ite_eq_right hk]
    have he : k = 2 * (k / 2) + 1 := by omega
    conv_lhs => rw [he, pow_add, pow_mul, Complex.I_sq, hp]
    simp only [pow_one, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, Complex.ofReal_re, mul_one, mul_zero, add_zero]

/-- The full odd-degree Cayley expansion. The coefficient at degree `2r + 1` is
`(-1)^r e_(2r+1)(J U)` and every even-degree contribution vanishes. -/
lemma conjForm_odd_cayley (n q : ℕ) (U : Matrix (Fin n) (Fin n) ℝ) :
    conjForm n q U = (sigMatrix n q).det *
      ∑ k ∈ Finset.range (n + 1),
        if k % 2 = 0 then 0 else
          (-1 : ℝ) ^ (k / 2) * (cayleyPolynomial (sigMatrix n q * U)).coeff k := by
  have hdeg : (cayleyPolynomial (sigMatrix n q * U)).natDegree < n + 1 := by
    have hh := Polynomial.natDegree_det_X_add_C_le (sigMatrix n q * U) 1
    simpa [cayleyPolynomial, add_comm] using Nat.lt_succ_of_le hh
  unfold conjForm
  rw [conjForm_cayley_eval, Polynomial.eval₂_eq_sum_range' Complex.ofRealHom hdeg]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    add_zero, Complex.im_sum, im_I_pow]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  split_ifs <;> simp_all; ring

/-- The symbol matrix at the real point zero. -/
def conjSymbol (n q : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  (sigMatrix n q).det • sigMatrix n q

lemma conjSymbol_isSymm (n q : ℕ) : (conjSymbol n q).IsSymm :=
  (Matrix.isSymm_diagonal _).smul _

/-- The actual linear coefficient along `t U` is the real trace pairing with the symbol. -/
lemma conjForm_directional_coeff_one (n q : ℕ) (U : Matrix (Fin n) (Fin n) ℝ) :
    Complex.im ((((sigMatrix n q).map Complex.ofReal).map C +
      (X : ℂ[X]) • (Complex.I • U.map Complex.ofReal).map C).det.coeff 1) =
        (conjSymbol n q * U).trace := by
  let J := (sigMatrix n q).map Complex.ofReal
  let B := Complex.I • U.map Complex.ofReal
  have hj : J * J = 1 := by
    change (sigMatrix n q).map Complex.ofRealHom * (sigMatrix n q).map Complex.ofRealHom = 1
    rw [← Matrix.map_mul, sigMatrix_sq_eq_one]
    simp
  have hp : J.map C + (X : ℂ[X]) • B.map C =
      J.map C * (1 + (X : ℂ[X]) • (J * B).map C) := by
    simp [Matrix.mul_add, ← Matrix.map_mul, ← Matrix.mul_assoc, hj]
  change Complex.im ((J.map C + (X : ℂ[X]) • B.map C).det.coeff 1) = _
  rw [hp, Matrix.det_mul, ← show C J.det = (J.map C).det from C.map_det J,
    coeff_C_mul, Matrix.coeff_det_one_add_X_smul_one]
  have hd : J.det = ((sigMatrix n q).det : ℂ) :=
    (Complex.ofRealHom.map_det (sigMatrix n q)).symm
  have ht : (J * U.map Complex.ofReal).trace = ((sigMatrix n q * U).trace : ℂ) := by
    change ((sigMatrix n q).map Complex.ofRealHom * U.map Complex.ofRealHom).trace = _
    rw [← Matrix.map_mul (f := Complex.ofRealHom)]
    exact (AddMonoidHom.map_trace Complex.ofRealHom (sigMatrix n q * U)).symm
  simp [B, Matrix.trace_smul, hd, ht, conjSymbol]

/-- The linear Cayley term is exactly the symbol pairing. -/
lemma conjForm_linear_term (n q : ℕ) (U : Matrix (Fin n) (Fin n) ℝ) :
    (sigMatrix n q).det * (cayleyPolynomial (sigMatrix n q * U)).coeff 1 =
      (conjSymbol n q * U).trace := by
  simp [cayleyPolynomial_coeff_one, conjSymbol, Matrix.trace_smul]

/-- Every signature has a nondegenerate real symbol at zero, including `n = 0`. -/
lemma conjSymbol_det_ne_zero (n q : ℕ) : (conjSymbol n q).det ≠ 0 := by
  simp only [conjSymbol, Matrix.det_smul, Fintype.card_fin]
  exact mul_ne_zero (pow_ne_zero _ (sigMatrix_det_ne_zero n q)) (sigMatrix_det_ne_zero n q)

end RealForms
end
end IntegrableSystems.HeavenlyLattice.FKNRealDescent
