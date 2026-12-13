module

public import Mathlib
public import IntegrableSystems.HeavenlyLattice.FKNThirdJetObstruction

public section

/-!
# Coordinate Hessian curvature and the four-frame discriminant

* `coordinateRiemann_hessian` computes the coordinate curvature convention displayed
  in Astra M5: it is `-1/4` times `hessianCurv`, with cancellation of every fourth
  derivative. `oppositeRiemann_hessian` records the reversed convention.
* `coordinateRiemann_witness_not_ricciType` transfers the determinant third-jet
  obstruction to this coordinate curvature, repairing the algebraic part of L4/M5.
* `gramDiscriminant_not_isSquare_fractionRing` removes the abstract prime input in
  L4 for the generic complex four-frame Gram determinant in every dimension at
  least five. Integral closure allows specialization of a putative rational
  square root. The specialization has a simple zero, detected by its derivative.
* `eq_zero_of_sq_eq_nonsquare_mul_sq` is the field parity argument using only
  non-squareness; `gramDiscriminant_parity` instantiates it without a prime premise.

Scope: curvature here is the coordinate formula at an identity metric with
prescribed symmetric third and fourth jets. Analytic realization of those jets,
identification with a solution metric away from the point, and geometric transport
are separate obligations. No claim of irreducibility of the discriminant is needed.
-/

namespace IntegrableSystems.HeavenlyLattice.FKNCurvatureAndDiscriminant

open scoped BigOperators
open Matrix FKNThirdJetObstruction

section Curvature

variable {K : Type*} [Field K] [CharZero K] {n : ℕ}

/-- The adjacent transpositions generating total symmetry of a cubic jet. -/
@[expose] def Symmetric3 (T : Fin n → Fin n → Fin n → K) : Prop :=
  ∀ a b c, T a b c = T b a c ∧ T a b c = T a c b

/-- The adjacent transpositions generating total symmetry of a quartic jet. -/
@[expose] def Symmetric4 (D : Fin n → Fin n → Fin n → Fin n → K) : Prop :=
  ∀ a b c d, D a b c d = D b a c d ∧
    D a b c d = D a c b d ∧ D a b c d = D a b d c

/-- Christoffel symbols with all indices lowered, using `T a b c = g_ab,c`. -/
@[expose] def christoffelLower (T : Fin n → Fin n → Fin n → K)
    (a b c : Fin n) : K :=
  (T a b c + T a c b - T b c a) / 2

/-- Coordinate Riemann curvature at `g = I`, with the sign of Astra M5's display.
The fourth-jet input is indexed as `D a b c d = g_ab,cd`. -/
@[expose] def coordinateRiemann (T : Fin n → Fin n → Fin n → K)
    (D : Fin n → Fin n → Fin n → Fin n → K) (a b c d : Fin n) : K :=
  (D a d b c + D b c a d - D a c b d - D b d a c +
    2 * ∑ p, (christoffelLower T p b c * christoffelLower T p a d -
      christoffelLower T p b d * christoffelLower T p a c)) / 2

/-- Reversing the Riemann sign convention reverses the entire tensor. -/
@[expose] def oppositeRiemann (T : Fin n → Fin n → Fin n → K)
    (D : Fin n → Fin n → Fin n → Fin n → K) (a b c d : Fin n) : K :=
  -coordinateRiemann T D a b c d

/-- The definition satisfies exactly the requested doubled coordinate formula. -/
theorem two_mul_coordinateRiemann (T : Fin n → Fin n → Fin n → K)
    (D : Fin n → Fin n → Fin n → Fin n → K) (a b c d : Fin n) :
    2 * coordinateRiemann T D a b c d =
      D a d b c + D b c a d - D a c b d - D b d a c +
      2 * ∑ p, (christoffelLower T p b c * christoffelLower T p a d -
        christoffelLower T p b d * christoffelLower T p a c) := by
  unfold coordinateRiemann
  ring

omit [Field K] [CharZero K] in
/-- A cyclic permutation of a symmetric cubic leaves it unchanged. -/
theorem symmetric3_cycle {T : Fin n → Fin n → Fin n → K} (hT : Symmetric3 T)
    (a b c : Fin n) : T a b c = T b c a :=
  (hT a b c).1.trans (hT b a c).2

/-- For a Hessian metric the lowered Christoffel symbols are half the cubic jet. -/
theorem christoffelLower_hessian {T : Fin n → Fin n → Fin n → K}
    (hT : Symmetric3 T) (a b c : Fin n) : christoffelLower T a b c = T a b c / 2 := by
  unfold christoffelLower
  rw [← (hT a b c).2, ← symmetric3_cycle hT a b c]
  ring

omit [CharZero K] in
/-- The complete fourth-derivative contribution cancels by total symmetry. -/
theorem fourth_derivatives_cancel {D : Fin n → Fin n → Fin n → Fin n → K}
    (hD : Symmetric4 D) (a b c d : Fin n) :
    D a d b c + D b c a d - D a c b d - D b d a c = 0 := by
  have h1 : D a d b c = D a b c d :=
    (hD a d b c).2.1.trans (hD a b d c).2.2
  have h2 : D b c a d = D a b c d :=
    (hD b c a d).2.1.trans (hD b a c d).1
  have h3 : D a c b d = D a b c d := (hD a c b d).2.1
  have h4 : D b d a c = D a b c d :=
    (hD b d a c).2.1.trans ((hD b a d c).1.trans (hD a b d c).2.2)
  rw [h1, h2, h3, h4]
  ring

/-- The exact sign and factor for the displayed coordinate convention. -/
theorem coordinateRiemann_hessian {T : Fin n → Fin n → Fin n → K}
    {D : Fin n → Fin n → Fin n → Fin n → K}
    (hT : Symmetric3 T) (hD : Symmetric4 D) (a b c d : Fin n) :
    coordinateRiemann T D a b c d = -(1 / 4 : K) * hessianCurv T a b c d := by
  unfold coordinateRiemann
  rw [fourth_derivatives_cancel hD]
  simp only [christoffelLower_hessian hT, symmetric3_cycle hT]
  unfold hessianCurv
  rw [zero_add, mul_div_cancel_left₀ _ (by norm_num : (2 : K) ≠ 0), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  ring

/-- In the opposite convention the factor is positive `1/4`. -/
theorem oppositeRiemann_hessian {T : Fin n → Fin n → Fin n → K}
    {D : Fin n → Fin n → Fin n → Fin n → K}
    (hT : Symmetric3 T) (hD : Symmetric4 D) (a b c d : Fin n) :
    oppositeRiemann T D a b c d = (1 / 4 : K) * hessianCurv T a b c d := by
  rw [oppositeRiemann, coordinateRiemann_hessian hT hD]
  ring

/-- The coordinate witness has `4 R_0101 = +2` in the displayed convention. -/
theorem coordinateRiemann_witness_0101 (hn : 4 ≤ n)
    {D : Fin n → Fin n → Fin n → Fin n → K} (hD : Symmetric4 D) :
    4 * coordinateRiemann (witnessT (K := K) n) D
      ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩ = 2 := by
  rw [coordinateRiemann_hessian (witnessT_symm n) hD,
    hessianCurv_witnessT_0101 n hn]
  norm_num

/-- The same witness has `4 R_0101 = -2` after reversing the convention. -/
theorem oppositeRiemann_witness_0101 (hn : 4 ≤ n)
    {D : Fin n → Fin n → Fin n → Fin n → K} (hD : Symmetric4 D) :
    4 * oppositeRiemann (witnessT (K := K) n) D
      ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩ = -2 := by
  rw [oppositeRiemann_hessian (witnessT_symm n) hD,
    hessianCurv_witnessT_0101 n hn]
  norm_num

/-- The genuine coordinate formula, for any symmetric fourth jet, is not Ricci type. -/
theorem coordinateRiemann_witness_not_ricciType (hn : 4 ≤ n)
    {D : Fin n → Fin n → Fin n → Fin n → K} (hD : Symmetric4 D) :
    ¬ ∃ S : Matrix (Fin n) (Fin n) K, S.IsSymm ∧
      coordinateRiemann (witnessT n) D = kulkarniNomizu 1 S := by
  rintro ⟨S, _, hS⟩
  have hb := ricciType_sectional_balance (coordinateRiemann (witnessT n) D) S
    (fun a b c d ↦ congrFun (congrFun (congrFun (congrFun hS a) b) c) d)
    (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  simp only [coordinateRiemann_hessian (witnessT_symm n) hD] at hb
  have ho := hessianCurv_witnessT_other (K := K) n hn
  rw [hessianCurv_witnessT_0101 n hn, ho.1, ho.2.1, ho.2.2] at hb
  norm_num at hb

end Curvature

noncomputable section Nonsquare

/-- A field square identity with a nonsquare coefficient has only the zero solution. -/
theorem eq_zero_of_sq_eq_nonsquare_mul_sq {F : Type*} [Field F] {Δ N W : F}
    (hΔ : ¬ IsSquare Δ) (h : N ^ 2 = Δ * W ^ 2) : N = 0 ∧ W = 0 := by
  have hw : W = 0 := by
    by_contra hw
    apply hΔ
    refine (isSquare_iff_exists_sq Δ).mpr ⟨N / W, ?_⟩
    rw [div_pow, h, mul_div_cancel_right₀ _ (pow_ne_zero 2 hw)]
  exact ⟨by simpa [hw] using h, hw⟩

/-- A rational square root of an element of an integrally closed domain lies in the domain. -/
theorem isSquare_of_isSquare_fractionRing {R : Type*} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] {Δ : R}
    (h : IsSquare (algebraMap R (FractionRing R) Δ)) : IsSquare Δ := by
  obtain ⟨x, hx⟩ := (isSquare_iff_exists_sq _).mp h
  have hi : IsIntegral R (x ^ 2) := by
    rw [← hx]
    exact isIntegral_algebraMap
  obtain ⟨f, hf⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (by norm_num : 0 < (2 : ℕ)) hi
  refine (isSquare_iff_exists_sq Δ).mpr ⟨f, ?_⟩
  apply IsFractionRing.injective R (FractionRing R)
  simpa only [map_pow, hf] using hx

/-- A polynomial square cannot have a simple zero: its derivative vanishes there. -/
theorem derivative_eval_zero_of_square {F : Type*} [Field F] {f : Polynomial F}
    (hf : IsSquare f) (h0 : f.eval 0 = 0) : f.derivative.eval 0 = 0 := by
  obtain ⟨g, rfl⟩ := hf
  have hg : g.eval 0 = 0 := by simpa using h0
  simp [Polynomial.derivative_mul, hg]

/-- This quadratic has a simple zero at zero, so cannot be a polynomial square. -/
theorem lineDiscriminant_not_isSquare :
    ¬ IsSquare (Polynomial.X * (Polynomial.X + Polynomial.C (2 * Complex.I))) := by
  intro h
  have hh := derivative_eval_zero_of_square h (by simp)
  norm_num [Polynomial.derivative_mul] at hh

/-- The coefficient ring of a generic complex `4 × d` frame. -/
@[expose, reducible] def FrameRing (d : ℕ) := MvPolynomial (Fin 4 × Fin d) ℂ

/-- The generic matrix, with independent entries. -/
@[expose] def genericFrame (d : ℕ) : Matrix (Fin 4) (Fin d) (FrameRing d) :=
  fun a p ↦ MvPolynomial.X (a, p)

/-- The travelling-wave discriminant for the identity ambient symbol. -/
@[expose] def gramDiscriminant (d : ℕ) : FrameRing d :=
  (genericFrame d * (genericFrame d).transpose).det

/-- The polynomial frame `(e₁,e₂,e₃,e₄+(i+t)e₅)`. -/
@[expose] def lineFrame (d : ℕ) : Matrix (Fin 4) (Fin d) (Polynomial ℂ) :=
  fun a p ↦ if p.val = a.val then 1 else
    if a.val = 3 ∧ p.val = 4 then Polynomial.C Complex.I + Polynomial.X else 0

/-- Specialization of all generic entries to the one-parameter frame. -/
@[expose] def frameSpecialization (d : ℕ) : FrameRing d →+* Polynomial ℂ :=
  MvPolynomial.eval₂Hom Polynomial.C (fun ap ↦ lineFrame d ap.1 ap.2)

/-- The specialized Gram matrix is diagonal. -/
theorem lineFrame_gram (d : ℕ) (hd : 5 ≤ d) :
    lineFrame d * (lineFrame d).transpose =
      Matrix.diagonal ![1, 1, 1, 1 + (Polynomial.C Complex.I + Polynomial.X) ^ 2] := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hd
  rw [Nat.add_comm] at hm
  subst d
  apply Matrix.ext
  intro a b
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Matrix.transpose_apply, lineFrame, Fin.sum_univ_succ,
      Matrix.diagonal, Fin.isValue, pow_two]

/-- The generic determinant specializes to `t(t+2i)`. -/
theorem frameSpecialization_discriminant (d : ℕ) (hd : 5 ≤ d) :
    frameSpecialization d (gramDiscriminant d) =
      Polynomial.X * (Polynomial.X + Polynomial.C (2 * Complex.I)) := by
  have hm : (genericFrame d).map (frameSpecialization d) = lineFrame d := by
    ext a p
    simp [genericFrame, frameSpecialization]
  rw [gramDiscriminant, RingHom.map_det]
  change ((genericFrame d * (genericFrame d).transpose).map (frameSpecialization d)).det = _
  rw [Matrix.map_mul, Matrix.transpose_map, hm,
    lineFrame_gram d hd, Matrix.det_diagonal]
  simp only [Fin.prod_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Matrix.cons_val_fin_one, Fin.prod_univ_zero, mul_one, one_mul]
  have hi : (Polynomial.C Complex.I : Polynomial ℂ) ^ 2 = -1 := by
    rw [← map_pow, Complex.I_sq, map_neg, map_one]
  simp only [map_mul, map_ofNat]
  linear_combination hi

/-- No polynomial square root exists, since squares specialize to squares. -/
theorem gramDiscriminant_not_isSquare (d : ℕ) (hd : 5 ≤ d) :
    ¬ IsSquare (gramDiscriminant d) := by
  intro h
  apply lineDiscriminant_not_isSquare
  rw [← frameSpecialization_discriminant d hd]
  exact h.map (frameSpecialization d)

/-- The generic complex four-frame Gram determinant is not a rational square. -/
theorem gramDiscriminant_not_isSquare_fractionRing (d : ℕ) (hd : 5 ≤ d) :
    ¬ IsSquare (algebraMap (FrameRing d) (FractionRing (FrameRing d))
      (gramDiscriminant d)) := by
  intro h
  exact gramDiscriminant_not_isSquare d hd (isSquare_of_isSquare_fractionRing h)

/-- The travelling-wave parity conclusion without any abstract prime assumption. -/
theorem gramDiscriminant_parity (d : ℕ) (hd : 5 ≤ d)
    {N W : FractionRing (FrameRing d)}
    (h : N ^ 2 = algebraMap (FrameRing d) (FractionRing (FrameRing d))
      (gramDiscriminant d) * W ^ 2) : N = 0 ∧ W = 0 :=
  eq_zero_of_sq_eq_nonsquare_mul_sq (gramDiscriminant_not_isSquare_fractionRing d hd) h

end Nonsquare

end IntegrableSystems.HeavenlyLattice.FKNCurvatureAndDiscriminant
