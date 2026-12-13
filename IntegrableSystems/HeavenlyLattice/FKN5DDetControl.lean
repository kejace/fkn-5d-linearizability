module

public import Mathlib

public section

/-!
# 5D SMA Determinant Control: algebraic core of FKN linearisability

For the symplectic Monge–Ampère (SMA) equation `det U = c` on symmetric n×n matrices U,
the Hessian determinant and principal symbol `G(U) := adjugate U` satisfy exact algebraic
identities.  This module formalises the pure-algebra core needed for the FKN linearisability
analysis (GP Batch 2 sprint, 2026-12-10):

* **`smaDet`, `smaSymbol`**: the SMA polynomial `det U − c` and its principal symbol on `Matrix ι ι K`.
* **Cayley–Hamilton** (`smaDet_mul_adjugate`): `U * adjugate U = det U • 1`.
* **Symmetry propagation** (`smaSymbol_isSymm`): `adjugate U` is symmetric when U is symmetric.
* **Symbol determinant formula** (`smaSymbol_det`): `det (adjugate U) = (det U) ^ (card ι - 1)`.
* **4D and 5D specialisations** (`smaSymbol_det_n4/n5`, `smaSymbol_nondegenerate_n4/n5`):
  for n=4 the exponent is 3, for n=5 it is 4; non-degeneracy `c ≠ 0 → det (adjugate U) ≠ 0`
  holds over any domain.
* **Symbol as scaled inverse** (`smaSymbol_eq_smul_inv`): `adjugate U = c • U⁻¹` over a field.
* **SL_n invariance** (`smaDet_conj_sl`): `det P = 1 → det (P * U * Pᵀ) = det U`, so the
  SMA equation is invariant under symplectic (SL_n ⊂ Sp_{2n}) conjugation.
* **Legendre self-duality** (`smaDet_inv_legendre`): `det (U⁻¹) = (det U)⁻¹` over a field,
  explaining why `det U = c` is self-dual under the Legendre transform `U ↦ U⁻¹`.
-/

namespace IntegrableSystems.HeavenlyLattice.FKN5DDetControl

open Matrix

/-! ### Definitions -/

section Defs

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [CommRing K]

/-- The SMA Monge–Ampère polynomial `F(U) = det U − c`.
Setting `c = 1` gives the standard 5D SMA equation `det U = 1`. -/
@[expose] def smaDet (U : Matrix ι ι K) (c : K) : K := det U - c

/-- The principal symbol matrix `G(U) = adjugate U` of the SMA equation. -/
@[expose] def smaSymbol (U : Matrix ι ι K) : Matrix ι ι K := adjugate U

/-- The SMA hypersurface condition `det U = c` is equivalent to `smaDet U c = 0`. -/
@[simp]
theorem smaDet_eq_zero_iff (U : Matrix ι ι K) (c : K) :
    smaDet U c = 0 ↔ det U = c := by
  simp [smaDet, sub_eq_zero]

end Defs

/-! ### Section 1 — Cayley–Hamilton identities -/

section CayleyHamilton

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [CommRing K]

/-- **Cayley–Hamilton for the principal symbol**: `U * adjugate U = det U • 1`.
This is the fundamental identity linking the matrix, its adjugate, and its determinant. -/
theorem smaDet_mul_adjugate (U : Matrix ι ι K) : U * adjugate U = det U • 1 :=
  mul_adjugate U

/-- Left variant: `adjugate U * U = det U • 1`. -/
theorem smaAdjugate_mul (U : Matrix ι ι K) : adjugate U * U = det U • 1 :=
  adjugate_mul U

/-- Multiplicativity of the adjugate: `adjugate (A * B) = adjugate B * adjugate A`. -/
theorem smaSymbol_mul_distrib {K : Type*} [CommRing K]
    (A B : Matrix ι ι K) : adjugate (A * B) = adjugate B * adjugate A :=
  adjugate_mul_distrib A B

end CayleyHamilton

/-! ### Section 2 — Symmetry of the principal symbol -/

section Symmetry

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [CommRing K]

/-- **Symmetry propagation**: if U is symmetric then `adjugate U` is symmetric. -/
theorem smaSymbol_isSymm {U : Matrix ι ι K} (hU : U.IsSymm) : (adjugate U).IsSymm :=
  hU.adjugate

/-- Equivalent transpose formulation: `Uᵀ = U → (adjugate U)ᵀ = adjugate U`. -/
theorem smaSymbol_transpose_eq {U : Matrix ι ι K} (hU : Uᵀ = U) :
    (adjugate U)ᵀ = adjugate U :=
  Matrix.IsSymm.adjugate hU

/-- The inverse of a symmetric matrix is symmetric. -/
theorem smaSymbol_inv_isSymm {K : Type*} [CommRing K]
    {U : Matrix ι ι K} (hU : U.IsSymm) : (U⁻¹).IsSymm :=
  hU.inv

/-- On the SMA hypersurface `det U = c` with `c ≠ 0`, the Legendre transform `U ↦ U⁻¹`
preserves symmetry. -/
theorem smaLegendre_isSymm {K : Type*} [Field K]
    {U : Matrix ι ι K} (hU : U.IsSymm) : (U⁻¹).IsSymm :=
  hU.inv

end Symmetry

/-! ### Section 3 — Determinant of the principal symbol -/

section SymbolDet

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Symbol determinant formula**: `det (adjugate U) = (det U) ^ (Fintype.card ι - 1)`.
The principal symbol is non-degenerate precisely when det U ≠ 0. -/
theorem smaSymbol_det {K : Type*} [CommRing K] (U : Matrix ι ι K) :
    det (adjugate U) = det U ^ (Fintype.card ι - 1) :=
  det_adjugate U

/-- **4D specialisation**: `det (adjugate U) = (det U) ^ 3` for 4×4 matrices. -/
theorem smaSymbol_det_n4 {K : Type*} [CommRing K] (U : Matrix (Fin 4) (Fin 4) K) :
    det (adjugate U) = det U ^ 3 := by
  rw [det_adjugate, Fintype.card_fin]

/-- **5D specialisation**: `det (adjugate U) = (det U) ^ 4` for 5×5 matrices. -/
theorem smaSymbol_det_n5 {K : Type*} [CommRing K] (U : Matrix (Fin 5) (Fin 5) K) :
    det (adjugate U) = det U ^ 4 := by
  rw [det_adjugate, Fintype.card_fin]

/-- **4D non-degeneracy**: `det U = c` and `c ≠ 0` imply `det (adjugate U) ≠ 0`
(equivalently `det (adjugate U) = c ^ 3 ≠ 0`). -/
theorem smaSymbol_nondegenerate_n4 {K : Type*} [CommRing K] [NoZeroDivisors K]
    (U : Matrix (Fin 4) (Fin 4) K) {c : K} (hU : det U = c) (hc : c ≠ 0) :
    det (adjugate U) ≠ 0 := by
  rw [smaSymbol_det_n4, hU]; exact pow_ne_zero 3 hc

/-- **5D non-degeneracy**: `det U = c` and `c ≠ 0` imply `det (adjugate U) ≠ 0`
(equivalently `det (adjugate U) = c ^ 4 ≠ 0`). -/
theorem smaSymbol_nondegenerate_n5 {K : Type*} [CommRing K] [NoZeroDivisors K]
    (U : Matrix (Fin 5) (Fin 5) K) {c : K} (hU : det U = c) (hc : c ≠ 0) :
    det (adjugate U) ≠ 0 := by
  rw [smaSymbol_det_n5, hU]; exact pow_ne_zero 4 hc

/-- **4D value**: on the SMA hypersurface `det U = c`, `det (adjugate U) = c ^ 3`. -/
theorem smaSymbol_det_n4_on_sma {K : Type*} [CommRing K]
    (U : Matrix (Fin 4) (Fin 4) K) {c : K} (hU : det U = c) :
    det (adjugate U) = c ^ 3 := by
  rw [smaSymbol_det_n4, hU]

/-- **5D value**: on the SMA hypersurface `det U = c`, `det (adjugate U) = c ^ 4`. -/
theorem smaSymbol_det_n5_on_sma {K : Type*} [CommRing K]
    (U : Matrix (Fin 5) (Fin 5) K) {c : K} (hU : det U = c) :
    det (adjugate U) = c ^ 4 := by
  rw [smaSymbol_det_n5, hU]

end SymbolDet

/-! ### Section 4 — Symbol as scaled inverse (over a field) -/

section ScaledInverse

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Symbol as scaled inverse**: over a field, `det U = c ≠ 0` implies `adjugate U = c • U⁻¹`.
The principal symbol is a non-degenerate rescaling of the inverse Hessian metric `g = G⁻¹`. -/
theorem smaSymbol_eq_smul_inv {K : Type*} [Field K] (U : Matrix ι ι K)
    {c : K} (hU : det U = c) (hc : c ≠ 0) : adjugate U = c • U⁻¹ := by
  rw [inv_def, hU, Ring.inverse_eq_inv, smul_smul, mul_inv_cancel₀ hc, one_smul]

/-- **On det U = 1**: `adjugate U = U⁻¹`. The 5D SMA equation `det U = 1` has
`G(U) = adj U = U⁻¹`, so the conformal structure is `g = U`. -/
theorem smaSymbol_eq_inv_of_detOne {K : Type*} [Field K] (U : Matrix ι ι K)
    (hU : det U = 1) : adjugate U = U⁻¹ := by
  have := smaSymbol_eq_smul_inv U hU one_ne_zero
  rwa [one_smul] at this

end ScaledInverse

/-! ### Section 5 — SL_n invariance -/

section SLinvariance

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [CommRing K]

/-- **SL_n invariance**: if `det P = 1` then `det (P * U * Pᵀ) = det U`.
The SMA equation `det U = c` is preserved under the conjugation `U ↦ P U Pᵀ`. -/
theorem smaDet_conj_sl (U P : Matrix ι ι K) (hP : det P = 1) :
    det (P * U * Pᵀ) = det U := by
  rw [det_mul, det_mul, det_transpose, hP, one_mul, mul_one]

/-- **SL_n invariance via the SpecialLinearGroup**: `P ∈ SL_n(K)` preserves `det U`. -/
theorem smaDet_conj_SL (U : Matrix ι ι K) (P : Matrix.SpecialLinearGroup ι K) :
    det ((P : Matrix ι ι K) * U * (P : Matrix ι ι K)ᵀ) = det U :=
  smaDet_conj_sl U P (Matrix.SpecialLinearGroup.det_coe P)

/-- **SMA polynomial invariance**: `P * U * Pᵀ` lies on the same SMA hypersurface as U. -/
theorem smaDet_conj_sl_polynomial (U P : Matrix ι ι K) (hP : det P = 1) (c : K) :
    smaDet (P * U * Pᵀ) c = smaDet U c := by
  simp [smaDet, smaDet_conj_sl U P hP]

/-- Adjugate is anti-multiplicative under congruence transforms (holds for all P). -/
theorem smaSymbol_conj_sl {K : Type*} [CommRing K] (U P : Matrix ι ι K) :
    adjugate (P * U * Pᵀ) = adjugate Pᵀ * adjugate U * adjugate P := by
  rw [adjugate_mul_distrib, adjugate_mul_distrib]
  exact (mul_assoc _ _ _).symm

end SLinvariance

/-! ### Section 6 — Legendre-transform self-duality -/

section Legendre

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Legendre self-duality**: `det (U⁻¹) = (det U)⁻¹` over a field.
The SMA constraint `det U = c` is self-dual under `U ↦ U⁻¹`:
the Legendre transform sends the hypersurface `{det U = c}` to `{det U = c⁻¹}`.
(When `det U = 0`, both sides vanish: `U⁻¹ = 0` by convention, and `0⁻¹ = 0`.) -/
theorem smaDet_inv_legendre {K : Type*} [Field K] (U : Matrix ι ι K) :
    det U⁻¹ = (det U)⁻¹ := by
  rw [det_nonsing_inv, Ring.inverse_eq_inv]

/-- For `det U = c`, the inverse satisfies `det (U⁻¹) = c⁻¹`. -/
theorem smaDet_inv_legendre_of {K : Type*} [Field K] (U : Matrix ι ι K)
    {c : K} (hU : det U = c) : det U⁻¹ = c⁻¹ := by
  rw [smaDet_inv_legendre, hU]

/-- Self-duality: `det U = c` iff `det (U⁻¹) = c⁻¹` (holds for all c, including c = 0). -/
theorem smaDet_inv_self_dual {K : Type*} [Field K] (U : Matrix ι ι K) (c : K) :
    det U = c ↔ det U⁻¹ = c⁻¹ := by
  rw [smaDet_inv_legendre]
  constructor
  · exact congrArg Inv.inv
  · intro h; have := congrArg Inv.inv h; rwa [inv_inv, inv_inv] at this

end Legendre

end IntegrableSystems.HeavenlyLattice.FKN5DDetControl
