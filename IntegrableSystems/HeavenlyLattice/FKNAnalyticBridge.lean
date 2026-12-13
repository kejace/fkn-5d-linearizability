module

public import Mathlib
public import IntegrableSystems.HeavenlyLattice.FKNProlongation
public import IntegrableSystems.HeavenlyLattice.FKNThirdJetObstruction
public import IntegrableSystems.HeavenlyLattice.FKNGibbonsTsarev
public import IntegrableSystems.HeavenlyLattice.FKNGTDerivation
public import IntegrableSystems.HeavenlyLattice.FKNNullPairDichotomy
public import IntegrableSystems.HeavenlyLattice.FKNNullPairToTwoFlat
public import IntegrableSystems.HeavenlyLattice.FKNGTCovariance
public import IntegrableSystems.HeavenlyLattice.FKNBoundarySymbolRank
public import IntegrableSystems.HeavenlyLattice.FKNCurvatureAndDiscriminant
public import IntegrableSystems.HeavenlyLattice.FKNRealFormsObstruction
import all IntegrableSystems.HeavenlyLattice.FKNNullPairToTwoFlat

public section

/-!
# Audited analytic boundary: proved algebraic consequences and outstanding work

This module supersedes the *scope description* of `FKNMainTheorems`, without
claiming that its abstract orbit predicates have been instantiated.

Main results and exact scope:

* `exists_symbol_factorization`, `exists_symbol_normalization`: every invertible
  symmetric symbol over an algebraically closed characteristic-zero field admits
  `G = Q Qᵀ` and an invertible congruence taking it to the identity (M2/L7).
* `nullPair_congruence_iff`, `quartic_divisibility_congruence_iff`,
  `gauss_ricci_congruence_iff`: congruence covariance of null-pair vanishing,
  quartic divisibility, and vanishing of the Gauss Weyl class (M2/L7).
* `twoFlat_invariants`: quartic divisibility and a symmetric Ricci parameter for
  an arbitrary nondegenerate symbol, without an identity-symbol premise (M2).
* `gtFormalTest_doublePole`, `gtFormalTest_twoFlat`: the actual rational GT test
  on regular COMPLEX null triples implies the double-pole identity, all-pairs
  vanishing, and the preceding intrinsic invariants, in dimension at least five.
  The passage to the pole is proved, not included in the test (B1/B2/L6/L7).
* `adapted_parameter_zero`: the complex formal test excludes every nonzero
  adapted cubic parameter (the algebraic final obstruction of M7).
* `analytic_determinant_nonflat`: CK plus the stated coordinate-curvature bridge
  produces a real analytic determinant solution with non-Ricci curvature at zero
  (L4/M5, conditional analytic scope).
* `real_model_obstructions`: complexified GT failure and a real compatible
  cubic curvature obstruction for every diagonal real signature (B2/L7).

The four requested manuscript theorems are NOT yet theorems of this module:

| Manuscript result | Remaining obligation beyond the proved results below |
| --- | --- |
| 1.1, GT linearization | reconstruct the full Hessian and its geometric prolongations |
| 1.2, orbit classification | the same reconstruction, plus model/germ identification |
| 1.3, solution flatness | principal solution-curvature test and its geometric transport |
| 1.4, all real forms | global incidence presentation, conjugacy and real descent |

In particular F1d explicitly leaves extraction of the symmetric quadratic factor
and reconstruction of `H = gaugeHessian G B + ricciHessian G S` open. None of
`firstProlongation_eq_smul`, `secondProlongation_eq_zero`, or the rank certificate
supplies that statement. It is an ALGEBRAIC gap, not an analytic interface. The
normalized matrix-map prolongation also still needs identification with geometric
prolongations. Adding a field asserting classification, linearization, or this
Hessian identity to a structure called analytic would conceal these gaps.

`CKJetRealization`, `FiniteTypeUniqueness` and `LagrangianGraphCurvature` below
state analytic obligations using actual functions, derivatives and neighborhoods.
`GTFormalTest` is the definition of the formal compatibility convention. These
interfaces contain no orbit or algebraic classification field. The permitted
Tier-2 obligations on nonlinear rational coordinate order, global Grassmannian
presentations and chart-to-Taylor identification remain as documented in the
source modules; they are not silently asserted here. No theorem below identifies
kernel consistency with analytic existence.
-/

noncomputable section

namespace IntegrableSystems.HeavenlyLattice.FKNAnalyticBridge

open scoped BigOperators Topology
open Matrix Filter
open FKNGibbonsTsarev FKNGTCovariance

abbrev Mat (K : Type*) (n : ℕ) := Matrix (Fin n) (Fin n) K
abbrev Vec (K : Type*) (n : ℕ) := Fin n → K
abbrev Hess (K : Type*) [Field K] (n : ℕ) := Mat K n →ₗ[K] Mat K n →ₗ[K] K
abbrev Third (K : Type*) [Field K] (n : ℕ) :=
  Mat K n →ₗ[K] Mat K n →ₗ[K] Mat K n →ₗ[K] K


variable {K : Type*} [Field K] [CharZero K] {n : ℕ}

/-- Vanishing on all orthogonal null pairs for the actual symbol. -/
@[expose] def NullPair (G : Mat K n) (H : Hess K n) : Prop :=
  ∀ x y, gDot G x x = 0 → gDot G y y = 0 → gDot G x y = 0 →
    H (rankOne x) (rankOne y) = 0

/-- The symbol's actual quadratic polynomial. -/
@[expose] def symbolPolynomial (G : Mat K n) : MvPolynomial (Fin n) K :=
  ∑ a, ∑ b, MvPolynomial.C (G a b) * MvPolynomial.X a * MvPolynomial.X b

/-- Polynomial substitution by the transpose of a linear coordinate change. -/
@[expose] def substitute (A : Mat K n) :
    MvPolynomial (Fin n) K →+* MvPolynomial (Fin n) K :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun j ↦ ∑ i, MvPolynomial.C (A i j) * MvPolynomial.X i)

omit [CharZero K] in
/-- Evaluation of the symbol polynomial agrees with the bilinear convention. -/
theorem eval_symbolPolynomial (G : Mat K n) (x : Vec K n) :
    MvPolynomial.eval x (symbolPolynomial G) = gDot G x x := by
  simp only [symbolPolynomial, map_sum, map_mul, MvPolynomial.eval_C,
    MvPolynomial.eval_X, gDot]
  congr 1; ext a; congr 1; ext b; ring

omit [CharZero K] in
/-- Substitution is the actual linear change on evaluation vectors. -/
theorem eval_substitute (A : Mat K n) (p : MvPolynomial (Fin n) K) (x : Vec K n) :
    MvPolynomial.eval x (substitute A p) = MvPolynomial.eval (Aᵀ *ᵥ x) p := by
  change MvPolynomial.eval x (MvPolynomial.eval₂ _ _ p) = _
  rw [MvPolynomial.eval_eval₂]
  congr 1
  · ext c; simp
  · funext j
    simp [Matrix.mulVec, dotProduct]

/-- The polynomial itself transforms, not just its zero set. -/
theorem substitute_symbol (A G : Mat K n) :
    substitute A (symbolPolynomial G) = symbolPolynomial (A * G * Aᵀ) := by
  apply MvPolynomial.funext
  intro x
  rw [eval_substitute, eval_symbolPolynomial, eval_symbolPolynomial, congr_pairing]

/-- The actual characteristic quartic obeys the same substitution law. -/
theorem substitute_quartic (A : Mat K n) (H : Hess K n) :
    substitute A (FKNNullPairToTwoFlat.hessianQuartic H) = FKNNullPairToTwoFlat.hessianQuartic
      (congrH A H) := by
  apply MvPolynomial.funext
  intro x
  rw [eval_substitute, FKNNullPairToTwoFlat.eval_hessianQuartic,
    FKNNullPairToTwoFlat.eval_hessianQuartic]
  exact (congrArg₂ (fun U V ↦ H U V) (congrMap_rankOne A x)
    (congrMap_rankOne A x)).symm

/-- An inverse linear substitution restores every polynomial. -/
theorem substitute_inverse (A B : Mat K n) (hBA : B * A = 1)
    (p : MvPolynomial (Fin n) K) : substitute B (substitute A p) = p := by
  apply MvPolynomial.funext
  intro x
  rw [eval_substitute, eval_substitute, inverse_transpose_transport A B hBA]

/-- Divisibility is invariant under invertible congruence. -/
theorem quartic_divisibility_congruence_iff (A B G : Mat K n)
    (hBA : B * A = 1) (H : Hess K n) :
    symbolPolynomial (A * G * Aᵀ) ∣ FKNNullPairToTwoFlat.hessianQuartic (congrH A H) ↔
      symbolPolynomial G ∣ FKNNullPairToTwoFlat.hessianQuartic H := by
  rw [← substitute_symbol, ← substitute_quartic]
  constructor
  · intro h
    have h' := map_dvd (substitute B) h
    simpa only [substitute_inverse A B hBA] using h'
  · exact map_dvd (substitute A)

omit [CharZero K] in
/-- Null-pair vanishing is covariant under the same actual Hessian pullback. -/
theorem nullPair_congruence_iff (A B G : Mat K n) (hBA : B * A = 1)
    (H : Hess K n) : NullPair (A * G * Aᵀ) (congrH A H) ↔ NullPair G H := by
  constructor
  · intro h x y hx hy hxy
    have h' := h (Bᵀ *ᵥ x) (Bᵀ *ᵥ y)
      (by rwa [congr_pairing_invariant A B G hBA])
      (by rwa [congr_pairing_invariant A B G hBA])
      (by rwa [congr_pairing_invariant A B G hBA])
    simpa only [congrH, LinearMap.compl₂_apply, LinearMap.comp_apply,
      congrMap_rankOne, inverse_transpose_transport A B hBA] using h'
  · intro h x y hx hy hxy
    simpa only [congrH, LinearMap.compl₂_apply, LinearMap.comp_apply,
      congrMap_rankOne] using h (Aᵀ *ᵥ x) (Aᵀ *ᵥ y) (by rwa [← congr_pairing])
        (by rwa [← congr_pairing]) (by rwa [← congr_pairing])

/-- Nondegeneracy removes every zero entry from the existing diagonal normal form. -/
theorem exists_symbol_factorization [IsAlgClosed K] (G : Mat K n)
    (hG : G.IsSymm) (hd : G.det ≠ 0) :
    ∃ Q : Mat K n, Q.det ≠ 0 ∧ G = Q * Qᵀ := by
  classical
  obtain ⟨Q, hQ, Z, he⟩ := FKNBoundarySymbolRank.exists_congruence_normal_form hG
  have hZ : Z = ∅ := by
    by_contra hz
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hz
    have hd0 : (FKNBoundarySymbolRank.normal (R := K) Z).det = 0 := by
      rw [FKNBoundarySymbolRank.normal, Matrix.det_diagonal]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    exact hd (by rw [he, Matrix.det_mul, Matrix.det_mul, hd0, mul_zero, zero_mul])
  refine ⟨Q, hQ, ?_⟩
  simpa [hZ, FKNBoundarySymbolRank.normal] using he

/-- The requested identity chart is constructed from symmetry and invertibility. -/
theorem exists_symbol_normalization [IsAlgClosed K] (G : Mat K n)
    (hG : G.IsSymm) (hd : G.det ≠ 0) :
    ∃ A B : Mat K n, B * A = 1 ∧ A * B = 1 ∧ A * G * Aᵀ = 1 := by
  obtain ⟨Q, hQ, rfl⟩ := exists_symbol_factorization G hG hd
  have hL := Matrix.nonsing_inv_mul Q hQ.isUnit
  have hR := Matrix.mul_nonsing_inv Q hQ.isUnit
  refine ⟨Q⁻¹, Q, hR, hL, ?_⟩
  calc
    Q⁻¹ * (Q * Qᵀ) * Q⁻¹ᵀ = (Q⁻¹ * Q) * (Q⁻¹ * Q)ᵀ := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = 1 := by rw [hL]; simp

/-- Coordinate multilinear Gauss contraction. Its values are defined from `H`. -/
@[expose] def gaussForm (H : Hess K n) : (Fin 4 → Vec K n) →ₘₗ[K] K :=
  MultilinearMap.mk' (fun v ↦ FKNNullPairToTwoFlat.curvature H (v 0) (v 1) (v 2) (v 3)) (by
    intro v i x y
    fin_cases i <;>
      simp [FKNNullPairToTwoFlat.curvature, Function.update,
        show ∀ x y z : Vec K n, FKNNullPairToTwoFlat.symProduct (x + y) z =
          FKNNullPairToTwoFlat.symProduct x z + FKNNullPairToTwoFlat.symProduct y z from
          fun x y z ↦ by ext a b; simp [FKNNullPairToTwoFlat.symProduct]; ring,
        show ∀ x y z : Vec K n, FKNNullPairToTwoFlat.symProduct x (y + z) =
          FKNNullPairToTwoFlat.symProduct x y + FKNNullPairToTwoFlat.symProduct x z from
          fun x y z ↦ by ext a b; simp [FKNNullPairToTwoFlat.symProduct]; ring] <;> ring) (by
    intro v i t x
    fin_cases i <;>
      simp [Function.update,
        show ∀ x y : Vec K n, FKNNullPairToTwoFlat.symProduct (t • x) y = t •
          FKNNullPairToTwoFlat.symProduct x y from
          fun x y ↦ by ext a b; simp [FKNNullPairToTwoFlat.symProduct]; ring,
        show ∀ x y : Vec K n, FKNNullPairToTwoFlat.symProduct x (t • y) = t •
          FKNNullPairToTwoFlat.symProduct x y from
          fun x y ↦ by ext a b; simp [FKNNullPairToTwoFlat.symProduct]; ring,
        FKNNullPairToTwoFlat.curvature, map_smul, smul_eq_mul] <;> ring)

/-- Equality on coordinate basis entries gives equality on every four-vector test. -/
theorem curvature_ext (H E : Hess K n)
    (he : FKNProlongation.gaussTensor (fun M N ↦ H M N) = FKNProlongation.gaussTensor (fun M N ↦ E
      M N))
    (x y z w : Vec K n) : FKNNullPairToTwoFlat.curvature H x y z w = FKNNullPairToTwoFlat.curvature
      E x y z w := by
  have h : gaussForm H = gaussForm E := by
    apply Module.Basis.ext_multilinear (fun _ : Fin 4 ↦ Pi.basisFun K (Fin n))
    intro v
    simpa only [gaussForm, MultilinearMap.mk'_apply, Pi.basisFun_apply,
      FKNNullPairToTwoFlat.curvature_basis] using congrFun (congrFun (congrFun (congrFun he (v 0))
        (v 1)) (v 2)) (v 3)
  exact congrArg (fun f ↦ f ![x, y, z, w]) h

/-- A bilinear presentation of the gauge Hessian, with ordinary trace pairings. -/
@[expose] def gauge (G S : Mat K n) : Hess K n :=
  (conormal G).smulRight (conormal S) + (conormal S).smulRight (conormal G)

/-- The coordinate Gauss tensor of the gauge is the metric product. -/
theorem gauss_gauge (G S : Mat K n) (hG : G.IsSymm) (hS : S.IsSymm) :
    FKNProlongation.gaussTensor (fun M N ↦ gauge G S M N) = FKNProlongation.kulkarniNomizu G S := by
  have hg : (fun M N ↦ gauge G S M N) = FKNProlongation.gaugeHessian G S := by
    funext M N
    simp only [gauge, LinearMap.add_apply, LinearMap.smulRight_apply,
      LinearMap.smul_apply, smul_eq_mul, conormal_apply, FKNProlongation.gaugeHessian]
    ring
  rw [hg]
  exact FKNProlongation.gauss_gauge G S hG hS

/-- Vector contractions of the Gauss tensor transform by the actual congruence. -/
theorem curvature_congruence (A : Mat K n) (H : Hess K n) (x y z w : Vec K n) :
    FKNNullPairToTwoFlat.curvature (congrH A H) x y z w =
      FKNNullPairToTwoFlat.curvature H (Aᵀ *ᵥ x) (Aᵀ *ᵥ y) (Aᵀ *ᵥ z) (Aᵀ *ᵥ w) := by
  have hsp (x y : Vec K n) : FKNNullPairToTwoFlat.symProduct x y = symOuter x y := by
    ext a b
    simp only [FKNNullPairToTwoFlat.symProduct, symOuter, Matrix.of_apply]
    ring
  simp only [FKNNullPairToTwoFlat.curvature, hsp, congrH,
    LinearMap.compl₂_apply, LinearMap.comp_apply]
  change H (congrMap A (symOuter x z)) (congrMap A (symOuter y w)) -
    H (congrMap A (symOuter x w)) (congrMap A (symOuter y z)) = _
  simp only [congrMap_symOuter]

omit [CharZero K] in
/-- Congruence of a gauge is derived from trace cyclicity. -/
theorem congr_gauge (A G S : Mat K n) :
    congrH A (gauge G S) = gauge (A * G * Aᵀ) (A * S * Aᵀ) := by
  have hc (G U : Mat K n) : conormal G (congrMap A U) =
      conormal (A * G * Aᵀ) U := by
    simp only [conormal_apply, congrMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm A]
    simp only [Matrix.mul_assoc]
  ext U V
  change conormal G (congrMap A U) * conormal S (congrMap A V) +
    conormal S (congrMap A U) * conormal G (congrMap A V) = _
  simp only [hc]
  rfl

/-- Ricci type, equivalently zero Gauss Weyl class, without a chosen metric chart. -/
@[expose] def GaussRicci (G : Mat K n) (H : Hess K n) : Prop :=
  ∃ S : Mat K n, S.IsSymm ∧
    FKNProlongation.gaussTensor (fun M N ↦ H M N) = FKNProlongation.kulkarniNomizu G S

/-- Zero Gauss Weyl class is covariant in both directions. -/
theorem gauss_ricci_congruence_iff (A B G : Mat K n) (hBA : B * A = 1)
    (hG : G.IsSymm) (H : Hess K n) :
    GaussRicci (A * G * Aᵀ) (congrH A H) ↔ GaussRicci G H := by
  have pull (A G : Mat K n) (hG : G.IsSymm) (H : Hess K n)
      (h : GaussRicci G H) : GaussRicci (A * G * Aᵀ) (congrH A H) := by
    obtain ⟨S, hS, he⟩ := h
    refine ⟨A * S * Aᵀ, ?_, ?_⟩
    · simp only [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose,
        hS.eq, Matrix.mul_assoc]
    · have he' := he.trans (gauss_gauge G S hG hS).symm
      have heq : FKNProlongation.gaussTensor (fun M N ↦ congrH A H M N) =
          FKNProlongation.gaussTensor (fun M N ↦ congrH A (gauge G S) M N) := by
        funext a b c d
        rw [← FKNNullPairToTwoFlat.curvature_basis, ← FKNNullPairToTwoFlat.curvature_basis,
          curvature_congruence,
          curvature_congruence]
        exact curvature_ext H (gauge G S) he' _ _ _ _
      rw [heq, congr_gauge]
      exact gauss_gauge _ _
        (by simp [Matrix.IsSymm, Matrix.transpose_mul, hG.eq, Matrix.mul_assoc])
        (by simp [Matrix.IsSymm, Matrix.transpose_mul, hS.eq, Matrix.mul_assoc])
  refine ⟨fun h ↦ ?_, pull A G hG H⟩
  have hsym : (A * G * Aᵀ).IsSymm := by
    simp [Matrix.IsSymm, Matrix.transpose_mul, hG.eq, Matrix.mul_assoc]
  have h' := pull B (A * G * Aᵀ) hsym (congrH A H) h
  have hmat : B * (A * G * Aᵀ) * Bᵀ = G := by
    calc
      _ = (B * A) * G * (B * A)ᵀ := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = G := by rw [hBA]; simp
  have hh : congrH B (congrH A H) = H := by
    have hc (U : Mat K n) : congrMap A (congrMap B U) = U := by
      change Aᵀ * (Bᵀ * U * B) * A = U
      calc
        _ = (B * A)ᵀ * U * (B * A) := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = U := by rw [hBA]; simp
    ext U V
    exact congrArg₂ (fun X Y ↦ H X Y) (hc U) (hc V)
  simpa only [hmat, hh] using h'

omit [CharZero K] in
private lemma rankOne_agrees (x : Vec K n) :
    FKNNullPairToTwoFlat.rankOne x = rankOne x := by
  rw [FKNNullPairToTwoFlat.rankOne_expansion]
  ext a b
  simp [rankOne, Matrix.single_apply, Matrix.sum_apply, ite_and]

/-- Both intrinsic two-flat invariants for every nondegenerate symmetric symbol. -/
theorem twoFlat_invariants [IsAlgClosed K] (hn : 4 ≤ n) (G : Mat K n)
    (hG : G.IsSymm) (hd : G.det ≠ 0) (H : Hess K n)
    (hs : ∀ M N, M.IsSymm → N.IsSymm → H M N = H N M) (hH : NullPair G H) :
    symbolPolynomial G ∣ FKNNullPairToTwoFlat.hessianQuartic H ∧ GaussRicci G H := by
  obtain ⟨A, B, hBA, _, hnorm⟩ := exists_symbol_normalization G hG hd
  have hnull := (nullPair_congruence_iff A B G hBA H).2 hH
  rw [hnorm] at hnull
  have hs' : ∀ M N, M.IsSymm → N.IsSymm → congrH A H M N = congrH A H N M := by
    intro M N hM hN
    apply hs
    · simp [congrMap, Matrix.IsSymm, Matrix.transpose_mul, hM.eq, Matrix.mul_assoc]
    · simp [congrMap, Matrix.IsSymm, Matrix.transpose_mul, hN.eq, Matrix.mul_assoc]
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) (by decide : 0 < 2)
  have hv : FKNNullPairToTwoFlat.NullPairVanishing (congrH A H) := by
    intro x y hx hy hxy
    rw [rankOne_agrees x, rankOne_agrees y]
    exact hnull x y (by simpa only [gDot_one, FKNNullPairToTwoFlat.dot, dotProduct] using hx)
      (by simpa only [gDot_one, FKNNullPairToTwoFlat.dot, dotProduct] using hy)
      (by simpa only [gDot_one, FKNNullPairToTwoFlat.dot, dotProduct] using hxy)
  obtain ⟨hq, _, hR⟩ :=
    FKNNullPairToTwoFlat.twoFlat_invariants_of_null_pair_vanishing_on_symm hn i hi _ hs' hv
  have hp : symbolPolynomial (1 : Mat K n) = FKNNullPairToTwoFlat.normPolynomial := by
    apply MvPolynomial.funext
    intro x
    simp only [eval_symbolPolynomial, gDot_one, FKNNullPairToTwoFlat.eval_normPolynomial,
      FKNNullPairToTwoFlat.dot, dotProduct]
  constructor
  · apply (quartic_divisibility_congruence_iff A B G hBA H).mp
    simpa only [hnorm, hp] using hq
  · apply (gauss_ricci_congruence_iff A B G hBA hG H).mp
    simpa only [hnorm, GaussRicci] using hR

section ComplexFormalTest

/-- The formal hydrodynamic compatibility convention, at every point of a family.
The residual is computed by differentiating the cubic Taylor model. Only regular
complex null triples are tested; no pole specialization is a field of this structure. -/
structure GTFormalTest {Point : Type*}
    (data : Point → FKNGTDerivation.TaylorData ℂ n) : Prop where
  residual : ∀ p x y z, gDot (data p).G x x = 0 → gDot (data p).G y y = 0 →
    gDot (data p).G z z = 0 → gDot (data p).G x y ≠ 0 →
    gDot (data p).G x z ≠ 0 → gDot (data p).G y z ≠ 0 →
    FKNGTDerivation.DzB (data p) x y z -
      FKNGTDerivation.B (data p) x z * FKNGTDerivation.B (data p) y z = 0

/-- The definition implies vanishing of the derived numerator on its regular domain. -/
theorem gtFormalTest_cleared {Point : Type*}
    {data : Point → FKNGTDerivation.TaylorData ℂ n} (test : GTFormalTest data)
    (p : Point) (x y z : Vec ℂ n)
    (hx : gDot (data p).G x x = 0) (hy : gDot (data p).G y y = 0)
    (hz : gDot (data p).G z z = 0) (ht : gDot (data p).G x y ≠ 0)
    (hr : gDot (data p).G x z ≠ 0) (hs : gDot (data p).G y z ≠ 0) :
    gtClearedPoly (data p).G (data p).H (fun A B C ↦ (data p).T A B C) x y z = 0 := by
  have he := FKNGTDerivation.gt_residual_cleared_eq (data p) x y z ht hr hs
  rw [test.residual p x y z hx hy hz ht hr hs, mul_zero] at he
  exact he.symm

private lemma rankOne_line (x y : Vec K n) (t : K) :
    rankOne (x + t • y) = rankOne x + (2 * t) • symOuter x y + t ^ 2 • rankOne y := by
  ext i j
  simp only [rankOne, symOuter, Matrix.of_apply, Pi.add_apply, Pi.smul_apply,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private lemma symOuter_line_left (x y z : Vec K n) (t : K) :
    symOuter (x + t • y) z = symOuter x z + t • symOuter y z := by
  ext i j
  simp only [symOuter, Matrix.of_apply, Pi.add_apply, Pi.smul_apply,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private lemma symOuter_line_right (x y z : Vec K n) (t : K) :
    symOuter x (y + t • z) = symOuter x y + t • symOuter x z := by
  ext i j
  simp only [symOuter, Matrix.of_apply, Pi.add_apply, Pi.smul_apply,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- On a vector line the cleared residual is a polynomial, hence continuous.
This uses multilinearity of the actual third derivative, with no density input. -/
theorem continuous_cleared_line (G : Mat ℂ n) (H : Hess ℂ n) (T : Third ℂ n)
    (x y a z : Vec ℂ n) :
    Continuous (fun t : ℂ ↦ gtClearedPoly G H (fun A B C ↦ T A B C) x (y + t • a) z) := by
  simp only [gtClearedPoly_expanded, cleared, rankOne_line, symOuter_line_left,
    symOuter_line_right, FKNNullPairDichotomy.gDot_eq_bilin,
    map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  fun_prop

/-- Regular complex triples imply the actual double-pole product on the divisor.
A null dual supplies the null line `y + t a`; limits specialize its polynomial
numerator at zero. Dependent pairs have zero pole vector identically. -/
theorem gtFormalTest_doublePole {Point : Type*}
    {data : Point → FKNGTDerivation.TaylorData ℂ n} (test : GTFormalTest data)
    (p : Point) (hd : (data p).G.det ≠ 0) :
    FKNNullPairDichotomy.DoublePoleHyp (data p).G (data p).H := by
  let J := data p
  let G := J.G
  let B := G.toBilin'
  have hB : B.Nondegenerate := LinearMap.BilinForm.nondegenerate_toBilin'_of_det_ne_zero' G hd
  have hsym : B.IsSymm := Matrix.isSymm_toBilin'_iff_isSymm.mpr J.symbol_symm
  intro x y z hx hy hz hxy hr hs
  by_cases hind : x ∈ Submodule.span ℂ {y}
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hind
    have hw : wVec G (c • y) y z = 0 := by
      ext i
      simp only [wVec, FKNNullPairDichotomy.gDot_eq_bilin, map_smul,
        LinearMap.smul_apply, smul_eq_mul, Pi.smul_apply, Pi.zero_apply]
      ring
    change J.H (rankOne (c • y)) (rankOne y) *
      J.H (rankOne (wVec G (c • y) y z)) (rankOne z) = 0
    rw [hw]
    have hzero : rankOne (0 : Vec ℂ n) = 0 := by ext i j; simp [rankOne]
    rw [hzero, map_zero, LinearMap.zero_apply, mul_zero]
  · obtain ⟨a, ha, hay, hax⟩ := FKNNullPairDichotomy.exists_null_dual B hsym hB y x
      (by simpa only [FKNNullPairDichotomy.gDot_eq_bilin] using hx)
      (by simpa only [FKNNullPairDichotomy.gDot_eq_bilin] using
        (gDot_comm J.symbol_symm y x).trans hxy) hind
    have hnull (t : ℂ) : gDot G (y + t • a) (y + t • a) = 0 := by
      rw [FKNNullPairDichotomy.gDot_eq_bilin]
      change B (y + t • a) (y + t • a) = 0
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        smul_eq_mul, show B y y = 0 by
          simpa only [FKNNullPairDichotomy.gDot_eq_bilin] using hy, ha, hay, hsym.eq y a]
      ring
    have hpair (t : ℂ) : gDot G x (y + t • a) = t := by
      rw [FKNNullPairDichotomy.gDot_eq_bilin]
      change B x (y + t • a) = t
      simp only [map_add, map_smul, smul_eq_mul, show B x y = 0 by
          simpa only [FKNNullPairDichotomy.gDot_eq_bilin] using hxy,
        hsym.eq x a, hax, mul_one, zero_add]
    have hc : Continuous (fun t : ℂ ↦ gDot G (y + t • a) z) := by
      simp only [FKNNullPairDichotomy.gDot_eq_bilin, map_add, map_smul,
        LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      fun_prop
    have hsz : ∀ᶠ t in 𝓝 (0 : ℂ), gDot G (y + t • a) z ≠ 0 :=
      hc.continuousAt.eventually_ne (by simpa using hs)
    have heq : (fun t : ℂ ↦ gtClearedPoly G J.H (fun A B C ↦ J.T A B C)
        x (y + t • a) z) =ᶠ[𝓝[≠] (0 : ℂ)] (fun _ ↦ 0) := by
      filter_upwards [self_mem_nhdsWithin, hsz.filter_mono nhdsWithin_le_nhds] with t ht hst
      exact gtFormalTest_cleared test p x (y + t • a) z hx (hnull t) hz
        (by change gDot G x (y + t • a) ≠ 0; rw [hpair]; exact ht) hr hst
    have hlim := (continuous_cleared_line G J.H J.T x y a z).continuousAt.tendsto.mono_left
      (show 𝓝[≠] (0 : ℂ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    have hlim0 := tendsto_const_nhds.congr' heq.symm
    have he : gtClearedPoly G J.H (fun A B C ↦ J.T A B C) x y z = 0 := by
      simpa using tendsto_nhds_unique hlim hlim0
    rw [gtClearedPoly_eq_doublePole_of_orth G J.H _ x y z hxy] at he
    exact (mul_eq_zero.mp (by simpa only [mul_assoc] using he)).resolve_left (by norm_num)

/-- The regular formal test forces vanishing on ALL complex orthogonal null pairs. -/
theorem gtFormalTest_nullPair (hn : 5 ≤ n) {Point : Type*}
    {data : Point → FKNGTDerivation.TaylorData ℂ n} (test : GTFormalTest data)
    (p : Point) (hd : (data p).G.det ≠ 0) : NullPair (data p).G (data p).H :=
  FKNNullPairDichotomy.h_vanishes_on_null_pairs hn _ (data p).symbol_symm hd _
    (gtFormalTest_doublePole test p hd)

/-- The pointwise algebraic consequence of Theorem 1.1, at every family point.
It asserts both intrinsic invariants for the unnormalized symbol, not germ linearization. -/
theorem gtFormalTest_twoFlat (hn : 5 ≤ n) {Point : Type*}
    {data : Point → FKNGTDerivation.TaylorData ℂ n} (test : GTFormalTest data)
    (hd : ∀ p, (data p).G.det ≠ 0) : ∀ p,
    symbolPolynomial (data p).G ∣ FKNNullPairToTwoFlat.hessianQuartic (data p).H ∧
      GaussRicci (data p).G (data p).H := by
  intro p
  exact twoFlat_invariants (by omega) _ (data p).symbol_symm (hd p) _
    (fun M N _ _ ↦ (data p).hessian_symm M N) (gtFormalTest_nullPair hn test p (hd p))

/-- The adapted-model obstruction with existence of its regular triple discharged. -/
theorem adapted_parameter_zero (hn : 4 ≤ n) (c : ℂ)
    (test : ∀ x y z : Vec ℂ n, gDot 1 x x = 0 → gDot 1 y y = 0 → gDot 1 z z = 0 →
      gDot 1 x y ≠ 0 → gDot 1 x z ≠ 0 → gDot 1 y z ≠ 0 →
      gtResidual 1 0 (fun A B C ↦ c * e3Polar 1 A B C) x y z = 0) : c = 0 := by
  obtain ⟨x, y, z, hx, hy, hz, ht, hr, hs⟩ :=
    exists_regular_null_triple hn Complex.I Complex.I_sq
  have h := test x y z hx hy hz ht hr hs
  rw [adapted_chart_divided_residual 1 Matrix.isSymm_one c x y z ht hr hs] at h
  exact neg_eq_zero.mp (((mul_eq_zero.mp h).resolve_right hs |> mul_eq_zero.mp).resolve_right hr)

end ComplexFormalTest

/-- Both obstructions at the real model point, after complexifying the GT data.
This is a model-point statement, not the global real-orbit list or CK realization. -/
theorem real_model_obstructions (hn : 4 ≤ n) (ε : Fin n → ℝ)
    (hε : FKNRealFormsObstruction.IsSignPattern ε) (c : ℂ) (hc : c ≠ 0) :
    (∃ x y z : Vec ℂ n,
      gDot (FKNRealFormsObstruction.complexSignature ε) x x = 0 ∧
      gDot (FKNRealFormsObstruction.complexSignature ε) y y = 0 ∧
      gDot (FKNRealFormsObstruction.complexSignature ε) z z = 0 ∧
      gDot (FKNRealFormsObstruction.complexSignature ε) x y ≠ 0 ∧
      gDot (FKNRealFormsObstruction.complexSignature ε) x z ≠ 0 ∧
      gDot (FKNRealFormsObstruction.complexSignature ε) y z ≠ 0 ∧
      gtClearedPoly (FKNRealFormsObstruction.complexSignature ε) 0
        (fun A B C ↦ c * e3Polar (FKNRealFormsObstruction.complexSignature ε) A B C)
          x y z ≠ 0) ∧
    (∃ T : Fin n → Fin n → Fin n → ℝ,
      (∀ i j k, T i j k = T j i k ∧ T i j k = T i k j) ∧
      (∀ k, ∑ i, ε i * T i i k = 0) ∧
      ¬ ∃ S : Mat ℝ n, S.IsSymm ∧ FKNRealFormsObstruction.signedHessianCurv ε T =
        FKNThirdJetObstruction.kulkarniNomizu (Matrix.diagonal ε) S) :=
  ⟨FKNRealFormsObstruction.complexified_gt_nonvanishing ε hε hn c hc,
    FKNRealFormsObstruction.real_signature_third_jet_obstruction ε hε hn⟩

section AnalyticInterfaces

open scoped Matrix.Norms.Elementwise

/-- Actual Hessian entries of a real scalar function. -/
@[expose] def solutionHessian (u : Vec ℝ n → ℝ) (x : Vec ℝ n) : Mat ℝ n :=
  fun i j ↦ iteratedFDeriv ℝ 2 u x ![Pi.single i 1, Pi.single j 1]

/-- Actual third derivatives, in the same coordinate convention as the cubic witness. -/
@[expose] def solutionThird (u : Vec ℝ n → ℝ) (x : Vec ℝ n)
    (i j k : Fin n) : ℝ :=
  iteratedFDeriv ℝ 3 u x ![Pi.single i 1, Pi.single j 1, Pi.single k 1]

/-- Actual fourth derivatives of a real scalar function. -/
@[expose] def solutionFourth (u : Vec ℝ n → ℝ) (x : Vec ℝ n)
    (i j k l : Fin n) : ℝ :=
  iteratedFDeriv ℝ 4 u x ![Pi.single i 1, Pi.single j 1, Pi.single k 1, Pi.single l 1]

/-- An actual local analytic solution of the scalar Hessian PDE `F(D²u) = 0`. -/
@[expose] def AnalyticPDESolution (F : Mat ℝ n → ℝ) (u : Vec ℝ n → ℝ) : Prop :=
  AnalyticAt ℝ u 0 ∧ ∀ᶠ x in 𝓝 0, F (solutionHessian u x) = 0

/-- The two differentiated PDE constraints on physical third and fourth jets.
They use actual Frechet derivatives of `F`, rather than unspecified compatibility. -/
structure CompatiblePDEJet (F : Mat ℝ n → ℝ) (U : Mat ℝ n)
    (T : Fin n → Fin n → Fin n → ℝ)
    (D : Fin n → Fin n → Fin n → Fin n → ℝ) : Prop where
  symmetric_third : FKNCurvatureAndDiscriminant.Symmetric3 T
  symmetric_fourth : FKNCurvatureAndDiscriminant.Symmetric4 D
  first : ∀ i, fderiv ℝ F U (fun a b ↦ T a b i) = 0
  second : ∀ i j, fderiv ℝ F U (fun a b ↦ D a b i j) +
    iteratedFDeriv ℝ 2 F U ![(fun a b ↦ T a b i), (fun a b ↦ T a b j)] = 0

/-- An analytic solution germ of the determinant-one equation at the origin. -/
@[expose] def DeterminantSolution (u : Vec ℝ n → ℝ) : Prop :=
  AnalyticAt ℝ u 0 ∧ ∀ᶠ x in 𝓝 0, (solutionHessian u x).det = 1

/-- CK realization of compatible third/fourth jets for a nondegenerate analytic
Hessian PDE. The determinant field is the version prescribing only the third jet;
CK chooses the higher coefficients. Neither field asserts curvature or an orbit. -/
structure CKJetRealization (n : ℕ) : Prop where
  realize : ∀ (F : Mat ℝ n → ℝ) (U G : Mat ℝ n)
    (T : Fin n → Fin n → Fin n → ℝ)
    (D : Fin n → Fin n → Fin n → Fin n → ℝ),
    AnalyticAt ℝ F U → U.IsSymm → G.IsSymm → G.det ≠ 0 → F U = 0 →
    (∀ M : Mat ℝ n, M.IsSymm → fderiv ℝ F U M = (G * M).trace) →
    CompatiblePDEJet F U T D →
    ∃ u : Vec ℝ n → ℝ, AnalyticPDESolution F u ∧ solutionHessian u 0 = U ∧
      solutionThird u 0 = T ∧ solutionFourth u 0 = D
  determinant : ∀ T : Fin n → Fin n → Fin n → ℝ,
    (∀ a b c, T a b c = T b a c ∧ T a b c = T a c b) →
    (∀ c, ∑ a, T a a c = 0) →
    ∃ u : Vec ℝ n → ℝ, DeterminantSolution u ∧
      solutionHessian u 0 = 1 ∧ solutionThird u 0 = T

/-- The value and derivatives through order three, as an actual ODE state space. -/
abbrev ThreeJetState (m : ℕ) :=
  ℝ × (Vec ℝ m →L[ℝ] ℝ) × (Vec ℝ m [×2]→L[ℝ] ℝ) × (Vec ℝ m [×3]→L[ℝ] ℝ)

/-- The jet lift of an actual function, rather than a relation supplied by a caller. -/
@[expose] def threeJetState {m : ℕ} (f : Vec ℝ m → ℝ) (x : Vec ℝ m) : ThreeJetState m :=
  (f x, fderiv ℝ f x, iteratedFDeriv ℝ 2 f x, iteratedFDeriv ℝ 3 f x)

/-- Radial uniqueness after the finite-type equation has been solved for fourth
jets, and analytic continuation on connected open coordinate domains.
No assertion that a particular hypersurface has this solved form is a field here.
The algebraic kernel statement is proved separately by `second_prolongation_closed`. -/
structure FiniteTypeUniqueness (m : ℕ) : Prop where
  radialODE : ∀ Φ : Vec ℝ m → ThreeJetState m → Vec ℝ m →L[ℝ] ThreeJetState m,
    ContDiff ℝ 1 (fun p : Vec ℝ m × ThreeJetState m ↦ Φ p.1 p.2) →
    ∀ f g : Vec ℝ m → ℝ, ContDiff ℝ 4 f → ContDiff ℝ 4 g →
      (∀ᶠ x in 𝓝 0, fderiv ℝ (threeJetState f) x = Φ x (threeJetState f x)) →
      (∀ᶠ x in 𝓝 0, fderiv ℝ (threeJetState g) x = Φ x (threeJetState g x)) →
      threeJetState f 0 = threeJetState g 0 → f =ᶠ[𝓝 0] g
  continuation : ∀ (S : Set (Vec ℝ m)) (f g : Vec ℝ m → ℝ),
    IsOpen S → IsPreconnected S → AnalyticOnNhd ℝ f S → AnalyticOnNhd ℝ g S →
    (∃ x ∈ S, f =ᶠ[𝓝 x] g) → Set.EqOn f g S

/-- Finite type is an algebraic theorem, and is never a field of the analytic interface. -/
theorem second_prolongation_closed (hn : 4 ≤ n) (ℓ : Mat K n →ₗ[K] K)
    (hs : ∀ W X Y Z, FKNProlongation.IsTraceFreeSymm W →
      FKNProlongation.IsTraceFreeSymm X → FKNProlongation.IsTraceFreeSymm Y →
      FKNProlongation.IsTraceFreeSymm Z →
      ℓ W * FKNProlongation.traceCubePolar X Y Z =
        ℓ Z * FKNProlongation.traceCubePolar X Y W) :
    ∀ W, FKNProlongation.IsTraceFreeSymm W → ℓ W = 0 :=
  FKNProlongation.secondProlongation_eq_zero hn ℓ hs

/-- Coordinate first derivatives of a metric field. -/
@[expose] def metricFirst (g : Vec ℝ n → Mat ℝ n) (x : Vec ℝ n) (a b c : Fin n) : ℝ :=
  fderiv ℝ (fun y ↦ g y a b) x (Pi.single c 1)

/-- Coordinate second derivatives of a metric field. -/
@[expose] def metricSecond (g : Vec ℝ n → Mat ℝ n) (x : Vec ℝ n)
    (a b c d : Fin n) : ℝ :=
  iteratedFDeriv ℝ 2 (fun y ↦ g y a b) x ![Pi.single c 1, Pi.single d 1]

/-- Coordinate Riemann tensor with the convention fixed in Astra M5.
Both metric derivatives and the inverse contraction are evaluated from `g`. -/
@[expose] def metricRiemann (g : Vec ℝ n → Mat ℝ n) (x : Vec ℝ n)
    (a b c d : Fin n) : ℝ :=
  let D := metricSecond g x
  let Γ := FKNCurvatureAndDiscriminant.christoffelLower (metricFirst g x)
  (D a d b c + D b c a d - D a c b d - D b d a c) / 2 +
    ∑ p, ∑ q, (g x)⁻¹ p q * (Γ p b c * Γ q a d - Γ p b d * Γ q a c)

/-- The actual inverse-adjugate symbol metric along a determinant solution. -/
@[expose] def determinantMetric (u : Vec ℝ n → ℝ) (x : Vec ℝ n) : Mat ℝ n :=
  (solutionHessian u x).adjugate⁻¹

/-- Coordinate-curvature derivation along actual Lagrangian solution graphs.
This specialized bridge has precisely the displayed sign/factor and no flatness,
classification or real-orbit premise. The full principal-curvature test for general
PDEs and symplectic transport on solution graphs remain outside this specialization. -/
structure LagrangianGraphCurvature (n : ℕ) : Prop where
  determinant : ∀ u : Vec ℝ n → ℝ, DeterminantSolution u → solutionHessian u 0 = 1 →
    metricRiemann (determinantMetric u) 0 =
      fun a b c d ↦ -(1 / 4 : ℝ) * FKNThirdJetObstruction.hessianCurv (solutionThird u 0) a b c d

/-- Genuine analytic content of the determinant exclusion, conditional only on the
CK and the specialized coordinate-curvature bridge. The witness is a real solution. -/
theorem analytic_determinant_nonflat (hn : 4 ≤ n) (ck : CKJetRealization n)
    (curv : LagrangianGraphCurvature n) :
    ∃ u : Vec ℝ n → ℝ, DeterminantSolution u ∧ solutionHessian u 0 = 1 ∧
      ¬ ∃ S : Mat ℝ n, S.IsSymm ∧ metricRiemann (determinantMetric u) 0 =
        FKNThirdJetObstruction.kulkarniNomizu 1 S := by
  obtain ⟨u, hu, hU, hT⟩ := ck.determinant (FKNThirdJetObstruction.witnessT n)
    (FKNThirdJetObstruction.witnessT_symm n)
    (FKNThirdJetObstruction.witnessT_traceFree n (by omega))
  refine ⟨u, hu, hU, ?_⟩
  have he : metricRiemann (determinantMetric u) 0 =
      FKNCurvatureAndDiscriminant.coordinateRiemann (FKNThirdJetObstruction.witnessT n)
        (fun _ _ _ _ ↦ 0) := by
    rw [curv.determinant u hu hU, hT]
    funext a b c d
    exact (FKNCurvatureAndDiscriminant.coordinateRiemann_hessian
      (FKNThirdJetObstruction.witnessT_symm n) (by intro a b c d; exact ⟨rfl, rfl, rfl⟩)
      a b c d).symm
  rw [he]
  exact FKNCurvatureAndDiscriminant.coordinateRiemann_witness_not_ricciType hn
    (by intro a b c d; exact ⟨rfl, rfl, rfl⟩)

end AnalyticInterfaces

end IntegrableSystems.HeavenlyLattice.FKNAnalyticBridge
