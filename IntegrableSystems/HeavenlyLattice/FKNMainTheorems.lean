module

public import IntegrableSystems.HeavenlyLattice.FKN5DDetControl
public import IntegrableSystems.HeavenlyLattice.FKNProlongation
public import IntegrableSystems.HeavenlyLattice.FKNCayleySylvester
public import IntegrableSystems.HeavenlyLattice.FKNThirdJetObstruction
public import IntegrableSystems.HeavenlyLattice.FKNRealDescent

/-!
# Milestone 2A-1: algebraic assembly and explicit geometric interfaces

This file assembles Draft 1 of `fkn5d-m2a1-theorems-abc`. It proves the algebraic
implications in every stated dimension. Germs, solution spaces and orbit predicates
are parameters: no analytic realization, ODE uniqueness, continuation, real orbit
classification, discriminant irreducibility or FKN Theorem 3 is silently asserted.
The structures below state the exact interfaces required of those external bridges.

`DetOrbit` means the geometric determinant orbit (including descended real forms),
not necessarily equivalence over the base field to the split equation `det U = 1`.
Over an arbitrary characteristic-zero field, even a nonzero scalar need not have a
square root. The Cayley identities therefore have their explicit square-root and
chart hypotheses. A connected equation may replace a germ only after supplying
the same interfaces, including continuation of its single linearizing map.
-/

@[expose] public section
noncomputable section

namespace IntegrableSystems.HeavenlyLattice.FKNMainTheorems

open Matrix FKNProlongation FKNCayleySylvester FKNThirdJetObstruction FKNRealDescent

abbrev Mat (K : Type*) (n : ℕ) := Matrix (Fin n) (Fin n) K
abbrev Curv (K : Type*) (n : ℕ) := Fin n → Fin n → Fin n → Fin n → K

variable {K : Type*} [Field K] [CharZero K] {n : ℕ}

/-- The algebraic third jet of a normalized two-flat germ, in the `G = I` chart. -/
structure NormalizedTwoFlatJet (K : Type*) [Field K] (n : ℕ) where
  B : Mat K n →ₗ[K] Mat K n
  symmetric : ∀ X, IsTraceFreeSymm X → (B X).IsSymm
  first : FirstCondition B

/-- Equality of the prolongation parameter on its actual domain. -/
def ScalarJet (J : NormalizedTwoFlatJet K n) (c : K) : Prop :=
  ∀ X, IsTraceFreeSymm X → J.B X = c • X

omit [CharZero K] in
/-- Uniqueness is not part of the imported existence theorem; a matrix unit detects it. -/
theorem scalarJet_unique (hn : 4 ≤ n) (J : NormalizedTwoFlatJet K n)
    {c e : K} (hc : ScalarJet J c) (he : ScalarJet J e) : c = e := by
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j]
  let X : Mat K n := Matrix.single i j 1 + Matrix.single j i 1
  have hX : IsTraceFreeSymm X := by
    constructor
    · simp [X, Matrix.IsSymm, transpose_add, transpose_single, add_comm]
    · simp [X, trace_add, trace_single_eq_of_ne, hij, hij.symm]
  have h := congrArg (fun M : Mat K n ↦ M i j) ((hc X hX).symm.trans (he X hX))
  simpa [X, hij, hij.symm] using h

/-- Vanishing of the second prolongation means vanishing on trace-free symmetric inputs. -/
def SecondProlongationZero (K : Type*) [Field K] (n : ℕ) : Prop :=
  ∀ ℓ : Mat K n →ₗ[K] K,
    (∀ W X Y Z, IsTraceFreeSymm W → IsTraceFreeSymm X →
      IsTraceFreeSymm Y → IsTraceFreeSymm Z →
      ℓ W * traceCubePolar X Y Z = ℓ Z * traceCubePolar X Y W) →
    ∀ W, IsTraceFreeSymm W → ℓ W = 0

/-- The denominator-cleared model and its conformally symplectic chart change. -/
structure CayleyModelFacts (K : Type*) [Field K] (n : ℕ) : Prop where
  odd_identity : ∀ (lam : K) (U : Mat K n),
    2 * lam * cayleyPoly n (lam ^ 2) U = det (1 + lam • U) - det (1 - lam • U)
  conformal : ∀ lam : K,
    (cayleyMat (n := n) lam)ᵀ * J_n n * cayleyMat lam = (2 * lam) • J_n n
  multiplier : ∀ lam : K, lam ≠ 0 → 2 * lam ≠ 0
  pullback : ∀ (lam : K) (U V : Mat K n), det (1 - lam • U) ≠ 0 →
    V = (1 + lam • U) * (1 - lam • U)⁻¹ →
    det (1 - lam • U) * FKN5DDetControl.smaDet V 1 =
      2 * lam * cayleyPoly n (lam ^ 2) U

/-- All algebraic conclusions of A, with the uniquely determined cubic parameter. -/
def AlgebraicClassification (J : NormalizedTwoFlatJet K n) (c : K) : Prop :=
  ScalarJet J c ∧ SecondProlongationZero K n ∧ CayleyModelFacts K n

/-- Radial ODE uniqueness of normalized graphs with fixed three-jet, plus identification
of the model germs. `matching` includes the chosen normalization of the trace cubic;
`nonzero_model` includes splitting-field orbit identification and any required descent. -/
structure GermUniquenessHyp {Germ : Type*} (J : NormalizedTwoFlatJet K n)
    (g : Germ) (LinearOrbit DetOrbit : Germ → Prop) where
  model : K → Germ
  sameThreeJet : Germ → Germ → Prop
  matching : ∀ c, ScalarJet J c → sameThreeJet g (model c)
  radialODE : ∀ c, sameThreeJet g (model c) → g = model c
  zero_model : LinearOrbit (model 0)
  nonzero_model : ∀ c, c ≠ 0 → DetOrbit (model c)

/-- The two branches retain their parameter, rather than forgetting its vanishing. -/
def OrbitDichotomy {Germ : Type*} (g : Germ) (LinearOrbit DetOrbit : Germ → Prop)
    (c : K) : Prop := (c = 0 ∧ LinearOrbit g) ∨ (c ≠ 0 ∧ DetOrbit g)

/-- Theorem A for every `n ≥ 4`: all algebraic assertions are proved; identification
of analytic/geometric germs uses exactly `GermUniquenessHyp`. -/
theorem theoremA_twoFlat_classification (hn : 4 ≤ n) (J : NormalizedTwoFlatJet K n)
    {Germ : Type*} {g : Germ} {LinearOrbit DetOrbit : Germ → Prop}
    (hg : GermUniquenessHyp J g LinearOrbit DetOrbit) :
    ∃! c : K, AlgebraicClassification J c ∧ OrbitDichotomy g LinearOrbit DetOrbit c := by
  obtain ⟨c, hc⟩ := firstProlongation_eq_smul hn J.B J.symmetric J.first
  have hmodel : g = hg.model c := hg.radialODE c (hg.matching c hc)
  have hcy : CayleyModelFacts K n := by
    refine ⟨fun lam U ↦ (cayley_det_identity lam U).symm,
      cayleyMat_symplectic, fun lam h ↦ mul_ne_zero (by norm_num) h, ?_⟩
    intro lam U V hU hV
    exact (cayley_pullback_det lam U V hU hV).1.trans (cayley_det_identity lam U)
  refine ⟨c, ⟨⟨hc, secondProlongation_eq_zero hn, hcy⟩, ?_⟩, ?_⟩
  · by_cases hz : c = 0
    · exact Or.inl ⟨hz, by simpa [hmodel, hz] using hg.zero_model⟩
    · exact Or.inr ⟨hz, hmodel ▸ hg.nonzero_model c hz⟩
  · intro e he
    exact scalarJet_unique hn J he.1.1 hc

/-- Ricci type in the normalized identity metric. -/
def RicciType (R : Curv K n) : Prop :=
  ∃ S : Mat K n, S.IsSymm ∧ R = FKNThirdJetObstruction.kulkarniNomizu 1 S

/-- Cauchy–Kovalevskaya realization, completion to compatible fourth jets, and the
third-order curvature formula after transport to the determinant-one base Hessian.
For real forms this interface includes complexification and real jet density. -/
structure CKJetRealizationHyp (K : Type*) [Field K] (n : ℕ)
    (Solution : Type*) (curvature : Solution → Curv K n) : Prop where
  realize : ∀ T : Fin n → Fin n → Fin n → K,
    (∀ a b c, T a b c = T b a c ∧ T a b c = T a c b) →
    (∀ c, ∑ a, T a a c = 0) → ∃ s, curvature s = hessianCurv T

/-- CK is an explicit premise; the contradiction itself is purely algebraic. -/
theorem determinant_excluded (hn : 4 ≤ n) {Solution : Type*}
    {curvature : Solution → Curv K n} (hck : CKJetRealizationHyp K n Solution curvature)
    (hflat : ∀ s, RicciType (curvature s)) : False := by
  obtain ⟨s, hs⟩ := hck.realize (witnessT n) (witnessT_symm n)
    (witnessT_traceFree n (by omega))
  exact det_orbit_not_ricciType n hn (hs ▸ hflat s)

/-- The null-quartic test in the normalized identity metric. -/
def NullQuartic (H : Mat K n → Mat K n → K) : Prop :=
  ∀ x : Fin n → K, (∑ i, x i * x i) = 0 → H (vecMulVec x x) (vecMulVec x x) = 0

/-- Local solution-flatness interfaces. `normalize` includes the principal curvature
calculation, Gauss/Ricci recovery and normalization of the two-flat equation; these
are geometric/differential bridges, not consequences of prolongation alone.
`linear_flat` includes covariance; on a connected equation it also needs continuation. -/
structure FlatSolutionHyp {Germ : Type*} (J : NormalizedTwoFlatJet K n)
    (g : Germ) (LinearOrbit DetOrbit : Germ → Prop) (Flat : Prop) where
  H : Mat K n → Mat K n → K
  null_quartic : Flat → NullQuartic H
  normalize : Flat → NullQuartic H → GermUniquenessHyp J g LinearOrbit DetOrbit
  Solution : Type*
  curvature : Solution → Curv K n
  ck : DetOrbit g → CKJetRealizationHyp K n Solution curvature
  transport : Flat → ∀ s, RicciType (curvature s)
  linear_flat : LinearOrbit g → Flat

/-- Theorem B, locally (or with the stated connected continuation bridge). There is
no dimension-four exception and no integrability/reduction assumption. -/
theorem theoremB_conformalFlatness_iff_linearizable (hn : 4 ≤ n)
    (J : NormalizedTwoFlatJet K n) {Germ : Type*} {g : Germ}
    {LinearOrbit DetOrbit : Germ → Prop} {Flat : Prop}
    (hf : FlatSolutionHyp J g LinearOrbit DetOrbit Flat) :
    (Flat ↔ LinearOrbit g) ∧
      (Flat → ¬ DetOrbit g) ∧ (Flat → ∃ c, ScalarJet J c ∧ c = 0) := by
  have hex : Flat → ¬ DetOrbit g := fun h hd ↦
    determinant_excluded hn (hf.ck hd) (hf.transport h)
  have classify (h : Flat) : LinearOrbit g ∧ ∃ c, ScalarJet J c ∧ c = 0 := by
    obtain ⟨c, hc, _⟩ := theoremA_twoFlat_classification hn J
      (hf.normalize h (hf.null_quartic h))
    rcases hc.2 with ⟨hz, hl⟩ | ⟨_, hd⟩
    · exact ⟨hl, c, hc.1.1, hz⟩
    · exact (hex h hd).elim
  exact ⟨⟨fun h ↦ (classify h).1, hf.linear_flat⟩, hex, fun h ↦ (classify h).2⟩

omit [CharZero K] in
/-- The exact algebraic two-sheet counterexample. Flatness of its local branches
and the global no-single-map assertion require the geometric interpretation of sheets. -/
theorem theoremB_disconnected_counterexample (hn : 4 ≤ n) :
    (∀ U : Mat K n, disconnectedPolynomial U = 0 ↔ U.trace = 0 ∨ U.trace = 1) ∧
    (∀ U : Mat K n, disconnectedPolynomial U = 0 →
      ((2 * U.trace - 1) • (1 : Mat K n)).det ≠ 0) ∧
    ({U : Mat K n | U.trace = 0} : Set _).Nonempty ∧
    ({U : Mat K n | U.trace = 1} : Set _).Nonempty ∧
    Disjoint {U : Mat K n | U.trace = 0} {U : Mat K n | U.trace = 1} :=
  ⟨disconnected_zero_iff, disconnected_flat_counterexample hn⟩

/-- Algebraic real descent ingredients, valid already for `n ≥ 3`. This asserts
uniqueness in the derivative chart and the full stabilizer identity, not unproved
global uniqueness of `L_∞` or completeness/inequivalence of the real orbit list. -/
theorem theorem_realDescent_linear_and_det (hn : 3 ≤ n) :
    (∀ B : Mat K n, B.IsSymm →
      (∀ V : Mat K n, V.IsSymm → deriv_tr_adj V B = 0) → B = 0) ∧
    (∀ (a b c : Mat K n) (μ : K), b.IsSymm → c.IsSymm →
      (∀ U : Mat K n, U.IsSymm →
        (U.adjugate * c).trace - a.trace * U.det - a.trace - (b * U).trace =
          μ * (U.det - 1)) → b = 0 ∧ c = 0 ∧ a.trace = 0 ∧ μ = 0) ∧
    (∀ a : Mat K n, a.trace = 0 → ∀ U : Mat K n,
      (U.adjugate * (0 : Mat K n)).trace - a.trace * U.det - a.trace -
        ((0 : Mat K n) * U).trace = (0 : K) * (U.det - 1)) ∧
    (∀ q : ℕ, conjForm n q 0 = 0 ∧ (conjSymbol n q).IsSymm ∧
      (conjSymbol n q).det ≠ 0) := by
  exact ⟨directional_deriv_enm1_zero_imp_zero hn,
    fun a b c μ hb hc h ↦ det_infinitesimal_stabilizer hn a b c hb hc μ h,
    det_infinitesimal_stabilizer_converse,
    fun q ↦ ⟨conjForm_zero n q, conjSymbol_isSymm n q, conjSymbol_det_ne_zero n q⟩⟩

abbrev Frame (K : Type*) (d : ℕ) := Matrix (Fin 4) (Fin d) K
abbrev Component := Fin 4 × Fin 4 × Fin 4 × Fin 4

section ConditionalC

variable {d : ℕ} {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]

/-- FKN Theorem 3 in four dimensions, with all additional rational-jet bridges named.
The squared identity includes CK jet uniformity, Hodge algebra and density; it does
not assume a rational choice of chirality. `recover_solution` identifies rational
components with actual curvature modulo Ricci type, including chart continuation. -/
structure FKNThm3Hyp (K R : Type*) [Field K] [CommRing R] [IsDomain R] (d : ℕ)
    (Δ : R) (W N : Frame K d → Component → FractionRing R)
    (Integrable HalfFlat SMA : Frame K d → Prop) where
  half_flat : ∀ A, Integrable A → HalfFlat A
  sma : ∀ A, Integrable A → SMA A
  squared_identity : ∀ A, HalfFlat A → ∀ i,
    N A i ^ 2 = algebraMap R (FractionRing R) Δ * W A i ^ 2
  Solution : Frame K d → Type*
  curvature : ∀ A, Solution A → Curv K 4
  recover_solution : ∀ A, (∀ i, W A i = 0) → ∀ s, RicciType (curvature A s)

/-- Pointed `(R*)`: reductions are taken through the specified point after translation.
Primality (in all `d ≥ 5`), restriction/density, ambient polarization and normalization
are explicit geometric obligations. The determinant presentation is in the original
coordinates; `good_frame` supplies a nondegenerate generic restriction. The last field
is CK and orbit covariance for that reduced equation, not preservation of travelling
waves by arbitrary symplectic maps. -/
structure PointedReductionHyp (J : NormalizedTwoFlatJet K d) {Germ : Type*}
    (g : Germ) (LinearOrbit DetOrbit : Germ → Prop) (Δ : R)
    (W N : Frame K d → Component → FractionRing R)
    (Generic Integrable HalfFlat SMA : Frame K d → Prop)
    (h3 : FKNThm3Hyp K R d Δ W N Integrable HalfFlat SMA) where
  pointed_integrable : ∀ A, Generic A → Integrable A
  discriminant_prime : Prime Δ
  sectional : Fin d → Fin d → K
  symmetric : ∀ i j, sectional i j = sectional j i
  diagonal : ∀ i, sectional i i = 0
  trace_zero : ∀ i, ∑ j, sectional i j = 0
  restriction_balance : (∀ A, Generic A → ∀ i, W A i = 0) →
    ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      sectional i k - sectional i l - sectional j k + sectional j l = 0
  ambient_normalization : (∀ i j, sectional i j = 0) →
    GermUniquenessHyp J g LinearOrbit DetOrbit
  equation : Mat K d → K
  pointed_pair : DetOrbit g → ∃ S₁ S₂ : Mat K d,
    S₁.IsSymm ∧ S₂.IsSymm ∧ det (S₁ - S₂) ≠ 0 ∧
      ∀ U, equation U = det (1 - S₁ * U) - det (1 - S₂ * U)
  good_frame : ∀ S₁ S₂ : Mat K d, S₁.IsSymm → S₂.IsSymm →
    det (S₁ - S₂) ≠ 0 → ∃ A, Generic A ∧ det (A * (S₁ - S₂) * Aᵀ) ≠ 0
  det_ck_transport : ∀ (S₁ S₂ : Mat K d) A, S₁.IsSymm → S₂.IsSymm →
    Generic A → det (A * (S₁ - S₂) * Aᵀ) ≠ 0 → SMA A →
    (∀ V : Mat K 4, equation (Aᵀ * V * A) =
      det (1 - (A * S₁ * Aᵀ) * V) - det (1 - (A * S₂ * Aᵀ) * V)) →
    CKJetRealizationHyp K 4 (h3.Solution A) (h3.curvature A)

/-- Theorem C in every `d ≥ 5`, conditional on pointed reduction and the displayed
FKN/jet/geometry interfaces. The valuation, sectional deduction, Sylvester reduction
and dimension-four determinant contradiction are all kernel-checked deductions. -/
theorem theoremC_conditional_on_pointed_R (hd : 5 ≤ d)
    (J : NormalizedTwoFlatJet K d) {Germ : Type*} {g : Germ}
    {LinearOrbit DetOrbit : Germ → Prop} {Δ : R}
    {W N : Frame K d → Component → FractionRing R}
    {Generic Integrable HalfFlat SMA : Frame K d → Prop}
    (h3 : FKNThm3Hyp K R d Δ W N Integrable HalfFlat SMA)
    (hr : PointedReductionHyp J g LinearOrbit DetOrbit Δ W N
      Generic Integrable HalfFlat SMA h3) :
    (∀ A, Generic A → ∀ i, W A i = 0 ∧ N A i = 0) ∧
    (∀ i j, hr.sectional i j = 0) ∧ ¬ DetOrbit g ∧
      ∃! c : K, AlgebraicClassification J c ∧ c = 0 ∧ LinearOrbit g := by
  have hzero : ∀ A, Generic A → ∀ i, W A i = 0 ∧ N A i = 0 := by
    intro A hA i
    exact eq_zero_of_sq_eq_prime_mul_sq_fractionRing hr.discriminant_prime
      (h3.squared_identity A (h3.half_flat A (hr.pointed_integrable A hA)) i)
  have hw : ∀ A, Generic A → ∀ i, W A i = 0 := fun A hA i ↦ (hzero A hA i).1
  have hs := sectional_zero_of_balance (by omega : 4 ≤ d) hr.sectional hr.symmetric
    hr.diagonal hr.trace_zero (hr.restriction_balance hw)
  have hex : ¬ DetOrbit g := by
    intro hdet
    obtain ⟨S₁, S₂, hS₁, hS₂, hdiff, hp⟩ := hr.pointed_pair hdet
    obtain ⟨A, hA, hnd⟩ := hr.good_frame S₁ S₂ hS₁ hS₂ hdiff
    have heq (V : Mat K 4) : hr.equation (Aᵀ * V * A) =
        det (1 - (A * S₁ * Aᵀ) * V) - det (1 - (A * S₂ * Aᵀ) * V) := by
      rw [hp]
      exact basePointFree_det_reduction S₁ S₂ A V
    exact determinant_excluded (by decide : 4 ≤ 4)
      (hr.det_ck_transport S₁ S₂ A hS₁ hS₂ hA hnd
        (h3.sma A (hr.pointed_integrable A hA)) heq)
      (h3.recover_solution A (hw A hA))
  obtain ⟨c, hc, _⟩ := theoremA_twoFlat_classification (by omega : 4 ≤ d) J
    (hr.ambient_normalization hs)
  have hlin : c = 0 ∧ LinearOrbit g := hc.2.resolve_right (fun h ↦ hex h.2)
  refine ⟨hzero, hs, hex, c, ⟨hc.1, hlin⟩, ?_⟩
  intro e he
  exact scalarJet_unique (by omega) J he.1.1 hc.1.1

end ConditionalC
end IntegrableSystems.HeavenlyLattice.FKNMainTheorems
