module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.SymplecticGroup
public import Mathlib.Topology.Connected.Basic
import IntegrableSystems.HeavenlyLattice.FKNModelComparison
import IntegrableSystems.HeavenlyLattice.FKNCayleyClassification
import IntegrableSystems.HeavenlyLattice.FKNSingleMapContinuation
import IntegrableSystems.HeavenlyLattice.FKNRealOrbitClassification
import IntegrableSystems.HeavenlyLattice.FKNExplicitRealFormSolutions
import IntegrableSystems.HeavenlyLattice.FKNDegenerateGermFinal
import all IntegrableSystems.HeavenlyLattice.FKNDegenerateGTMain
import all IntegrableSystems.HeavenlyLattice.FKNRiccatiIntegration
import all IntegrableSystems.HeavenlyLattice.FKNRealDescent

/-!
# Comparator solution for FKN-5D Higher-Dimensional Linearizability

Proves all flagship statements of `Challenge.lean` directly from the
kernel-checked pure-Mathlib library under `IntegrableSystems.HeavenlyLattice`.
-/

@[expose] public section

namespace FKNChallenge

open Matrix Filter
open scoped BigOperators Topology Matrix.Norms.Elementwise
open IntegrableSystems.HeavenlyLattice

noncomputable section

abbrev Mat (K : Type*) (n : ℕ) := Matrix (Fin n) (Fin n) K
abbrev Vec (K : Type*) (n : ℕ) := Fin n → K
abbrev Frame (K : Type*) (n : ℕ) := Matrix (Fin n ⊕ Fin n) (Fin n) K

/-- Trace-free symmetric `n × n` real matrices. -/
def IsTraceFreeSymm {n : ℕ} (M : Mat ℝ n) : Prop :=
  M.IsSymm ∧ M.trace = 0

/-- Symmetric outer product `(u vᵀ + v uᵀ) / 2`. -/
def symOuter {K : Type*} [Field K] {n : ℕ} (u v : Vec K n) : Mat K n :=
  Matrix.of fun i j ↦ (1 / 2 : K) * (u i * v j + v i * u j)

/-- Rank-one symmetric matrix `u uᵀ`. -/
def rankOne {K : Type*} [Field K] {n : ℕ} (u : Vec K n) : Mat K n :=
  Matrix.of fun i j ↦ u i * u j

/-- Bilinear symbol pairing `uᵀ G v`. -/
def gDot {K : Type*} [Field K] {n : ℕ} (G : Mat K n) (u v : Vec K n) : K :=
  ∑ i, ∑ j, u i * G i j * v j

/-- Auxiliary vector `w = ⟨y, z⟩_G x - ⟨x, z⟩_G y`. -/
def wVec {K : Type*} [Field K] {n : ℕ} (G : Mat K n) (x y z : Vec K n) : Vec K n :=
  fun i ↦ gDot G y z * x i - gDot G x z * y i

/-- The cleared five-term Gibbons–Tsarev compatibility polynomial. -/
def gtClearedPoly {K : Type*} [Field K] {n : ℕ} (G : Mat K n)
    (H : Mat K n →ₗ[K] Mat K n →ₗ[K] K)
    (T : Mat K n → Mat K n → Mat K n → K) (x y z : Vec K n) : K :=
  -(1 / 2 : K) * H (rankOne x) (rankOne y) * H (rankOne (wVec G x y z)) (rankOne z) -
    gDot G x y * gDot G x z * gDot G y z * T (rankOne x) (rankOne y) (rankOne z) +
    gDot G x y * gDot G y z * H (rankOne x) (rankOne z) *
      H (symOuter x z) (rankOne y) +
    gDot G x y * gDot G x z * H (rankOne y) (rankOne z) *
      H (rankOne x) (symOuter y z) -
    (1 / 2 : K) * (gDot G x y) ^ 2 * H (rankOne x) (rankOne z) *
      H (rankOne y) (rankOne z)

/-- Pointwise third-order Taylor data `(G, H, T)` over `ℂ`. -/
structure TaylorData (n : ℕ) where
  G : Mat ℂ n
  H : Mat ℂ n →ₗ[ℂ] Mat ℂ n →ₗ[ℂ] ℂ
  T : Mat ℂ n →ₗ[ℂ] Mat ℂ n →ₗ[ℂ] Mat ℂ n →ₗ[ℂ] ℂ
  symbol_symm : G.IsSymm
  hessian_symm : ∀ A B, H A B = H B A
  third_swap12 : ∀ A B C, T A B C = T B A C
  third_swap23 : ∀ A B C, T A B C = T A C B

/-- Formal three-phase Gibbons–Tsarev compatibility test on regular complex null triples. -/
structure GTFormalTest {n : ℕ} {Point : Type*} (data : Point → TaylorData n) : Prop where
  cleared : ∀ p x y z,
    gDot (data p).G x x = 0 → gDot (data p).G y y = 0 → gDot (data p).G z z = 0 →
    gDot (data p).G x y ≠ 0 → gDot (data p).G x z ≠ 0 → gDot (data p).G y z ≠ 0 →
    gtClearedPoly (data p).G (data p).H (fun A B C ↦ (data p).T A B C) x y z = 0

/-- Real Taylor family matching a real defining function `F` near the normalized base point `0`. -/
structure RealTaylorFamily {n : ℕ} (F : Mat ℝ n → ℝ) (data : Mat ℝ n → TaylorData n) : Prop where
  symbol_zero : (data 0).G = 1
  hessian_zero : (data 0).H = 0
  jets : ∀ᶠ U in 𝓝 0, F U = 0 → ∃ G : Mat ℝ n,
    G.IsSymm ∧ G.det ≠ 0 ∧ (data U).G = G.map Complex.ofReal ∧
      (∀ M, M.IsSymm → fderiv ℝ F U M = (G * M).trace) ∧
      ∀ M N, M.IsSymm → N.IsSymm →
        (data U).H (M.map Complex.ofReal) (N.map Complex.ofReal) =
          (iteratedFDeriv ℝ 2 F U ![M, N] : ℝ)
  third : ∀ U X Y : Mat ℝ n, IsTraceFreeSymm U → IsTraceFreeSymm X → IsTraceFreeSymm Y →
    (data 0).T (U.map Complex.ofReal) (X.map Complex.ofReal) (Y.map Complex.ofReal) =
      (iteratedFDeriv ℝ 3 F 0 ![U, X, Y] : ℝ)

/-- Gauge Hessian `tr(GM) tr(BN) + tr(GN) tr(BM)`. -/
def gaugeHessian {n : ℕ} (G B M N : Mat ℝ n) : ℝ :=
  (G * M).trace * (B * N).trace + (G * N).trace * (B * M).trace

/-- Ricci-type Hessian `tr(G M S N + G N S M)`. -/
def ricciHessian {n : ℕ} (G S M N : Mat ℝ n) : ℝ :=
  (G * M * S * N + G * N * S * M).trace

/-- Kulkarni–Nomizu product of two symmetric matrices. -/
def kulkarniNomizu {n : ℕ} (G S : Mat ℝ n) (a b c d : Fin n) : ℝ :=
  G a c * S b d + G b d * S a c - G a d * S b c - G b c * S a d

/-- Actual Hessian `D²u(x)` of a scalar function `u : ℝⁿ → ℝ`. -/
def solutionHessian {n : ℕ} (u : Vec ℝ n → ℝ) (x : Vec ℝ n) : Mat ℝ n :=
  fun i j ↦ iteratedFDeriv ℝ 2 u x ![Pi.single i 1, Pi.single j 1]

/-- Coordinate first derivatives of a metric field. -/
def metricFirst {n : ℕ} (g : Vec ℝ n → Mat ℝ n) (x : Vec ℝ n) (a b c : Fin n) : ℝ :=
  fderiv ℝ (fun y ↦ g y a b) x (Pi.single c 1)

/-- Coordinate second derivatives of a metric field. -/
def metricSecond {n : ℕ} (g : Vec ℝ n → Mat ℝ n) (x : Vec ℝ n) (a b c d : Fin n) : ℝ :=
  iteratedFDeriv ℝ 2 (fun y ↦ g y a b) x ![Pi.single c 1, Pi.single d 1]

/-- Lowered Christoffel symbols from coordinate metric derivatives. -/
def christoffelLower {n : ℕ} (T : Fin n → Fin n → Fin n → ℝ) (a b c : Fin n) : ℝ :=
  (T a b c + T a c b - T b c a) / 2

/-- Coordinate Riemann curvature tensor of a metric field `g`. -/
def metricRiemann {n : ℕ} (g : Vec ℝ n → Mat ℝ n) (x : Vec ℝ n) (a b c d : Fin n) : ℝ :=
  let D := metricSecond g x
  let Γ := christoffelLower (metricFirst g x)
  (D a d b c + D b c a d - D a c b d - D b d a c) / 2 +
    ∑ p, ∑ q, (g x)⁻¹ p q * (Γ p b c * Γ q a d - Γ p b d * Γ q a c)

/-- Standard diagonal signature matrix `diag(-1, …, -1, 1, …, 1)` with `q` minus signs. -/
def sigMatrix (n q : ℕ) : Mat ℝ n :=
  Matrix.diagonal fun i ↦ if i.val < q then (-1 : ℝ) else 1

/-- Conjugate real-form defining polynomial `Im det(sigMatrix n q + i U)`. -/
def conjForm (n q : ℕ) (U : Mat ℝ n) : ℝ :=
  ((sigMatrix n q).map Complex.ofReal + Complex.I • U.map Complex.ofReal).det.im

/-- Canonical index of real $\operatorname{Sp}(2n, \mathbb{R})$-orbits of $\{\det U = 1\}$. -/
inductive RealDetOrbit (n : ℕ) where
  | splitPos
  | splitNeg (heven : Even n)
  | conjugate (q : ℕ) (hq : q ≤ n / 2)
  deriving DecidableEq

/-- Real graph equation on symmetric matrices for each canonical real orbit. -/
def canonicalGraphEq {n : ℕ} : RealDetOrbit n → Mat ℝ n → Prop
  | .splitPos, U => U.det = 1
  | .splitNeg _, U => U.det = -1
  | .conjugate q _, U => conjForm n q U = 0

/-- Characteristic symbol metric along a solution of a canonical real orbit. -/
def realOrbitMetric {n : ℕ} (o : RealDetOrbit n) (u : Vec ℝ n → ℝ) (x : Vec ℝ n) : Mat ℝ n :=
  match o with
  | .splitPos => (solutionHessian u x).adjugate⁻¹
  | .splitNeg _ => (-(solutionHessian u x).adjugate)⁻¹
  | .conjugate q _ =>
    ((sigMatrix (n - 2) q).det⁻¹ •
      ((sigMatrix n q).map Complex.ofReal +
        Complex.I • (solutionHessian u x).map Complex.ofReal).adjugate.map Complex.re)⁻¹

/-- Full-rank isotropic complex Lagrangian frame. -/
def IsLagrangian {n : ℕ} (F : Frame ℂ n) : Prop :=
  Function.Injective F.mulVec ∧ F.transpose * Matrix.J (Fin n) ℂ * F = 0

/-- Homogeneous determinant section `det Y - det X` on column frames. -/
def sectionValue {n : ℕ} (F : Frame ℂ n) : ℂ :=
  (Matrix.toRows₂ F).det - (Matrix.toRows₁ F).det

/-- Entrywise complex conjugation on frames. -/
def conjugateFrame {n : ℕ} (F : Frame ℂ n) : Frame ℂ n :=
  F.map (starRingEnd ℂ)

/-- Homogeneous canonical zero set in $\LG(n, 2n)$ for each real orbit. -/
def canonicalZeroSet {n : ℕ} : RealDetOrbit n → Set (Frame ℂ n)
  | .splitPos => {F | (Matrix.toRows₂ F).det - 1 * (Matrix.toRows₁ F).det = 0}
  | .splitNeg _ => {F | (Matrix.toRows₂ F).det - (-1 : ℂ) * (Matrix.toRows₁ F).det = 0}
  | .conjugate q _ =>
    let D : Mat ℂ n := Matrix.diagonal fun i ↦ ((if i.val < q then (-1 : ℝ) else 1 : ℝ) : ℂ)
    {F | (Matrix.toRows₁ F + Complex.I • (D * Matrix.toRows₂ F)).det -
      (Matrix.toRows₁ F - Complex.I • (D * Matrix.toRows₂ F)).det = 0}

/-- Real symplectic equivalence of homogeneous zero sets on complex Lagrangian frames. -/
def RealEquivalent {n : ℕ} (Z W : Set (Frame ℂ n)) : Prop :=
  ∃ r : symplecticGroup (Fin n) ℝ,
    ∀ F : Frame ℂ n, IsLagrangian F →
      ((r.val.map Complex.ofReal) * F ∈ Z ↔ F ∈ W)

/-- Symmetric basis element `(E_{ab} + E_{ba}) / 2`. -/
def symPair {n : ℕ} (a b : Fin n) : Mat ℝ n :=
  (1 / 2 : ℝ) • (Matrix.single a b 1 + Matrix.single b a 1)

/-- Canonical symmetric symbol matrix extracted from the raw Fréchet derivative of `F`. -/
def rawSymbol {n : ℕ} (F : Mat ℝ n → ℝ) (u : Mat ℝ n) : Mat ℝ n :=
  fun i j ↦ fderiv ℝ F u (symPair i j)

/-- Raw bilinear Hessian of `F` at `u`. -/
def rawHessian {n : ℕ} (F : Mat ℝ n → ℝ) (u : Mat ℝ n) :
    Mat ℝ n →ₗ[ℝ] Mat ℝ n →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun A B ↦ fderiv ℝ (fderiv ℝ F) u A B)
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)

/-- Matrix coordinate projection linear map `(i, j) ↦ A i j`. -/
def entryLM {n : ℕ} (i : Fin n × Fin n) : Mat ℂ n →ₗ[ℂ] ℂ :=
  (LinearMap.proj i.2 : (Fin n → ℂ) →ₗ[ℂ] ℂ).comp
    ((LinearMap.proj i.1 : (Fin n → Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)).comp
      (Matrix.ofLinearEquiv ℂ).symm.toLinearMap)

/-- Complex bilinear extension of a real bilinear form on `n × n` matrices. -/
def complexifyHessian {n : ℕ} (H : Mat ℝ n →ₗ[ℝ] Mat ℝ n →ₗ[ℝ] ℝ) :
    Mat ℂ n →ₗ[ℂ] Mat ℂ n →ₗ[ℂ] ℂ :=
  ∑ i : Fin n × Fin n, ∑ j : Fin n × Fin n,
    (H (Matrix.single i.1 i.2 1) (Matrix.single j.1 j.2 1) : ℂ) •
      (entryLM i).smulRight (entryLM j)

/-- Complex trilinear third jet extracted from the raw third Fréchet derivative of `F`. -/
def rawThirdJet {n : ℕ} (F : Mat ℝ n → ℝ) (u : Mat ℝ n) (A B Z : Mat ℂ n) : ℂ :=
  ∑ i, ∑ j, Z i j * complexifyHessian ((ContinuousLinearMap.coeLM ℝ).comp
      (fderiv ℝ (fderiv ℝ (fderiv ℝ F)) u (Matrix.single i j 1)).toLinearMap) A B

/-- Cleared Gibbons–Tsarev compatibility on all complex null triples of `G` (including radical directions). -/
def ClearedGT {n : ℕ} (G : Mat ℂ n)
    (H : Mat ℂ n →ₗ[ℂ] Mat ℂ n →ₗ[ℂ] ℂ)
    (T : Mat ℂ n → Mat ℂ n → Mat ℂ n → ℂ) : Prop :=
  ∀ x y z, gDot G x x = 0 → gDot G y y = 0 → gDot G z z = 0 →
    gtClearedPoly G H T x y z = 0

end

section Bridge

private def toLibTaylor {n : ℕ} (D : TaylorData n) : FKNGTDerivation.TaylorData ℂ n where
  G := D.G
  H := D.H
  T := D.T
  symbol_symm := D.symbol_symm
  hessian_symm := D.hessian_symm
  third_swap12 := D.third_swap12
  third_swap23 := D.third_swap23

private theorem gtTest_toLib {n : ℕ} {Point : Type*} {data : Point → TaylorData n}
    (test : GTFormalTest data) :
    FKNAnalyticBridge.GTFormalTest (fun p ↦ toLibTaylor (data p)) where
  residual p x y z hx hy hz ht hr hs := by
    have hmul := FKNGTDerivation.gt_residual_cleared_eq (toLibTaylor (data p)) x y z ht hr hs
    have hzero : FKNGibbonsTsarev.gtClearedPoly (toLibTaylor (data p)).G
        (toLibTaylor (data p)).H (fun A B C ↦ (toLibTaylor (data p)).T A B C) x y z = 0 :=
      test.cleared p x y z hx hy hz ht hr hs
    rw [hzero] at hmul
    have hcoeff : (2 : ℂ) * FKNGibbonsTsarev.gDot (toLibTaylor (data p)).G x z *
        FKNGibbonsTsarev.gDot (toLibTaylor (data p)).G y z *
        (FKNGibbonsTsarev.gDot (toLibTaylor (data p)).G x y) ^ 2 ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hr) hs) (pow_ne_zero 2 ht)
    exact (mul_eq_zero.mp hmul).resolve_left hcoeff

private theorem realFamily_toLib {n : ℕ} {F : Mat ℝ n → ℝ} {data : Mat ℝ n → TaylorData n}
    (hreal : RealTaylorFamily F data) :
    FKNModelComparison.RealTaylorFamily F (fun U ↦ toLibTaylor (data U)) where
  symbol_zero := hreal.symbol_zero
  hessian_zero := hreal.hessian_zero
  jets := hreal.jets
  third := hreal.third

private def toLibOrbit {n : ℕ} : RealDetOrbit n → FKNRealOrbitClassification.RealDetOrbit n
  | .splitPos => .splitPos
  | .splitNeg h => .splitNeg h
  | .conjugate q hq => .conjugate q hq

private def ofLibOrbit {n : ℕ} : FKNRealOrbitClassification.RealDetOrbit n → RealDetOrbit n
  | .splitPos => .splitPos
  | .splitNeg h => .splitNeg h
  | .conjugate q hq => .conjugate q hq

private theorem ofLib_toLib {n : ℕ} (o : RealDetOrbit n) : ofLibOrbit (toLibOrbit o) = o := by
  cases o <;> rfl

private theorem toLib_ofLib {n : ℕ} (o : FKNRealOrbitClassification.RealDetOrbit n) :
    toLibOrbit (ofLibOrbit o) = o := by
  cases o <;> rfl

private theorem canonicalZeroSet_eq {n : ℕ} (o : RealDetOrbit n) :
    canonicalZeroSet o = FKNRealOrbitClassification.canonicalZeroSet (toLibOrbit o) := by
  cases o with
  | splitPos => rfl
  | splitNeg h => rfl
  | conjugate q hq => rfl

private theorem canonicalGraphEq_eq {n : ℕ} (o : RealDetOrbit n) (U : Mat ℝ n) :
    canonicalGraphEq o U = FKNRealOrbitClassification.canonicalGraphEq (toLibOrbit o) U := by
  cases o <;> rfl

private theorem realOrbitMetric_eq {n : ℕ} (o : RealDetOrbit n) (u : Vec ℝ n → ℝ) (x : Vec ℝ n) :
    realOrbitMetric o u x = FKNExplicitRealFormSolutions.realOrbitMetric (toLibOrbit o) u x := by
  cases o <;> rfl

end Bridge

theorem thm1_1_gt_linearizes_connected {n : ℕ} (hn : 5 ≤ n) {F : Mat ℝ n → ℝ}
    {Ω : Set (Mat ℝ n)} (h0 : (0 : Mat ℝ n) ∈ Ω) (hFan : ∀ U ∈ Ω, AnalyticAt ℝ F U)
    (hF0 : F 0 = 0) (hDF : ∀ M, M.IsSymm → fderiv ℝ F 0 M = M.trace)
    (hD2F : ∀ X Y, IsTraceFreeSymm X → IsTraceFreeSymm Y →
      iteratedFDeriv ℝ 2 F 0 ![X, Y] = 0)
    {data : Mat ℝ n → TaylorData n} (test : GTFormalTest data)
    (hreal : RealTaylorFamily F data) :
    ∀ U ∈ connectedComponentIn (Ω ∩ {U | IsTraceFreeSymm U}) 0, F U = 0 :=
  FKNSingleMapContinuation.gtFormalTest_linearizes_connected hn h0 hFan hF0 hDF hD2F
    (gtTest_toLib test) (realFamily_toLib hreal)

theorem thm1_2_twoFlat_local_trichotomy {n : ℕ} (hn : 4 ≤ n) {F : Mat ℝ n → ℝ}
    (hF : ContDiffAt ℝ ⊤ F 0) (hF0 : F 0 = 0)
    (hDF : ∀ M, M.IsSymm → fderiv ℝ F 0 M = M.trace)
    (hD2 : ∀ X Y, IsTraceFreeSymm X → IsTraceFreeSymm Y →
      iteratedFDeriv ℝ 2 F 0 ![X, Y] = 0)
    (hdec : ∀ᶠ U in 𝓝 0, U.IsSymm → F U = 0 → ∃ G B S : Mat ℝ n,
      G.IsSymm ∧ B.IsSymm ∧ S.IsSymm ∧ G.trace ≠ 0 ∧
      (∀ M, M.IsSymm → fderiv ℝ F U M = (G * M).trace) ∧
      ∀ M N, M.IsSymm → N.IsSymm → iteratedFDeriv ℝ 2 F U ![M, N] =
        gaugeHessian G B M N + ricciHessian G S M N) :
    ∃ f : Mat ℝ n → ℝ, f 0 = 0 ∧ (∀ᶠ W in 𝓝 0, ContDiffAt ℝ ⊤ f W) ∧
      (∀ᶠ W in 𝓝 0, IsTraceFreeSymm W → F (W + f W • 1) = 0) ∧
      ((∀ᶠ W in 𝓝 0, IsTraceFreeSymm W → F W = 0) ∨
       (∃ c : ℝ, 0 < c ∧ ∀ᶠ W in 𝓝 0, IsTraceFreeSymm W →
          (1 + Real.sqrt c • (W + f W • 1)).det =
            (1 - Real.sqrt c • (W + f W • 1)).det) ∨
       (∃ c : ℝ, 0 < c ∧ ∀ᶠ W in 𝓝 0, IsTraceFreeSymm W →
          ((1 + (Complex.I * (Real.sqrt c : ℂ)) •
            (W + f W • 1).map Complex.ofReal).det).im = 0)) := by
  let C := FKNModelComparison.standardTraceFreeChart n (by omega)
  have hC := FKNModelComparison.standardTraceFreeChart_complete n (by omega)
  obtain ⟨g, hsg, hNg, _, hgz, _, htri⟩ :=
    FKNCayleyClassification.definingFunction_local_classification_standard hn hF hF0 hDF hD2 hdec
  let πCLM : Mat ℝ n →L[ℝ] FKNAnalyticBridge.Vec ℝ (FKNModelComparison.traceFreeDim n) :=
    C.π.toContinuousLinearMap
  have hπ0 : πCLM 0 = 0 := map_zero πCLM
  have hπt : Tendsto πCLM (𝓝 0) (𝓝 0) :=
    hπ0 ▸ (πCLM.continuous.continuousAt (x := 0)).tendsto
  refine ⟨fun W ↦ g (πCLM W), ?_, ?_, ?_, ?_⟩
  · simpa only [hπ0] using hNg.1
  · filter_upwards [hπt.eventually hsg] with W hW
    exact hW.comp W (πCLM.contDiff.contDiffAt)
  · filter_upwards [hπt.eventually hgz] with W hW htf
    have hrec : C.ι (πCLM W) = W := hC W htf
    change F (C.ι (πCLM W) + g (πCLM W) • 1) = 0 at hW
    rwa [hrec] at hW
  · rcases htri with hflat | ⟨c, hc, _, hpos⟩ | ⟨c, hc, _, hneg⟩
    · left
      filter_upwards [hπt.eventually hgz, hπt.eventually hflat] with W hW hg0 htf
      have hrec : C.ι (πCLM W) = W := hC W htf
      change F (C.ι (πCLM W) + g (πCLM W) • 1) = 0 at hW
      change g (πCLM W) = 0 at hg0
      rw [hrec, hg0, zero_smul, add_zero] at hW
      exact hW
    · right; left
      refine ⟨c, hc, ?_⟩
      filter_upwards [hπt.eventually hpos] with W hW htf
      have hrec : C.ι (πCLM W) = W := hC W htf
      change (1 + Real.sqrt c • (C.ι (πCLM W) + g (πCLM W) • 1)).det =
        (1 - Real.sqrt c • (C.ι (πCLM W) + g (πCLM W) • 1)).det at hW
      rwa [hrec] at hW
    · right; right
      refine ⟨c, hc, ?_⟩
      filter_upwards [hπt.eventually hneg] with W hW htf
      have hrec : C.ι (πCLM W) = W := hC W htf
      change ((1 + (Complex.I * (Real.sqrt c : ℂ)) •
        (C.ι (πCLM W) + g (πCLM W) • 1).map Complex.ofReal).det).im = 0 at hW
      rwa [hrec] at hW

theorem thm1_3_real_orbit_analytic_nonflat {n : ℕ} (hn : 4 ≤ n) (o : RealDetOrbit n) :
    ∃ u : Vec ℝ n → ℝ, AnalyticAt ℝ u 0 ∧
      (∀ᶠ x in 𝓝 0, canonicalGraphEq o (solutionHessian u x)) ∧
      (realOrbitMetric o u 0).det ≠ 0 ∧
      ¬ ∃ S : Mat ℝ n, S.IsSymm ∧ metricRiemann (realOrbitMetric o u) 0 =
        kulkarniNomizu (realOrbitMetric o u 0) S := by
  obtain ⟨u, hu, hsol, hdet, hcurv⟩ :=
    FKNExplicitRealFormSolutions.real_orbit_analytic_nonflat hn (toLibOrbit o)
  have hmet : realOrbitMetric o u = FKNExplicitRealFormSolutions.realOrbitMetric (toLibOrbit o) u := by
    funext x; exact realOrbitMetric_eq o u x
  have hR : metricRiemann (realOrbitMetric o u) 0 =
      FKNAnalyticBridge.metricRiemann (FKNExplicitRealFormSolutions.realOrbitMetric (toLibOrbit o) u) 0 := by
    rw [hmet]
    funext a b c d
    rfl
  refine ⟨u, hu, ?_, ?_, ?_⟩
  · filter_upwards [hsol] with x hx
    rwa [canonicalGraphEq_eq]
  · simpa only [realOrbitMetric_eq] using hdet
  · rw [hR, hmet]
    exact hcurv

theorem thm1_4_real_orbit_classification {n : ℕ} (hn : 3 ≤ n)
    (g : symplecticGroup (Fin n) ℂ)
    (hzero : ∀ F : Frame ℂ n, IsLagrangian F →
      (sectionValue (g.val * conjugateFrame F) = 0 ↔ sectionValue (g.val * F) = 0)) :
    ∃! o : RealDetOrbit n,
      RealEquivalent {F | sectionValue (g.val * F) = 0} (canonicalZeroSet o) := by
  obtain ⟨o, ho, huniq⟩ := FKNRealOrbitClassification.real_det_orbit_classification hn g hzero
  refine ⟨ofLibOrbit o, ?_, ?_⟩
  · dsimp only
    rwa [canonicalZeroSet_eq, toLib_ofLib]
  · intro p hp
    rw [canonicalZeroSet_eq] at hp
    have heq := huniq (toLibOrbit p) hp
    rw [← ofLib_toLib p, heq]

theorem thm1_4_canonical_presentation_exists {n : ℕ} (hn : 0 < n) (o : RealDetOrbit n) :
    ∃ g : symplecticGroup (Fin n) ℂ, ∀ F : Frame ℂ n,
      sectionValue (g.val * F) = 0 ↔ F ∈ canonicalZeroSet o := by
  obtain ⟨g, hg⟩ := FKNRealOrbitClassification.canonical_presentation_exists hn (toLibOrbit o)
  refine ⟨g, fun F ↦ ?_⟩
  rw [canonicalZeroSet_eq]
  exact hg F

theorem thm1_5_degenerate_gt_linearizable_germ {d : ℕ} (F : Mat ℝ d → ℝ) (U : Set (Mat ℝ d))
    (p : Mat ℝ d) (hs : p.IsSymm) (hU : IsOpen U) (hp : p ∈ U) (hz : F p = 0)
    (hF : ContDiffOn ℝ 3 F U) (hr : 5 ≤ (rawSymbol F p).rank)
    (hGT : ∀ u ∈ U, u.IsSymm → F u = 0 → ClearedGT
      ((rawSymbol F u).map Complex.ofReal) (complexifyHessian (rawHessian F u)) (rawThirdJet F u)) :
    ∃ V : Set (Mat ℝ d), IsOpen V ∧ p ∈ V ∧ ∃ S₀ : Mat ℝ d, S₀.IsSymm ∧ ∀ u ∈ V, u.IsSymm →
      IsUnit (1 + S₀ * (u - p)) ∧ (F u = 0 ↔
        (rawSymbol F p * ((u - p) * (1 + S₀ * (u - p))⁻¹)).trace = 0) :=
  FKNDegenerateGermFinal.fkn_degenerate_gt_linearizable_germ F U p hs hU hp hz hF hr hGT

theorem thm1_5_degenerate_rank_locally_constant_germ {d : ℕ} (F : Mat ℝ d → ℝ) (U : Set (Mat ℝ d))
    (p : Mat ℝ d) (hs : p.IsSymm) (hU : IsOpen U) (hp : p ∈ U) (hz : F p = 0)
    (hF : ContDiffOn ℝ 3 F U) (hr : 5 ≤ (rawSymbol F p).rank)
    (hGT : ∀ u ∈ U, u.IsSymm → F u = 0 → ClearedGT
      ((rawSymbol F u).map Complex.ofReal) (complexifyHessian (rawHessian F u)) (rawThirdJet F u)) :
    ∃ V : Set (Mat ℝ d), IsOpen V ∧ p ∈ V ∧ ∀ u ∈ V, u.IsSymm → F u = 0 →
      (rawSymbol F u).rank = (rawSymbol F p).rank :=
  FKNDegenerateGermFinal.fkn_degenerate_rank_locally_constant_germ F U p hs hU hp hz hF hr hGT

end FKNChallenge
