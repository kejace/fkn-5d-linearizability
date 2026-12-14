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

/-!
# Comparator challenge: FKN-5D Higher-Dimensional Linearizability

Self-contained Mathlib-only trusted statements of the main theorems of
*Linearisability of higher-dimensional dispersionless Hirota equations*,
judged by `lake comparator` (Lean + NanoDa + `con-ron`) against `Solution.lean`.
-/

@[expose] public section

namespace FKNChallenge

open Matrix Filter
open scoped BigOperators Topology Matrix.Norms.Elementwise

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

/-- **Manuscript Theorem 1.4 (second-order-normalized definite-symbol real-analytic connected continuation core, `d ≥ 5`).**
Every real-analytic defining function `F(U) = 0` normalized at `0` to the **definite** identity
symbol (`F 0 = 0`, `fderiv ℝ F 0 M = M.trace`) and **vanishing base-point Hessian**
(`iteratedFDeriv ℝ 2 F 0 ![X, Y] = 0` on trace-free symmetric matrices, and full vanishing of
the base-point Hessian on `Sym_n` via `(data 0).H = 0` in `RealTaylorFamily`) on an open set
`Ω` containing `0`, equipped with supplied pointwise third-order complex Taylor data `data`
satisfying `GTFormalTest data` and `RealTaylorFamily F data`, vanishes identically on the
connected component of `0` in `Ω ∩ {U | Uᵀ = U ∧ tr U = 0}`. Reducing a general definite germ
to this second-order normal form (via shear-and-gauge normalisation and the pointwise step from
the Gibbons–Tsarev test to two-flatness at `0`), indefinite-symbol equations (`G(0) = J ≠ ±I`),
general symplectic linearisation, and the hydrodynamic-reduction bridge (Proposition 5.1) remain
paper proofs in the manuscript. -/
theorem thm1_1_gt_linearizes_connected {n : ℕ} (hn : 5 ≤ n) {F : Mat ℝ n → ℝ}
    {Ω : Set (Mat ℝ n)} (h0 : (0 : Mat ℝ n) ∈ Ω) (hFan : ∀ U ∈ Ω, AnalyticAt ℝ F U)
    (hF0 : F 0 = 0) (hDF : ∀ M, M.IsSymm → fderiv ℝ F 0 M = M.trace)
    (hD2F : ∀ X Y, IsTraceFreeSymm X → IsTraceFreeSymm Y →
      iteratedFDeriv ℝ 2 F 0 ![X, Y] = 0)
    {data : Mat ℝ n → TaylorData n} (test : GTFormalTest data)
    (hreal : RealTaylorFamily F data) :
    ∀ U ∈ connectedComponentIn (Ω ∩ {U | IsTraceFreeSymm U}) 0, F U = 0 := by
  sorry

/-- **Manuscript Theorem 1.5(i) (local second-order-normalized definite-symbol real-analytic two-flat trichotomy, `n ≥ 4`).**
Every real-analytic (`ContDiffAt ℝ ⊤ F 0`, where `⊤ = ω` in Mathlib) defining function `F`
normalized at `0` to the **definite** identity symbol (`fderiv ℝ F 0 M = M.trace`) and
**vanishing base-point Hessian on trace-free symmetric directions**
(`hD2 : iteratedFDeriv ℝ 2 F 0 ![X, Y] = 0`) with pointwise decomposable (two-flat) Hessian
along `{F = 0}` near `0` agrees near `0` with the trace hyperplane `{tr U = 0}`, the split
Cayley/determinant hypersurface `{det(I + √c U) = det(I - √c U)}`, or the conjugate Cayley
hypersurface `{Im det(I + i√c U) = 0}`. Reducing a general definite germ to this second-order
normal form (shear-and-gauge normalisation), indefinite-signature Cayley models
(`G(0) = J ≠ ±I`), real `C⁴` and complex holomorphic germs, and the global complex
classification remain paper proofs in the manuscript. -/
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
  sorry

/-- **Manuscript Theorem 1.7(ii) (explicit analytic non-flat example on each canonical real orbit, `n ≥ 4`).**
For every dimension `n ≥ 4` and every canonical real determinant orbit `o`, there exists
an explicit real-analytic solution `u` near `0` whose characteristic symbol metric is
nondegenerate at `0` and has non-Ricci-type Riemann curvature. The stronger assertions in the
final sentence of manuscript Theorem 1.7(ii)—pointwise existence at every real nondegenerate
point via Cauchy–Kovalevskaya and nonvanishing of the complexified Gibbons–Tsarev residual
`𝓔`—are paper proofs and are not formalized here. -/
theorem thm1_3_real_orbit_analytic_nonflat {n : ℕ} (hn : 4 ≤ n) (o : RealDetOrbit n) :
    ∃ u : Vec ℝ n → ℝ, AnalyticAt ℝ u 0 ∧
      (∀ᶠ x in 𝓝 0, canonicalGraphEq o (solutionHessian u x)) ∧
      (realOrbitMetric o u 0).det ≠ 0 ∧
      ¬ ∃ S : Mat ℝ n, S.IsSymm ∧ metricRiemann (realOrbitMetric o u) 0 =
        kulkarniNomizu (realOrbitMetric o u 0) S := by
  sorry

/-- **Manuscript Theorem 1.7(ii) (second sentence (orbit-classification clause)) & Lemma 2.3(ii) (real determinant orbit classification, `n ≥ 3`).**
Every conjugation-invariant complex $\operatorname{Sp}(2n, \mathbb{C})$-transform of
$\{\det U = 1\}$ is $\operatorname{Sp}(2n, \mathbb{R})$-equivalent to a unique canonical
real orbit `o : RealDetOrbit n`. Combined with `thm1_4_canonical_presentation_exists`, this
establishes the exact orbit count ($\lfloor n/2 \rfloor + 2$ for odd $n$, $n/2 + 3$ for even $n$).
(Theorem 1.7(i) and Lemma 2.3(i) remain paper proofs.) -/
theorem thm1_4_real_orbit_classification {n : ℕ} (hn : 3 ≤ n)
    (g : symplecticGroup (Fin n) ℂ)
    (hzero : ∀ F : Frame ℂ n, IsLagrangian F →
      (sectionValue (g.val * conjugateFrame F) = 0 ↔ sectionValue (g.val * F) = 0)) :
    ∃! o : RealDetOrbit n,
      RealEquivalent {F | sectionValue (g.val * F) = 0} (canonicalZeroSet o) := by
  sorry

/-- **Manuscript Theorem 1.7(ii) (second sentence (orbit-classification clause)) & Lemma 2.3(ii) (realization of every canonical real orbit, `n ≥ 1`).**
Every canonical real orbit index `o : RealDetOrbit n` is realized as the zero locus of
`sectionValue (g.val * ·)` for some `g ∈ Sp(2n, ℂ)`. Together with
`thm1_4_real_orbit_classification`, this justifies the exact real-orbit census.
(Theorem 1.7(i) and Lemma 2.3(i) remain paper proofs.) -/
theorem thm1_4_canonical_presentation_exists {n : ℕ} (hn : 0 < n) (o : RealDetOrbit n) :
    ∃ g : symplecticGroup (Fin n) ℂ, ∀ F : Frame ℂ n,
      sectionValue (g.val * F) = 0 ↔ F ∈ canonicalZeroSet o := by
  sorry

/-- **Manuscript Theorem 1.8, part 1 (raw-`C³` local shear linearisation for symbol rank `≥ 5`).**
Every `C³` defining function `F` on an open set `U ⊆ Mat ℝ d` whose characteristic symbol at
a symmetric zero `p` has rank at least `5` and which satisfies the cleared Gibbons–Tsarev
identity (`ClearedGT`) along the symmetric zero locus is locally linearized on `Sym_d` by a
single constant real symmetric shear `S₀`. (Low symbol rank `r ≤ 4` remains Open Problem 8.1.) -/
theorem thm1_5_degenerate_gt_linearizable_germ {d : ℕ} (F : Mat ℝ d → ℝ) (U : Set (Mat ℝ d))
    (p : Mat ℝ d) (hs : p.IsSymm) (hU : IsOpen U) (hp : p ∈ U) (hz : F p = 0)
    (hF : ContDiffOn ℝ 3 F U) (hr : 5 ≤ (rawSymbol F p).rank)
    (hGT : ∀ u ∈ U, u.IsSymm → F u = 0 → ClearedGT
      ((rawSymbol F u).map Complex.ofReal) (complexifyHessian (rawHessian F u)) (rawThirdJet F u)) :
    ∃ V : Set (Mat ℝ d), IsOpen V ∧ p ∈ V ∧ ∃ S₀ : Mat ℝ d, S₀.IsSymm ∧ ∀ u ∈ V, u.IsSymm →
      IsUnit (1 + S₀ * (u - p)) ∧ (F u = 0 ↔
        (rawSymbol F p * ((u - p) * (1 + S₀ * (u - p))⁻¹)).trace = 0) := by
  sorry

/-- **Manuscript Theorem 1.8, part 2 (local constancy of symbol rank for rank `≥ 5`).**
Under the hypotheses of Theorem 1.8 (`C³`, symbol rank `≥ 5` at `p`, and `ClearedGT` along
the symmetric zero locus), the characteristic symbol rank is locally constant along the
symmetric zero set near `p`. -/
theorem thm1_5_degenerate_rank_locally_constant_germ {d : ℕ} (F : Mat ℝ d → ℝ) (U : Set (Mat ℝ d))
    (p : Mat ℝ d) (hs : p.IsSymm) (hU : IsOpen U) (hp : p ∈ U) (hz : F p = 0)
    (hF : ContDiffOn ℝ 3 F U) (hr : 5 ≤ (rawSymbol F p).rank)
    (hGT : ∀ u ∈ U, u.IsSymm → F u = 0 → ClearedGT
      ((rawSymbol F u).map Complex.ofReal) (complexifyHessian (rawHessian F u)) (rawThirdJet F u)) :
    ∃ V : Set (Mat ℝ d), IsOpen V ∧ p ∈ V ∧ ∀ u ∈ V, u.IsSymm → F u = 0 →
      (rawSymbol F u).rank = (rawSymbol F p).rank := by
  sorry

end

end FKNChallenge
