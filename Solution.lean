module

public import FKNStatement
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

Proves all four flagship statements of `Challenge.lean` directly from the
kernel-checked pure-Mathlib library under `IntegrableSystems.HeavenlyLattice`.
-/

@[expose] public section

namespace FKNChallenge

open Matrix Filter
open scoped Topology Matrix.Norms.Elementwise
open IntegrableSystems.HeavenlyLattice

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
