module

public import IntegrableSystems.HeavenlyLattice.FKNProlongationODE

/-!
# Model comparison: complete charts, defining functions and GT linearizability

This module connects the graph-level results of `FKNProlongationODE` with defining functions
`F` on `Sym_n(ℝ)` and with the complex formal GT test.

* **Complete charts.** A `TraceFreeChart` is only a split injection into the trace-free
  symmetric matrices; `ChartComplete C` adds surjectivity (`chartComplete_iff`), which gives
  the reconstruction `X = ι(πX) + (tr X / n) • 1` (`chart_reconstruction`). The standard chart
  `standardTraceFreeChart n` on `Vec ℝ (traceFreeDim n)` is complete
  (`standardTraceFreeChart_complete`, using `finrank_symmTraceFree`).
* **From `F` to `TwoFlatGraph`.** For the graph `graphLift C f y = ι y + f y • 1`:
  `exists_implicit_graph` produces a normalized implicit graph of `F = 0`;
  `fderiv_graph_symbolMat` identifies the conormal of `F` with `symbolMat`;
  `graph_hessian_identity` is the second-order chain rule `D²F = -dF(1) · D²f`; and
  `twoFlatGraph_of_definingFunction` turns pointwise two-flat Hessians of `F` into
  `TwoFlatGraph C f`. `third_graph_identity` and `cubicParam_of_definingFunction` transfer the
  cubic parameter. `cubicParam_unique` and `twoFlat_existsUnique_cubicParam` (`n ≥ 4`) show
  that it is unique.
* **Canonical polynomials.** `cayleyDef c` is the trace for `c = 0` and a real or imaginary
  Cayley determinant pencil otherwise; it is smooth, odd and has zero second jet at `0`.
* **GT linearizability** (`n ≥ 5`). The complex formal GT test forces the cubic parameter to
  vanish (`gtFormalTest_cubic_parameter_zero`, with `e3Polar_one_eq_traceCubePolar` matching
  the two cubic conventions). Hence a normalized `F` with a `RealTaylorFamily` passing the test
  vanishes near `0` on the trace-free symmetric matrices (`gtFormalTest_linearizes_germ`,
  `gtFormalTest_linearizes_standard`).
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.HeavenlyLattice.FKNModelComparison

open Matrix Filter
open scoped Topology Matrix.Norms.Elementwise ContDiff
open FKNProlongation FKNSecondJetProlongation FKNProlongationODE

-- Match the topological derivatives to the elementwise normed matrix instances.
@[reducible] local instance {n : ℕ} : AddCommGroup (Matrix (Fin n) (Fin n) ℝ) :=
  (inferInstance : NormedAddCommGroup (Matrix (Fin n) (Fin n) ℝ)).toAddCommGroup
@[reducible] local instance {n : ℕ} : AddCommMonoid (Matrix (Fin n) (Fin n) ℝ) :=
  (inferInstance : NormedAddCommGroup (Matrix (Fin n) (Fin n) ℝ)).toAddCommMonoid
@[reducible] local instance {n : ℕ} : TopologicalSpace (Matrix (Fin n) (Fin n) ℝ) :=
  (inferInstance : NormedAddCommGroup (Matrix (Fin n) (Fin n) ℝ)).toUniformSpace.toTopologicalSpace
@[reducible] local instance {n : ℕ} : Module ℝ (Matrix (Fin n) (Fin n) ℝ) :=
  (inferInstance : NormedSpace ℝ (Matrix (Fin n) (Fin n) ℝ)).toModule

/-- The additional property needed for full matrix coordinates, as opposed to a
split injection into the trace-free symmetric matrices. -/
def ChartComplete {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : TraceFreeChart n E) : Prop :=
  ∀ X, IsTraceFreeSymm X → C.ι (C.π X) = X

/-- Completeness is exactly surjectivity onto the trace-free symmetric matrices. -/
theorem chartComplete_iff {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : TraceFreeChart n E) :
    ChartComplete C ↔ ∀ X, IsTraceFreeSymm X → ∃ v, C.ι v = X := by
  refine ⟨fun h X hX ↦ ⟨C.π X, h X hX⟩, fun h X hX ↦ ?_⟩
  obtain ⟨v, rfl⟩ := h X hX
  rw [C.π_ι]

/-- The matrix reconstruction identity used in the symbol-scaling argument.
Its proof requires completeness in addition to the existing chart fields. -/
theorem chart_reconstruction {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (C : TraceFreeChart n E) (hC : ChartComplete C)
    (hn : 1 ≤ n) (X : Matrix (Fin n) (Fin n) ℝ) (hX : X.IsSymm) :
    X = C.ι (C.π X) + (X.trace / (n : ℝ)) • 1 := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  let Z := X - (X.trace / (n : ℝ)) • 1
  have hZ : IsTraceFreeSymm Z := by
    constructor
    · exact hX.sub (Matrix.isSymm_one.smul _)
    · simp only [Z, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one,
        Fintype.card_fin, smul_eq_mul]
      field_simp
      ring
  have he := hC Z hZ
  have hπ : C.π Z = C.π X := by simp [Z, C.π_one]
  rw [← hπ, he]
  exact (sub_add_cancel X _).symm

/-- Dimension of the trace-free symmetric matrices. -/
def traceFreeDim (n : ℕ) : ℕ := n * (n + 1) / 2 - 1

/-- The trace-free symmetric matrices, as a real submodule. -/
def SymmTraceFreeSubmodule (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := {A | IsTraceFreeSymm A}
  zero_mem' := ⟨Matrix.isSymm_zero, by simp⟩
  add_mem' hA hB := ⟨hA.1.add hB.1, by simp [hA.2, hB.2]⟩
  smul_mem' r A hA := ⟨hA.1.smul r, by simp [hA.2]⟩

private def symmetricCoordinates (n : ℕ) :
    symSub n ≃ₗ[ℝ] (Sym2 (Fin n) → ℝ) where
  toFun A := Sym2.lift ⟨A, A.property⟩
  invFun v := ⟨fun i j ↦ v s(i, j), fun i j ↦ congrArg v (Sym2.eq_swap)⟩
  left_inv A := by rfl
  right_inv v := by ext q; induction q using Sym2.inductionOn with | hf i j => rfl
  map_add' A B := by ext q; induction q using Sym2.inductionOn with | hf i j => rfl
  map_smul' r A := by ext q; induction q using Sym2.inductionOn with | hf i j => rfl

private def symmetricTrace (n : ℕ) : symSub n →ₗ[ℝ] ℝ where
  toFun A := Matrix.trace (Matrix.of (A : Fin n → Fin n → ℝ))
  map_add' A B := Matrix.trace_add _ _
  map_smul' r A := by simp [Matrix.trace, Finset.mul_sum]

private def traceFreeKernelEquiv (n : ℕ) :
    SymmTraceFreeSubmodule n ≃ₗ[ℝ] (symmetricTrace n).ker where
  toFun A := ⟨⟨A.val, fun i j ↦ A.property.1.apply j i⟩, by
    simpa [symmetricTrace, LinearMap.mem_ker, Matrix.trace, Matrix.diag] using A.property.2⟩
  invFun A := ⟨A.val.val, ⟨of_isSymm A.val, by
    simpa [symmetricTrace, LinearMap.mem_ker, Matrix.trace, Matrix.diag] using A.property⟩⟩
  left_inv A := rfl
  right_inv A := rfl
  map_add' A B := rfl
  map_smul' r A := rfl

/-- The dimension count includes the exceptional one-dimensional matrix case. -/
theorem finrank_symmTraceFree (n : ℕ) (hn : 1 ≤ n) :
    Module.finrank ℝ (SymmTraceFreeSubmodule n) = traceFreeDim n := by
  have hs : Function.Surjective (symmetricTrace n) := by
    intro r
    let i : Fin n := ⟨0, by omega⟩
    refine ⟨⟨Matrix.single i i r, ?_⟩, ?_⟩
    · exact fun a b ↦ (show (Matrix.single i i r).IsSymm by simp [Matrix.IsSymm]).apply b a
    · change (Matrix.single i i r).trace = r
      exact Matrix.trace_single_eq_same i r
  have hdim : Module.finrank ℝ (symSub n) = n * (n + 1) / 2 := by
    rw [(symmetricCoordinates n).finrank_eq, Module.finrank_pi]
    have hc : Fintype.card (Sym2 (Fin n)) = (n + 1).choose 2 := by
      simpa using (Finset.card_sym2 (Finset.univ : Finset (Fin n)))
    simp [hc, Nat.choose_two_right, Nat.mul_comm]
  have hr := (symmetricTrace n).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, Module.finrank_self] at hr
  rw [(traceFreeKernelEquiv n).finrank_eq]
  unfold traceFreeDim
  omega

/-- Orthogonal symmetrization followed by removal of the trace. -/
def projTraceFree (n : ℕ) (hn : 1 ≤ n) :
    Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] SymmTraceFreeSubmodule n where
  toFun A := ⟨(1 / 2 : ℝ) • (A + Aᵀ) - (A.trace / (n : ℝ)) • 1, by
    constructor
    · apply Matrix.IsSymm.sub
      · simp [Matrix.IsSymm, Matrix.transpose_add, add_comm]
      · exact Matrix.isSymm_one.smul _
    · have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      simp only [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_add,
        Matrix.trace_transpose, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
      field_simp
      ring⟩
  map_add' A B := by
    ext1
    simp only [Submodule.coe_add, Matrix.trace_add, Matrix.transpose_add, add_div, add_smul]
    module
  map_smul' r A := by
    ext1
    simp only [Submodule.coe_smul, Matrix.trace_smul, Matrix.transpose_smul, smul_eq_mul,
      RingHom.id_apply]
    module

/-- Projection fixes every trace-free symmetric matrix. -/
theorem projTraceFree_eq (n : ℕ) (hn : 1 ≤ n)
    (A : SymmTraceFreeSubmodule n) : projTraceFree n hn A = A := by
  apply Subtype.ext
  change (1 / 2 : ℝ) • (A.val + A.valᵀ) - (A.val.trace / (n : ℝ)) • 1 = A.val
  rw [A.property.1, A.property.2]
  simp only [zero_div, zero_smul, sub_zero]
  module

def standardChartEquiv (n : ℕ) (hn : 1 ≤ n) :
    FKNAnalyticBridge.Vec ℝ (traceFreeDim n) ≃ₗ[ℝ] SymmTraceFreeSubmodule n :=
  LinearEquiv.ofFinrankEq _ _ (by simp [FKNAnalyticBridge.Vec, finrank_symmTraceFree n hn])

/-- A complete coordinate chart on all trace-free symmetric matrices. -/
def standardTraceFreeChart (n : ℕ) (hn : 1 ≤ n) :
    TraceFreeChart n (FKNAnalyticBridge.Vec ℝ (traceFreeDim n)) where
  ι := (SymmTraceFreeSubmodule n).subtype.comp (standardChartEquiv n hn).toLinearMap
  π := (standardChartEquiv n hn).symm.toLinearMap.comp (projTraceFree n hn)
  ι_mem v := ((standardChartEquiv n hn) v).property
  π_ι v := by
    change (standardChartEquiv n hn).symm
      (projTraceFree n hn ((standardChartEquiv n hn) v)) = v
    rw [projTraceFree_eq, LinearEquiv.symm_apply_apply]
  π_one := by
    have hp : projTraceFree n hn 1 = 0 := by
      apply Subtype.ext
      have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      change (1 / 2 : ℝ) • (1 + (1 : Matrix (Fin n) (Fin n) ℝ)ᵀ) -
        ((1 : Matrix (Fin n) (Fin n) ℝ).trace / (n : ℝ)) • 1 = 0
      simp only [Matrix.transpose_one, Matrix.trace_one, Fintype.card_fin,
        div_self hnR, one_smul]
      module
    change (standardChartEquiv n hn).symm (projTraceFree n hn 1) = 0
    rw [hp, map_zero]

/-- The standard chart is onto the entire trace-free symmetric subspace. -/
theorem standardTraceFreeChart_complete (n : ℕ) (hn : 1 ≤ n) :
    ChartComplete (standardTraceFreeChart n hn) := by
  intro A hA
  change ((standardChartEquiv n hn) ((standardChartEquiv n hn).symm
    (projTraceFree n hn A))).val = A
  rw [LinearEquiv.apply_symm_apply]
  exact congrArg Subtype.val (projTraceFree_eq n hn ⟨A, hA⟩)

section Graph

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (C : TraceFreeChart n E)

/-- A graph in the scalar identity direction over the trace-free coordinates. -/
def graphLift (f : E → ℝ) (y : E) : Matrix (Fin n) (Fin n) ℝ :=
  C.ι y + f y • 1

@[simp] theorem graphLift_zero (f : E → ℝ) (hf : f 0 = 0) : graphLift C f 0 = 0 := by
  simp [graphLift, hf]

theorem graphLift_isSymm (f : E → ℝ) (y : E) : (graphLift C f y).IsSymm :=
  (C.ι_mem y).1.add (Matrix.isSymm_one.smul _)

@[simp] theorem trace_graphLift (f : E → ℝ) (y : E) :
    (graphLift C f y).trace = (n : ℝ) * f y := by
  simp [graphLift, (C.ι_mem y).2, mul_comm]

@[simp] theorem pi_graphLift (f : E → ℝ) (y : E) : C.π (graphLift C f y) = y := by
  simp [graphLift, C.π_one, C.π_ι]

variable [FiniteDimensional ℝ E]

/-- The differential of the graph parametrization. -/
theorem hasFDerivAt_graphLift {f : E → ℝ} {y : E} (hf : DifferentiableAt ℝ f y) :
    HasFDerivAt (graphLift C f)
      (C.ι.toContinuousLinearMap + (fderiv ℝ f y).smulRight 1) y :=
  C.ι.toContinuousLinearMap.hasFDerivAt.add (hf.hasFDerivAt.smul_const 1)

omit [FiniteDimensional ℝ E] in
private theorem symbol_symm (p : E →L[ℝ] ℝ) : (symbolMat C p).IsSymm := by
  apply Matrix.isSymm_one.sub
  apply Matrix.IsSymm.smul
  ext a b
  simp [gradMatrix, symPair, add_comm]

private theorem trace_pair (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.IsSymm)
    (a b : Fin n) : (G * symPair a b).trace = G a b := by
  simp [symPair, Matrix.mul_add, Matrix.trace_mul_single, hG.apply]
  ring

/-- The conormal of a defining function is the graph symbol with its trace normalization. -/
theorem fderiv_graph_symbolMat (hC : ChartComplete C) (hn : 1 ≤ n)
    {F : Matrix (Fin n) (Fin n) ℝ → ℝ} {f : E → ℝ} {y : E}
    (hf : DifferentiableAt ℝ f y)
    (hzero : ∀ᶠ z in 𝓝 y, F (graphLift C f z) = 0)
    (hF : DifferentiableAt ℝ F (graphLift C f y))
    (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.IsSymm) (_htr : G.trace ≠ 0)
    (hDF : ∀ M, M.IsSymm → fderiv ℝ F (graphLift C f y) M = (G * M).trace) :
    G = (G.trace / (n : ℝ)) • symbolMat C (fderiv ℝ f y) := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hd := hF.hasFDerivAt.comp y (hasFDerivAt_graphLift C hf)
  have hz : (fderiv ℝ F (graphLift C f y)).comp
      (C.ι.toContinuousLinearMap + (fderiv ℝ f y).smulRight 1) = 0 :=
    hd.fderiv.symm.trans ((show (fun z ↦ F (graphLift C f z)) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ)
      from hzero).fderiv_eq.trans (fderiv_const_apply (𝕜 := ℝ) (x := y) (0 : ℝ)))
  have he (v : E) : (G * C.ι v).trace + fderiv ℝ f y v * G.trace = 0 := by
    have e := congrArg (fun L : E →L[ℝ] ℝ ↦ L v) hz
    simp only [ContinuousLinearMap.comp_apply, add_apply,
      LinearMap.coe_toContinuousLinearMap', ContinuousLinearMap.smulRight_apply] at e
    rw [hDF _ ((C.ι_mem v).1.add (Matrix.isSymm_one.smul _))] at e
    simpa [Matrix.mul_add, Matrix.mul_smul] using e
  have htrace (X : Matrix (Fin n) (Fin n) ℝ) (hX : X.IsSymm) :
      (G * X).trace = (G.trace / (n : ℝ)) *
        (symbolMat C (fderiv ℝ f y) * X).trace := by
    rw [trace_symbolMat_mul C _ X hX]
    conv_lhs => rw [chart_reconstruction C hC hn X hX]
    simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_add,
      Matrix.trace_smul, smul_eq_mul]
    have e := he (C.π X)
    field_simp
    nlinarith
  ext a b
  have e := htrace (symPair a b) (symPair_isSymm a b)
  rwa [trace_pair G hG, trace_pair _ (symbol_symm C _)] at e

/-- The linear coordinates used to apply the product-domain implicit function theorem. -/
def graphCoordinates : E × ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  C.ι.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ E ℝ) +
    (ContinuousLinearMap.snd ℝ E ℝ).smulRight 1

/-- A normalized defining function admits a smooth implicit graph with zero first jet. -/
theorem exists_implicit_graph (_hC : ChartComplete C) (hn : 1 ≤ n)
    {F : Matrix (Fin n) (Fin n) ℝ → ℝ} (hF : ContDiffAt ℝ ⊤ F 0)
    (hF0 : F 0 = 0)
    (hDF : ∀ M, M.IsSymm → fderiv ℝ F 0 M = M.trace) :
    ∃ f : E → ℝ, f 0 = 0 ∧ fderiv ℝ f 0 = 0 ∧
      (∀ᶠ y in 𝓝 0, ContDiffAt ℝ ⊤ f y) ∧
      ∀ᶠ y in 𝓝 0, F (graphLift C f y) = 0 := by
  let L := graphCoordinates C
  let P := F ∘ L
  have hP : ContDiffAt ℝ ⊤ P 0 :=
    (by simpa only [map_zero] using hF : ContDiffAt ℝ ⊤ F (L 0)).comp 0 L.contDiff.contDiffAt
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hdP : fderiv ℝ P 0 = (n : ℝ) • ContinuousLinearMap.snd ℝ E ℝ := by
    have hF' : DifferentiableAt ℝ F (L 0) := by
      simpa only [map_zero] using hF.differentiableAt (by simp)
    rw [(hF'.hasFDerivAt.comp 0 L.hasFDerivAt).fderiv]
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [map_zero, ContinuousLinearMap.comp_apply]
    change fderiv ℝ F 0 (C.ι v.1 + v.2 • 1) = (n : ℝ) * v.2
    rw [hDF _ ((C.ι_mem v.1).1.add (Matrix.isSymm_one.smul _))]
    simp [(C.ι_mem v.1).2, mul_comm]
  have hright : (fderiv ℝ P 0 ∘L ContinuousLinearMap.inr ℝ E ℝ).IsInvertible := by
    apply ContinuousLinearMap.IsInvertible.of_inverse
      (g := (n : ℝ)⁻¹ • ContinuousLinearMap.id ℝ ℝ) <;> ext <;> simp [hdP, hnR]
  let f := hP.implicitFunction (by simp) hright
  have hf0 : f 0 = 0 := hP.implicitFunction_apply_self (by simp) hright
  have hdf : fderiv ℝ f 0 = 0 := by
    have hd := hP.hasStrictFDerivAt_implicitFunction (by simp) hright
    have hleft : fderiv ℝ P 0 ∘L ContinuousLinearMap.inl ℝ E ℝ = 0 := by ext v; simp [hdP]
    change fderiv ℝ f (0 : E × ℝ).1 = 0
    rw [hd.hasFDerivAt.fderiv, hleft, ContinuousLinearMap.comp_zero, neg_zero]
  refine ⟨f, hf0, hdf, ?_, ?_⟩
  · exact (hP.contDiffAt_implicitFunction (by simp) hright).eventually (by simp)
  · have hz := hP.eventually_apply_implicitFunction (by simp) hright
    change ∀ᶠ y in 𝓝 (0 : E), F (L (y, f y)) = F (L 0) at hz
    filter_upwards [hz] with y hy
    change F (L (y, f y)) = 0
    simpa only [map_zero, hF0] using hy

omit [FiniteDimensional ℝ E] in
private theorem second_comp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : E → V} {F : V → ℝ} {y : E} (hg : ContDiffAt ℝ 2 g y)
    (hF : ContDiffAt ℝ 2 F (g y)) (w v : E) :
    iteratedFDeriv ℝ 2 (F ∘ g) y ![w, v] =
      iteratedFDeriv ℝ 2 F (g y) ![fderiv ℝ g y w, fderiv ℝ g y v] +
        fderiv ℝ F (g y) (iteratedFDeriv ℝ 2 g y ![w, v]) := by
  have hgd := hg.differentiableAt (by norm_num)
  have hddg := (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hddF := (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hc := hF.comp y hg
  have hddc := (hc.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have heq : (fun z ↦ fderiv ℝ (F ∘ g) z v) =ᶠ[𝓝 y]
      (fun z ↦ fderiv ℝ F (g z) (fderiv ℝ g z v)) := by
    filter_upwards [hg.eventually (by norm_num),
      hgd.continuousAt.eventually (hF.eventually (by norm_num))] with z hz hFz
    exact congrArg (fun L : E →L[ℝ] ℝ ↦ L v)
      (fderiv_comp z (hFz.differentiableAt (by norm_num))
        (hz.differentiableAt (by norm_num)))
  have hl := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp y hddc.hasFDerivAt
  have hv := (ContinuousLinearMap.apply ℝ V v).hasFDerivAt.comp y hddg.hasFDerivAt
  have hr := (hddF.hasFDerivAt.comp y hgd.hasFDerivAt).clm_apply hv
  have he := congrArg (fun L : E →L[ℝ] ℝ ↦ L w)
    (hl.fderiv.symm.trans (heq.fderiv_eq.trans hr.fderiv))
  simpa [iteratedFDeriv_two_apply, add_comm] using he

/-- The graph parametrization is as regular as its height function. -/
theorem contDiffAt_graphLift {f : E → ℝ} {y : E} {k : ℕ∞ω}
    (hf : ContDiffAt ℝ k f y) : ContDiffAt ℝ k (graphLift C f) y :=
  C.ι.toContinuousLinearMap.contDiff.contDiffAt.add (hf.smul contDiffAt_const)

private theorem graphLift_second {f : E → ℝ} {y : E}
    (hf : ContDiffAt ℝ 2 f y) (w v : E) :
    iteratedFDeriv ℝ 2 (graphLift C f) y ![w, v] =
      iteratedFDeriv ℝ 2 f y ![w, v] • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  have hlin : fderiv ℝ (fun z ↦ C.ι z) = fun _ ↦ C.ι.toContinuousLinearMap :=
    funext fun _ ↦ C.ι.toContinuousLinearMap.fderiv
  have h1 : ContDiffAt ℝ 2 (fun z ↦ C.ι z) y :=
    C.ι.toContinuousLinearMap.contDiff.contDiffAt
  have h2 : ContDiffAt ℝ 2 (fun z ↦ f z • (1 : Matrix (Fin n) (Fin n) ℝ)) y :=
    hf.smul contDiffAt_const
  rw [show graphLift C f = (fun z ↦ C.ι z + f z • 1) from rfl,
    fun_iteratedFDeriv_add_apply h1 h2, add_apply, iteratedFDeriv_smul_const_apply hf]
  simp [iteratedFDeriv_two_apply, hlin]

/-- Differentiating the defining equation twice in graph coordinates. -/
theorem graph_hessian_identity {F : Matrix (Fin n) (Fin n) ℝ → ℝ} {f : E → ℝ}
    {y : E} (hf : ContDiffAt ℝ 2 f y)
    (hF : ContDiffAt ℝ 2 F (graphLift C f y))
    (hz : ∀ᶠ z in 𝓝 y, F (graphLift C f z) = 0) (w v : E) :
    iteratedFDeriv ℝ 2 F (graphLift C f y)
        ![C.ι w + fderiv ℝ f y w • 1, C.ι v + fderiv ℝ f y v • 1] =
      -(fderiv ℝ F (graphLift C f y) 1) * iteratedFDeriv ℝ 2 f y ![w, v] := by
  have he := second_comp (contDiffAt_graphLift C hf) hF w v
  have hzero : (F ∘ graphLift C f) =ᶠ[𝓝 y] (fun _ ↦ (0 : ℝ)) := hz
  rw [(hzero.iteratedFDeriv ℝ 2).eq_of_nhds,
    iteratedFDeriv_const_of_ne (by norm_num)] at he
  simp only [Pi.zero_apply, zero_apply] at he
  rw [graphLift_second C hf] at he
  rw [(hasFDerivAt_graphLift C (hf.differentiableAt (by norm_num))).fderiv] at he
  simp only [add_apply, LinearMap.coe_toContinuousLinearMap',
    ContinuousLinearMap.smulRight_apply, map_smul, smul_eq_mul] at he
  linarith

/-- A defining function with zero tangential Hessian gives a normalized graph. -/
theorem normalized_of_definingFunction (_hC : ChartComplete C) (hn : 1 ≤ n)
    {F : Matrix (Fin n) (Fin n) ℝ → ℝ} {f : E → ℝ}
    (hf : ContDiffAt ℝ 2 f 0) (hF : ContDiffAt ℝ 2 F 0)
    (hf0 : f 0 = 0) (hdf0 : fderiv ℝ f 0 = 0)
    (hz : ∀ᶠ y in 𝓝 0, F (graphLift C f y) = 0)
    (hDF : ∀ M, M.IsSymm → fderiv ℝ F 0 M = M.trace)
    (hD2F : ∀ X Y, IsTraceFreeSymm X → IsTraceFreeSymm Y →
      iteratedFDeriv ℝ 2 F 0 ![X, Y] = 0) : Normalized f := by
  refine ⟨hf0, hdf0, ?_⟩
  ext v
  have he := graph_hessian_identity C hf (by simpa [hf0] using hF) hz (v 0) (v 1)
  simp only [graphLift_zero C f hf0, hdf0, zero_apply,
    zero_smul, add_zero, hDF 1 Matrix.isSymm_one, Matrix.trace_one, Fintype.card_fin,
    hD2F _ _ (C.ι_mem _) (C.ι_mem _)] at he
  have hnR : -(n : ℝ) ≠ 0 := neg_ne_zero.mpr (by exact_mod_cast (by omega : n ≠ 0))
  have he' := (mul_eq_zero.mp he.symm).resolve_left hnR
  have hv : ![v 0, v 1] = v := by ext i; fin_cases i <;> rfl
  simpa only [hv, zero_apply] using he'

private def tangentGauge (G S : Matrix (Fin n) (Fin n) ℝ) :=
  (-(1 / G.trace)) • (G * S + S * G) + ((G * S).trace / G.trace ^ 2) • G

private theorem tangentGauge_symm {G S : Matrix (Fin n) (Fin n) ℝ}
    (hG : G.IsSymm) (hS : S.IsSymm) : (tangentGauge G S).IsSymm := by
  have hsum : (G * S + S * G).IsSymm := by
    simp only [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_mul, hG.eq, hS.eq, add_comm]
  exact (hsum.smul _).add (hG.smul _)

private theorem ricci_tangent (G S X Y : Matrix (Fin n) (Fin n) ℝ) :
    ricciHessian G S (X - ((G * X).trace / G.trace) • 1)
        (Y - ((G * Y).trace / G.trace) • 1) =
      gaugeHessian G (tangentGauge G S) X Y + ricciHessian G S X Y := by
  have hx : (S * G * X).trace = (G * X * S).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
  have hy : (S * G * Y).trace = (G * Y * S).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [ricciHessian, gaugeHessian, tangentGauge, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.add_mul, Matrix.trace_sub,
    Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, hx, hy]
  ring

/-- Pointwise two-flat defining equations give the graph two-flat system. -/
theorem twoFlatGraph_of_definingFunction (hC : ChartComplete C) (hn : 1 ≤ n)
    {F : Matrix (Fin n) (Fin n) ℝ → ℝ} {f : E → ℝ}
    (hF : ContDiffAt ℝ ⊤ F 0) (hsf : ∀ᶠ y in 𝓝 0, ContDiffAt ℝ ⊤ f y)
    (hf0 : f 0 = 0) (hdf0 : fderiv ℝ f 0 = 0)
    (hz : ∀ᶠ y in 𝓝 0, F (graphLift C f y) = 0)
    (hdec : ∀ᶠ y in 𝓝 0, ∃ G B S : Matrix (Fin n) (Fin n) ℝ,
      G.IsSymm ∧ B.IsSymm ∧ S.IsSymm ∧ G.trace ≠ 0 ∧
      (∀ M, M.IsSymm → fderiv ℝ F (graphLift C f y) M = (G * M).trace) ∧
      ∀ M N, M.IsSymm → N.IsSymm →
        iteratedFDeriv ℝ 2 F (graphLift C f y) ![M, N] =
          gaugeHessian G B M N + ricciHessian G S M N) : TwoFlatGraph C f := by
  refine ⟨hdf0, ?_⟩
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hc : ContinuousAt (graphLift C f) 0 :=
    (contDiffAt_graphLift C hsf.self_of_nhds).continuousAt
  have hFnear : ∀ᶠ y in 𝓝 0, ContDiffAt ℝ ⊤ F (graphLift C f y) := by
    apply hc.eventually
    simpa only [graphLift_zero C f hf0] using (hF.eventually (by simp))
  filter_upwards [hsf, hz.eventually_nhds, hdec, hFnear] with y hfy hzy hdy hFy
  obtain ⟨G, B, S, hG, _, hS, htr, hDF, hD2F⟩ := hdy
  have hGs := fderiv_graph_symbolMat C hC hn (hfy.differentiableAt (by simp))
    hzy (hFy.differentiableAt (by simp)) G hG htr hDF
  have ht (X : Matrix (Fin n) (Fin n) ℝ) (hX : X.IsSymm) :
      C.ι (C.π X) + fderiv ℝ f y (C.π X) • 1 =
        X - ((G * X).trace / G.trace) • 1 := by
    have he : (G * X).trace = (G.trace / (n : ℝ)) *
        (X.trace - n * fderiv ℝ f y (C.π X)) := by
      conv_lhs => rw [hGs]
      simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
        trace_symbolMat_mul C _ X hX]
    have hp : fderiv ℝ f y (C.π X) = X.trace / n - (G * X).trace / G.trace := by
      field_simp at he ⊢
      nlinarith
    have hr := chart_reconstruction C hC hn X hX
    conv_rhs => lhs; rw [hr]
    rw [hp]
    module
  have ht0 (X : Matrix (Fin n) (Fin n) ℝ) :
      (G * (X - ((G * X).trace / G.trace) • 1)).trace = 0 := by
    simp [Matrix.mul_sub, htr]
  refine ⟨tangentGauge G S, S, tangentGauge_symm hG hS, hS, ?_⟩
  intro X Y hX hY
  have he := graph_hessian_identity C (hfy.of_le (by norm_num))
    (hFy.of_le (by norm_num)) hzy (C.π X) (C.π Y)
  rw [hDF 1 Matrix.isSymm_one, Matrix.mul_one, ht X hX, ht Y hY,
    hD2F _ _ (hX.sub (Matrix.isSymm_one.smul _))
      (hY.sub (Matrix.isSymm_one.smul _)), gaugeHessian, ht0, ht0, zero_mul,
    zero_mul, zero_add, ricci_tangent] at he
  have hs : gaugeHessian G (tangentGauge G S) X Y + ricciHessian G S X Y =
      (G.trace / n) * (gaugeHessian (symbolMat C (fderiv ℝ f y)) (tangentGauge G S) X Y +
        ricciHessian (symbolMat C (fderiv ℝ f y)) S X Y) := by
    generalize tangentGauge G S = B0
    conv_lhs => rw [hGs]
    simp only [gaugeHessian, ricciHessian, Matrix.smul_mul, Matrix.trace_smul,
      smul_eq_mul, Matrix.trace_add]
    ring
  simp only [zero_add] at he
  apply mul_left_cancel₀ (div_ne_zero htr hnR)
  rw [← hs, he]
  field_simp

/-- The third-order chain rule at a normalized implicit graph. -/
theorem third_graph_identity {F : Matrix (Fin n) (Fin n) ℝ → ℝ} {f : E → ℝ}
    (hf : ContDiffAt ℝ ⊤ f 0) (hF : ContDiffAt ℝ 3 F 0) (hN : Normalized f)
    (hz : ∀ᶠ y in 𝓝 0, F (graphLift C f y) = 0)
    (hDF : ∀ M, M.IsSymm → fderiv ℝ F 0 M = M.trace) (u w v : E) :
    iteratedFDeriv ℝ 3 F 0 ![C.ι u, C.ι w, C.ι v] =
      -(n : ℝ) * iteratedFDeriv ℝ 3 f 0 ![u, w, v] := by
  let g := graphLift C f
  let t (a : E) (y : E) := C.ι a + fderiv ℝ f y a • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hg0 : g 0 = 0 := graphLift_zero C f hN.1
  have hgd := hasFDerivAt_graphLift C (hf.differentiableAt (by simp))
  have hF' : ContDiffAt ℝ 3 F (g 0) := by simpa only [hg0] using hF
  have ht (a : E) : HasFDerivAt (𝕜 := ℝ) (t a) 0 0 := by
    have hd := (hf.fderiv_right (m := 1) (by simp)).differentiableAt (by norm_num)
    have he := (ContinuousLinearMap.apply ℝ ℝ a).hasFDerivAt.comp 0 hd.hasFDerivAt
    have he0 : HasFDerivAt (𝕜 := ℝ) (fun y ↦ fderiv ℝ f y a) 0 0 := by
      have hL : (ContinuousLinearMap.apply ℝ ℝ a).comp (fderiv ℝ (fderiv ℝ f) 0) = 0 := by
        ext b
        have h := congrArg (fun q : Form E 2 ↦ q ![b, a]) hN.2.2
        simpa [iteratedFDeriv_two_apply] using h
      rw [hL] at he
      exact he
    have hs := (hasFDerivAt_const (C.ι a) (0 : E)).add (he0.smul_const 1)
    convert hs using 1; simp
  have ht0 (a : E) : t a 0 = C.ι a := by simp [t, hN.2.1]
  have hF2 := (hF'.iteratedFDeriv_right (i := 2) (m := 1)
    (by norm_num)).differentiableAt (by norm_num)
  have hA := (hF2.hasFDerivAt.comp 0 hgd).continuousMultilinearMap_apply
    (fun i : Fin 2 ↦ ht (![w, v] i))
  have hF1 := (hF'.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hB1 := ((hF1.hasFDerivAt.comp 0 hgd).clm_apply
    (hasFDerivAt_const (1 : Matrix (Fin n) (Fin n) ℝ) (0 : E)))
  have hB2 := ((hf.iteratedFDeriv_right (i := 2) (m := 1)
    (by simp)).differentiableAt (by norm_num)).hasFDerivAt.continuousMultilinear_apply_const
      ![w, v]
  have hB := hB1.mul hB2
  have heq : (fun y ↦ iteratedFDeriv ℝ 2 F (g y) (fun i : Fin 2 ↦ t (![w, v] i) y) +
      fderiv ℝ F (g y) 1 * iteratedFDeriv ℝ 2 f y ![w, v]) =ᶠ[𝓝 0] (fun _ ↦ 0) := by
    have hFn : ∀ᶠ y in 𝓝 0, ContDiffAt ℝ 3 F (g y) := by
      apply (contDiffAt_graphLift C hf).continuousAt.eventually
      simpa only [graphLift_zero C f hN.1] using (hF.eventually (by norm_num))
    filter_upwards [hf.eventually (by simp), hFn, hz.eventually_nhds] with y hfy hFy hzy
    have he := graph_hessian_identity C (hfy.of_le (by norm_num))
      (hFy.of_le (by norm_num)) hzy w v
    have hv : (fun i : Fin 2 ↦ t (![w, v] i) y) = ![t w y, t v y] := by
      ext i; fin_cases i <;> rfl
    rw [hv]
    change iteratedFDeriv ℝ 2 F (g y) ![t w y, t v y] + _ = 0
    change iteratedFDeriv ℝ 2 F (g y) ![t w y, t v y] = _ at he
    linarith
  have he := congrArg (fun L : E →L[ℝ] ℝ ↦ L u)
    ((hA.add hB).fderiv.symm.trans
      (heq.fderiv_eq.trans (fderiv_const_apply (𝕜 := ℝ) (x := (0 : E)) (0 : ℝ))))
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousMultilinearMap.apply_apply, Function.comp_apply,
    ContinuousLinearMap.flipMultilinear_apply_apply,
    ContinuousLinearMap.comp_zero, Finset.sum_const_zero, zero_apply, add_zero,
    hg0, ht0, hN.2.1, hN.2.2, zero_smul,
    ContinuousLinearMap.smulRight_apply, LinearMap.coe_toContinuousLinearMap',
    smul_apply, smul_eq_mul, hDF 1 Matrix.isSymm_one,
    Matrix.trace_one, Fintype.card_fin] at he
  have hv : (fun i : Fin 2 ↦ C.ι (![w, v] i)) = ![C.ι w, C.ι v] := by
    ext i; fin_cases i <;> rfl
  rw [hv] at he
  change iteratedFDeriv ℝ 3 F 0 ![C.ι u, C.ι w, C.ι v] +
    (n : ℝ) * iteratedFDeriv ℝ 3 f 0 ![u, w, v] = 0 at he
  linarith

/-- The third jets of a defining function and its normalized graph have the same cubic parameter. -/
theorem cubicParam_of_definingFunction (hC : ChartComplete C)
    {F : Matrix (Fin n) (Fin n) ℝ → ℝ} {f : E → ℝ}
    (hf : ContDiffAt ℝ ⊤ f 0) (hF : ContDiffAt ℝ 3 F 0) (hN : Normalized f)
    (hz : ∀ᶠ y in 𝓝 0, F (graphLift C f y) = 0)
    (hDF : ∀ M, M.IsSymm → fderiv ℝ F 0 M = M.trace) (c : ℝ) :
    CubicParam C f c ↔ ∀ U X Y, IsTraceFreeSymm U → IsTraceFreeSymm X →
      IsTraceFreeSymm Y → iteratedFDeriv ℝ 3 F 0 ![U, X, Y] = c * traceCubePolar X Y U := by
  have he (U X Y : Matrix (Fin n) (Fin n) ℝ) (hU : IsTraceFreeSymm U)
      (hX : IsTraceFreeSymm X) (hY : IsTraceFreeSymm Y) :
      iteratedFDeriv ℝ 3 F 0 ![U, X, Y] =
        -(n : ℝ) * iteratedFDeriv ℝ 3 f 0 ![C.π U, C.π X, C.π Y] := by
    simpa only [hC U hU, hC X hX, hC Y hY] using
      third_graph_identity C hf hF hN hz hDF (C.π U) (C.π X) (C.π Y)
  exact ⟨fun h U X Y hU hX hY ↦ (he U X Y hU hX hY).trans (h U X Y hU hX hY),
    fun h U X Y hU hX hY ↦ (he U X Y hU hX hY).symm.trans (h U X Y hU hX hY)⟩

end Graph

/-!
### Canonical defining polynomials

Smoothness, oddness and the vanishing second jet are proved here. The normalized first and
tangential third jets, the decomposable Hessians, the implicit model graphs and the
determinant classification are in `FKNCayleyClassification`.
-/

/-- The positive Cayley determinant pencil. -/
def cayleyPosDef {n : ℕ} (l : ℝ) (U : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (1 / (2 * l)) * ((1 + l • U).det - (1 - l • U).det)

/-- The imaginary Cayley determinant pencil. -/
def cayleyNegDef {n : ℕ} (μ : ℝ) (U : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (1 / μ) * ((1 + (Complex.I * (μ : ℂ)) • U.map Complex.ofReal).det).im

/-- The canonical defining polynomial for every real cubic parameter. -/
def cayleyDef {n : ℕ} (c : ℝ) (U : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  if c = 0 then U.trace else if 0 < c then cayleyPosDef (Real.sqrt c) U
  else cayleyNegDef (Real.sqrt (-c)) U

/-- The positive pencil is smooth in its matrix variable, including at zero scale. -/
theorem cayleyPosDef_smooth {n : ℕ} (l : ℝ) : ContDiff ℝ ⊤ (cayleyPosDef (n := n) l) := by
  unfold cayleyPosDef
  simp only [Matrix.det_apply', Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply]
  fun_prop

/-- The imaginary pencil is smooth in its real matrix variable. -/
theorem cayleyNegDef_smooth {n : ℕ} (μ : ℝ) : ContDiff ℝ ⊤ (cayleyNegDef (n := n) μ) := by
  have hcast : ContDiff ℝ ⊤ Complex.ofReal := Complex.ofRealCLM.contDiff
  unfold cayleyNegDef
  apply contDiff_const.mul
  apply Complex.imCLM.contDiff.comp
  simp only [Matrix.det_apply', Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply]
  fun_prop

/-- Each canonical defining polynomial is smooth everywhere. -/
theorem cayleyDef_smooth {n : ℕ} (c : ℝ) : ContDiff ℝ ⊤ (cayleyDef (n := n) c) := by
  unfold cayleyDef
  split_ifs
  · simp only [Matrix.trace, Matrix.diag]
    fun_prop
  · exact cayleyPosDef_smooth _
  · exact cayleyNegDef_smooth _

@[simp] theorem cayleyDef_zero {n : ℕ} (c : ℝ) :
    cayleyDef c (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
  have hz : (0 : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal = 0 := by ext; simp
  simp [cayleyDef, cayleyPosDef, cayleyNegDef, hz]

/-- Oddness of the positive determinant pencil. -/
theorem cayleyPosDef_neg {n : ℕ} (l : ℝ) (U : Matrix (Fin n) (Fin n) ℝ) :
    cayleyPosDef l (-U) = -cayleyPosDef l U := by
  simp only [cayleyPosDef, smul_neg, ← sub_eq_add_neg, sub_neg_eq_add]
  ring

/-- Conjugation gives oddness of the imaginary determinant pencil. -/
theorem cayleyNegDef_neg {n : ℕ} (μ : ℝ) (U : Matrix (Fin n) (Fin n) ℝ) :
    cayleyNegDef μ (-U) = -cayleyNegDef μ U := by
  have hm : (1 + (Complex.I * (μ : ℂ)) • (-U).map Complex.ofReal) =
      (1 + (Complex.I * (μ : ℂ)) • U.map Complex.ofReal).map (starRingEnd ℂ) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  have hd : (1 + (Complex.I * (μ : ℂ)) • (-U).map Complex.ofReal).det =
      star ((1 + (Complex.I * (μ : ℂ)) • U.map Complex.ofReal).det) := by
    rw [hm]
    exact ((starRingEnd ℂ).map_det _).symm
  simp only [cayleyNegDef, hd, Complex.star_def, Complex.conj_im]
  ring

/-- Every canonical defining polynomial is odd. -/
theorem cayleyDef_neg {n : ℕ} (c : ℝ) (U : Matrix (Fin n) (Fin n) ℝ) :
    cayleyDef c (-U) = -cayleyDef c U := by
  unfold cayleyDef
  split_ifs <;> simp [cayleyPosDef_neg, cayleyNegDef_neg]

/-- Oddness eliminates the entire second jet at the origin. -/
theorem cayleyDef_second_zero {n : ℕ} (c : ℝ) :
    iteratedFDeriv ℝ 2 (cayleyDef (n := n) c) 0 = 0 := by
  have ho : (fun U : Matrix (Fin n) (Fin n) ℝ ↦ cayleyDef c ((-1 : ℝ) • U)) =
      -cayleyDef c := by
    funext U
    simp only [neg_one_smul, cayleyDef_neg, Pi.neg_apply]
  have he := congrArg (fun f : Matrix (Fin n) (Fin n) ℝ → ℝ ↦ iteratedFDeriv ℝ 2 f 0) ho
  rw [iteratedFDeriv_comp_const_smul (-1 : ℝ) ((cayleyDef_smooth c).of_le (by simp)),
    iteratedFDeriv_neg_apply] at he
  simp only [even_two, Even.neg_pow, one_pow, one_smul, smul_zero] at he
  ext v
  have hv := congrArg (fun q : Form (Matrix (Fin n) (Fin n) ℝ) 2 ↦ q v) he
  simp only [_root_.neg_apply] at hv
  simp only [_root_.zero_apply]
  linarith

/-- The real restriction of a complex GT Hessian has real symmetric decomposition coefficients. -/
theorem real_decomposable_of_complex_gt {n : ℕ} (hn : 5 ≤ n) {Point : Type*}
    {data : Point → FKNGTDerivation.TaylorData ℂ n}
    (test : FKNAnalyticBridge.GTFormalTest data) (p : Point)
    (G : Matrix (Fin n) (Fin n) ℝ) (hdet : G.det ≠ 0)
    (H : FKNHessianReconstruction.Hess ℝ n)
    (hGc : (data p).G = G.map Complex.ofReal)
    (hHc : ∀ M N, M.IsSymm → N.IsSymm →
      (data p).H (M.map Complex.ofReal) (N.map Complex.ofReal) = (H M N : ℂ)) :
    ∃ B S : Matrix (Fin n) (Fin n) ℝ, B.IsSymm ∧ S.IsSymm ∧
      ∀ M N, M.IsSymm → N.IsSymm →
        H M N = gaugeHessian G B M N + ricciHessian G S M N := by
  have test' : FKNAnalyticBridge.GTFormalTest (fun _ : Unit ↦ data p) :=
    ⟨fun _ ↦ test.residual p⟩
  have hd : (data p).G.det ≠ 0 := by
    rw [hGc, show (G.map Complex.ofReal).det = (G.det : ℂ) from
      (Complex.ofRealHom.map_det G).symm]
    exact_mod_cast hdet
  obtain ⟨B, S, hB, hS, he⟩ :=
    FKNHessianReconstruction.gtFormalTest_hessian_decomposition hn test' (fun _ ↦ hd) ()
  refine ⟨B.map Complex.re, S.map Complex.re, hB.map _, hS.map _, ?_⟩
  intro M N hM hN
  have hr := congrArg Complex.re (he (M.map Complex.ofReal) (N.map Complex.ofReal)
    (hM.map _) (hN.map _))
  rw [hHc M N hM hN, hGc] at hr
  simpa [gaugeHessian, ricciHessian, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Complex.mul_re, Complex.mul_im] using hr

section Parameter

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] (C : TraceFreeChart n E)

omit [FiniteDimensional ℝ E] in
/-- The cubic parameter is unique in dimension at least four. -/
theorem cubicParam_unique (hn : 4 ≤ n) {f : E → ℝ} {c d : ℝ}
    (hc : CubicParam C f c) (hd : CubicParam C f d) : c = d := by
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  let Z : Matrix (Fin n) (Fin n) ℝ := Matrix.single i i 1 - Matrix.single j j 1
  have hij : i ≠ j := fun h ↦ Nat.zero_ne_one (congrArg Fin.val h)
  have hZ : IsTraceFreeSymm Z := by
    constructor
    · simp [Z, Matrix.IsSymm, Matrix.transpose_sub]
    · simp [Z]
  have hZ0 : Z ≠ 0 := by
    intro h
    have h' := congrArg (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A i i) h
    simp [Z, hij.symm] at h'
  obtain ⟨X, Y, hX, hY, hT⟩ := traceCubePolar_nondegenerate hn Z hZ hZ0
  exact mul_right_cancel₀ hT ((hc Z X Y hZ hX hY).symm.trans (hd Z X Y hZ hX hY))

/-- Normalized two-flat graphs have exactly one cubic parameter. -/
theorem twoFlat_existsUnique_cubicParam (hn : 4 ≤ n) {f : E → ℝ}
    (hsf : ∀ᶠ y in 𝓝 0, ContDiffAt ℝ ⊤ f y) (htf : TwoFlatGraph C f)
    (hN : Normalized f) : ∃! c, CubicParam C f c := by
  obtain ⟨c, hc⟩ := twoFlat_exists_cubicParam C hn hsf htf hN
  exact ⟨c, hc, fun _ hd ↦ cubicParam_unique C hn hd hc⟩

end Parameter

/-- The adapted cubic and the prolongation cubic have exactly the same normalization. -/
theorem e3Polar_one_eq_traceCubePolar {K : Type*} [Field K] {n : ℕ}
    (U X Y : Matrix (Fin n) (Fin n) K) :
    FKNGibbonsTsarev.e3Polar 1 U X Y = traceCubePolar X Y U := by
  simp only [FKNGibbonsTsarev.e3Polar, traceCubePolar, Matrix.one_mul, Matrix.mul_one,
    Matrix.mul_add, Matrix.mul_assoc]

private def traceCubeLinear (n : ℕ) :
    Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ]
      Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ where
  toFun U := {
    toFun := fun X ↦ {
      toFun := fun Y ↦ traceCubePolar X Y U
      map_add' := by intros; simp [traceCubePolar, Matrix.mul_add, Matrix.add_mul]; ring
      map_smul' := by intros; simp [traceCubePolar, ← smul_add] }
    map_add' := by intros; ext; simp [traceCubePolar, Matrix.mul_add, Matrix.add_mul]; ring
    map_smul' := by intros; ext; simp [traceCubePolar, ← smul_add] }
  map_add' := by intros; ext; simp [traceCubePolar, Matrix.add_mul]
  map_smul' := by intros; ext; simp [traceCubePolar]

@[simp] private theorem traceCubeLinear_apply {n : ℕ}
    (U X Y : Matrix (Fin n) (Fin n) ℂ) :
    traceCubeLinear n U X Y = traceCubePolar X Y U := rfl

private theorem traceCube_complexify {n : ℕ} (U X Y : Matrix (Fin n) (Fin n) ℝ) :
    traceCubePolar (X.map Complex.ofReal) (Y.map Complex.ofReal) (U.map Complex.ofReal) =
      ((traceCubePolar X Y U : ℝ) : ℂ) := by
  simp [traceCubePolar, Matrix.trace, Matrix.diag, Matrix.mul_apply]

private theorem complex_trilinear_vanishes {n : ℕ}
    (T : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ]
      Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ)
    (hT : ∀ U X Y : Matrix (Fin n) (Fin n) ℝ, IsTraceFreeSymm U → IsTraceFreeSymm X →
      IsTraceFreeSymm Y → T (U.map Complex.ofReal) (X.map Complex.ofReal)
        (Y.map Complex.ofReal) = 0)
    (U X Y : Matrix (Fin n) (Fin n) ℂ) (hU : IsTraceFreeSymm U)
    (hX : IsTraceFreeSymm X) (hY : IsTraceFreeSymm Y) : T U X Y = 0 := by
  have hre (A : Matrix (Fin n) (Fin n) ℂ) (hA : IsTraceFreeSymm A) :
      IsTraceFreeSymm (A.map Complex.re) :=
    ⟨hA.1.map _, by simpa [Matrix.trace, Matrix.diag] using congrArg Complex.re hA.2⟩
  have him (A : Matrix (Fin n) (Fin n) ℂ) (hA : IsTraceFreeSymm A) :
      IsTraceFreeSymm (A.map Complex.im) :=
    ⟨hA.1.map _, by simpa [Matrix.trace, Matrix.diag] using congrArg Complex.im hA.2⟩
  have hs (A : Matrix (Fin n) (Fin n) ℂ) :
      A = (A.map Complex.re).map Complex.ofReal +
        Complex.I • (A.map Complex.im).map Complex.ofReal := by
    ext i j
    simpa [smul_eq_mul, mul_comm] using (Complex.re_add_im (A i j)).symm
  rw [hs U, hs X, hs Y]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [hT _ _ _ (hre U hU) (hre X hX) (hre Y hY), hT _ _ _ (hre U hU) (hre X hX) (him Y hY),
    hT _ _ _ (hre U hU) (him X hX) (hre Y hY), hT _ _ _ (hre U hU) (him X hX) (him Y hY),
    hT _ _ _ (him U hU) (hre X hX) (hre Y hY), hT _ _ _ (him U hU) (hre X hX) (him Y hY),
    hT _ _ _ (him U hU) (him X hX) (hre Y hY), hT _ _ _ (him U hU) (him X hX) (him Y hY)]
  simp

/-- Equality of real trace-free cubics extends to all complex trace-free symmetric arguments. -/
theorem complex_cubic_of_real {n : ℕ}
    (T : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ]
      Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ) (c : ℝ)
    (hT : ∀ U X Y : Matrix (Fin n) (Fin n) ℝ, IsTraceFreeSymm U → IsTraceFreeSymm X →
      IsTraceFreeSymm Y → T (U.map Complex.ofReal) (X.map Complex.ofReal)
        (Y.map Complex.ofReal) = (c * traceCubePolar X Y U : ℝ))
    (U X Y : Matrix (Fin n) (Fin n) ℂ) (hU : IsTraceFreeSymm U)
    (hX : IsTraceFreeSymm X) (hY : IsTraceFreeSymm Y) :
    T U X Y = (c : ℂ) * traceCubePolar X Y U := by
  have hr : ∀ U X Y : Matrix (Fin n) (Fin n) ℝ, IsTraceFreeSymm U → IsTraceFreeSymm X →
      IsTraceFreeSymm Y → (T - (c : ℂ) • traceCubeLinear n)
        (U.map Complex.ofReal) (X.map Complex.ofReal) (Y.map Complex.ofReal) = 0 := by
    intro U X Y hU hX hY
    simp [hT U X Y hU hX hY, traceCube_complexify]
  have h := complex_trilinear_vanishes _ hr U X Y hU hX hY
  simpa [sub_eq_zero] using h

/-- The complex formal GT test kills a cubic identified first on real trace-free matrices. -/
theorem gtFormalTest_cubic_parameter_zero {n : ℕ} (hn : 5 ≤ n) {Point : Type*}
    {data : Point → FKNGTDerivation.TaylorData ℂ n}
    (test : FKNAnalyticBridge.GTFormalTest data) (p : Point)
    (hG : (data p).G = 1) (hH : (data p).H = 0) (c : ℝ)
    (hT : ∀ U X Y : Matrix (Fin n) (Fin n) ℝ, IsTraceFreeSymm U → IsTraceFreeSymm X →
      IsTraceFreeSymm Y → (data p).T (U.map Complex.ofReal) (X.map Complex.ofReal)
        (Y.map Complex.ofReal) = (c * traceCubePolar X Y U : ℝ)) : c = 0 := by
  have hnull (x : Fin n → ℂ) (hx : FKNGibbonsTsarev.gDot 1 x x = 0) :
      IsTraceFreeSymm (FKNGibbonsTsarev.rankOne x) := by
    refine ⟨by ext i j; simp [FKNGibbonsTsarev.rankOne, mul_comm], ?_⟩
    simpa [FKNGibbonsTsarev.gDot, FKNGibbonsTsarev.rankOne,
      Matrix.trace, Matrix.diag, Matrix.one_apply] using hx
  have hTnull (x y z : Fin n → ℂ) (hx : FKNGibbonsTsarev.gDot 1 x x = 0)
      (hy : FKNGibbonsTsarev.gDot 1 y y = 0) (hz : FKNGibbonsTsarev.gDot 1 z z = 0) :
      (data p).T (FKNGibbonsTsarev.rankOne x) (FKNGibbonsTsarev.rankOne y)
        (FKNGibbonsTsarev.rankOne z) = (c : ℂ) * FKNGibbonsTsarev.e3Polar 1
          (FKNGibbonsTsarev.rankOne x) (FKNGibbonsTsarev.rankOne y)
          (FKNGibbonsTsarev.rankOne z) := by
    rw [e3Polar_one_eq_traceCubePolar]
    exact complex_cubic_of_real _ c hT _ _ _ (hnull x hx) (hnull y hy) (hnull z hz)
  have hc := FKNAnalyticBridge.adapted_parameter_zero (n := n) (by omega) (c : ℂ) (by
    intro x y z hx hy hz ht hr hs
    have he := FKNAnalyticBridge.gtFormalTest_cleared test p x y z
      (by simpa only [hG] using hx) (by simpa only [hG] using hy)
      (by simpa only [hG] using hz) (by simpa only [hG] using ht)
      (by simpa only [hG] using hr) (by simpa only [hG] using hs)
    rw [hG, hH] at he
    unfold FKNGTCovariance.gtResidual
    have hpoly : FKNGibbonsTsarev.gtClearedPoly 1 0
        (fun A B C ↦ (c : ℂ) * FKNGibbonsTsarev.e3Polar 1 A B C) x y z =
        FKNGibbonsTsarev.gtClearedPoly 1 0 (fun A B C ↦ (data p).T A B C) x y z := by
      simp only [FKNGTCovariance.gtClearedPoly_expanded, hTnull x y z hx hy hz]
    rw [hpoly, he, zero_div])
  exact_mod_cast hc

/-- Actual real restrictions of the complex Taylor family near the normalized point.
The coefficients are supplied pointwise; no smooth choice of Hessian decomposition is assumed. -/
structure RealTaylorFamily {n : ℕ} (F : Matrix (Fin n) (Fin n) ℝ → ℝ)
    (data : Matrix (Fin n) (Fin n) ℝ → FKNGTDerivation.TaylorData ℂ n) : Prop where
  symbol_zero : (data 0).G = 1
  hessian_zero : (data 0).H = 0
  jets : ∀ᶠ U in 𝓝 0, F U = 0 → ∃ G : Matrix (Fin n) (Fin n) ℝ,
    G.IsSymm ∧ G.det ≠ 0 ∧ (data U).G = G.map Complex.ofReal ∧
      (∀ M, M.IsSymm → fderiv ℝ F U M = (G * M).trace) ∧
      ∀ M N, M.IsSymm → N.IsSymm →
        (data U).H (M.map Complex.ofReal) (N.map Complex.ofReal) =
          (iteratedFDeriv ℝ 2 F U ![M, N] : ℝ)
  third : ∀ U X Y : Matrix (Fin n) (Fin n) ℝ, IsTraceFreeSymm U → IsTraceFreeSymm X →
    IsTraceFreeSymm Y → (data 0).T (U.map Complex.ofReal) (X.map Complex.ofReal)
      (Y.map Complex.ofReal) = (iteratedFDeriv ℝ 3 F 0 ![U, X, Y] : ℝ)

private def hessianLinear {n : ℕ} (F : Matrix (Fin n) (Fin n) ℝ → ℝ)
    (U : Matrix (Fin n) (Fin n) ℝ) : FKNHessianReconstruction.Hess ℝ n where
  toFun M := (bil2 (iteratedFDeriv ℝ 2 F U) M).toLinearMap
  map_add' M N := by ext P; simp
  map_smul' r M := by ext P; simp

@[simp] private theorem hessianLinear_apply {n : ℕ} (F : Matrix (Fin n) (Fin n) ℝ → ℝ)
    (U M N : Matrix (Fin n) (Fin n) ℝ) :
    hessianLinear F U M N = iteratedFDeriv ℝ 2 F U ![M, N] := bil2_apply _ _ _

/-- End-to-end flatness of the normalized implicit graph under the complex formal GT test. -/
theorem gtFormalTest_linearizes_germ {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (C : TraceFreeChart n E) (hn : 5 ≤ n) (hC : ChartComplete C)
    {F : Matrix (Fin n) (Fin n) ℝ → ℝ} (hF : ContDiffAt ℝ ⊤ F 0) (hF0 : F 0 = 0)
    (hDF : ∀ M, M.IsSymm → fderiv ℝ F 0 M = M.trace)
    (hD2F : ∀ X Y, IsTraceFreeSymm X → IsTraceFreeSymm Y →
      iteratedFDeriv ℝ 2 F 0 ![X, Y] = 0)
    {data : Matrix (Fin n) (Fin n) ℝ → FKNGTDerivation.TaylorData ℂ n}
    (test : FKNAnalyticBridge.GTFormalTest data) (hreal : RealTaylorFamily F data) :
    ∃ f : E → ℝ, (∀ᶠ y in 𝓝 0, ContDiffAt ℝ ⊤ f y) ∧ Normalized f ∧ TwoFlatGraph C f ∧
      (∀ᶠ y in 𝓝 0, F (graphLift C f y) = 0) ∧ f =ᶠ[𝓝 0] 0 ∧
        ∀ᶠ y in 𝓝 0, F (C.ι y) = 0 := by
  obtain ⟨f, hf0, hdf0, hsf, hz⟩ := exists_implicit_graph C hC (by omega) hF hF0 hDF
  have hN := normalized_of_definingFunction C hC (by omega)
    (hsf.self_of_nhds.of_le (by simp)) (hF.of_le (by simp)) hf0 hdf0 hz hDF hD2F
  have hc := (contDiffAt_graphLift C hsf.self_of_nhds).continuousAt
  have hmap : Tendsto (graphLift C f) (𝓝 0) (𝓝 0) := by
    simpa only [graphLift_zero C f hf0] using hc.tendsto
  have hcn : ContinuousAt (fun U ↦ fderiv ℝ F U 1) 0 :=
    (hF.fderiv_right (m := 1) (by simp)).continuousAt.clm_apply continuousAt_const
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hnz : ∀ᶠ y in 𝓝 0, fderiv ℝ F (graphLift C f y) 1 ≠ 0 :=
    hmap.eventually (hcn.eventually_ne
      (show fderiv ℝ F 0 1 ≠ 0 by simpa only [hDF 1 Matrix.isSymm_one,
        Matrix.trace_one, Fintype.card_fin] using hnR))
  have htf := twoFlatGraph_of_definingFunction C hC (by omega) hF hsf hf0 hdf0 hz (by
    filter_upwards [hmap.eventually hreal.jets, hz, hnz] with y hy hzy hny
    obtain ⟨G, hG, hdet, hGc, hD, hH⟩ := hy hzy
    obtain ⟨B, S, hB, hS, he⟩ := real_decomposable_of_complex_gt hn test (graphLift C f y)
      G hdet (hessianLinear F (graphLift C f y)) hGc (by simpa only [hessianLinear_apply] using hH)
    refine ⟨G, B, S, hG, hB, hS, ?_, hD, ?_⟩
    · simpa only [hD 1 Matrix.isSymm_one, Matrix.mul_one] using hny
    · simpa only [hessianLinear_apply] using he)
  obtain ⟨c, hcf⟩ := twoFlat_exists_cubicParam C (by omega) hsf htf hN
  have hthird := (cubicParam_of_definingFunction C hC hsf.self_of_nhds
    (hF.of_le (by simp)) hN hz hDF c).mp hcf
  have hc0 := gtFormalTest_cubic_parameter_zero hn test 0 hreal.symbol_zero
    hreal.hessian_zero c (by
      intro U X Y hU hX hY
      rw [hreal.third U X Y hU hX hY, hthird U X Y hU hX hY])
  rw [hc0] at hcf
  have hflat := twoFlat_eq_zero_of_cubicParam_zero C (by omega) hsf htf hN hcf
  refine ⟨f, hsf, hN, htf, hz, hflat, ?_⟩
  filter_upwards [hz, hflat] with y hy hfy
  simpa only [graphLift, hfy, Pi.zero_apply, zero_smul, add_zero] using hy

/-- The GT linearization bridge in the standard, complete trace-free coordinates. -/
theorem gtFormalTest_linearizes_standard {n : ℕ} (hn : 5 ≤ n)
    {F : Matrix (Fin n) (Fin n) ℝ → ℝ} (hF : ContDiffAt ℝ ⊤ F 0) (hF0 : F 0 = 0)
    (hDF : ∀ M, M.IsSymm → fderiv ℝ F 0 M = M.trace)
    (hD2F : ∀ X Y, IsTraceFreeSymm X → IsTraceFreeSymm Y →
      iteratedFDeriv ℝ 2 F 0 ![X, Y] = 0)
    {data : Matrix (Fin n) (Fin n) ℝ → FKNGTDerivation.TaylorData ℂ n}
    (test : FKNAnalyticBridge.GTFormalTest data) (hreal : RealTaylorFamily F data) :
    ∀ᶠ y in 𝓝 0, F ((standardTraceFreeChart n (by omega)).ι y) = 0 :=
  let ⟨_, _, _, _, _, _, hflat⟩ := gtFormalTest_linearizes_germ
    (standardTraceFreeChart n (by omega)) hn (standardTraceFreeChart_complete n (by omega))
    hF hF0 hDF hD2F test hreal
  hflat

end IntegrableSystems.HeavenlyLattice.FKNModelComparison
