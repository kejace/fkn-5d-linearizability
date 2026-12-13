module

public import Mathlib
public import IntegrableSystems.HeavenlyLattice.FKNHessianReconstruction

/-!
# Graph residual and the second algebraic prolongation for two-flat hypersurfaces

Setting. `E` is a real normed space with a linear chart `C : TraceFreeChart n E`: the map
`C.ι` embeds `E` into the trace-free symmetric `n × n` matrices, and `C.π` is a left inverse
of `C.ι` with `C.π 1 = 0`. A graph function `f : E → ℝ` determines the defining function
`F(U) = tr U - n f(πU)` on `Sym_n(ℝ)`. Its symbol (the matrix of `dF_U`) at the first jet
`p = Df(πU)` is `symbolMat C p = 1 - n · gradMatrix C p`, so that
`tr(symbolMat C p · X) = tr X - n p(πX)` for symmetric `X` (`trace_symbolMat_mul`). Its
Hessian on symmetric directions is `-n D²f(πX, πY)`. The chain-rule identity for `F` is
not stated in this file: `Decomposable` is written directly in these graph terms.

Contents.
* `Decomposable C p q`: the pointwise two-flat Hessian decomposition, with symbol
  `symbolMat C p`, of the graph Hessian `-n q(πX, πY)`, in the gauge-plus-Ricci form of
  `FKNHessianReconstruction`.
* An `ℝ`-native coefficient map `coefFam C p` that is affine in `p`. It has a fixed left
  inverse `leftInv` at `p = 0`. `coeffT C p` is invertible near `0`
  (`eventually_isUnit_coeffT`, `n ≥ 3`).
* The residual `residual C (p, q) = (1 - coeffProj C p)(samp C q)`, which is linear in `q`
  and `C^k` wherever `coeffT C p` is invertible (`residual_contDiffAt`). It vanishes on
  decomposable jets (`residual_eq_zero_of_decomposable`). Its partial derivative in `q`
  is `residualLin C p` (`fderiv_residual_inr`).
* First algebraic prolongation at `p = 0` (`ricciFamily_eq_smul`, `family_eq_traceCube`,
  `n ≥ 4`). A symmetric family of residual-kernel Hessians is `c · tr(U(XY + YX))` for one
  scalar `c`. This uses `FKNProlongation.firstProlongation_eq_smul`.
* **Second algebraic prolongation** (`secondProlongation_kernel`, `n ≥ 4`). A fully
  symmetric four-form whose second-jet slices all lie in `ker (residualLin C 0)` is zero.
  This uses `FKNProlongation.secondProlongation_eq_zero`.

Scope. All statements are algebraic or about the residual map. Turning them into the
solved fourth-order ODE and germ uniqueness is done in `FKNProlongationODE`. The
existence of a `TraceFreeChart` for a given `E` is not constructed here; it is a
hypothesis wherever it is used.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.HeavenlyLattice.FKNSecondJetProlongation

open Matrix Filter
open scoped Topology BigOperators
open FKNProlongation FKNHessianReconstruction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Form (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) :=
  ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E) ℝ

def curryL (k : ℕ) : Form E (k + 1) →L[ℝ] (E →L[ℝ] Form E k) :=
  (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) ↦ E) ℝ).toContinuousLinearEquiv.toContinuousLinearMap

@[simp] theorem curryL_apply (k : ℕ) (Z : Form E (k + 1)) (w : E) (v : Fin k → E) :
    curryL (E := E) k Z w v = Z (Fin.cons w v) := by
  simp [curryL]

def bil2 : Form E 2 →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ E (Form E 1) (E →L[ℝ] ℝ)
    (continuousMultilinearCurryFin1 ℝ E ℝ).toContinuousLinearEquiv.toContinuousLinearMap).comp
    (curryL 1)

@[simp] theorem bil2_apply (q : Form E 2) (u v : E) : bil2 q u v = q ![u, v] := by
  simp [bil2]

def slice4 (w v : E) : Form E 4 →L[ℝ] Form E 2 :=
  (ContinuousLinearMap.apply ℝ _ v).comp ((curryL 2).comp ((ContinuousLinearMap.apply ℝ _ w).comp
    (curryL 3)))

@[simp] theorem slice4_apply (w v : E) (Z : Form E 4) (c d : E) :
    slice4 w v Z ![c, d] = Z ![w, v, c, d] := by
  simp [slice4]

/-- For fixed `v`, the family `w ↦ slice4 w v Z`, as a continuous linear map. -/
def sliceFamily (v : E) (Z : Form E 4) : E →L[ℝ] Form E 2 :=
  ((ContinuousLinearMap.apply ℝ _ v).comp (curryL 2)).comp (curryL (E := E) 3 Z)

@[simp] theorem sliceFamily_apply (v : E) (Z : Form E 4) (w : E) :
    sliceFamily v Z w = slice4 w v Z := rfl

variable {n : ℕ}
local notation "M" => Matrix (Fin n) (Fin n) ℝ

/-- A linear coordinate system on the trace-free symmetric matrices: `ι` embeds the
coordinates as trace-free symmetric matrices, `π` is a left inverse killing the identity. -/
structure TraceFreeChart (n : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  ι : E →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ
  π : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] E
  ι_mem : ∀ v, IsTraceFreeSymm (ι v)
  π_ι : ∀ v, π (ι v) = v
  π_one : π 1 = 0

variable (C : TraceFreeChart n E)

/-- Entries `p (π (symPair a b))` of the gradient matrix of a first jet `p`. -/
def gradMatrix : (E →L[ℝ] ℝ) →L[ℝ] (Fin n → Fin n → ℝ) :=
  ContinuousLinearMap.pi fun a ↦ ContinuousLinearMap.pi fun b ↦
    ContinuousLinearMap.apply ℝ ℝ (C.π (symPair a b))

@[simp] theorem gradMatrix_apply (p : E →L[ℝ] ℝ) (a b : Fin n) :
    gradMatrix C p a b = p (C.π (symPair a b)) := rfl

/-- Symbol of `F(U) = tr U - n f(π U)` at a point where `f` has first jet `p`. -/
def symbolMat (p : E →L[ℝ] ℝ) : M := 1 - (n : ℝ) • Matrix.of (gradMatrix C p)

theorem trace_gradMatrix_mul (p : E →L[ℝ] ℝ) (X : M) (hX : X.IsSymm) :
    (Matrix.of (gradMatrix C p) * X).trace = p (C.π X) := by
  conv_rhs => rw [symmetric_expansion X hX]
  simp only [map_sum, map_smul, smul_eq_mul, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.of_apply, gradMatrix_apply]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [hX.apply b a, mul_comm]

/-- The symbol represents the differential of `U ↦ tr U - n f(π U)` on symmetric matrices. -/
theorem trace_symbolMat_mul (p : E →L[ℝ] ℝ) (X : M) (hX : X.IsSymm) :
    (symbolMat C p * X).trace = X.trace - n * p (C.π X) := by
  rw [symbolMat, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.smul_mul,
    Matrix.trace_smul, trace_gradMatrix_mul C p X hX, smul_eq_mul]

@[simp] theorem symbolMat_zero : symbolMat C 0 = 1 := by
  ext a b; simp [symbolMat]

/-! ### An ℝ-native coefficient map -/

/-- Symmetric arrays. -/
def symSub (n : ℕ) : Submodule ℝ (Fin n → Fin n → ℝ) where
  carrier := {A | ∀ i j, A i j = A j i}
  zero_mem' := by intro i j; rfl
  add_mem' := by intro A B hA hB i j; simp [hA i j, hB i j]
  smul_mem' := by intro t A hA i j; simp [hA i j]

/-- Pairs of symmetric coefficients. -/
abbrev Coef (n : ℕ) := symSub n × symSub n

/-- Sample arrays on pairs of symmetric matrix units. -/
abbrev Smp (n : ℕ) := Fin n → Fin n → Fin n → Fin n → ℝ

theorem of_isSymm (A : symSub n) : (Matrix.of (A : Fin n → Fin n → ℝ)).IsSymm := by
  ext i j; exact (A.property j i)

/-- The gauge-plus-Ricci model value. -/
def mval (G B S X Y : M) : ℝ := gaugeHessian G B X Y + ricciHessian G S X Y

/-- For fixed symbol, the model samples are linear in the coefficients. -/
def coefLin (G : M) : Coef n →ₗ[ℝ] Smp n where
  toFun c a b c' d := mval G (Matrix.of (c.1 : Fin n → Fin n → ℝ))
    (Matrix.of (c.2 : Fin n → Fin n → ℝ)) (symPair a b) (symPair c' d)
  map_add' c c' := by
    funext a b c'' d
    simp only [mval, gaugeHessian, ricciHessian, Prod.fst_add, Prod.snd_add,
      Submodule.coe_add, Pi.add_apply, ← Matrix.of_add_of, Matrix.add_mul, Matrix.mul_add,
      Matrix.trace_add]
    ring
  map_smul' t c := by
    funext a b c'' d
    have hs : ∀ A : Fin n → Fin n → ℝ, Matrix.of (t • A) = t • Matrix.of A := fun _ ↦ rfl
    simp only [mval, gaugeHessian, ricciHessian, Prod.smul_fst, Prod.smul_snd,
      Submodule.coe_smul, RingHom.id_apply, Pi.smul_apply, smul_eq_mul, hs,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul]
    ring

/-- The model value is linear in the symbol. -/
def mvalSymbol (B S X Y : M) : M →ₗ[ℝ] ℝ where
  toFun G := mval G B S X Y
  map_add' G G' := by
    simp only [mval, gaugeHessian, ricciHessian, Matrix.add_mul, Matrix.trace_add]; ring
  map_smul' t G := by
    simp only [mval, gaugeHessian, ricciHessian, Matrix.smul_mul, Matrix.trace_add,
      Matrix.trace_smul, smul_eq_mul, RingHom.id_apply, ← smul_add]; ring

@[simp] theorem mvalSymbol_apply (B S X Y G : M) : mvalSymbol B S X Y G = mval G B S X Y := rfl

/-- The coefficient map as a continuous linear map. -/
def coefCLM (G : M) : Coef n →L[ℝ] Smp n :=
  LinearMap.toContinuousLinearMap (coefLin G)

@[simp] theorem coefCLM_apply (G : M) (c : Coef n) (a b c' d : Fin n) :
    coefCLM G c a b c' d = mval G (Matrix.of (c.1 : Fin n → Fin n → ℝ))
      (Matrix.of (c.2 : Fin n → Fin n → ℝ)) (symPair a b) (symPair c' d) := rfl

/-- The coefficient map at the symbol of first jet `p`, affine in `p`. -/
def coefFam (p : E →L[ℝ] ℝ) : Coef n →L[ℝ] Smp n :=
  coefCLM 1 + ∑ a, ∑ b, ContinuousLinearMap.smulRight
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) b).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ Fin n → ℝ) a)).comp (gradMatrix C))
    ((-(n : ℝ)) • coefCLM (Matrix.single a b 1)) p

theorem symbolMat_eq_sum (p : E →L[ℝ] ℝ) :
    symbolMat C p = 1 + ∑ a, ∑ b, gradMatrix C p a b • ((-(n : ℝ)) • Matrix.single a b 1) := by
  rw [symbolMat, sub_eq_add_neg]
  congr 1
  conv_lhs => rw [Matrix.matrix_eq_sum_single (Matrix.of (gradMatrix C p))]
  simp only [Finset.smul_sum, ← Finset.sum_neg_distrib, Matrix.of_apply]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  ext i j
  simp [Matrix.single_apply]
  split_ifs <;> ring

theorem coefFam_apply (p : E →L[ℝ] ℝ) (c : Coef n) :
    coefFam C p c = coefCLM (symbolMat C p) c := by
  funext a b c' d
  have h := congrArg (mvalSymbol (Matrix.of (c.1 : Fin n → Fin n → ℝ))
    (Matrix.of (c.2 : Fin n → Fin n → ℝ)) (symPair a b) (symPair c' d)) (symbolMat_eq_sum C p)
  simp only [map_add, map_sum, map_smul, smul_eq_mul] at h
  simp [coefFam, Finset.sum_apply, smul_eq_mul] at h ⊢
  linarith

@[simp] theorem coefFam_zero : coefFam C 0 = coefCLM 1 := by
  simp [coefFam]

theorem contDiff_coefFam {k : WithTop ℕ∞} : ContDiff ℝ k (fun p ↦ coefFam C p) := by
  unfold coefFam
  exact contDiff_const.add (ContDiff.sum fun a _ ↦ ContDiff.sum fun b _ ↦
    ContinuousLinearMap.contDiff _)

/-- The symmetric matrix units are symmetric. -/
theorem symPair_isSymm (a b : Fin n) : (symPair (K := ℝ) a b).IsSymm := by
  simp [symPair, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_single, add_comm]

/-- Bilinear forms equal on symmetric units agree on all symmetric matrices. -/
theorem hess_eq_of_pairs (H J : Hess ℝ n)
    (he : ∀ a b c d, H (symPair a b) (symPair c d) = J (symPair a b) (symPair c d))
    (X Y : M) (hX : X.IsSymm) (hY : Y.IsSymm) : H X Y = J X Y := by
  rw [symmetric_expansion X hX, symmetric_expansion Y hY]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, he]

/-- The model value as a bilinear form. -/
def mvalHess (G B S : M) : Hess ℝ n :=
  LinearMap.mk₂ ℝ (fun X Y ↦ mval G B S X Y)
    (by intros; simp only [mval, gaugeHessian, ricciHessian, Matrix.add_mul, Matrix.mul_add,
      Matrix.trace_add]; ring)
    (by intros; simp only [mval, gaugeHessian, ricciHessian, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]; ring)
    (by intros; simp only [mval, gaugeHessian, ricciHessian, Matrix.add_mul, Matrix.mul_add,
      Matrix.trace_add]; ring)
    (by intros; simp only [mval, gaugeHessian, ricciHessian, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]; ring)

/-- Injectivity of the coefficient map at the identity symbol, from
`FKNHessianReconstruction.hessian_decomposition_unique`. -/
theorem coefCLM_one_injective (hn : 3 ≤ n) : Function.Injective (coefCLM (n := n) 1) := by
  intro c c' h
  have he : ∀ X Y : M, X.IsSymm → Y.IsSymm →
      mvalHess 1 (Matrix.of (c.1 : Fin n → Fin n → ℝ)) (Matrix.of (c.2 : Fin n → Fin n → ℝ)) X Y =
      mvalHess 1 (Matrix.of (c'.1 : Fin n → Fin n → ℝ))
        (Matrix.of (c'.2 : Fin n → Fin n → ℝ)) X Y :=
    hess_eq_of_pairs _ _ (fun a b c'' d ↦ congrFun (congrFun (congrFun (congrFun h a) b) c'') d)
  have hu := hessian_decomposition_unique hn (1 : M)
    (mvalHess 1 (Matrix.of (c.1 : Fin n → Fin n → ℝ)) (Matrix.of (c.2 : Fin n → Fin n → ℝ)))
    Matrix.isSymm_one (by simp) _ _ _ _ (of_isSymm c.1) (of_isSymm c.2) (of_isSymm c'.1)
    (of_isSymm c'.2) (fun X Y _ _ ↦ rfl) (fun X Y hX hY ↦ he X Y hX hY)
  exact Prod.ext (Subtype.ext (congrArg (fun A : M ↦ (A : Fin n → Fin n → ℝ)) hu.1))
    (Subtype.ext (congrArg (fun A : M ↦ (A : Fin n → Fin n → ℝ)) hu.2))

/-! ### The second-order residual of the graph system -/

/-- Samples of `-n` times a bilinear form on `E`, pulled back by `π`. -/
def sampBil : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] Smp n :=
  ContinuousLinearMap.pi fun a ↦ ContinuousLinearMap.pi fun b ↦
    ContinuousLinearMap.pi fun c ↦ ContinuousLinearMap.pi fun d ↦
      (-(n : ℝ)) • ((ContinuousLinearMap.apply ℝ ℝ (C.π (symPair c d))).comp
        (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (C.π (symPair a b))))

/-- Samples of `-n` times a two-form on `E`, pulled back by `π`. -/
def samp : Form E 2 →L[ℝ] Smp n := (sampBil C).comp bil2

theorem samp_apply (q : Form E 2) (a b c d : Fin n) :
    samp C q a b c d = -(n : ℝ) * q ![C.π (symPair a b), C.π (symPair c d)] := by
  simp [samp, sampBil]

open Classical in
/-- A fixed left inverse of the coefficient map at the identity symbol. -/
def leftInv : Smp n →L[ℝ] Coef n :=
  if h : Function.Injective (coefCLM (n := n) 1) then
    Classical.choose (ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional h)
  else 0

theorem leftInv_spec (hn : 3 ≤ n) (c : Coef n) : leftInv (coefCLM 1 c) = c := by
  have h := coefCLM_one_injective hn
  simp only [leftInv, h, ↓reduceDIte]
  exact Classical.choose_spec
    (ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional h) c

/-- The coefficient map followed by the fixed left inverse. -/
def coeffT (p : E →L[ℝ] ℝ) : Coef n →L[ℝ] Coef n := leftInv.comp (coefFam C p)

theorem coeffT_zero (hn : 3 ≤ n) : coeffT C 0 = ContinuousLinearMap.id ℝ (Coef n) := by
  refine ContinuousLinearMap.ext fun c ↦ ?_
  simp [coeffT, leftInv_spec hn]

/-- Projection onto the coefficient image, meaningful wherever `coeffT` is invertible. -/
def coeffProj (p : E →L[ℝ] ℝ) : Smp n →L[ℝ] Smp n :=
  (coefFam C p).comp ((coeffT C p).inverse.comp leftInv)

/-- For fixed first jet, the residual is linear in the second jet. -/
def residualLin (p : E →L[ℝ] ℝ) : Form E 2 →L[ℝ] Smp n :=
  (1 - coeffProj C p).comp (samp C)

/-- The second-order residual of the two-flat graph system. -/
def residual (j : (E →L[ℝ] ℝ) × Form E 2) : Smp n := residualLin C j.1 j.2

theorem coeffProj_zero (hn : 3 ≤ n) : coeffProj C 0 = (coefCLM 1).comp leftInv := by
  simp only [coeffProj, coeffT_zero C hn, ContinuousLinearMap.inverse_id, coefFam_zero]
  rfl

/-- The algebraic two-flat condition at a graph point: the Hessian `-n q(π X, π Y)` of the
defining function `tr U - n f(π U)` has a gauge-plus-Ricci decomposition for its symbol. -/
def Decomposable (p : E →L[ℝ] ℝ) (q : Form E 2) : Prop :=
  ∃ B S : M, B.IsSymm ∧ S.IsSymm ∧ ∀ X Y : M, X.IsSymm → Y.IsSymm →
    -(n : ℝ) * q ![C.π X, C.π Y] =
      gaugeHessian (symbolMat C p) B X Y + ricciHessian (symbolMat C p) S X Y

/-- Pointwise decomposability kills the residual wherever `coeffT` is invertible. -/
theorem residual_eq_zero_of_decomposable (p : E →L[ℝ] ℝ) (q : Form E 2)
    (hu : (coeffT C p).IsInvertible) (h : Decomposable C p q) : residual C (p, q) = 0 := by
  obtain ⟨B, S, hB, hS, he⟩ := h
  let c : Coef n := (⟨B, fun i j ↦ hB.apply j i⟩, ⟨S, fun i j ↦ hS.apply j i⟩)
  have hc : samp C q = coefFam C p c := by
    rw [coefFam_apply]
    funext a b c' d
    rw [samp_apply, coefCLM_apply]
    exact he _ _ (symPair_isSymm a b) (symPair_isSymm c' d)
  change (1 - coeffProj C p) (samp C q) = 0
  rw [sub_apply, one_apply_eq_self, hc, sub_eq_zero]
  change _ = coefFam C p ((coeffT C p).inverse (coeffT C p c))
  rw [← ContinuousLinearMap.comp_apply (coeffT C p).inverse, hu.inverse_comp_self]; rfl

theorem contDiff_coeffT {k : WithTop ℕ∞} : ContDiff ℝ k (fun p ↦ coeffT C p) :=
  contDiff_const.clm_comp (contDiff_coefFam C)

/-- Near the zero first jet, `coeffT` stays invertible. -/
theorem eventually_isUnit_coeffT (hn : 3 ≤ n) :
    ∀ᶠ p in 𝓝 (0 : E →L[ℝ] ℝ), (coeffT C p).IsInvertible := by
  have hopen : IsOpen (Set.range (ContinuousLinearEquiv.toContinuousLinearMap
      (R₁ := ℝ) (M₁ := Coef n) (M₂ := Coef n))) := ContinuousLinearEquiv.isOpen
  have h1 : coeffT C 0 ∈ Set.range (ContinuousLinearEquiv.toContinuousLinearMap
      (R₁ := ℝ) (M₁ := Coef n) (M₂ := Coef n)) :=
    ⟨ContinuousLinearEquiv.refl ℝ (Coef n), by rw [coeffT_zero C hn]; rfl⟩
  filter_upwards [((contDiff_coeffT C (k := 0)).continuous.continuousAt).preimage_mem_nhds
    (hopen.mem_nhds h1)] with p hp using hp

/-- The residual is smooth of every order at every first jet where `coeffT` is a unit. -/
theorem residual_contDiffAt {k : WithTop ℕ∞} (p : E →L[ℝ] ℝ) (q : Form E 2)
    (hu : (coeffT C p).IsInvertible) : ContDiffAt ℝ k (residual C) (p, q) := by
  have hI : ContDiffAt ℝ k (fun p ↦ (coeffT C p).inverse) p := by
    obtain ⟨e, he⟩ := hu
    have h := contDiffAt_map_inverse (n := k) e
    rw [he] at h
    exact h.comp p (contDiff_coeffT C).contDiffAt
  have hP : ContDiffAt ℝ k (fun j : (E →L[ℝ] ℝ) × Form E 2 ↦ coeffProj C j.1) (p, q) :=
    ((contDiff_coefFam C).contDiffAt.comp (p, q) contDiffAt_fst).clm_comp
      ((hI.comp (p, q) contDiffAt_fst).clm_comp contDiffAt_const)
  have hR : ContDiffAt ℝ k (fun j : (E →L[ℝ] ℝ) × Form E 2 ↦ residualLin C j.1) (p, q) :=
    (contDiffAt_const.sub hP).clm_comp contDiffAt_const
  exact hR.clm_apply contDiffAt_snd

/-- The partial derivative in the second-jet variable is the linear residual. -/
theorem fderiv_residual_inr (p : E →L[ℝ] ℝ) (q : Form E 2)
    (hd : DifferentiableAt ℝ (residual C) (p, q)) :
    (fderiv ℝ (residual C) (p, q)).comp (ContinuousLinearMap.inr ℝ _ _) = residualLin C p := by
  exact (hd.hasFDerivAt.comp q (hasFDerivAt_prodMk_right p q)).unique
    (residualLin C p).hasFDerivAt

/-! ### The algebraic prolongations at the normalized base point -/

/-- The symmetric coefficient attached to a second jet in the base kernel. -/
def ricciCoeff (β : Form E 2) : M := Matrix.of ((leftInv (samp C β)).2 : Fin n → Fin n → ℝ)

theorem ricciCoeff_isSymm (β : Form E 2) : (ricciCoeff C β).IsSymm := of_isSymm _

/-- The kernel of the base residual consists of pulled-back model Hessians. -/
theorem model_of_residualLin_zero (hn : 3 ≤ n) (β : Form E 2)
    (h : residualLin C 0 β = 0) (X Y : M) (hX : X.IsSymm) (hY : Y.IsSymm) :
    -(n : ℝ) * β ![C.π X, C.π Y] =
      mval 1 (Matrix.of ((leftInv (samp C β)).1 : Fin n → Fin n → ℝ)) (ricciCoeff C β) X Y := by
  have hs : samp C β = coefCLM 1 (leftInv (samp C β)) := by
    have h' : samp C β - coeffProj C 0 (samp C β) = 0 := by simpa [residualLin] using h
    rwa [sub_eq_zero, coeffProj_zero C hn] at h'
  let H : Hess ℝ n := LinearMap.mk₂ ℝ (fun X Y ↦ -(n : ℝ) * bil2 β (C.π X) (C.π Y))
    (by intros; simp only [map_add, add_apply]; ring)
    (by intros; simp only [map_smul, smul_apply, smul_eq_mul]; ring)
    (by intros; simp only [map_add]; ring)
    (by intros; simp only [map_smul, smul_eq_mul]; ring)
  have he := hess_eq_of_pairs H (mvalHess 1 (Matrix.of ((leftInv (samp C β)).1 :
      Fin n → Fin n → ℝ)) (ricciCoeff C β))
    (fun a b c d ↦ by
      have := congrFun (congrFun (congrFun (congrFun hs a) b) c) d
      rw [samp_apply, coefCLM_apply] at this
      simpa [H, mvalHess, ricciCoeff] using this) X Y hX hY
  simpa [H, mvalHess] using he

theorem ricciHessian_one (S X Y : M) :
    ricciHessian 1 S X Y = traceCubePolar X Y S := by
  simp only [ricciHessian, traceCubePolar, Matrix.one_mul, Matrix.mul_add, Matrix.trace_add]
  rw [add_comm, Matrix.trace_mul_comm S, Matrix.trace_mul_comm S, Matrix.trace_mul_cycle,
    Matrix.trace_mul_cycle Y]
  congr 1
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm X]

/-- On trace-free arguments the base kernel is the trace-cubic family. -/
theorem traceCube_of_residualLin_zero (hn : 3 ≤ n) (β : Form E 2)
    (h : residualLin C 0 β = 0) (X Y : M) (hX : IsTraceFreeSymm X) (hY : IsTraceFreeSymm Y) :
    -(n : ℝ) * β ![C.π X, C.π Y] = traceCubePolar X Y (ricciCoeff C β) := by
  rw [model_of_residualLin_zero C hn β h X Y hX.1 hY.1, mval, ← ricciHessian_one]
  simp [gaugeHessian, hX.2, hY.2]

/-- A symmetric matrix annihilating every trace-free symmetric matrix is scalar. -/
theorem trace_annihilator (hn : 0 < n) (A : M) (hA : A.IsSymm)
    (h : ∀ Y, IsTraceFreeSymm Y → (A * Y).trace = 0) : ∃ c : ℝ, A = c • (1 : M) := by
  classical
  have hoff : ∀ i j, i ≠ j → A i j = 0 := by
    intro i j hij
    let Y : M := single i j 1 + single j i 1
    have hY : IsTraceFreeSymm Y := by
      constructor
      · simp [Y, Matrix.IsSymm, transpose_add, transpose_single, add_comm]
      · simp [Y, trace_add, trace_single_eq_of_ne, hij, hij.symm]
    have he := h Y hY
    simp only [Y, mul_add, trace_add, trace_mul_single, op_smul_eq_mul, mul_one] at he
    rw [hA.apply i j] at he
    linear_combination he / 2
  have hdiag : ∀ i j, A i i = A j j := by
    intro i j
    let Y : M := single i i 1 - single j j 1
    have hY : IsTraceFreeSymm Y := by
      constructor
      · simp [Y, Matrix.IsSymm, transpose_sub, transpose_single]
      · simp [Y, trace_sub]
    have he := h Y hY
    simpa [Y, mul_sub, trace_sub, trace_mul_single, sub_eq_zero] using he
  refine ⟨A ⟨0, hn⟩ ⟨0, hn⟩, ?_⟩
  ext a b
  by_cases hab : a = b
  · subst b
    simpa using hdiag a ⟨0, hn⟩
  · simp [hoff a b hab, hab]

theorem trace_anticomm_mul (X S Y : M) :
    ((X * S + S * X) * Y).trace = traceCubePolar X Y S := by
  simp only [traceCubePolar, add_mul, mul_add, trace_add, Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm X (S * Y), Matrix.mul_assoc, add_comm]

/-- The Ricci coefficient of a linear family of second jets, as a linear map on matrices. -/
def ricciFamily (T : E →L[ℝ] Form E 2) : M →ₗ[ℝ] M where
  toFun U := ricciCoeff C (T (C.π U))
  map_add' U V := by ext i j; simp [ricciCoeff]
  map_smul' t U := by ext i j; simp [ricciCoeff]

/-- **First prolongation at the base.** A family of second jets in the base kernel,
symmetric in its first two slots, has Ricci coefficients `b • U` on trace-free `U`. -/
theorem ricciFamily_eq_smul (hn : 4 ≤ n) (T : E →L[ℝ] Form E 2)
    (hsym : ∀ a b c, T a ![b, c] = T b ![a, c])
    (hker : ∀ w, residualLin C 0 (T w) = 0) :
    ∃ b : ℝ, ∀ U, IsTraceFreeSymm U → ricciCoeff C (T (C.π U)) = b • U := by
  have hs : ∀ X, IsTraceFreeSymm X → (ricciFamily C T X).IsSymm :=
    fun X _ ↦ ricciCoeff_isSymm C _
  have hB : FirstCondition (ricciFamily C T) := by
    intro X Z hX hZ
    apply trace_annihilator (by omega)
    · have h1 := ricciCoeff_isSymm C (T (C.π Z))
      have h2 := ricciCoeff_isSymm C (T (C.π X))
      simp only [ricciFamily, LinearMap.coe_mk, AddHom.coe_mk, Matrix.IsSymm, transpose_sub,
        transpose_add, transpose_mul, hX.1.eq, hZ.1.eq, h1.eq, h2.eq]
      abel
    · intro Y hY
      have e1 := traceCube_of_residualLin_zero C (by omega) _ (hker (C.π Z)) X Y hX hY
      have e2 := traceCube_of_residualLin_zero C (by omega) _ (hker (C.π X)) Z Y hZ hY
      have e3 := hsym (C.π Z) (C.π X) (C.π Y)
      simp only [ricciFamily, LinearMap.coe_mk, AddHom.coe_mk]
      rw [show X * ricciCoeff C (T (C.π Z)) + ricciCoeff C (T (C.π Z)) * X -
          Z * ricciCoeff C (T (C.π X)) - ricciCoeff C (T (C.π X)) * Z =
          (X * ricciCoeff C (T (C.π Z)) + ricciCoeff C (T (C.π Z)) * X) -
          (Z * ricciCoeff C (T (C.π X)) + ricciCoeff C (T (C.π X)) * Z) by abel,
        Matrix.sub_mul, Matrix.trace_sub, trace_anticomm_mul, trace_anticomm_mul, ← e1, ← e2,
        e3, sub_self]
  exact firstProlongation_eq_smul hn (ricciFamily C T) hs hB

/-- First prolongation, stated on the forms themselves. -/
theorem family_eq_traceCube (hn : 4 ≤ n) (T : E →L[ℝ] Form E 2)
    (hsym : ∀ a b c, T a ![b, c] = T b ![a, c])
    (hker : ∀ w, residualLin C 0 (T w) = 0) :
    ∃ b : ℝ, ∀ U X Y, IsTraceFreeSymm U → IsTraceFreeSymm X → IsTraceFreeSymm Y →
      -(n : ℝ) * T (C.π U) ![C.π X, C.π Y] = b * traceCubePolar X Y U := by
  obtain ⟨b, hb⟩ := ricciFamily_eq_smul C hn T hsym hker
  refine ⟨b, fun U X Y hU hX hY ↦ ?_⟩
  rw [traceCube_of_residualLin_zero C (by omega) _ (hker _) X Y hX hY, hb U hU]
  simp [traceCubePolar, Matrix.trace_smul]

def unitI (hn : 2 ≤ n) : Fin n := ⟨0, by omega⟩
def unitJ (hn : 2 ≤ n) : Fin n := ⟨1, by omega⟩

/-- A trace-free diagonal unit with `(0,0)` entry one. -/
def diagUnit (hn : 2 ≤ n) : M := single (unitI hn) (unitI hn) 1 - single (unitJ hn) (unitJ hn) 1

theorem diagUnit_tf (hn : 2 ≤ n) : IsTraceFreeSymm (diagUnit (n := n) hn) := by
  constructor
  · simp [diagUnit, Matrix.IsSymm]
  · simp [diagUnit]

theorem diagUnit_apply (hn : 2 ≤ n) : diagUnit (n := n) hn (unitI hn) (unitI hn) = 1 := by
  have : unitI (n := n) hn ≠ unitJ hn := by simp [unitI, unitJ, Fin.ext_iff]
  simp [diagUnit, Matrix.sub_apply, Ne.symm this]

/-- **Second prolongation at the base.** A fully symmetric four-form all of whose
second-jet slices lie in the base residual kernel vanishes, in dimension at least four. -/
theorem secondProlongation_kernel (hn : 4 ≤ n) (Z : Form E 4)
    (hperm : ∀ σ : Equiv.Perm (Fin 4), ∀ v, Z (v ∘ σ) = Z v)
    (hker : ∀ w v, residualLin C 0 (slice4 w v Z) = 0) : Z = 0 := by
  have hn2 : 2 ≤ n := by omega
  have s01 : ∀ a b c d : E, Z ![a, b, c, d] = Z ![b, a, c, d] := by
    intro a b c d
    rw [← hperm (Equiv.swap 0 1) ![a, b, c, d]]
    congr 1; ext i; fin_cases i <;> rfl
  have s02 : ∀ a b c d : E, Z ![a, b, c, d] = Z ![c, b, a, d] := by
    intro a b c d
    rw [← hperm (Equiv.swap 0 2) ![a, b, c, d]]
    congr 1; ext i; fin_cases i <;> rfl
  -- First prolongation for each fixed second slot.
  have hfam : ∀ v : E, ∃ b : ℝ, ∀ U, IsTraceFreeSymm U →
      ricciCoeff C (sliceFamily v Z (C.π U)) = b • U := fun v ↦
    ricciFamily_eq_smul C hn (sliceFamily v Z)
      (fun a b c ↦ by simpa using s02 a v b c) (fun w ↦ hker w v)
  let U₀ : M := diagUnit hn2
  let ℓ : M →ₗ[ℝ] ℝ :=
    { toFun := fun W ↦ ricciCoeff C (slice4 (C.π U₀) (C.π W) Z) (unitI hn2) (unitI hn2)
      map_add' := by intro W W'; simp [ricciCoeff, slice4]
      map_smul' := by intro t W; simp [ricciCoeff, slice4] }
  have hℓ : ∀ W, IsTraceFreeSymm W → ∀ U, IsTraceFreeSymm U →
      ricciCoeff C (slice4 (C.π U) (C.π W) Z) = ℓ W • U := by
    intro W _ U hU
    obtain ⟨b, hb⟩ := hfam (C.π W)
    have h0 : ℓ W = b := by
      change ricciCoeff C (sliceFamily (C.π W) Z (C.π U₀)) (unitI hn2) (unitI hn2) = b
      rw [hb U₀ (diagUnit_tf hn2)]
      simp only [U₀, Matrix.smul_apply, smul_eq_mul, diagUnit_apply, mul_one]
    rw [h0]; exact hb U hU
  have hrel : ∀ U W X Y, IsTraceFreeSymm U → IsTraceFreeSymm W → IsTraceFreeSymm X →
      IsTraceFreeSymm Y → -(n : ℝ) * Z ![C.π U, C.π W, C.π X, C.π Y] =
        ℓ W * traceCubePolar X Y U := by
    intro U W X Y hU hW hX hY
    have h := traceCube_of_residualLin_zero C (by omega) _ (hker (C.π U) (C.π W)) X Y hX hY
    rw [slice4_apply, hℓ W hW U hU] at h
    rw [h]; simp [traceCubePolar, Matrix.trace_smul]
  have hzero := secondProlongation_eq_zero hn ℓ (by
    intro W X Y Z' hW hX hY hZ'
    rw [← hrel Z' W X Y hZ' hW hX hY, ← hrel W Z' X Y hW hZ' hX hY, s01])
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  ext v
  have hv : v = ![C.π (C.ι (v 0)), C.π (C.ι (v 1)), C.π (C.ι (v 2)), C.π (C.ι (v 3))] := by
    ext i; fin_cases i <;> simp [C.π_ι]
  have h := hrel _ _ _ _ (C.ι_mem (v 0)) (C.ι_mem (v 1)) (C.ι_mem (v 2)) (C.ι_mem (v 3))
  rw [hzero _ (C.ι_mem (v 1)), zero_mul] at h
  rw [hv]
  simpa [hn0] using h

end IntegrableSystems.HeavenlyLattice.FKNSecondJetProlongation
