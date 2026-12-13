module

public import Mathlib
public import IntegrableSystems.HeavenlyLattice.FKNSecondJetProlongation
public import IntegrableSystems.HeavenlyLattice.FKNFiniteTypeUniqueness

/-!
# The solved fourth-jet system and germ uniqueness for normalized two-flat graphs

**Engine** (a general residual `Ψ : Jet2 E → T`).
* `jet_ode`: let `f` be `C⁴`, analytic near `0` (`ContDiffAt ℝ ⊤`, i.e. `C^ω`), with
  `Ψ(Df, D²f) = 0` near `0`, and let `Ψ` be `C³` at the initial second jet. Differentiating
  the equation twice gives `Kp(D⁴f slices) = -Nterm(third jet)`. If the square operator
  `Qop Ψ A` is invertible near that jet, the jet state `(f, Df, D²f, D³f)` then solves the
  explicit first-order system `jetField Ψ A` near `0`.
* `contDiffAt_jetField`: `jetField Ψ A` is `C¹` at every such state (finite-dimensional
  `E`, `T`).
* `firstOrder_germ_unique_local`: radial ODE uniqueness, as in
  `FKNFiniteTypeUniqueness.firstOrder_germ_unique`, but needing the field to be `C¹` only
  at the initial point.
* `exists_Qop_eq_id`: trivial second prolongation at `j₀` gives an `A` with `Qop Ψ A j₀ = 1`.
* `germ_unique`, `germ_unique_of_eventually`: under trivial second prolongation, two
  solutions with the same value and three jets at `0` agree near `0`.

**Two-flat graphs** (`Ψ = residual C`, chart `C : TraceFreeChart n E`, `n ≥ 4`,
`E` finite-dimensional).
* `TwoFlatGraph C f`: `Df(0) = 0`, and `Decomposable C (Df x) (D²f x)` holds for `x`
  near `0`.
* `twoFlat_kernel`: the second geometric prolongation, from
  `FKNSecondJetProlongation.secondProlongation_kernel`.
* `twoFlat_germ_unique`, `twoFlat_eqOn`: germ uniqueness, and agreement on any
  preconnected neighbourhood of `0` where both functions are analytic.
* `twoFlat_exists_cubicParam`: for a normalized graph (`f(0) = 0`, `Df(0) = 0`,
  `D²f(0) = 0`), `D³f(0)` is `c · tr(U(XY + YX))` for one scalar `c`.
* `twoFlat_germ_unique_of_cubicParam`, `twoFlat_eqOn_of_cubicParam`: a common `c` forces
  agreement.
* `twoFlat_eq_zero_of_cubicParam_zero`: `c = 0` forces `f = 0` near `0`, which is the
  trace hyperplane.
* `jetState_eq_threeJetState`: for `E = Vec ℝ m`, `jetState` is the existing
  `FKNAnalyticBridge.threeJetState`.

**Scope.**
* Regularity: analyticity (`C^ω`) near `0` is assumed. It is used for the symmetry of
  `D⁴f`.
* Uniqueness is proved by our local radial lemma, not by
  `FKNFiniteTypeUniqueness.analytic_eqOn_of_same_third_jet`. That theorem needs a field
  that is `C¹` on all of `E × ThreeJetState`, and none is constructed here.
* The scalar `c` is computed at the base point only. The statement "`dc = 0` along the
  germ" is not formalized; it is replaced by uniqueness.

**Downstream.** This module is stated in graph terms over an abstract chart. The remaining
steps are proved in later modules:
* `FKNModelComparison`: the complete chart `standardTraceFreeChart` on
  `Vec ℝ (traceFreeDim n)`, the chain rule from a defining function `F` with two-flat Hessian
  to `TwoFlatGraph` (`twoFlatGraph_of_definingFunction`), the transfer of the cubic parameter
  (`cubicParam_of_definingFunction`), the canonical polynomials `cayleyDef c`, and GT
  linearizability for `n ≥ 5` (`gtFormalTest_linearizes_germ`).
* `FKNCayleyClassification`: the Cayley models `cayleyModelGraph C hC hn c` are normalized
  `TwoFlatGraph`s with cubic parameter `c`, which gives the local classification and the
  trace / real determinant / imaginary determinant trichotomy for `n ≥ 4`.
* `FKNSingleMapContinuation`: continuation of these local models along connected analytic
  hypersurface pieces, and a single symplectic chart map on connected sets.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.HeavenlyLattice.FKNProlongationODE

open Filter Set
open scoped Topology NNReal
open FKNSecondJetProlongation

section Engine

variable {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- First and second jets. -/
abbrev Jet2 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := (E →L[ℝ] ℝ) × Form E 2
/-- First, second and third jets. -/
abbrev Jet3 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  (E →L[ℝ] ℝ) × Form E 2 × Form E 3
/-- Value and first three jets; for `E = Vec ℝ m` this is `ThreeJetState m`. -/
abbrev JetState (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  ℝ × (E →L[ℝ] ℝ) × Form E 2 × Form E 3

/-- The actual second-order jet of `f`. -/
def jet2 (f : E → ℝ) (y : E) : Jet2 E := (fderiv ℝ f y, iteratedFDeriv ℝ 2 f y)
/-- The actual third-order jet of `f`, without its value. -/
def jet3 (f : E → ℝ) (y : E) : Jet3 E :=
  (fderiv ℝ f y, iteratedFDeriv ℝ 2 f y, iteratedFDeriv ℝ 3 f y)
/-- The actual value-and-three-jet lift of `f`. -/
def jetState (f : E → ℝ) (y : E) : JetState E := (f y, jet3 f y)

theorem fderiv_fderiv_eq (f : E → ℝ) (y : E) :
    fderiv ℝ (fderiv ℝ f) y = bil2 (iteratedFDeriv ℝ 2 f y) := by
  ext u v
  rw [bil2_apply, iteratedFDeriv_two_apply]
  rfl

theorem fderiv_iteratedFDeriv_eq (f : E → ℝ) (k : ℕ) (y : E) :
    fderiv ℝ (iteratedFDeriv ℝ k f) y = curryL (E := E) k (iteratedFDeriv ℝ (k + 1) f y) := by
  rw [fderiv_iteratedFDeriv]
  rfl

variable {f : E → ℝ}

theorem differentiable_fderiv (hf : ContDiff ℝ 4 f) : Differentiable ℝ (fderiv ℝ f) :=
  (hf.fderiv_right (m := 3) (by norm_num)).differentiable (by norm_num)

theorem differentiable_iteratedFDeriv (hf : ContDiff ℝ 4 f) {k : ℕ} (hk : k < 4) :
    Differentiable ℝ (iteratedFDeriv ℝ k f) :=
  hf.differentiable_iteratedFDeriv (by exact_mod_cast hk)

theorem fderiv_jet2 (hf : ContDiff ℝ 4 f) (y : E) :
    fderiv ℝ (jet2 f) y =
      (bil2 (iteratedFDeriv ℝ 2 f y)).prod (curryL (E := E) 2 (iteratedFDeriv ℝ 3 f y)) := by
  unfold jet2
  rw [DifferentiableAt.fderiv_prodMk (differentiable_fderiv hf y)
    (differentiable_iteratedFDeriv hf (by norm_num) y), fderiv_fderiv_eq,
    fderiv_iteratedFDeriv_eq]

theorem fderiv_jet3 (hf : ContDiff ℝ 4 f) (y : E) :
    fderiv ℝ (jet3 f) y =
      (bil2 (iteratedFDeriv ℝ 2 f y)).prod ((curryL (E := E) 2 (iteratedFDeriv ℝ 3 f y)).prod
        (curryL (E := E) 3 (iteratedFDeriv ℝ 4 f y))) := by
  unfold jet3
  rw [DifferentiableAt.fderiv_prodMk (differentiable_fderiv hf y)
    ((differentiable_iteratedFDeriv hf (by norm_num) y).prodMk
      (differentiable_iteratedFDeriv hf (by norm_num) y)),
    DifferentiableAt.fderiv_prodMk (differentiable_iteratedFDeriv hf (by norm_num) y)
      (differentiable_iteratedFDeriv hf (by norm_num) y),
    fderiv_fderiv_eq, fderiv_iteratedFDeriv_eq, fderiv_iteratedFDeriv_eq]

theorem differentiable_jet2 (hf : ContDiff ℝ 4 f) : Differentiable ℝ (jet2 f) :=
  fun y ↦ (differentiable_fderiv hf y).prodMk (differentiable_iteratedFDeriv hf (by norm_num) y)

theorem differentiable_jet3 (hf : ContDiff ℝ 4 f) : Differentiable ℝ (jet3 f) :=
  fun y ↦ (differentiable_fderiv hf y).prodMk
    ((differentiable_iteratedFDeriv hf (by norm_num) y).prodMk
      (differentiable_iteratedFDeriv hf (by norm_num) y))

theorem fderiv_jetState (hf : ContDiff ℝ 4 f) (y : E) :
    fderiv ℝ (jetState f) y = (fderiv ℝ f y).prod (fderiv ℝ (jet3 f) y) := by
  unfold jetState
  rw [DifferentiableAt.fderiv_prodMk (hf.differentiable (by norm_num) y)
    (differentiable_jet3 hf y)]

theorem contDiff_jetState (hf : ContDiff ℝ 4 f) : ContDiff ℝ 1 (jetState f) :=
  (hf.of_le (by norm_num)).prodMk ((hf.fderiv_right (by norm_num)).prodMk
    ((hf.iteratedFDeriv_right (by norm_num)).prodMk (hf.iteratedFDeriv_right (by norm_num))))

/-! ### Differentiating a second-order residual twice -/

variable (Ψ : Jet2 E → T)

/-- Partial derivative of the residual in the second-jet variable. -/
def Kp (j : Jet2 E) : Form E 2 →L[ℝ] T :=
  (fderiv ℝ Ψ j).comp (ContinuousLinearMap.inr ℝ (E →L[ℝ] ℝ) (Form E 2))

/-- The once-differentiated residual, as a function of the third jet. -/
def Ψ1 (j3 : Jet3 E) : E →L[ℝ] T :=
  (fderiv ℝ Ψ (j3.1, j3.2.1)).comp ((bil2 j3.2.1).prod (curryL (E := E) 2 j3.2.2))

/-- Directions of lower order in the derivative of the third jet. -/
def lowerDir (j3 : Jet3 E) : E →L[ℝ] Jet3 E :=
  (bil2 j3.2.1).prod ((curryL (E := E) 2 j3.2.2).prod 0)

/-- The part of the twice-differentiated residual not involving the fourth jet. -/
def Nterm (j3 : Jet3 E) : E →L[ℝ] (E →L[ℝ] T) :=
  (fderiv ℝ (Ψ1 Ψ) j3).comp (lowerDir j3)

variable {Ψ}

/-- Differentiating `Ψ (jet2 f) = 0` once. -/
theorem first_diff (hf : ContDiff ℝ 4 f)
    (hd : ∀ᶠ y in 𝓝 0, DifferentiableAt ℝ Ψ (jet2 f y))
    (h0 : ∀ᶠ y in 𝓝 0, Ψ (jet2 f y) = 0) : ∀ᶠ y in 𝓝 0, Ψ1 Ψ (jet3 f y) = 0 := by
  filter_upwards [h0.eventually_nhds, hd] with y hy hdy
  have e1 : fderiv ℝ (fun z ↦ Ψ (jet2 f z)) y = 0 := by
    rw [Filter.EventuallyEq.fderiv_eq (f := fun _ ↦ (0 : T)) hy, fderiv_const_apply]
  have e2 : fderiv ℝ (fun z ↦ Ψ (jet2 f z)) y = (fderiv ℝ Ψ (jet2 f y)).comp
      (fderiv ℝ (jet2 f) y) := fderiv_comp y hdy (differentiable_jet2 hf y)
  rw [e2, fderiv_jet2 hf] at e1
  exact e1

/-- `Ψ1` is affine in the third jet; its partial derivative there is `Kp`. -/
theorem fderiv_Ψ1_inr (j3 : Jet3 E) (hd : DifferentiableAt ℝ (Ψ1 Ψ) j3) (s : Form E 3) :
    fderiv ℝ (Ψ1 Ψ) j3 (0, 0, s) = (Kp Ψ (j3.1, j3.2.1)).comp (curryL (E := E) 2 s) := by
  let Λ : Form E 3 →L[ℝ] (E →L[ℝ] T) :=
    (ContinuousLinearMap.compL ℝ E (Form E 2) T (Kp Ψ (j3.1, j3.2.1))).comp (curryL (E := E) 2)
  let c : E →L[ℝ] T := (fderiv ℝ Ψ (j3.1, j3.2.1)).comp ((bil2 j3.2.1).prod 0)
  have hsplit : (fun s' ↦ Ψ1 Ψ (j3.1, j3.2.1, s')) = fun s' ↦ c + Λ s' := by
    funext s'
    ext w
    simp only [Ψ1, c, Λ, Kp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      add_apply, ContinuousLinearMap.compL_apply, zero_apply,
      ContinuousLinearMap.inr_apply]
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  have h1 : HasFDerivAt (fun s' ↦ Ψ1 Ψ (j3.1, j3.2.1, s')) Λ j3.2.2 := by
    rw [hsplit]
    exact Λ.hasFDerivAt.const_add c
  have hin : HasFDerivAt (fun s' : Form E 3 ↦ (j3.1, j3.2.1, s'))
      ((ContinuousLinearMap.inr ℝ (E →L[ℝ] ℝ) (Form E 2 × Form E 3)).comp
        (ContinuousLinearMap.inr ℝ (Form E 2) (Form E 3))) j3.2.2 :=
    (hasFDerivAt_prodMk_right j3.1 (j3.2.1, j3.2.2)).comp j3.2.2
      (hasFDerivAt_prodMk_right j3.2.1 j3.2.2)
  have h2 := HasFDerivAt.comp j3.2.2 (hd.hasFDerivAt : HasFDerivAt (Ψ1 Ψ) _
    (j3.1, j3.2.1, j3.2.2)) hin
  simpa [Λ] using congrArg (fun L : Form E 3 →L[ℝ] (E →L[ℝ] T) ↦ L s) (h2.unique h1)

/-- Differentiating `Ψ1 (jet3 f) = 0` once more isolates the fourth jet. -/
theorem second_diff (hf : ContDiff ℝ 4 f)
    (hd : ∀ᶠ y in 𝓝 0, DifferentiableAt ℝ (Ψ1 Ψ) (jet3 f y))
    (h1 : ∀ᶠ y in 𝓝 0, Ψ1 Ψ (jet3 f y) = 0) :
    ∀ᶠ y in 𝓝 0, ∀ w : E, Nterm Ψ (jet3 f y) w +
      (Kp Ψ (jet2 f y)).comp (curryL (E := E) 2 (curryL (E := E) 3 (iteratedFDeriv ℝ 4 f y) w))
        = 0 := by
  filter_upwards [h1.eventually_nhds, hd] with y hy hdy
  intro w
  have e1 : fderiv ℝ (fun z ↦ Ψ1 Ψ (jet3 f z)) y = 0 := by
    rw [Filter.EventuallyEq.fderiv_eq (f := fun _ ↦ (0 : E →L[ℝ] T)) hy, fderiv_const_apply]
  have e2 : fderiv ℝ (fun z ↦ Ψ1 Ψ (jet3 f z)) y = (fderiv ℝ (Ψ1 Ψ) (jet3 f y)).comp
      (fderiv ℝ (jet3 f) y) := fderiv_comp y hdy (differentiable_jet3 hf y)
  rw [e2, fderiv_jet3 hf] at e1
  have e3 := congrArg (fun L : E →L[ℝ] (E →L[ℝ] T) ↦ L w) e1
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    zero_apply] at e3
  have hsplit : ((bil2 (iteratedFDeriv ℝ 2 f y)) w, (curryL (E := E) 2 (iteratedFDeriv ℝ 3 f y)) w,
      (curryL (E := E) 3 (iteratedFDeriv ℝ 4 f y)) w) =
      lowerDir (jet3 f y) w + (0, 0, (curryL (E := E) 3 (iteratedFDeriv ℝ 4 f y)) w) := by
    simp [lowerDir, jet3]
  rw [hsplit, map_add, fderiv_Ψ1_inr _ hdy] at e3
  exact e3

theorem contDiffAt_prod_clm {X F G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {k : WithTop ℕ∞} {a : X → E →L[ℝ] F} {b : X → E →L[ℝ] G} {x : X}
    (ha : ContDiffAt ℝ k a x) (hb : ContDiffAt ℝ k b x) :
    ContDiffAt ℝ k (fun x ↦ (a x).prod (b x)) x := by
  have h := (ContinuousLinearMap.prodₗᵢ (E := E) (F := F) (G := G) ℝ).toContinuousLinearEquiv
    |>.toContinuousLinearMap.contDiff.contDiffAt.comp x (ha.prodMk hb)
  exact h

private theorem contDiffAt_clm {X F G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {k : WithTop ℕ∞} (L : F →L[ℝ] G) {g : X → F} {x : X} (hg : ContDiffAt ℝ k g x) :
    ContDiffAt ℝ k (fun y ↦ L (g y)) x :=
  L.contDiff.contDiffAt.comp x hg

private theorem contDiffAt_curryL {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m : WithTop ℕ∞} (k : ℕ) {g : X → Form E (k + 1)} {x : X} (hg : ContDiffAt ℝ m g x) :
    ContDiffAt ℝ m (fun y ↦ curryL (E := E) k (g y)) x := by
  have h : ContDiff ℝ m (fun q : Form E (k + 1) ↦ curryL (E := E) k q) := by
    apply ContinuousLinearMap.contDiff
  exact h.contDiffAt.comp x hg

private theorem contDiffAt_bil2 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m : WithTop ℕ∞} {g : X → Form E 2} {x : X} (hg : ContDiffAt ℝ m g x) :
    ContDiffAt ℝ m (fun y ↦ bil2 (g y)) x := by
  have h : ContDiff ℝ m (fun q : Form E 2 ↦ bil2 q) := by apply ContinuousLinearMap.contDiff
  exact h.contDiffAt.comp x hg

/-- `Ψ1` inherits two derivatives from three derivatives of `Ψ`. -/
theorem contDiffAt_Ψ1 (j3 : Jet3 E) (h : ContDiffAt ℝ 3 Ψ (j3.1, j3.2.1)) :
    ContDiffAt ℝ 2 (Ψ1 Ψ) j3 := by
  have hD : ContDiffAt ℝ 2 (fderiv ℝ Ψ) (j3.1, j3.2.1) := h.fderiv_right (by norm_num)
  have hproj : ContDiffAt ℝ 2 (fun j : Jet3 E ↦ (j.1, j.2.1)) j3 :=
    contDiffAt_fst.prodMk (contDiffAt_snd.fst)
  exact (hD.comp j3 hproj).clm_comp (contDiffAt_prod_clm
    (contDiffAt_bil2 contDiffAt_snd.fst)
    (contDiffAt_curryL 2 contDiffAt_snd.snd))

/-! ### Solving for the fourth jet -/

/-- Fully symmetric four-forms. -/
def IsSym4 (Z : Form E 4) : Prop := ∀ σ : Equiv.Perm (Fin 4), ∀ v, Z (v ∘ σ) = Z v

/-- Symmetrization of four-forms. -/
def symz : Form E 4 →L[ℝ] Form E 4 :=
  (24 : ℝ)⁻¹ • ∑ σ : Equiv.Perm (Fin 4),
    ContinuousMultilinearMap.domDomCongrL (𝕜 := ℝ) (F := E) (G := ℝ) σ

theorem symz_apply (Z : Form E 4) (v : Fin 4 → E) :
    symz Z v = (24 : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin 4), Z (v ∘ σ) := by
  simp only [symz, smul_apply, sum_apply, smul_eq_mul]
  congr 1

theorem symz_of_isSym4 {Z : Form E 4} (hZ : IsSym4 Z) : symz Z = Z := by
  ext v
  rw [symz_apply]
  rw [Finset.sum_congr rfl (fun σ _ ↦ hZ σ v), Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  norm_num [Nat.factorial]
  ring

theorem isSym4_symz (Z : Form E 4) : IsSym4 (symz Z) := by
  intro τ v
  rw [symz_apply, symz_apply]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ (fun σ ↦ rfl)

/-- All second-jet slices of a four-form, pushed through `K`. -/
def LopK (K : Form E 2 →L[ℝ] T) : Form E 4 →L[ℝ] (E →L[ℝ] E →L[ℝ] T) :=
  (ContinuousLinearMap.compL ℝ E (Form E 3) (E →L[ℝ] T)
    ((ContinuousLinearMap.compL ℝ E (Form E 2) T K).comp (curryL (E := E) 2))).comp
      (curryL (E := E) 3)

theorem LopK_apply (K : Form E 2 →L[ℝ] T) (Z : Form E 4) (w v : E) :
    LopK K Z w v = K (slice4 w v Z) := rfl

theorem LopK_add (K K' : Form E 2 →L[ℝ] T) : LopK (K + K') = LopK K + LopK K' := by
  ext Z w v; rfl

theorem LopK_smul (t : ℝ) (K : Form E 2 →L[ℝ] T) : LopK (t • K) = t • LopK K := by
  ext Z w v; rfl

variable (Ψ) in
/-- The square operator used to solve for the fourth jet: on symmetric forms it is
`A ∘ LopK (Kp Ψ j)`, and on the antisymmetric defect `1 - symz` it is the identity. -/
def Qop (A : (E →L[ℝ] E →L[ℝ] T) →L[ℝ] Form E 4) (j : Jet2 E) : Form E 4 →L[ℝ] Form E 4 :=
  A.comp ((LopK (Kp Ψ j)).comp symz) + (ContinuousLinearMap.id ℝ (Form E 4) - symz)

variable (Ψ) in
/-- The solved fourth jet. -/
def Sol (A : (E →L[ℝ] E →L[ℝ] T) →L[ℝ] Form E 4) (j3 : Jet3 E) : Form E 4 :=
  (Qop Ψ A (j3.1, j3.2.1)).inverse (A (-(Nterm Ψ j3)))

variable (Ψ) in
/-- The solved first-order field for the value-and-three-jet state. -/
def jetField (A : (E →L[ℝ] E →L[ℝ] T) →L[ℝ] Form E 4) (_x : E) (s : JetState E) :
    E →L[ℝ] JetState E :=
  s.2.1.prod ((bil2 s.2.2.1).prod ((curryL (E := E) 2 s.2.2.2).prod
    (curryL (E := E) 3 (Sol Ψ A s.2))))

theorem isSym4_iteratedFDeriv (hsm : ContDiffAt ℝ ⊤ f y) :
    IsSym4 (iteratedFDeriv ℝ 4 f y) := fun σ v ↦ hsm.iteratedFDeriv_comp_perm v σ

/-- **Solved fourth-jet system.** If `f` is `C⁴`, smooth near `0`, and satisfies a
residual equation `Ψ(Df, D²f) = 0` near `0` whose residual is `C³` at the initial
second jet, and `Qop Ψ A` is invertible near that jet, then the actual jet state of
`f` solves the explicit first-order system `jetField Ψ A` near `0`. -/
theorem jet_ode (hf : ContDiff ℝ 4 f) (hsm : ∀ᶠ y in 𝓝 0, ContDiffAt ℝ ⊤ f y)
    (hΨ : ContDiffAt ℝ 3 Ψ (jet2 f 0)) (h0 : ∀ᶠ y in 𝓝 0, Ψ (jet2 f y) = 0)
    (A : (E →L[ℝ] E →L[ℝ] T) →L[ℝ] Form E 4)
    (hA : ∀ᶠ j in 𝓝 (jet2 f 0), (Qop Ψ A j).IsInvertible) :
    ∀ᶠ y in 𝓝 0, fderiv ℝ (jetState f) y = jetField Ψ A y (jetState f y) := by
  have hJ2 : Continuous (jet2 f) := (differentiable_jet2 hf).continuous
  have hΨe : ∀ᶠ y in 𝓝 0, ContDiffAt ℝ 3 Ψ (jet2 f y) :=
    hJ2.continuousAt.eventually (hΨ.eventually (by simp))
  have hAe : ∀ᶠ y in 𝓝 0, (Qop Ψ A (jet2 f y)).IsInvertible :=
    hJ2.continuousAt.eventually hA
  have hd1 : ∀ᶠ y in 𝓝 0, DifferentiableAt ℝ Ψ (jet2 f y) :=
    hΨe.mono fun y hy ↦ hy.differentiableAt (by norm_num)
  have hΨ1 : ∀ᶠ y in 𝓝 0, DifferentiableAt ℝ (Ψ1 Ψ) (jet3 f y) :=
    hΨe.mono fun y hy ↦ (contDiffAt_Ψ1 (jet3 f y) hy).differentiableAt (by norm_num)
  have h2 := second_diff hf hΨ1 (first_diff hf hd1 h0)
  filter_upwards [h2, hsm, hAe] with y hy hsy hAy
  have hmem := isSym4_iteratedFDeriv (f := f) hsy
  have hL : LopK (Kp Ψ (jet2 f y)) (iteratedFDeriv ℝ 4 f y) = -(Nterm Ψ (jet3 f y)) := by
    ext w v
    have := congrArg (fun L : E →L[ℝ] T ↦ L v) (hy w)
    simp only [ContinuousLinearMap.comp_apply, add_apply, zero_apply] at this
    rw [LopK_apply, neg_apply, neg_apply, eq_neg_iff_add_eq_zero, add_comm]
    simpa [slice4] using this
  have hQ : Qop Ψ A (jet2 f y) (iteratedFDeriv ℝ 4 f y) = A (-(Nterm Ψ (jet3 f y))) := by
    simp only [Qop, add_apply, ContinuousLinearMap.comp_apply,
      sub_apply, ContinuousLinearMap.id_apply, symz_of_isSym4 hmem,
      sub_self, add_zero, hL]
  have hsol : Sol Ψ A (jet3 f y) = iteratedFDeriv ℝ 4 f y := by
    change (Qop Ψ A (jet2 f y)).inverse (A (-(Nterm Ψ (jet3 f y)))) = _
    rw [← hQ, ← ContinuousLinearMap.comp_apply, hAy.inverse_comp_self]
    rfl
  rw [fderiv_jetState hf, fderiv_jet3 hf]
  simp only [jetField, jetState, jet3]
  rw [show (fderiv ℝ f y, iteratedFDeriv ℝ 2 f y, iteratedFDeriv ℝ 3 f y) = jet3 f y from rfl,
    hsol]

end Engine

/-! ### Regularity of the solved field (finite-dimensional case) -/

section Regularity

variable {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  (Ψ : Jet2 E → T)

/-- Spaces of continuous multilinear forms on a finite-dimensional space are
finite-dimensional. -/
instance instFiniteDimensionalForm : ∀ k : ℕ, FiniteDimensional ℝ (Form E k)
  | 0 => (continuousMultilinearCurryFin0 ℝ E ℝ).symm.toLinearEquiv.finiteDimensional
  | k + 1 => by
    have := instFiniteDimensionalForm k
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) ↦ E) ℝ).symm.toLinearEquiv.finiteDimensional

theorem contDiffAt_Qop (A : (E →L[ℝ] E →L[ℝ] T) →L[ℝ] Form E 4) (j : Jet2 E)
    (h : ContDiffAt ℝ 3 Ψ j) : ContDiffAt ℝ 2 (fun j ↦ Qop Ψ A j) j := by
  have hK : ContDiffAt ℝ 2 (fun j ↦ Kp Ψ j) j :=
    (h.fderiv_right (m := 2) (by norm_num)).clm_comp contDiffAt_const
  rw [← contDiffWithinAt_univ, contDiffWithinAt_clm_apply]
  intro Z
  rw [contDiffWithinAt_univ]
  change ContDiffAt ℝ 2 (fun j ↦ A (LopK (Kp Ψ j) (symz Z)) + (Z - symz Z)) j
  refine ContDiffAt.add (contDiffAt_clm A (g := fun j ↦ LopK (Kp Ψ j) (symz Z)) ?_)
    contDiffAt_const
  rw [← contDiffWithinAt_univ, contDiffWithinAt_clm_apply]
  intro w
  rw [contDiffWithinAt_clm_apply]
  intro v
  rw [contDiffWithinAt_univ]
  exact hK.clm_apply contDiffAt_const

theorem contDiffAt_Sol (A : (E →L[ℝ] E →L[ℝ] T) →L[ℝ] Form E 4) (j3 : Jet3 E)
    (hΨ : ContDiffAt ℝ 3 Ψ (j3.1, j3.2.1))
    (hA : (Qop Ψ A (j3.1, j3.2.1)).IsInvertible) : ContDiffAt ℝ 1 (Sol Ψ A) j3 := by
  have hproj : ContDiffAt ℝ 2 (fun j : Jet3 E ↦ (j.1, j.2.1)) j3 :=
    contDiffAt_fst.prodMk (contDiffAt_snd.fst)
  have hT : ContDiffAt ℝ 2 (fun j : Jet3 E ↦ Qop Ψ A (j.1, j.2.1)) j3 :=
    (contDiffAt_Qop Ψ A (j3.1, j3.2.1) hΨ).comp (g := fun j ↦ Qop Ψ A j) j3 hproj
  have hI : ContDiffAt ℝ 1 (fun j : Jet3 E ↦ (Qop Ψ A (j.1, j.2.1)).inverse) j3 := by
    obtain ⟨e, he⟩ := hA
    have h := contDiffAt_map_inverse (n := 1) e
    rw [he] at h
    exact h.comp j3 (hT.of_le (by norm_num))
  have hlow : ContDiffAt ℝ 1 (fun j : Jet3 E ↦ lowerDir j) j3 :=
    contDiffAt_prod_clm (contDiffAt_bil2 contDiffAt_snd.fst)
      (contDiffAt_prod_clm (contDiffAt_curryL 2 contDiffAt_snd.snd)
        contDiffAt_const)
  have hN : ContDiffAt ℝ 1 (Nterm Ψ) j3 :=
    ((contDiffAt_Ψ1 j3 hΨ).fderiv_right (m := 1) (by norm_num)).clm_comp hlow
  exact hI.clm_apply (contDiffAt_clm A hN.neg)

/-- **The solved field is `C¹`** at every state whose second jet is a `C³` point of the
residual and an invertibility point of `Qop`. -/
theorem contDiffAt_jetField (A : (E →L[ℝ] E →L[ℝ] T) →L[ℝ] Form E 4) (x : E)
    (s : JetState E) (hΨ : ContDiffAt ℝ 3 Ψ (s.2.1, s.2.2.1))
    (hA : (Qop Ψ A (s.2.1, s.2.2.1)).IsInvertible) :
    ContDiffAt ℝ 1 (fun p : E × JetState E ↦ jetField Ψ A p.1 p.2) (x, s) := by
  have hS : ContDiffAt ℝ 1 (fun p : E × JetState E ↦ Sol Ψ A p.2.2) (x, s) :=
    (contDiffAt_Sol Ψ A s.2 hΨ hA).comp (x, s) (contDiffAt_snd.snd)
  exact contDiffAt_prod_clm contDiffAt_snd.snd.fst
    (contDiffAt_prod_clm (contDiffAt_bil2 contDiffAt_snd.snd.snd.fst)
      (contDiffAt_prod_clm
        (contDiffAt_curryL 2 contDiffAt_snd.snd.snd.snd)
        (contDiffAt_curryL 3 hS)))

omit [FiniteDimensional ℝ E] in
theorem symz_symz (Z : Form E 4) : symz (symz Z) = symz Z :=
  symz_of_isSym4 (isSym4_symz Z)

/-- From trivial second prolongation at `j₀` one gets an operator `A` with `Qop Ψ A j₀ = 1`. -/
theorem exists_Qop_eq_id [FiniteDimensional ℝ T] (j₀ : Jet2 E)
    (hinj : ∀ Z : Form E 4, IsSym4 Z → (∀ w v, Kp Ψ j₀ (slice4 w v Z) = 0) → Z = 0) :
    ∃ A : (E →L[ℝ] E →L[ℝ] T) →L[ℝ] Form E 4, Qop Ψ A j₀ = ContinuousLinearMap.id ℝ _ := by
  set N0 : Form E 4 →L[ℝ] (E →L[ℝ] E →L[ℝ] T) × Form E 4 :=
    ((LopK (Kp Ψ j₀)).comp symz).prod (ContinuousLinearMap.id ℝ _ - symz) with hN0
  have hN : Function.Injective N0 := by
    intro Z Z' hZ
    have h1 : LopK (Kp Ψ j₀) (symz Z) = LopK (Kp Ψ j₀) (symz Z') := congrArg Prod.fst hZ
    have h2 : Z - symz Z = Z' - symz Z' := congrArg Prod.snd hZ
    have hs : symz Z - symz Z' = 0 := by
      apply hinj _ (by
        intro σ v
        simp only [sub_apply]
        rw [isSym4_symz Z σ v, isSym4_symz Z' σ v]) fun w v ↦ by
        have := congrArg (fun L : E →L[ℝ] E →L[ℝ] T ↦ L w v) h1
        simp only [LopK_apply] at this
        rw [map_sub, map_sub, this, sub_self]
    have hs' : symz Z = symz Z' := sub_eq_zero.mp hs
    calc Z = (Z - symz Z) + symz Z := by abel
      _ = (Z' - symz Z') + symz Z' := by rw [h2, hs']
      _ = Z' := by abel
  obtain ⟨B, hB⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional hN
  refine ⟨B.comp (ContinuousLinearMap.inl ℝ _ _), ?_⟩
  ext1 Z
  have hBZ := hB (symz Z)
  have hNZ : N0 (symz Z) = (LopK (Kp Ψ j₀) (symz Z), 0) := by
    rw [hN0, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply, symz_symz, sub_apply,
      ContinuousLinearMap.id_apply, symz_symz, sub_self]
  rw [hNZ] at hBZ
  change B (LopK (Kp Ψ j₀) (symz Z), 0) + (Z - symz Z) = Z
  rw [hBZ]
  abel

end Regularity

/-! ### Radial uniqueness with a coefficient that is only `C¹` at the initial state -/

section LocalUniqueness

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

open FKNFiniteTypeUniqueness in
/-- `FKNFiniteTypeUniqueness.firstOrder_germ_unique` needs only `C¹` regularity of the
coefficient at the common initial point; the proof is the same radial argument. -/
theorem firstOrder_germ_unique_local
    (Φ : E → F → E →L[ℝ] F) (A B : E → F)
    (hΦ : ContDiffAt ℝ 1 (fun p : E × F ↦ Φ p.1 p.2) ((0 : E), A 0))
    (hA : ContDiff ℝ 1 A) (hB : ContDiff ℝ 1 B)
    (hDA : ∀ᶠ y in 𝓝 0, fderiv ℝ A y = Φ y (A y))
    (hDB : ∀ᶠ y in 𝓝 0, fderiv ℝ B y = Φ y (B y))
    (hzero : A 0 = B 0) : A =ᶠ[𝓝 0] B := by
  obtain ⟨K, s, hs, hKs⟩ := hΦ.exists_lipschitzOnWith
  have hAs : ∀ᶠ y in 𝓝 (0 : E), (y, A y) ∈ s :=
    (continuous_id.prodMk hA.continuous).continuousAt.preimage_mem_nhds hs
  have hBs : ∀ᶠ y in 𝓝 (0 : E), (y, B y) ∈ s := by
    have hsB : s ∈ 𝓝 ((0 : E), B 0) := by rwa [← hzero]
    exact (continuous_id.prodMk hB.continuous).continuousAt.preimage_mem_nhds hsB
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hDA.and (hDB.and (hAs.and hBs)))
  filter_upwards [Metric.ball_mem_nhds (0 : E) hr] with x hx
  have hseg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :=
    hball (smul_mem_ball_zero hx ht)
  have hderA (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
      HasDerivWithinAt (fun u : ℝ ↦ A (u • x))
        (Φ (t • x) (A (t • x)) x) (Ici t) t := by
    have hd := hasDerivAt_radial (hA.differentiable one_ne_zero) x t
    rw [(hseg t ⟨ht.1, ht.2.le⟩).1] at hd
    exact hd.hasDerivWithinAt
  have hderB (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
      HasDerivWithinAt (fun u : ℝ ↦ B (u • x))
        (Φ (t • x) (B (t • x)) x) (Ici t) t := by
    have hd := hasDerivAt_radial (hB.differentiable one_ne_zero) x t
    rw [(hseg t ⟨ht.1, ht.2.le⟩).2.1] at hd
    exact hd.hasDerivWithinAt
  have heq : EqOn (fun t : ℝ ↦ A (t • x)) (fun t : ℝ ↦ B (t • x)) (Icc 0 1) :=
    ODE_solution_unique_of_mem_Icc_right
      (s := fun t ↦ {z | (t • x, z) ∈ s})
      (K := K * ‖x‖₊)
      (fun t _ ↦ lipschitzOnWith_slice_apply hKs (t • x) x)
      (hA.continuous.comp (continuous_id.smul continuous_const)).continuousOn
      hderA (fun t ht ↦ (hseg t ⟨ht.1, ht.2.le⟩).2.2.1)
      (hB.continuous.comp (continuous_id.smul continuous_const)).continuousOn
      hderB (fun t ht ↦ (hseg t ⟨ht.1, ht.2.le⟩).2.2.2)
      (by simpa using hzero)
  simpa using heq (show (1 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num)

end LocalUniqueness

section EngineUniqueness

variable {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]

/-- **Germ uniqueness for a second-order residual system with trivial second prolongation.**
Let `f, g` be `C⁴`, smooth (`C^∞`) near `0`, and solve `Ψ(Df, D²f) = 0` near `0`. Suppose
`Ψ` is `C³` at the initial second jet `j₀ = (Df(0), D²f(0))`, and that no nonzero
symmetric four-form has all of its second-jet slices in the kernel of the partial
derivative `Kp Ψ j₀` of `Ψ` in the second-jet variable. If `f` and `g` have the same
value and the same first three jets at `0`, they agree near `0`. -/
theorem germ_unique (Ψ : Jet2 E → T) {f g : E → ℝ} (hf : ContDiff ℝ 4 f)
    (hg : ContDiff ℝ 4 g)
    (hsf : ∀ᶠ y in 𝓝 0, ContDiffAt ℝ ⊤ f y) (hsg : ∀ᶠ y in 𝓝 0, ContDiffAt ℝ ⊤ g y)
    (hΨ : ContDiffAt ℝ 3 Ψ (jet2 f 0))
    (hinj : ∀ Z : Form E 4, IsSym4 Z → (∀ w v, Kp Ψ (jet2 f 0) (slice4 w v Z) = 0) → Z = 0)
    (h0f : ∀ᶠ y in 𝓝 0, Ψ (jet2 f y) = 0) (h0g : ∀ᶠ y in 𝓝 0, Ψ (jet2 g y) = 0)
    (hjet : jetState f 0 = jetState g 0) : f =ᶠ[𝓝 0] g := by
  have hj2 : jet2 g 0 = jet2 f 0 :=
    (congrArg (fun s : JetState E ↦ (s.2.1, s.2.2.1)) hjet).symm
  obtain ⟨A, hA⟩ := exists_Qop_eq_id Ψ (jet2 f 0) hinj
  have hA0 : (Qop Ψ A (jet2 f 0)).IsInvertible := by
    rw [hA]; exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
  have hAe : ∀ᶠ j in 𝓝 (jet2 f 0), (Qop Ψ A j).IsInvertible := by
    obtain ⟨e, he⟩ := hA0
    have hopen : IsOpen (Set.range (fun e : Form E 4 ≃L[ℝ] Form E 4 ↦
        (e : Form E 4 →L[ℝ] Form E 4))) := ContinuousLinearEquiv.isOpen
    have hc : ContinuousAt (fun j ↦ Qop Ψ A j) (jet2 f 0) :=
      (contDiffAt_Qop Ψ A _ hΨ).continuousAt
    filter_upwards [hc.preimage_mem_nhds (hopen.mem_nhds ⟨e, he⟩)] with j hj using hj
  have hDf := jet_ode hf hsf hΨ h0f A hAe
  have hDg := jet_ode hg hsg (hj2 ▸ hΨ) h0g A (hj2 ▸ hAe)
  have hΦ := contDiffAt_jetField Ψ A (0 : E) (jetState f 0) hΨ hA0
  have h := firstOrder_germ_unique_local (jetField Ψ A) (jetState f) (jetState g) hΦ
    (contDiff_jetState hf) (contDiff_jetState hg) hDf hDg hjet
  exact h.mono fun _ hx ↦ congrArg Prod.fst hx

end EngineUniqueness

/-! ### Removing the global `C⁴` hypothesis by a cutoff -/

section Cutoff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A function that is analytic (`C^ω`) near `0` agrees near `0` with a global `C⁴` function. -/
theorem exists_contDiff_eventuallyEq {f : E → ℝ} (h : ∀ᶠ y in 𝓝 0, ContDiffAt ℝ ⊤ f y) :
    ∃ F : E → ℝ, ContDiff ℝ 4 F ∧ F =ᶠ[𝓝 0] f := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp h
  let φ : ContDiffBump (0 : E) := ⟨r / 4, r / 2, by positivity, by linarith⟩
  refine ⟨fun y ↦ φ y * f y, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ Metric.ball (0 : E) r
    · exact (φ.contDiff.contDiffAt).mul ((hball x hx).of_le le_top)
    · have hnot : x ∉ tsupport φ := by
        rw [φ.tsupport_eq]
        intro hx'
        exact hx (Metric.closedBall_subset_ball (by simp [φ]; linarith) hx')
      have hev := notMem_tsupport_iff_eventuallyEq.mp hnot
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [hev] with y hy
      simp [hy]
  · filter_upwards [Metric.ball_mem_nhds (0 : E) (by positivity : 0 < r / 4)] with y hy
    rw [φ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy), one_mul]

omit [FiniteDimensional ℝ E] in
theorem jet2_eventuallyEq {f F : E → ℝ} (h : F =ᶠ[𝓝 0] f) :
    ∀ᶠ y in 𝓝 0, jet2 F y = jet2 f y := by
  filter_upwards [h.eventuallyEq_nhds] with y hy
  simp only [jet2, hy.fderiv_eq, (hy.iteratedFDeriv ℝ 2).eq_of_nhds]

omit [FiniteDimensional ℝ E] in
theorem jetState_eq_of_eventuallyEq {f F : E → ℝ} (h : F =ᶠ[𝓝 0] f) :
    jetState F 0 = jetState f 0 := by
  simp only [jetState, jet3, h.eq_of_nhds, h.fderiv_eq, (h.iteratedFDeriv ℝ 2).eq_of_nhds,
    (h.iteratedFDeriv ℝ 3).eq_of_nhds]

variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]

/-- **Germ uniqueness, local form.** As `germ_unique`, with only analyticity near `0`. -/
theorem germ_unique_of_eventually (Ψ : Jet2 E → T) {f g : E → ℝ}
    (hsf : ∀ᶠ y in 𝓝 0, ContDiffAt ℝ ⊤ f y) (hsg : ∀ᶠ y in 𝓝 0, ContDiffAt ℝ ⊤ g y)
    (hΨ : ContDiffAt ℝ 3 Ψ (jet2 f 0))
    (hinj : ∀ Z : Form E 4, IsSym4 Z → (∀ w v, Kp Ψ (jet2 f 0) (slice4 w v Z) = 0) → Z = 0)
    (h0f : ∀ᶠ y in 𝓝 0, Ψ (jet2 f y) = 0) (h0g : ∀ᶠ y in 𝓝 0, Ψ (jet2 g y) = 0)
    (hjet : jetState f 0 = jetState g 0) : f =ᶠ[𝓝 0] g := by
  obtain ⟨F, hF, hFf⟩ := exists_contDiff_eventuallyEq hsf
  obtain ⟨G, hG, hGg⟩ := exists_contDiff_eventuallyEq hsg
  have hj0 : jet2 F 0 = jet2 f 0 := (jet2_eventuallyEq hFf).self_of_nhds
  have hFG : F =ᶠ[𝓝 0] G := by
    refine germ_unique Ψ hF hG ?_ ?_ (hj0 ▸ hΨ) (hj0 ▸ hinj) ?_ ?_ ?_
    · filter_upwards [hFf.eventuallyEq_nhds, hsf] with y hy hs using hs.congr_of_eventuallyEq hy
    · filter_upwards [hGg.eventuallyEq_nhds, hsg] with y hy hs using hs.congr_of_eventuallyEq hy
    · filter_upwards [jet2_eventuallyEq hFf, h0f] with y hy h using hy ▸ h
    · filter_upwards [jet2_eventuallyEq hGg, h0g] with y hy h using hy ▸ h
    · rw [jetState_eq_of_eventuallyEq hFf, jetState_eq_of_eventuallyEq hGg, hjet]
  exact hFf.symm.trans (hFG.trans hGg)

end Cutoff

/-! ### Specialization to normalized two-flat graphs -/

section TwoFlat

open FKNProlongation

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (C : TraceFreeChart n E)

/-- A **normalized two-flat graph germ**: the graph function has vanishing first jet at `0`,
and at every point near `0` the Hessian `-n D²f(πX, πY)` of the defining function
`F(U) = tr U - n f(πU)` admits the two-flat decomposition with symbol `dF`
(`Decomposable`, Module `FKNSecondJetProlongation`). -/
def TwoFlatGraph (f : E → ℝ) : Prop :=
  fderiv ℝ f 0 = 0 ∧ ∀ᶠ x in 𝓝 0, Decomposable C (fderiv ℝ f x) (iteratedFDeriv ℝ 2 f x)

omit [FiniteDimensional ℝ E] in
theorem jet2_zero_of_fderiv {f : E → ℝ} (h0 : fderiv ℝ f 0 = 0) :
    jet2 f 0 = (0, iteratedFDeriv ℝ 2 f 0) := by
  simp [jet2, h0]

omit [FiniteDimensional ℝ E] in
theorem twoFlat_residual_eq_zero (hn : 3 ≤ n) {f : E → ℝ}
    (hc : ContinuousAt (fderiv ℝ f) 0) (h : TwoFlatGraph C f) :
    ∀ᶠ y in 𝓝 0, residual C (jet2 f y) = 0 := by
  have hu : ∀ᶠ y in 𝓝 0, (coeffT C (fderiv ℝ f y)).IsInvertible :=
    hc.eventually (h.1 ▸ eventually_isUnit_coeffT C hn)
  filter_upwards [hu, h.2] with y hy hd
  exact residual_eq_zero_of_decomposable C _ _ hy hd

omit [FiniteDimensional ℝ E] in
theorem twoFlat_residual_contDiffAt (hn : 3 ≤ n) {f : E → ℝ} (h0 : fderiv ℝ f 0 = 0) :
    ContDiffAt ℝ 3 (residual C) (jet2 f 0) := by
  have hu : (coeffT C 0).IsInvertible := by
    rw [coeffT_zero C hn]; exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
  rw [jet2_zero_of_fderiv h0]
  exact residual_contDiffAt C _ _ hu

omit [FiniteDimensional ℝ E] in
/-- **Second geometric prolongation, kernel form** (`n ≥ 4`): at a normalized point the
partial derivative of the residual in the Hessian variable kills no nonzero symmetric
four-form through all of its second-jet slices. -/
theorem twoFlat_kernel (hn : 4 ≤ n) {f : E → ℝ} (h0 : fderiv ℝ f 0 = 0) :
    ∀ Z : Form E 4, IsSym4 Z →
      (∀ w v, Kp (residual C) (jet2 f 0) (slice4 w v Z) = 0) → Z = 0 := by
  intro Z hZ hk
  have hd : DifferentiableAt ℝ (residual C) (jet2 f 0) :=
    (twoFlat_residual_contDiffAt C (by omega) h0).differentiableAt (by norm_num)
  rw [jet2_zero_of_fderiv h0] at hd hk
  have hK : Kp (residual C) (0, iteratedFDeriv ℝ 2 f 0) = residualLin C 0 :=
    fderiv_residual_inr C _ _ hd
  exact secondProlongation_kernel C hn Z hZ fun w v ↦ by rw [← hK]; exact hk w v

/-- **Germ uniqueness for normalized two-flat graphs** (`n ≥ 4`). Two graph functions,
analytic near `0`, both normalized two-flat, with the same value and first three jets at
`0`, agree near `0`. -/
theorem twoFlat_germ_unique (hn : 4 ≤ n) {f g : E → ℝ}
    (hsf : ∀ᶠ y in 𝓝 0, ContDiffAt ℝ ⊤ f y) (hsg : ∀ᶠ y in 𝓝 0, ContDiffAt ℝ ⊤ g y)
    (htf : TwoFlatGraph C f) (htg : TwoFlatGraph C g)
    (hjet : jetState f 0 = jetState g 0) : f =ᶠ[𝓝 0] g := by
  have hc : ∀ {h : E → ℝ}, (∀ᶠ y in 𝓝 0, ContDiffAt ℝ ⊤ h y) →
      ContinuousAt (fderiv ℝ h) 0 := fun hs ↦
    (hs.self_of_nhds.fderiv_right (m := 1) (by simp)).continuousAt
  exact germ_unique_of_eventually (residual C) hsf hsg
    (twoFlat_residual_contDiffAt C (by omega) htf.1) (twoFlat_kernel C hn htf.1)
    (twoFlat_residual_eq_zero C (by omega) (hc hsf) htf)
    (twoFlat_residual_eq_zero C (by omega) (hc hsg) htg) hjet

/-- **Analytic continuation of the germ uniqueness.** Two normalized two-flat graph
functions analytic on a preconnected neighbourhood `S` of `0`, with the same value and
first three jets at `0`, agree on `S`. -/
theorem twoFlat_eqOn (hn : 4 ≤ n) {S : Set E} (hS : IsPreconnected S) (h0 : (0 : E) ∈ S)
    (hSo : S ∈ 𝓝 (0 : E)) {f g : E → ℝ} (hf : AnalyticOnNhd ℝ f S) (hg : AnalyticOnNhd ℝ g S)
    (htf : TwoFlatGraph C f) (htg : TwoFlatGraph C g)
    (hjet : jetState f 0 = jetState g 0) : Set.EqOn f g S := by
  have hsf : ∀ᶠ y in 𝓝 0, ContDiffAt ℝ ⊤ f y := by
    filter_upwards [hSo] with y hy using (hf y hy).contDiffAt
  have hsg : ∀ᶠ y in 𝓝 0, ContDiffAt ℝ ⊤ g y := by
    filter_upwards [hSo] with y hy using (hg y hy).contDiffAt
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg hS h0
    (twoFlat_germ_unique C hn hsf hsg htf htg hjet)

omit [FiniteDimensional ℝ E] in
/-- The flat (trace-hyperplane) graph `f ≡ 0` is a normalized two-flat graph. -/
theorem twoFlatGraph_zero : TwoFlatGraph C (0 : E → ℝ) := by
  refine ⟨by simp, Filter.Eventually.of_forall fun x ↦ ?_⟩
  refine ⟨0, 0, Matrix.isSymm_zero, Matrix.isSymm_zero, fun X Y _ _ ↦ ?_⟩
  simp [gaugeHessian, ricciHessian]

/-- **Flat case of the classification** (`n ≥ 4`): a normalized two-flat graph analytic near
`0` whose value, first, second and third jets vanish at `0` is `0` near `0`, i.e. its
hypersurface germ is the trace hyperplane. -/
theorem twoFlat_eq_zero (hn : 4 ≤ n) {f : E → ℝ} (hsf : ∀ᶠ y in 𝓝 0, ContDiffAt ℝ ⊤ f y)
    (htf : TwoFlatGraph C f) (hjet : jetState f 0 = 0) : f =ᶠ[𝓝 0] 0 := by
  refine twoFlat_germ_unique C hn hsf
    (Filter.Eventually.of_forall fun _ ↦ contDiffAt_const) htf (twoFlatGraph_zero C) ?_
  rw [hjet]
  simp [jetState, jet3]
  rfl

end TwoFlat

/-! ### The scalar cubic parameter -/

section Cubic

open FKNProlongation

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (C : TraceFreeChart n E)

/-- Normalization of a graph at `0`: `f(0) = 0`, `Df(0) = 0`, `D²f(0) = 0`. -/
def Normalized (f : E → ℝ) : Prop :=
  f 0 = 0 ∧ fderiv ℝ f 0 = 0 ∧ iteratedFDeriv ℝ 2 f 0 = 0

/-- `c` is a cubic parameter of `f` at `0`: `-n D³f(0)(πU, πX, πY) = c · tr(U(XY + YX))` for
trace-free symmetric `U, X, Y`. -/
def CubicParam (f : E → ℝ) (c : ℝ) : Prop :=
  ∀ U X Y, IsTraceFreeSymm U → IsTraceFreeSymm X → IsTraceFreeSymm Y →
    -(n : ℝ) * iteratedFDeriv ℝ 3 f 0 ![C.π U, C.π X, C.π Y] = c * traceCubePolar X Y U

omit [FiniteDimensional ℝ E] in
theorem TwoFlatGraph.congr {f F : E → ℝ} (h : F =ᶠ[𝓝 0] f) (htf : TwoFlatGraph C f) :
    TwoFlatGraph C F := by
  refine ⟨h.fderiv_eq.trans htf.1, ?_⟩
  filter_upwards [jet2_eventuallyEq h, htf.2] with y hy hd
  rwa [show fderiv ℝ F y = _ from congrArg Prod.fst hy,
    show iteratedFDeriv ℝ 2 F y = _ from congrArg Prod.snd hy]

/-- **First geometric prolongation at the base point** (`n ≥ 4`): the third jet at `0` of
a normalized two-flat graph, analytic near `0`, is `c` times the trace-cube form. -/
theorem twoFlat_exists_cubicParam (hn : 4 ≤ n) {f : E → ℝ}
    (hsf : ∀ᶠ y in 𝓝 0, ContDiffAt ℝ ⊤ f y) (htf : TwoFlatGraph C f) (hN : Normalized f) :
    ∃ c, CubicParam C f c := by
  obtain ⟨F, hF, hFf⟩ := exists_contDiff_eventuallyEq hsf
  have htF := htf.congr C hFf
  have hD1 : fderiv ℝ F 0 = 0 := htF.1
  have hD2 : iteratedFDeriv ℝ 2 F 0 = 0 := ((hFf.iteratedFDeriv ℝ 2).eq_of_nhds).trans hN.2.2
  have hD3 : iteratedFDeriv ℝ 3 F 0 = iteratedFDeriv ℝ 3 f 0 :=
    (hFf.iteratedFDeriv ℝ 3).eq_of_nhds
  have hsF : ContDiffAt ℝ ⊤ F 0 := hsf.self_of_nhds.congr_of_eventuallyEq hFf
  have hΨ : ContDiffAt ℝ 3 (residual C) (jet2 F 0) :=
    twoFlat_residual_contDiffAt C (by omega) hD1
  have hJ2 : Continuous (jet2 F) := (differentiable_jet2 hF).continuous
  have hd1 : ∀ᶠ y in 𝓝 0, DifferentiableAt ℝ (residual C) (jet2 F y) :=
    hJ2.continuousAt.eventually ((hΨ.eventually (by simp)).mono
      fun _ hy ↦ hy.differentiableAt (by norm_num))
  have h0 := twoFlat_residual_eq_zero C (by omega) (differentiable_fderiv hF).continuous.continuousAt htF
  have h1 := (first_diff hF hd1 h0).self_of_nhds
  have hj : jet2 F 0 = (0, 0) := by simp [jet2, hD1, hD2]
  have hd : DifferentiableAt ℝ (residual C) (0, (0 : Form E 2)) :=
    hj ▸ hd1.self_of_nhds
  have hK := fderiv_residual_inr C _ _ hd
  set T : E →L[ℝ] Form E 2 := curryL (E := E) 2 (iteratedFDeriv ℝ 3 F 0)
  have hker : ∀ w, residualLin C 0 (T w) = 0 := by
    intro w
    have := congrArg (fun L : E →L[ℝ] Smp n ↦ L w) h1
    simp only [Ψ1, jet3, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, hD1,
      hD2, map_zero, zero_apply] at this
    rw [← hK]
    simpa [T] using this
  have hsym : ∀ a b c, T a ![b, c] = T b ![a, c] := by
    intro a b c
    simp only [T, curryL_apply]
    rw [← hsF.iteratedFDeriv_comp_perm (Fin.cons a ![b, c]) (Equiv.swap 0 1)]
    congr 1
    ext i; fin_cases i <;> rfl
  obtain ⟨c, hc⟩ := family_eq_traceCube C hn T hsym hker
  refine ⟨c, fun U X Y hU hX hY ↦ ?_⟩
  have := hc U X Y hU hX hY
  simp only [T, curryL_apply] at this
  rw [← hD3]; exact this

omit [FiniteDimensional ℝ E] in
/-- Two normalized graphs with a common cubic parameter have the same value-and-three-jet
state at `0` (`n ≠ 0`). -/
theorem jetState_eq_of_cubicParam (hn : n ≠ 0) {f g : E → ℝ} {c : ℝ}
    (hNf : Normalized f) (hNg : Normalized g) (hcf : CubicParam C f c) (hcg : CubicParam C g c) :
    jetState f 0 = jetState g 0 := by
  have h3 : iteratedFDeriv ℝ 3 f 0 = iteratedFDeriv ℝ 3 g 0 := by
    ext v
    have hv : v = ![C.π (C.ι (v 0)), C.π (C.ι (v 1)), C.π (C.ι (v 2))] := by
      ext i; fin_cases i <;> simp [C.π_ι]
    have e := (hcf _ _ _ (C.ι_mem (v 0)) (C.ι_mem (v 1)) (C.ι_mem (v 2))).trans
      (hcg _ _ _ (C.ι_mem (v 0)) (C.ι_mem (v 1)) (C.ι_mem (v 2))).symm
    rw [hv]
    exact mul_left_cancel₀ (by simpa using hn) e
  simp only [jetState, jet3, hNf.1, hNg.1, hNf.2.1, hNg.2.1, hNf.2.2, hNg.2.2, h3]

/-- **Germ classification by the cubic parameter** (`n ≥ 4`). Two normalized two-flat
graph functions, analytic near `0`, with a common cubic parameter `c`, agree near `0`. -/
theorem twoFlat_germ_unique_of_cubicParam (hn : 4 ≤ n) {f g : E → ℝ} {c : ℝ}
    (hsf : ∀ᶠ y in 𝓝 0, ContDiffAt ℝ ⊤ f y) (hsg : ∀ᶠ y in 𝓝 0, ContDiffAt ℝ ⊤ g y)
    (htf : TwoFlatGraph C f) (htg : TwoFlatGraph C g) (hNf : Normalized f) (hNg : Normalized g)
    (hcf : CubicParam C f c) (hcg : CubicParam C g c) : f =ᶠ[𝓝 0] g :=
  twoFlat_germ_unique C hn hsf hsg htf htg
    (jetState_eq_of_cubicParam C (by omega) hNf hNg hcf hcg)

/-- The same on a preconnected analytic neighbourhood of `0`. -/
theorem twoFlat_eqOn_of_cubicParam (hn : 4 ≤ n) {S : Set E} (hS : IsPreconnected S)
    (h0 : (0 : E) ∈ S) (hSo : S ∈ 𝓝 (0 : E)) {f g : E → ℝ} {c : ℝ}
    (hf : AnalyticOnNhd ℝ f S) (hg : AnalyticOnNhd ℝ g S)
    (htf : TwoFlatGraph C f) (htg : TwoFlatGraph C g) (hNf : Normalized f) (hNg : Normalized g)
    (hcf : CubicParam C f c) (hcg : CubicParam C g c) : Set.EqOn f g S :=
  twoFlat_eqOn C hn hS h0 hSo hf hg htf htg
    (jetState_eq_of_cubicParam C (by omega) hNf hNg hcf hcg)

omit [FiniteDimensional ℝ E] in
theorem normalized_zero : Normalized (0 : E → ℝ) := by
  refine ⟨rfl, by simp, ?_⟩
  rw [show (0 : E → ℝ) = fun _ ↦ (0 : ℝ) from rfl, iteratedFDeriv_const_of_ne (by norm_num)]
  rfl

omit [FiniteDimensional ℝ E] in
theorem cubicParam_zero : CubicParam C (0 : E → ℝ) 0 := by
  intro U X Y _ _ _
  rw [show (0 : E → ℝ) = fun _ ↦ (0 : ℝ) from rfl, iteratedFDeriv_const_of_ne (by norm_num)]
  simp

/-- **Flat case** (`n ≥ 4`): a normalized two-flat graph analytic near `0` with cubic
parameter `0` vanishes near `0`; its hypersurface germ is the trace hyperplane. -/
theorem twoFlat_eq_zero_of_cubicParam_zero (hn : 4 ≤ n) {f : E → ℝ}
    (hsf : ∀ᶠ y in 𝓝 0, ContDiffAt ℝ ⊤ f y) (htf : TwoFlatGraph C f) (hNf : Normalized f)
    (hcf : CubicParam C f 0) : f =ᶠ[𝓝 0] 0 :=
  twoFlat_germ_unique_of_cubicParam C hn hsf
    (Filter.Eventually.of_forall fun _ ↦ contDiffAt_const) htf (twoFlatGraph_zero C) hNf
    (normalized_zero) hcf (cubicParam_zero C)

end Cubic

/-! ### Coordinates `Vec ℝ m` and the existing `ThreeJetState` interface -/

theorem jetState_eq_threeJetState {m : ℕ} (f : FKNAnalyticBridge.Vec ℝ m → ℝ) :
    jetState f = FKNAnalyticBridge.threeJetState f := rfl

end IntegrableSystems.HeavenlyLattice.FKNProlongationODE
