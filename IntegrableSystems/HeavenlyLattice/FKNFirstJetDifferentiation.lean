module

public import Mathlib
public import IntegrableSystems.HeavenlyLattice.FKNProlongation

public section

/-!
# Differentiating the normalized FKN Hessian decomposition

This file addresses Astra M3/L3 at the first geometric prolongation only.

* `trace_annihilator` identifies the symmetric trace annihilator in every positive dimension.
* `differentiate_on_curve` differentiates the actual Hessian decomposition along a
  curve in the equation, on two trace-free symmetric arguments, without a dimension bound.
* `firstCondition_of_normalizedData` derives the scalar-annihilator condition for
  the actual derivative of the symmetric field `S` in positive dimension, using Schwarz symmetry.
* `ricci_derivative_eq_smul` proves that `dS(0)` is scalar on the tangent space for `n ≥ 4`.
* `thirdDerivative_eq_traceCubePolar` proves that in dimension at least four the
  actual third derivative on trace-free symmetric arguments is a scalar multiple
  of the trace cubic polarization.

The scalar field may be any `RCLike` field, in particular the reals or complexes.
All derivatives use that field (thus the complex case requires complex C³
regularity). The defining function is C³ at zero in Mathlib's local sense. The
three coefficient fields are differentiable at zero; `S` is symmetric near zero.
Their normalized values and the undifferentiated Hessian identity on the nearby
zero set are explicit inputs. Realizing every trace-free symmetric velocity by a
field-differentiable curve in that zero set is also an explicit input. This file
does not construct those curves by an implicit function theorem, construct the
coefficient fields from two-flatness, or prove their differentiability. It does
not close the varying-kernel-bundle, higher prolongation, or radial ODE bridges.
-/

namespace IntegrableSystems.HeavenlyLattice.FKNFirstJetDifferentiation

open Matrix Filter
open scoped Topology BigOperators Matrix.Norms.Elementwise
open FKNProlongation

variable {K : Type*} [RCLike K] {n : ℕ}
local notation "M" => Matrix (Fin n) (Fin n) K

-- Select the superclasses of the elementwise norm consistently also in nested
-- continuous-linear-map types (the derivative definitions themselves are topological).
local instance : TopologicalSpace M :=
  (inferInstance : NormedAddCommGroup M).toUniformSpace.toTopologicalSpace
local instance : Module K M := (inferInstance : NormedSpace K M).toModule

/-- The actual second Fréchet derivative, evaluated on two matrices. -/
@[expose] noncomputable def hessian (F : M → K) (U X Y : M) : K :=
  fderiv K (fderiv K F) U X Y

/-- The actual third Fréchet derivative at zero, in derivative-first order. -/
@[expose] noncomputable def thirdDerivative (F : M → K) (Z X Y : M) : K :=
  fderiv K (fderiv K (fderiv K F)) 0 Z X Y

/-- Standard tangent realization, without any identity about higher derivatives. -/
@[expose] def TangentCurves (F : M → K) : Prop :=
  ∀ Z, IsTraceFreeSymm Z → ∃ γ : K → M,
    γ 0 = 0 ∧ HasDerivAt γ Z 0 ∧ ∀ᶠ t in 𝓝 0, F (γ t) = 0

/-- Undifferentiated normalized geometric data. The derivative normalization
identifies the trace-free symmetric space as the hypersurface tangent space. -/
structure NormalizedData (F : M → K) (G B S : M → M) : Prop where
  regularity : ContDiffAt K 3 F 0
  base : F 0 = 0
  differential : ∀ X, fderiv K F 0 X = X.trace
  gauge_base : G 0 = 1
  gauge_zero : B 0 = 0
  ricci_zero : S 0 = 0
  gauge_diff : DifferentiableAt K G 0
  gauge_coeff_diff : DifferentiableAt K B 0
  ricci_diff : DifferentiableAt K S 0
  ricci_symm : ∀ᶠ U in 𝓝 0, (S U).IsSymm
  decomposition : ∀ᶠ U in 𝓝 0, F U = 0 →
    ∀ X Y, X.IsSymm → Y.IsSymm →
      hessian F U X Y = gaugeHessian (G U) (B U) X Y + ricciHessian (G U) (S U) X Y

/-- A symmetric matrix annihilating every trace-free symmetric matrix is scalar.
The proof tests off-diagonal symmetric units and differences of diagonal units. -/
theorem trace_annihilator (hn : 0 < n) (A : M) (hA : A.IsSymm)
    (h : ∀ Y, IsTraceFreeSymm Y → (A * Y).trace = 0) :
    ∃ c : K, A = c • (1 : M) := by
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
  let i : Fin n := ⟨0, hn⟩
  refine ⟨A i i, ?_⟩
  ext a b
  by_cases hab : a = b
  · subst b
    simpa using hdiag a i
  · simp [hoff a b hab, hab]

/-- Coordinatewise form of the matrix product rule for curves. This uses the
usual finite-dimensional matrix norm and does not replace its norm instance. -/
theorem hasDerivAt_matrix_mul {a b : K → M} {a' b' : M} {t : K}
    (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t) :
    HasDerivAt (fun s ↦ a s * b s) (a' * b t + a t * b') t := by
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  simpa only [Matrix.mul_apply, Matrix.add_apply, Finset.sum_add_distrib, Pi.mul_apply] using
    HasDerivAt.fun_sum (u := Finset.univ) (fun k _ ↦
      ((hasDerivAt_pi.mp (hasDerivAt_pi.mp ha i)) k).mul
        ((hasDerivAt_pi.mp (hasDerivAt_pi.mp hb k)) j))

/-- The trace commutes with differentiation of matrix-valued curves. -/
theorem hasDerivAt_trace {a : K → M} {a' : M} {t : K} (ha : HasDerivAt a a' t) :
    HasDerivAt (fun s ↦ (a s).trace) a'.trace t := by
  exact HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦
    (hasDerivAt_pi.mp (hasDerivAt_pi.mp ha i)) i)

/-- Symmetry near the base point passes to a derivative of a matrix curve. -/
theorem derivative_isSymm {a : K → M} {a' : M} (ha : HasDerivAt a a' 0)
    (hs : ∀ᶠ t in 𝓝 0, (a t).IsSymm) : a'.IsSymm := by
  ext i j
  have hi := (hasDerivAt_pi.mp (hasDerivAt_pi.mp ha j)) i
  have hj := (hasDerivAt_pi.mp (hasDerivAt_pi.mp ha i)) j
  exact hi.unique (hj.congr_of_eventuallyEq (hs.mono fun t ht ↦ ht.apply _ _))

/-- Schwarz symmetry for the first two slots of the actual third derivative. -/
theorem thirdDerivative_swap (F : M → K) (hF : ContDiffAt K 3 F 0) (Z X Y : M) :
    thirdDerivative F Z X Y = thirdDerivative F X Z Y := by
  have hc : ContDiffAt K 2 (fderiv K F) 0 := hF.fderiv_right (m := 2) (by norm_num)
  exact congrArg (fun L : M →L[K] K ↦ L Y) ((hc.isSymmSndFDerivAt (by simp)) Z X)

/-- Differentiating the Hessian along a curve gives the actual third derivative. -/
theorem hasDerivAt_hessian_curve (F : M → K) (hF : ContDiffAt K 3 F 0)
    {γ : K → M} {Z : M} (hγ0 : γ 0 = 0) (hγ : HasDerivAt γ Z 0) (X Y : M) :
    HasDerivAt (fun t ↦ hessian F (γ t) X Y) (thirdDerivative F Z X Y) 0 := by
  have hc : ContDiffAt K 1 (fderiv K (fderiv K F)) 0 :=
    (hF.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)
  have hd := hc.differentiableAt_one.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ hγ0.symm
  simpa [hessian, thirdDerivative] using
    (hd.clm_apply (hasDerivAt_const (0 : K) X)).clm_apply
      (hasDerivAt_const (0 : K) Y)

/-- Product rules at the normalized base point kill all gauge terms on
trace-free arguments, and all derivatives of `G`. Only the derivative of `S`
remains. The hypothesis here is an undifferentiated identity along a curve. -/
theorem differentiate_on_curve (F : M → K) (G B S : M → M)
    (D : NormalizedData F G B S) {γ : K → M} {Z : M}
    (hγ0 : γ 0 = 0) (hγ : HasDerivAt γ Z 0)
    (heq : ∀ᶠ t in 𝓝 0, F (γ t) = 0)
    (X Y : M) (hX : IsTraceFreeSymm X) (hY : IsTraceFreeSymm Y) :
    thirdDerivative F Z X Y =
      ((X * fderiv K S 0 Z + fderiv K S 0 Z * X) * Y).trace := by
  have hG := D.gauge_diff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ hγ0.symm
  have hB := D.gauge_coeff_diff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ hγ0.symm
  have hS := D.ricci_diff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ hγ0.symm
  have cX := hasDerivAt_const (0 : K) X
  have cY := hasDerivAt_const (0 : K) Y
  have hgauge :=
    ((hasDerivAt_trace (hasDerivAt_matrix_mul hG cX)).mul
      (hasDerivAt_trace (hasDerivAt_matrix_mul hB cY))).add
    ((hasDerivAt_trace (hasDerivAt_matrix_mul hG cY)).mul
      (hasDerivAt_trace (hasDerivAt_matrix_mul hB cX)))
  have hricci := hasDerivAt_trace
    ((hasDerivAt_matrix_mul
      (hasDerivAt_matrix_mul (hasDerivAt_matrix_mul hG cX) hS) cY).add
    (hasDerivAt_matrix_mul
      (hasDerivAt_matrix_mul (hasDerivAt_matrix_mul hG cY) hS) cX))
  have hrhs := hgauge.add hricci
  have hleft := hasDerivAt_hessian_curve F D.regularity hγ0 hγ X Y
  have hidentity : (fun t ↦ hessian F (γ t) X Y) =ᶠ[𝓝 0]
      (fun t ↦ gaugeHessian (G (γ t)) (B (γ t)) X Y +
        ricciHessian (G (γ t)) (S (γ t)) X Y) := by
    have hcont : Tendsto γ (𝓝 0) (𝓝 (0 : M)) := hγ0 ▸ hγ.continuousAt
    filter_upwards [hcont.eventually D.decomposition, heq] with t ht hz
    exact ht hz X Y hX.1 hY.1
  have he := hleft.unique (hrhs.congr_of_eventuallyEq hidentity)
  simp only [Function.comp_apply, hγ0, D.gauge_base, D.gauge_zero, D.ricci_zero,
    one_mul, mul_zero, zero_mul, add_zero, zero_add, Matrix.trace_zero, hX.2, hY.2] at he
  rw [he]
  simp only [add_mul, trace_add]
  congr 1
  exact (trace_mul_cycle (fderiv K S 0 Z) X Y).symm

/-- The derivative of the Ricci coefficient is symmetric on every realized tangent
velocity. Only ordinary first differentiability and symmetry near zero are used. -/
theorem ricci_derivative_isSymm (F : M → K) (G B S : M → M)
    (D : NormalizedData F G B S) (hcurves : TangentCurves F)
    (Z : M) (hZ : IsTraceFreeSymm Z) : (fderiv K S 0 Z).IsSymm := by
  obtain ⟨γ, hγ0, hγ, _⟩ := hcurves Z hZ
  apply derivative_isSymm
    (D.ricci_diff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ hγ0.symm)
  have hcont : Tendsto γ (𝓝 0) (𝓝 (0 : M)) := hγ0 ▸ hγ.continuousAt
  exact hcont.eventually D.ricci_symm

/-- The undifferentiated geometric data imply the algebraic first condition for
`dS(0)`. In particular this condition is derived, not assumed. -/
theorem firstCondition_of_normalizedData (F : M → K) (G B S : M → M)
    (hn : 0 < n) (D : NormalizedData F G B S) (hcurves : TangentCurves F) :
    FirstCondition (fun Z ↦ fderiv K S 0 Z) := by
  have hs := ricci_derivative_isSymm F G B S D hcurves
  have ht : ∀ Z X Y, IsTraceFreeSymm Z → IsTraceFreeSymm X → IsTraceFreeSymm Y →
      thirdDerivative F Z X Y =
        ((X * fderiv K S 0 Z + fderiv K S 0 Z * X) * Y).trace := by
    intro Z X Y hZ hX hY
    obtain ⟨γ, hγ0, hγ, heq⟩ := hcurves Z hZ
    exact differentiate_on_curve F G B S D hγ0 hγ heq X Y hX hY
  intro X Z hX hZ
  apply trace_annihilator hn
  · simp only [Matrix.IsSymm, transpose_sub, transpose_add, transpose_mul,
      hX.1.eq, hZ.1.eq, (hs X hX).eq, (hs Z hZ).eq]
    abel
  · intro Y hY
    have he := thirdDerivative_swap F D.regularity Z X Y
    rw [ht Z X Y hZ hX hY, ht X Z Y hX hZ hY] at he
    simpa [sub_mul, add_mul, trace_sub, trace_add, sub_sub] using sub_eq_zero.mpr he

/-- The actual derivative of the symmetric Ricci coefficient is a common scalar
multiple of the identity map on trace-free symmetric matrices, in all dimensions
at least four. -/
theorem ricci_derivative_eq_smul (F : M → K) (G B S : M → M)
    (hn : 4 ≤ n) (D : NormalizedData F G B S) (hcurves : TangentCurves F) :
    ∃ b : K, ∀ Z, IsTraceFreeSymm Z → fderiv K S 0 Z = b • Z := by
  exact firstProlongation_eq_smul hn (fderiv K S 0).toLinearMap
    (ricci_derivative_isSymm F G B S D hcurves)
    (firstCondition_of_normalizedData F G B S (by omega) D hcurves)

/-- First geometric prolongation: in dimension at least four the normalized
third derivative restricted to the hypersurface tangent space is the trace cubic. -/
theorem thirdDerivative_eq_traceCubePolar (F : M → K) (G B S : M → M)
    (hn : 4 ≤ n) (D : NormalizedData F G B S) (hcurves : TangentCurves F) :
    ∃ b : K, ∀ Z X Y, IsTraceFreeSymm Z → IsTraceFreeSymm X → IsTraceFreeSymm Y →
      thirdDerivative F Z X Y = b * traceCubePolar X Y Z := by
  obtain ⟨b, hb⟩ := ricci_derivative_eq_smul F G B S hn D hcurves
  refine ⟨b, fun Z X Y hZ hX hY ↦ ?_⟩
  obtain ⟨γ, hγ0, hγ, heq⟩ := hcurves Z hZ
  have hbZ : fderiv K S 0 Z = b • Z := hb Z hZ
  rw [differentiate_on_curve F G B S D hγ0 hγ heq X Y hX hY, hbZ]
  simp only [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, trace_smul, smul_eq_mul]
  congr 1
  simp only [traceCubePolar, add_mul, mul_add, trace_add]
  rw [← trace_mul_cycle Z Y X]
  simp only [Matrix.mul_assoc]
  exact add_comm _ _

end IntegrableSystems.HeavenlyLattice.FKNFirstJetDifferentiation
