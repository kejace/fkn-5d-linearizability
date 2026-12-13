module

public import Mathlib
public import IntegrableSystems.HeavenlyLattice.FKNFirstJetDifferentiation

public section

/-!
# Tangent curves for a normalized FKN defining function

The scalar field is any `RCLike` field; complex derivatives are complex linear.
For positive matrix size, a C³ defining function with value zero and differential
trace at zero admits all trace-free tangent velocities. No curve realization
hypothesis is used in this file.

* `trace_flatten` proves that Ψ(U) = U + (F(U) - trace U) • E₀₀ has trace F(U).
* `hasFDerivAt_flatten` proves dΨ(0) = id from the derivative normalization.
* `flatten_isSymm_iff` shows that Ψ preserves and reflects symmetry, with no
  symmetry assumption on the defining function itself.
* `exists_localInverse` constructs a local inverse by the inverse function
  theorem, with derivative identity and symmetry preservation near zero.
* `exists_symmetric_tangent_curve` realizes every trace-free symmetric velocity
  by a field-differentiable curve in the zero set, symmetric near zero.
* `tangentCurves_of_contDiffAt` discharges `FKNFirstJetDifferentiation.TangentCurves`.
* `firstCondition_of_normalizedData` derives the scalar-annihilator condition
  for dS(0) in positive dimension, without a separate curve hypothesis.
* `ricci_derivative_eq_smul` and `thirdDerivative_eq_traceCubePolar` give the
  first geometric prolongation in dimension at least four, also without a
  curve hypothesis.

This closes the tangent-realization input to the first geometric prolongation
in Astra M3/L3. The coefficient fields and their differentiability, symmetry,
normalized values, and Hessian decomposition are still the explicit standard
inputs of `NormalizedData`. Constructing these fields from two-flatness, the
varying kernel bundle, higher geometric prolongations, and radial uniqueness
remain outside this module. No full classification or analytic PDE existence
claim is made.
-/

namespace IntegrableSystems.HeavenlyLattice.FKNTangentCurves

open Matrix Filter
open scoped Topology BigOperators Matrix.Norms.Elementwise
open FKNProlongation
open FKNFirstJetDifferentiation (NormalizedData TangentCurves thirdDerivative)

variable {K : Type*} [RCLike K] {n : ℕ}
local notation "M" => Matrix (Fin n) (Fin n) K

-- Keep the normed-space superclasses explicit in the derivative constructions.
local instance : TopologicalSpace M :=
  (inferInstance : NormedAddCommGroup M).toUniformSpace.toTopologicalSpace
local instance : Module K M := (inferInstance : NormedSpace K M).toModule

/-- The continuous linear trace functional for the elementwise matrix norm. -/
@[expose] noncomputable def traceCLM : M →L[K] K :=
  (Matrix.traceLinearMap (Fin n) K K).toContinuousLinearMap

@[simp] theorem traceCLM_apply (U : M) : traceCLM U = U.trace := rfl

/-- A fixed symmetric transverse direction of trace one. -/
@[expose] def normalUnit (hn : 0 < n) : M :=
  Matrix.single ⟨0, hn⟩ ⟨0, hn⟩ 1

@[simp] theorem trace_normalUnit (hn : 0 < n) : (normalUnit (K := K) hn).trace = 1 := by
  classical
  simp [normalUnit]

/-- The chosen transverse direction is symmetric over both scalar fields. -/
theorem normalUnit_isSymm (hn : 0 < n) : (normalUnit (K := K) hn).IsSymm := by
  classical
  simp [normalUnit, Matrix.IsSymm, transpose_single]

/-- Replace the trace coordinate by the value of the defining function. -/
@[expose] def flatten (hn : 0 < n) (F : M → K) (U : M) : M :=
  U + (F U - U.trace) • normalUnit hn

/-- The new trace coordinate is exactly the defining function. -/
@[simp] theorem trace_flatten (hn : 0 < n) (F : M → K) (U : M) :
    (flatten hn F U).trace = F U := by
  simp [flatten, trace_add, trace_smul]

/-- A defining function vanishing at zero gives a coordinate change fixing zero. -/
theorem flatten_zero (hn : 0 < n) (F : M → K) (hF0 : F 0 = 0) :
    flatten hn F 0 = 0 := by
  simp [flatten, hF0]

/-- The correction changes only a symmetric direction, so it preserves symmetry. -/
theorem flatten_isSymm (hn : 0 < n) (F : M → K) {U : M} (hU : U.IsSymm) :
    (flatten hn F U).IsSymm :=
  hU.add ((normalUnit_isSymm hn).smul _)

/-- Symmetry can also be recovered from the image, independently of F. -/
theorem isSymm_of_flatten (hn : 0 < n) (F : M → K) {U : M}
    (hU : (flatten hn F U).IsSymm) : U.IsSymm := by
  have h := hU.sub ((normalUnit_isSymm (K := K) hn).smul (F U - U.trace))
  simpa only [flatten, add_sub_cancel_right] using h

/-- The coordinate change preserves and reflects the symmetric subspace globally. -/
theorem flatten_isSymm_iff (hn : 0 < n) (F : M → K) (U : M) :
    (flatten hn F U).IsSymm ↔ U.IsSymm :=
  ⟨isSymm_of_flatten hn F, flatten_isSymm hn F⟩

/-- The coordinate replacement inherits C³ regularity from F. -/
theorem contDiffAt_flatten (hn : 0 < n) (F : M → K) (hF : ContDiffAt K 3 F 0) :
    ContDiffAt K 3 (flatten hn F) 0 := by
  exact contDiffAt_id.add ((hF.sub (traceCLM (K := K) (n := n)).contDiff.contDiffAt).smul_const _)

/-- Normalization of the defining differential makes the coordinate change tangent
 to the identity. Only ordinary differentiability is needed for this calculation. -/
theorem hasFDerivAt_flatten (hn : 0 < n) (F : M → K)
    (hF : DifferentiableAt K F 0) (htrace : ∀ X, fderiv K F 0 X = X.trace) :
    HasFDerivAt (flatten hn F) (ContinuousLinearMap.id K M) 0 := by
  have he : fderiv K F 0 = traceCLM := by
    ext X
    exact htrace X
  have hz : HasFDerivAt (fun U : M ↦ F U - U.trace) (0 : M →L[K] K) 0 := by
    simpa only [he, sub_self, Pi.sub_def, traceCLM_apply] using
      hF.hasFDerivAt.sub (traceCLM (K := K) (n := n)).hasFDerivAt
  change HasFDerivAt (fun U : M ↦ U + (F U - U.trace) • normalUnit hn)
    (ContinuousLinearMap.id K M) 0
  simpa [Pi.add_def, id_def] using
    (hasFDerivAt_id (𝕜 := K) (0 : M)).add (hz.smul_const (normalUnit hn))

/-- The inverse function theorem gives a local inverse fixing zero, tangent to
 the identity, carrying symmetric inputs to symmetric matrices near zero. -/
theorem exists_localInverse (hn : 0 < n) (F : M → K) (hF : ContDiffAt K 3 F 0)
    (hF0 : F 0 = 0) (htrace : ∀ X, fderiv K F 0 X = X.trace) :
    ∃ g : M → M, g 0 = 0 ∧ ContDiffAt K 3 g 0 ∧
      HasFDerivAt g (ContinuousLinearMap.id K M) 0 ∧
      (∀ᶠ V in 𝓝 0, flatten hn F (g V) = V) ∧
      ∀ᶠ V in 𝓝 0, V.IsSymm → (g V).IsSymm := by
  let e : M ≃L[K] M := ContinuousLinearEquiv.refl K M
  have hc := contDiffAt_flatten hn F hF
  have hd : HasFDerivAt (flatten hn F) (e : M →L[K] M) 0 :=
    hasFDerivAt_flatten hn F (hF.differentiableAt (by norm_num)) htrace
  have hs := hc.hasStrictFDerivAt hd (by norm_num)
  let g : M → M := hs.localInverse (flatten hn F) e 0
  have hzero := flatten_zero hn F hF0
  have hg0 : g 0 = 0 := by
    simpa only [hzero] using hs.localInverse_apply_image
  have hgc : ContDiffAt K 3 g 0 := by
    simpa [g, hs, ContDiffAt.localInverse, hzero] using hc.to_localInverse hd (by norm_num)
  have hgd : HasFDerivAt g (ContinuousLinearMap.id K M) 0 := by
    simpa [g, e, hzero] using hs.to_localInverse.hasFDerivAt
  have hright : ∀ᶠ V in 𝓝 0, flatten hn F (g V) = V := by
    simpa only [hzero] using hs.eventually_right_inverse
  refine ⟨g, hg0, hgc, hgd, hright, ?_⟩
  filter_upwards [hright] with V hV hsymm
  apply isSymm_of_flatten hn F
  rwa [hV]

/-- The inverse of a trace-free line lies in the zero set near zero. Its velocity
 is the prescribed matrix, and symmetric velocities give symmetric curves. -/
theorem exists_symmetric_tangent_curve (hn : 0 < n) (F : M → K)
    (hF : ContDiffAt K 3 F 0) (hF0 : F 0 = 0)
    (htrace : ∀ X, fderiv K F 0 X = X.trace)
    (Z : M) (hZ : IsTraceFreeSymm Z) :
    ∃ γ : K → M, γ 0 = 0 ∧ ContDiffAt K 3 γ 0 ∧ HasDerivAt γ Z 0 ∧
      (∀ᶠ t in 𝓝 0, F (γ t) = 0) ∧ ∀ᶠ t in 𝓝 0, (γ t).IsSymm := by
  obtain ⟨g, hg0, hgc, hgd, hright, hsymm⟩ := exists_localInverse hn F hF hF0 htrace
  let line : K → M := fun t ↦ t • Z
  have hl0 : line 0 = 0 := by simp [line]
  have hld : HasDerivAt line Z 0 := by
    simpa [line] using (hasDerivAt_id (0 : K)).smul_const Z
  have hlc : ContDiffAt K 3 line 0 := contDiffAt_id.smul_const Z
  have hlt : Tendsto line (𝓝 0) (𝓝 (0 : M)) := hl0 ▸ hld.continuousAt
  refine ⟨fun t ↦ g (line t), by simp [hl0, hg0], ?_, ?_, ?_, ?_⟩
  · exact (hl0 ▸ hgc).comp 0 hlc
  · simpa [Function.comp_def] using hgd.comp_hasDerivAt_of_eq 0 hld hl0.symm
  · filter_upwards [hlt.eventually hright] with t ht
    have he := congrArg Matrix.trace ht
    simpa only [trace_flatten, line, trace_smul, hZ.2, smul_zero] using he
  · filter_upwards [hlt.eventually hsymm] with t ht
    exact ht (hZ.1.smul t)

/-- All trace-free symmetric tangent velocities are realized under the usual
 normalized defining-function hypotheses, in every positive dimension. -/
theorem tangentCurves_of_contDiffAt (hn : 0 < n) (F : M → K)
    (hF : ContDiffAt K 3 F 0) (hF0 : F 0 = 0)
    (htrace : ∀ X, fderiv K F 0 X = X.trace) : TangentCurves F := by
  intro Z hZ
  obtain ⟨γ, hγ0, _, hγd, hγF, _⟩ :=
    exists_symmetric_tangent_curve hn F hF hF0 htrace Z hZ
  exact ⟨γ, hγ0, hγd, hγF⟩

/-- Normalized geometric data supply their own tangent realization. -/
theorem tangentCurves_of_normalizedData (hn : 0 < n) (F : M → K) (G B S : M → M)
    (D : NormalizedData F G B S) : TangentCurves F :=
  tangentCurves_of_contDiffAt hn F D.regularity D.base D.differential

/-- The scalar-annihilator condition follows without any assumed curves. -/
theorem firstCondition_of_normalizedData (F : M → K) (G B S : M → M)
    (hn : 0 < n) (D : NormalizedData F G B S) :
    FirstCondition (fun Z ↦ fderiv K S 0 Z) :=
  FKNFirstJetDifferentiation.firstCondition_of_normalizedData F G B S hn D
    (tangentCurves_of_normalizedData hn F G B S D)

/-- In dimension at least four the actual Ricci derivative is a common scalar
 multiple of the tangent matrix, with no tangent-realization input. -/
theorem ricci_derivative_eq_smul (F : M → K) (G B S : M → M)
    (hn : 4 ≤ n) (D : NormalizedData F G B S) :
    ∃ b : K, ∀ Z, IsTraceFreeSymm Z → fderiv K S 0 Z = b • Z :=
  FKNFirstJetDifferentiation.ricci_derivative_eq_smul F G B S hn D
    (tangentCurves_of_normalizedData (by omega) F G B S D)

/-- The actual third derivative on the trace-free symmetric tangent space is
 a scalar multiple of the trace cubic polarization, in dimension at least four. -/
theorem thirdDerivative_eq_traceCubePolar (F : M → K) (G B S : M → M)
    (hn : 4 ≤ n) (D : NormalizedData F G B S) :
    ∃ b : K, ∀ Z X Y, IsTraceFreeSymm Z → IsTraceFreeSymm X → IsTraceFreeSymm Y →
      thirdDerivative F Z X Y = b * traceCubePolar X Y Z :=
  FKNFirstJetDifferentiation.thirdDerivative_eq_traceCubePolar F G B S hn D
    (tangentCurves_of_normalizedData (by omega) F G B S D)

end IntegrableSystems.HeavenlyLattice.FKNTangentCurves
