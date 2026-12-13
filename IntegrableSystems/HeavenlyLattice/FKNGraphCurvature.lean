module

public import Mathlib
public import IntegrableSystems.HeavenlyLattice.FKNAnalyticBridge
public import IntegrableSystems.HeavenlyLattice.FKNCurvatureAndDiscriminant
public import IntegrableSystems.HeavenlyLattice.FKNThirdJetObstruction

public section

/-!
# Actual analytic Hessians and determinant solution curvature

* `solutionThird_symmetric` and `solutionFourth_symmetric` obtain total jet
  symmetry from Mathlib's Schwarz theorem for analytic iterated derivatives.
* `hessian_metricFirst` and `hessian_metricSecond` identify the actual metric
  derivatives with the third and fourth derivatives of the scalar potential.
* `determinantMetric_eventuallyEq` identifies the inverse-adjugate symbol metric
  with the Hessian on a neighborhood of a determinant-one solution. This is a
  consequence of the equation on that neighborhood, not an off-equation identity.
* `metricRiemann_hessian` derives the coordinate curvature at an identity Hessian
  directly from these derivative identities and `coordinateRiemann_hessian`.
* `lagrangianGraphCurvature` discharges `LagrangianGraphCurvature n` for EVERY `n`.
  The sign is exactly the existing convention, `-1/4 * hessianCurv`; no definition
  is changed. These results close the specialized coordinate-curvature part of
  Astra L4/M5 and the corresponding analytic bridge in L7.
* `analytic_determinant_nonflat` realizes the real non-Ricci determinant witness
  in dimensions at least four assuming only `CKJetRealization n`. Its curvature
  premise is discharged here (L4/M5, specialized model-point scope).

Remaining scope: CK existence itself, curvature for general Hessian PDEs,
conformal/symplectic transport on solution graphs, and real-orbit transport are
not proved here. This does not establish the full principal Weyl test or the
manuscript's global solution-flatness theorem.
-/

noncomputable section

namespace IntegrableSystems.HeavenlyLattice.FKNGraphCurvature

open scoped BigOperators Topology ContDiff Matrix.Norms.Elementwise
open Matrix Filter FKNAnalyticBridge FKNCurvatureAndDiscriminant

variable {n : ℕ} {u : Vec ℝ n → ℝ} {x : Vec ℝ n}

/-- Evaluating an iterated derivative at fixed vectors preserves analytic smoothness. -/
theorem contDiffAt_evaluated_iteratedFDeriv (hu : AnalyticAt ℝ u x)
    (k : ℕ) (v : Fin k → Vec ℝ n) :
    ContDiffAt ℝ ω (fun y ↦ iteratedFDeriv ℝ k u y v) x := by
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ Vec ℝ n) ℝ v).contDiff.contDiffAt.comp x
    ((hu.contDiffAt : ContDiffAt ℝ ω u x).iteratedFDeriv_right (by simp))

/-- Differentiating a fixed-vector evaluation prepends the direction vector. -/
theorem fderiv_evaluated_iteratedFDeriv (hu : AnalyticAt ℝ u x)
    (k : ℕ) (v : Fin k → Vec ℝ n) (w : Vec ℝ n) :
    fderiv ℝ (fun y ↦ iteratedFDeriv ℝ k u y v) x w =
      iteratedFDeriv ℝ (k + 1) u x (Fin.cons w v) := by
  have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ k u) x :=
    (hu.contDiffAt : ContDiffAt ℝ ω u x).differentiableAt_iteratedFDeriv (by simp)
  simpa using (hd.iteratedFDeriv_succ_apply_left' (m := Fin.cons w v)).symm

/-- Two differentiations prepend both directions, in Mathlib's iterated order. -/
theorem second_evaluated_iteratedFDeriv (hu : AnalyticAt ℝ u x)
    (k : ℕ) (v : Fin k → Vec ℝ n) (w z : Vec ℝ n) :
    iteratedFDeriv ℝ 2 (fun y ↦ iteratedFDeriv ℝ k u y v) x ![w, z] =
      iteratedFDeriv ℝ (k + 2) u x (Fin.cons w (Fin.cons z v)) := by
  have hd : DifferentiableAt ℝ
      (iteratedFDeriv ℝ 1 (fun y ↦ iteratedFDeriv ℝ k u y v)) x :=
    (contDiffAt_evaluated_iteratedFDeriv hu k v).differentiableAt_iteratedFDeriv (by simp)
  rw [hd.iteratedFDeriv_succ_apply_left' (m := ![w, z])]
  have he : (fun y ↦ iteratedFDeriv ℝ 1 (fun t ↦ iteratedFDeriv ℝ k u t v) y ![z])
      =ᶠ[𝓝 x] (fun y ↦ iteratedFDeriv ℝ (k + 1) u y (Fin.cons z v)) := by
    filter_upwards [hu.eventually_analyticAt] with y hy
    rw [iteratedFDeriv_one_apply]
    exact fderiv_evaluated_iteratedFDeriv hy k v z
  change fderiv ℝ (fun y ↦ iteratedFDeriv ℝ 1
    (fun t ↦ iteratedFDeriv ℝ k u t v) y ![z]) x w = _
  rw [he.fderiv_eq]
  exact fderiv_evaluated_iteratedFDeriv hu (k + 1) (Fin.cons z v) w

/-- Schwarz symmetry for the two Hessian entries, obtained from an actual potential. -/
theorem solutionHessian_isSymm (hu : AnalyticAt ℝ u x) : (solutionHessian u x).IsSymm := by
  ext a b
  have h := hu.contDiffAt.iteratedFDeriv_comp_perm
    ![Pi.single a 1, Pi.single b 1] (Equiv.swap 0 1)
  have hv : (![Pi.single a 1, Pi.single b 1] : Fin 2 → Vec ℝ n) ∘ Equiv.swap 0 1 =
      ![Pi.single b 1, Pi.single a 1] := by ext i; fin_cases i <;> simp
  simpa only [hv, solutionHessian, Matrix.transpose_apply] using h

/-- Total symmetry of the physical cubic jet; no symmetry assumption on a supplied array. -/
theorem solutionThird_symmetric (hu : AnalyticAt ℝ u x) :
    Symmetric3 (solutionThird u x) := by
  intro a b c
  constructor
  · have h := hu.contDiffAt.iteratedFDeriv_comp_perm
      ![Pi.single a 1, Pi.single b 1, Pi.single c 1] (Equiv.swap 0 1)
    have hv : (![Pi.single a 1, Pi.single b 1, Pi.single c 1] : Fin 3 → Vec ℝ n) ∘
        Equiv.swap 0 1 = ![Pi.single b 1, Pi.single a 1, Pi.single c 1] := by
      ext i; fin_cases i <;> simp [Equiv.swap_apply_def]
    exact (by simpa only [solutionThird, hv] using h.symm)
  · have h := hu.contDiffAt.iteratedFDeriv_comp_perm
      ![Pi.single a 1, Pi.single b 1, Pi.single c 1] (Equiv.swap 1 2)
    have hv : (![Pi.single a 1, Pi.single b 1, Pi.single c 1] : Fin 3 → Vec ℝ n) ∘
        Equiv.swap 1 2 = ![Pi.single a 1, Pi.single c 1, Pi.single b 1] := by
      ext i; fin_cases i <;> simp [Equiv.swap_apply_def]
    exact (by simpa only [solutionThird, hv] using h.symm)

/-- Total symmetry of the physical quartic jet, including all adjacent transpositions. -/
theorem solutionFourth_symmetric (hu : AnalyticAt ℝ u x) :
    Symmetric4 (solutionFourth u x) := by
  intro a b c d
  have h (σ : Equiv.Perm (Fin 4)) := hu.contDiffAt.iteratedFDeriv_comp_perm
    ![Pi.single a 1, Pi.single b 1, Pi.single c 1, Pi.single d 1] σ
  have h01 : (![Pi.single a 1, Pi.single b 1, Pi.single c 1, Pi.single d 1] :
      Fin 4 → Vec ℝ n) ∘ Equiv.swap 0 1 =
      ![Pi.single b 1, Pi.single a 1, Pi.single c 1, Pi.single d 1] := by
    ext i; fin_cases i <;> simp [Equiv.swap_apply_def]
  have h12 : (![Pi.single a 1, Pi.single b 1, Pi.single c 1, Pi.single d 1] :
      Fin 4 → Vec ℝ n) ∘ Equiv.swap 1 2 =
      ![Pi.single a 1, Pi.single c 1, Pi.single b 1, Pi.single d 1] := by
    ext i; fin_cases i <;> simp [Equiv.swap_apply_def]
  have h23 : (![Pi.single a 1, Pi.single b 1, Pi.single c 1, Pi.single d 1] :
      Fin 4 → Vec ℝ n) ∘ Equiv.swap 2 3 =
      ![Pi.single a 1, Pi.single b 1, Pi.single d 1, Pi.single c 1] := by
    ext i; fin_cases i <;> simp [Equiv.swap_apply_def]
  exact ⟨by simpa only [solutionFourth, h01] using (h (Equiv.swap 0 1)).symm,
    by simpa only [solutionFourth, h12] using (h (Equiv.swap 1 2)).symm,
    by simpa only [solutionFourth, h23] using (h (Equiv.swap 2 3)).symm⟩

/-- The coordinate derivative of the Hessian is the physical third jet. -/
theorem hessian_metricFirst (hu : AnalyticAt ℝ u x) (a b c : Fin n) :
    metricFirst (solutionHessian u) x a b c = solutionThird u x a b c := by
  change fderiv ℝ (fun y ↦ iteratedFDeriv ℝ 2 u y
    ![Pi.single a 1, Pi.single b 1]) x (Pi.single c 1) = _
  rw [fderiv_evaluated_iteratedFDeriv hu]
  change solutionThird u x c a b = solutionThird u x a b c
  exact symmetric3_cycle (solutionThird_symmetric hu) c a b

/-- The two coordinate derivatives of the Hessian are the physical fourth jet. -/
theorem hessian_metricSecond (hu : AnalyticAt ℝ u x) (a b c d : Fin n) :
    metricSecond (solutionHessian u) x a b c d = solutionFourth u x a b c d := by
  change iteratedFDeriv ℝ 2 (fun y ↦ iteratedFDeriv ℝ 2 u y
    ![Pi.single a 1, Pi.single b 1]) x ![Pi.single c 1, Pi.single d 1] = _
  rw [second_evaluated_iteratedFDeriv hu]
  change solutionFourth u x c d a b = solutionFourth u x a b c d
  have h := solutionFourth_symmetric hu
  exact (h c d a b).2.1.trans ((h c a d b).1.trans
    ((h a c d b).2.2.trans (h a c b d).2.1))

/-- Metric first derivatives depend only on the metric germ. -/
theorem metricFirst_congr {g h : Vec ℝ n → Mat ℝ n} (he : g =ᶠ[𝓝 x] h) :
    metricFirst g x = metricFirst h x := by
  funext a b c
  have he' : (fun y ↦ g y a b) =ᶠ[𝓝 x] (fun y ↦ h y a b) :=
    he.mono fun _ hy ↦ congrArg (fun M : Mat ℝ n ↦ M a b) hy
  exact congrArg (fun L : Vec ℝ n →L[ℝ] ℝ ↦ L (Pi.single c 1)) he'.fderiv_eq

/-- Metric second derivatives also depend only on the metric germ. -/
theorem metricSecond_congr {g h : Vec ℝ n → Mat ℝ n} (he : g =ᶠ[𝓝 x] h) :
    metricSecond g x = metricSecond h x := by
  funext a b c d
  have he' : (fun y ↦ g y a b) =ᶠ[𝓝 x] (fun y ↦ h y a b) :=
    he.mono fun _ hy ↦ congrArg (fun M : Mat ℝ n ↦ M a b) hy
  exact congrArg (fun L : Vec ℝ n [×2]→L[ℝ] ℝ ↦ L ![Pi.single c 1, Pi.single d 1])
    ((he'.iteratedFDeriv ℝ 2).eq_of_nhds)

/-- The complete coordinate Riemann expression depends only on the metric germ. -/
theorem metricRiemann_congr {g h : Vec ℝ n → Mat ℝ n} (he : g =ᶠ[𝓝 x] h) :
    metricRiemann g x = metricRiemann h x := by
  unfold metricRiemann
  rw [metricFirst_congr he, metricSecond_congr he, he.eq_of_nhds]

/-- Inverse adjugate equals the matrix itself on the determinant-one level set. -/
theorem inverse_adjugate_of_det_one (U : Mat ℝ n) (hU : U.det = 1) :
    U.adjugate⁻¹ = U := by
  apply Matrix.inv_eq_left_inv
  rw [Matrix.mul_adjugate, hU, one_smul]

/-- The determinant PDE identifies the metric and the Hessian on an actual neighborhood. -/
theorem determinantMetric_eventuallyEq (hu : DeterminantSolution u) :
    determinantMetric u =ᶠ[𝓝 0] solutionHessian u := by
  filter_upwards [hu.2] with y hy
  exact inverse_adjugate_of_det_one _ hy

/-- At an identity Hessian the actual Hessian metric has the audited coordinate formula. -/
theorem metricRiemann_hessian (hu : AnalyticAt ℝ u x) (hU : solutionHessian u x = 1) :
    metricRiemann (solutionHessian u) x =
      coordinateRiemann (solutionThird u x) (solutionFourth u x) := by
  have hT : metricFirst (solutionHessian u) x = solutionThird u x := by
    funext a b c; exact hessian_metricFirst hu a b c
  have hD : metricSecond (solutionHessian u) x = solutionFourth u x := by
    funext a b c d; exact hessian_metricSecond hu a b c d
  funext a b c d
  simp only [metricRiemann, hT, hD, hU, inv_one, Matrix.one_apply]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, one_mul]
  unfold coordinateRiemann
  ring

/-- The full determinant curvature identity, including its sign and factor. -/
theorem determinant_metricRiemann (hu : DeterminantSolution u)
    (hU : solutionHessian u 0 = 1) :
    metricRiemann (determinantMetric u) 0 =
      fun a b c d ↦ -(1 / 4 : ℝ) *
        FKNThirdJetObstruction.hessianCurv (solutionThird u 0) a b c d := by
  rw [metricRiemann_congr (determinantMetric_eventuallyEq hu), metricRiemann_hessian hu.1 hU]
  funext a b c d
  exact coordinateRiemann_hessian (solutionThird_symmetric hu.1)
    (solutionFourth_symmetric hu.1) a b c d

/-- The specialized graph-curvature bridge is a theorem in every dimension. -/
theorem lagrangianGraphCurvature (n : ℕ) : LagrangianGraphCurvature n :=
  ⟨fun _ hu hU ↦ determinant_metricRiemann hu hU⟩

/-- A real analytic non-Ricci determinant solution, now conditional only on CK existence. -/
theorem analytic_determinant_nonflat (hn : 4 ≤ n) (ck : CKJetRealization n) :
    ∃ u : Vec ℝ n → ℝ, DeterminantSolution u ∧ solutionHessian u 0 = 1 ∧
      ¬ ∃ S : Mat ℝ n, S.IsSymm ∧ metricRiemann (determinantMetric u) 0 =
        FKNThirdJetObstruction.kulkarniNomizu 1 S :=
  FKNAnalyticBridge.analytic_determinant_nonflat hn ck (lagrangianGraphCurvature n)

end IntegrableSystems.HeavenlyLattice.FKNGraphCurvature
