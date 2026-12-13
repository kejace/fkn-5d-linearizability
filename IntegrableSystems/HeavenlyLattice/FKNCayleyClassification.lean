module

public import IntegrableSystems.HeavenlyLattice.FKNModelComparison
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import Mathlib.LinearAlgebra.Matrix.Bilinear
public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars

/-!
# Cayley determinant pencils and local graph classification

* **Determinant calculus** over a nontrivially normed field: Jacobi's formula
  (`det_fderiv_one`, `det_fderiv`), the derivative of inversion (`matrixInv_fderiv`), the second
  and third derivatives of `det` (`det_second`, `det_third_one`), and the jets of the pencils
  `U ↦ det(1 + z • U)` at `0` (`detPencil_second_zero`, `detPencil_third_zero_traceFree`).
* **Jets of the canonical polynomials** `cayleyDef c` of `FKNModelComparison`: trace first
  differential (`cayleyDef_fderiv_zero`), tangential cubic `c · tr(U(XY + YX))`
  (`cayleyDef_third_zero`), and decomposable Hessians on the zero set near `0`
  (`cayleyDef_decomposable_near_zero`).
* **Model graphs.** `cayleyModelGraph C hC hn c` is the normalized implicit graph of
  `cayleyDef c = 0` (the zero function for `c = 0`); it is a `TwoFlatGraph` with cubic
  parameter `c` and satisfies the explicit determinant equations.
* **Classification** (`n ≥ 4`, complete chart). A normalized analytic two-flat graph germ
  equals exactly one model (`twoFlat_local_classification`) and is the trace hyperplane, a
  real determinant pencil or an imaginary determinant pencil (`twoFlat_local_trichotomy`).
  `definingFunction_local_classification` (and its `_standard` form) start from a defining
  function with decomposable Hessian.
-/

@[expose] public section
noncomputable section
namespace IntegrableSystems.HeavenlyLattice.FKNCayleyClassification
open Matrix Filter
open scoped Topology Matrix.Norms.Elementwise ContDiff
open FKNProlongation FKNSecondJetProlongation FKNProlongationODE FKNModelComparison

@[reducible] local instance {n : ℕ} : AddCommGroup (Matrix (Fin n) (Fin n) ℝ) :=
  (inferInstance : NormedAddCommGroup (Matrix (Fin n) (Fin n) ℝ)).toAddCommGroup
@[reducible] local instance {n : ℕ} : AddCommMonoid (Matrix (Fin n) (Fin n) ℝ) :=
  (inferInstance : NormedAddCommGroup (Matrix (Fin n) (Fin n) ℝ)).toAddCommMonoid
@[reducible] local instance {n : ℕ} : TopologicalSpace (Matrix (Fin n) (Fin n) ℝ) :=
  (inferInstance : NormedAddCommGroup (Matrix (Fin n) (Fin n) ℝ)).toUniformSpace.toTopologicalSpace
@[reducible] local instance {n : ℕ} : Module ℝ (Matrix (Fin n) (Fin n) ℝ) :=
  (inferInstance : NormedSpace ℝ (Matrix (Fin n) (Fin n) ℝ)).toModule
section Determinant
variable {K : Type*} [NontriviallyNormedField K] {n : ℕ}
@[reducible] local instance : AddCommGroup (Matrix (Fin n) (Fin n) K) :=
  Matrix.normedAddCommGroup.toAddCommGroup
@[reducible] local instance : AddCommMonoid (Matrix (Fin n) (Fin n) K) :=
  Matrix.normedAddCommGroup.toAddCommMonoid
@[reducible] local instance : TopologicalSpace (Matrix (Fin n) (Fin n) K) :=
  Matrix.normedAddCommGroup.toUniformSpace.toTopologicalSpace
@[reducible] local instance : Module K (Matrix (Fin n) (Fin n) K) :=
  Matrix.normedSpace.toModule

private theorem det_smooth : ContDiff K ⊤ (Matrix.det : Matrix (Fin n) (Fin n) K → K) := by
  change ContDiff K ⊤ (fun A : Matrix (Fin n) (Fin n) K ↦ A.det)
  simp only [Matrix.det_apply']
  fun_prop

private theorem det_diffAt (A : Matrix (Fin n) (Fin n) K) : DifferentiableAt K Matrix.det A :=
  det_smooth.contDiffAt.differentiableAt (by simp)

private theorem matrix_line (A X : Matrix (Fin n) (Fin n) K) :
    HasDerivAt (fun t : K ↦ A + t • X) X 0 := by
  convert! (hasDerivAt_const (0 : K) A).add
    ((hasDerivAt_id (0 : K)).smul_const X) using 1
  simp only [zero_add, one_smul]

set_option backward.isDefEq.respectTransparency.types false in
/-- The derivative of the determinant at the identity is the trace. -/
theorem det_fderiv_one (X : Matrix (Fin n) (Fin n) K) :
    fderiv K Matrix.det (1 : Matrix (Fin n) (Fin n) K) X = X.trace := by
  let p : Polynomial K := (1 + (Polynomial.X : Polynomial K) • X.map Polynomial.C).det
  have hp : HasDerivAt (fun t : K ↦ (1 + t • X).det) X.trace 0 := by
    have h := p.hasDerivAt 0
    have he : (fun t ↦ p.eval t) = (fun t ↦ (1 + t • X).det) := by
      funext t
      change (Polynomial.evalRingHom t) _ = _
      rw [RingHom.map_det]
      congr 1
      ext i j
      change Polynomial.eval t ((1 + (Polynomial.X : Polynomial K) •
        X.map Polynomial.C) i j) = (1 + t • X) i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
      by_cases h : i = j <;>
        simp only [Matrix.one_apply, h, ↓reduceIte, Polynomial.eval_one, Polynomial.eval_zero]
    rw [he] at h
    simpa only [p, Matrix.derivative_det_one_add_X_smul] using h
  exact ((det_diffAt (K := K) 1).hasFDerivAt.comp_hasDerivAt_of_eq 0 (matrix_line 1 X) (by simp)).unique hp

/-- Jacobi's formula, evaluated on an arbitrary matrix direction. -/
theorem det_fderiv (A X : Matrix (Fin n) (Fin n) K) (hA : A.det ≠ 0) :
    fderiv K Matrix.det A X = A.det * (A⁻¹ * X).trace := by
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  have hd := det_diffAt (K := K) (1 : Matrix (Fin n) (Fin n) K)
  have h0 := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 (matrix_line 1 (A⁻¹ * X)) (by simp)
  rw [det_fderiv_one] at h0
  have he : (fun t : K ↦ (A + t • X).det) =
      (fun t : K ↦ A.det * (1 + t • (A⁻¹ * X)).det) := by
    funext t
    rw [← Matrix.det_mul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul,
      ← Matrix.mul_assoc, Matrix.mul_nonsing_inv A hunit, Matrix.one_mul]
  have hr := (hasDerivAt_const (0 : K) A.det).mul h0
  change HasDerivAt (fun t : K ↦ A.det * (1 + t • (A⁻¹ * X)).det) _ 0 at hr
  rw [← he] at hr
  have hdA := det_diffAt (K := K) A
  have hl := hdA.hasFDerivAt.comp_hasDerivAt_of_eq 0 (matrix_line A X) (by simp)
  simpa only [zero_mul, zero_add] using hl.unique hr

/-- Smoothness of a determinant pencil over a normed field. -/
theorem detPencil_smooth (z : K) :
    ContDiff K ⊤ (fun U : Matrix (Fin n) (Fin n) K ↦ (1 + z • U).det) := by
  simp only [Matrix.det_apply', Matrix.add_apply, Matrix.smul_apply]
  fun_prop

/-- The first Fréchet derivative of the determinant pencil at an invertible point. -/
theorem detPencil_fderiv (z : K) (U X : Matrix (Fin n) (Fin n) K)
    (hU : (1 + z • U).det ≠ 0) :
    fderiv K (fun V ↦ (1 + z • V).det) U X =
      z * (1 + z • U).det * ((1 + z • U)⁻¹ * X).trace := by
  have hL := (z • ContinuousLinearMap.id K (Matrix (Fin n) (Fin n) K)).hasFDerivAt
    (x := U)
  have hA := hL.const_add (1 : Matrix (Fin n) (Fin n) K)
  have hd := det_diffAt (K := K) (1 + z • U)
  have he := congrArg (fun L : Matrix (Fin n) (Fin n) K →L[K] K ↦ L X)
    (hd.hasFDerivAt.comp U hA).fderiv
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply] at he
  rw [det_fderiv _ _ hU] at he
  convert! he using 1
  simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_left_comm, mul_assoc]

/-- The pencil's first derivative at the origin is the scaled trace. -/
theorem detPencil_fderiv_zero (z : K) (X : Matrix (Fin n) (Fin n) K) :
    fderiv K (fun U ↦ (1 + z • U).det) 0 X = z * X.trace := by
  simpa using detPencil_fderiv z 0 X (by simp)
variable [CompleteSpace K]
omit [CompleteSpace K] in
private theorem inv_smooth (A : Matrix (Fin n) (Fin n) K) (hA : A.det ≠ 0) :
    ContDiffAt K ⊤ (fun B : Matrix (Fin n) (Fin n) K ↦ B⁻¹) A := by
  have ha : ContDiff K ⊤ (fun B : Matrix (Fin n) (Fin n) K ↦ B.adjugate) := by
    refine contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦ ?_
    simp only [Matrix.adjugate_apply]
    refine det_smooth.comp (contDiff_pi.mpr fun a ↦ contDiff_pi.mpr fun b ↦ ?_)
    simp only [Matrix.updateRow_apply]
    split_ifs <;> fun_prop
  have he : (fun B : Matrix (Fin n) (Fin n) K ↦ B⁻¹) =
      (fun B ↦ B.det⁻¹ • B.adjugate) := by
    funext B
    rw [Matrix.inv_def, Ring.inverse_eq_inv]
  rw [he]
  exact (det_smooth.contDiffAt.inv hA).smul ha.contDiffAt

/-- The differential of matrix inversion on the open set of invertible matrices. -/
theorem matrixInv_fderiv (A X : Matrix (Fin n) (Fin n) K) (hA : A.det ≠ 0) :
    fderiv K (fun B : Matrix (Fin n) (Fin n) K ↦ B⁻¹) A X = -(A⁻¹ * X * A⁻¹) := by
  let m := (LinearMap.mul K (Matrix (Fin n) (Fin n) K)).toContinuousBilinearMap
  have hi := (inv_smooth A hA).differentiableAt (by simp)
  have hp := m.hasFDerivAt_of_bilinear (hasFDerivAt_id A) hi.hasFDerivAt
  have hz : (fun B : Matrix (Fin n) (Fin n) K ↦ m B B⁻¹) =ᶠ[𝓝 A] (fun _ ↦ 1) := by
    filter_upwards [det_smooth.continuous.continuousAt.eventually_ne hA] with B hB
    exact Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hB)
  have he := congrArg (fun L : Matrix (Fin n) (Fin n) K →L[K]
      Matrix (Fin n) (Fin n) K ↦ L X)
    (hp.fderiv.symm.trans (hz.fderiv_eq.trans (fderiv_const_apply 1)))
  change A * fderiv K (fun B : Matrix (Fin n) (Fin n) K ↦ B⁻¹) A X + X * A⁻¹ = 0 at he
  have he' := congrArg (fun B ↦ A⁻¹ * B) he
  rw [Matrix.mul_add, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul A
    (isUnit_iff_ne_zero.mpr hA), Matrix.one_mul, Matrix.mul_zero] at he'
  simpa only [Matrix.mul_assoc] using eq_neg_of_add_eq_zero_left he'

private def trRight (Y : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin n) (Fin n) K →L[K] K :=
  ((Matrix.traceLinearMap (Fin n) K K).comp
    ((LinearMap.mul K (Matrix (Fin n) (Fin n) K)).flip Y)).toContinuousLinearMap

@[simp] private theorem trRight_apply (Y A : Matrix (Fin n) (Fin n) K) :
    trRight Y A = (A * Y).trace := rfl

/-- The bilinear form of the second derivative of the determinant. -/
theorem det_second (A X Y : Matrix (Fin n) (Fin n) K) (hA : A.det ≠ 0) :
    iteratedFDeriv K 2 Matrix.det A ![X, Y] = A.det *
      ((A⁻¹ * X).trace * (A⁻¹ * Y).trace - (A⁻¹ * X * A⁻¹ * Y).trace) := by
  have hi := (inv_smooth A hA).differentiableAt (by simp)
  have hd := det_diffAt (K := K) A
  have hdd : DifferentiableAt K (fderiv K Matrix.det) A :=
    (det_smooth.contDiffAt.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have hl := (ContinuousLinearMap.apply K K Y).hasFDerivAt.comp A hdd.hasFDerivAt
  have ht := (trRight Y).hasFDerivAt.comp A hi.hasFDerivAt
  have hr := hd.hasFDerivAt.mul ht
  have heq : (fun B : Matrix (Fin n) (Fin n) K ↦ fderiv K Matrix.det B Y) =ᶠ[𝓝 A]
      (fun B ↦ B.det * trRight Y B⁻¹) := by
    filter_upwards [det_smooth.continuous.continuousAt.eventually_ne hA] with B hB
    exact det_fderiv B Y hB
  have he := congrArg (fun L : Matrix (Fin n) (Fin n) K →L[K] K ↦ L X)
    (hl.fderiv.symm.trans (heq.fderiv_eq.trans hr.fderiv))
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, add_apply,
    smul_apply, trRight_apply, smul_eq_mul, matrixInv_fderiv A X hA, Matrix.neg_mul,
    Matrix.trace_neg, det_fderiv A X hA, Function.comp_apply] at he
  rw [iteratedFDeriv_two_apply]
  convert! he using 1
  simp only [Matrix.mul_assoc]
  ring

omit [CompleteSpace K] in
/-- Higher jets of a determinant pencil are scaled jets of the determinant. -/
theorem detPencil_iteratedFDeriv (z : K) (k : ℕ)
    (U : Matrix (Fin n) (Fin n) K) (v : Fin k → Matrix (Fin n) (Fin n) K) :
    iteratedFDeriv K k (fun V ↦ (1 + z • V).det) U v =
      z ^ k * iteratedFDeriv K k Matrix.det (1 + z • U) v := by
  have hs : ContDiff K k (fun V : Matrix (Fin n) (Fin n) K ↦ (1 + V).det) :=
    (det_smooth.comp (contDiff_const.add contDiff_id)).of_le (by simp)
  have he := congrArg (fun F ↦ F U v) (iteratedFDeriv_comp_const_smul z hs)
  simp only [smul_apply, smul_eq_mul] at he
  rw [iteratedFDeriv_comp_add_left] at he
  convert! he using 1

/-- Jacobi's second derivative formula for a determinant pencil. -/
theorem detPencil_second (z : K) (U X Y : Matrix (Fin n) (Fin n) K)
    (hU : (1 + z • U).det ≠ 0) :
    iteratedFDeriv K 2 (fun V ↦ (1 + z • V).det) U ![X, Y] =
      z ^ 2 * (1 + z • U).det *
        (((1 + z • U)⁻¹ * X).trace * ((1 + z • U)⁻¹ * Y).trace -
          ((1 + z • U)⁻¹ * X * (1 + z • U)⁻¹ * Y).trace) := by
  rw [detPencil_iteratedFDeriv, det_second _ _ _ hU]
  ring

/-- The second jet at the origin, without any invertibility hypothesis. -/
theorem detPencil_second_zero (z : K) (X Y : Matrix (Fin n) (Fin n) K) :
    iteratedFDeriv K 2 (fun V ↦ (1 + z • V).det) 0 ![X, Y] =
      z ^ 2 * (X.trace * Y.trace - (X * Y).trace) := by
  simpa using detPencil_second z 0 X Y (by simp)

/-- The full trilinear third derivative of the determinant at the identity. -/
theorem det_third_one (U X Y : Matrix (Fin n) (Fin n) K) :
    iteratedFDeriv K 3 Matrix.det (1 : Matrix (Fin n) (Fin n) K) ![U, X, Y] =
      U.trace * X.trace * Y.trace - U.trace * (X * Y).trace -
        X.trace * (U * Y).trace - Y.trace * (U * X).trace +
          (U * (X * Y + Y * X)).trace := by
  let tr := (Matrix.traceLinearMap (Fin n) K K).toContinuousLinearMap
  let rX := ((LinearMap.mul K (Matrix (Fin n) (Fin n) K)).flip X).toContinuousLinearMap
  let rY := ((LinearMap.mul K (Matrix (Fin n) (Fin n) K)).flip Y).toContinuousLinearMap
  let m := (LinearMap.mul K (Matrix (Fin n) (Fin n) K)).toContinuousBilinearMap
  have hi := (inv_smooth (1 : Matrix (Fin n) (Fin n) K) (by simp)).differentiableAt
    (by simp)
  have hx := rX.hasFDerivAt.comp 1 hi.hasFDerivAt
  have hy := rY.hasFDerivAt.comp 1 hi.hasFDerivAt
  have htx := tr.hasFDerivAt.comp 1 hx
  have hty := tr.hasFDerivAt.comp 1 hy
  have htxy := tr.hasFDerivAt.comp 1 (m.hasFDerivAt_of_bilinear hx hy)
  have hd := det_diffAt (K := K) (1 : Matrix (Fin n) (Fin n) K)
  have hr := hd.hasFDerivAt.mul ((htx.mul hty).sub htxy)
  have hdd : DifferentiableAt K (iteratedFDeriv K 2 Matrix.det)
      (1 : Matrix (Fin n) (Fin n) K) :=
    (det_smooth.contDiffAt.iteratedFDeriv_right (i := 2) (m := 1)
      (by simp)).differentiableAt (by simp)
  have hl := hdd.hasFDerivAt.continuousMultilinear_apply_const ![X, Y]
  have heq : (fun A : Matrix (Fin n) (Fin n) K ↦ iteratedFDeriv K 2 Matrix.det A ![X, Y])
      =ᶠ[𝓝 1] (fun A ↦ A.det * (tr (rX A⁻¹) * tr (rY A⁻¹) -
        tr (m (rX A⁻¹) (rY A⁻¹)))) := by
    filter_upwards [det_smooth.continuous.continuousAt.eventually_ne
      (show (1 : Matrix (Fin n) (Fin n) K).det ≠ 0 by simp)] with A hA
    change _ = A.det * ((A⁻¹ * X).trace * (A⁻¹ * Y).trace -
      ((A⁻¹ * X) * (A⁻¹ * Y)).trace)
    simpa only [Matrix.mul_assoc] using det_second A X Y hA
  have he := congrArg (fun L : Matrix (Fin n) (Fin n) K →L[K] K ↦ L U)
    (hl.fderiv.symm.trans (heq.fderiv_eq.trans hr.fderiv))
  simp [tr, rX, rY, m, ContinuousLinearMap.precompR, ContinuousLinearMap.precompL,
    matrixInv_fderiv, det_fderiv_one] at he
  rw [iteratedFDeriv_succ_apply_left]
  convert! he using 1
  simp only [Matrix.mul_add, Matrix.trace_add]
  have hcyc : (X * (U * Y)).trace = (U * Y * X).trace := Matrix.trace_mul_comm _ _
  rw [hcyc]
  simp only [Matrix.mul_assoc]
  ring

/-- The complete third jet of a determinant pencil at the origin. -/
theorem detPencil_third_zero (z : K) (U X Y : Matrix (Fin n) (Fin n) K) :
    iteratedFDeriv K 3 (fun V ↦ (1 + z • V).det) 0 ![U, X, Y] = z ^ 3 *
      (U.trace * X.trace * Y.trace - U.trace * (X * Y).trace -
        X.trace * (U * Y).trace - Y.trace * (U * X).trace +
          (U * (X * Y + Y * X)).trace) := by
  rw [detPencil_iteratedFDeriv]
  simp only [smul_zero, add_zero, det_third_one]

/-- On trace-free directions only the polarized trace cube remains. -/
theorem detPencil_third_zero_traceFree (z : K) (U X Y : Matrix (Fin n) (Fin n) K)
    (hU : U.trace = 0) (hX : X.trace = 0) (hY : Y.trace = 0) :
    iteratedFDeriv K 3 (fun V ↦ (1 + z • V).det) 0 ![U, X, Y] =
      z ^ 3 * traceCubePolar X Y U := by
  simp [detPencil_third_zero, hU, hX, hY, traceCubePolar]
end Determinant
@[reducible] local instance {n : ℕ} : AddCommGroup (Matrix (Fin n) (Fin n) ℂ) :=
  Matrix.normedAddCommGroup.toAddCommGroup
@[reducible] local instance {n : ℕ} : AddCommMonoid (Matrix (Fin n) (Fin n) ℂ) :=
  Matrix.normedAddCommGroup.toAddCommMonoid
@[reducible] local instance {n : ℕ} : TopologicalSpace (Matrix (Fin n) (Fin n) ℂ) :=
  Matrix.normedAddCommGroup.toUniformSpace.toTopologicalSpace
@[reducible] local instance {n : ℕ} : Module ℂ (Matrix (Fin n) (Fin n) ℂ) :=
  Matrix.normedSpace.toModule

private def complexify (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
  ({ toFun := fun A ↦ A.map Complex.ofReal
     map_add' := by intros; ext; simp
     map_smul' := by intros; ext; simp [Complex.real_smul] } :
    Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ).toContinuousLinearMap

@[simp] private theorem complexify_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    complexify n A = A.map Complex.ofReal := rfl

private theorem complexPencil_jet {n : ℕ} (z : ℂ) (k : ℕ)
    (U : Matrix (Fin n) (Fin n) ℝ) (v : Fin k → Matrix (Fin n) (Fin n) ℝ) :
    iteratedFDeriv ℝ k (fun V ↦ (1 + z • V.map Complex.ofReal).det) U v =
      iteratedFDeriv ℂ k (fun V : Matrix (Fin n) (Fin n) ℂ ↦ (1 + z • V).det)
        (U.map Complex.ofReal) (fun i ↦ (v i).map Complex.ofReal) := by
  have hs := (detPencil_smooth (n := n) z).restrict_scalars ℝ
  have he := congrArg (fun L ↦ L v)
    ((complexify n).iteratedFDeriv_comp_right hs U (i := k) (by simp))
  have hck : ContDiffAt ℂ k
      (fun V : Matrix (Fin n) (Fin n) ℂ ↦ (1 + z • V).det) (complexify n U) :=
    (detPencil_smooth z).contDiffAt.of_le (by simp)
  rw [← hck.restrictScalars_iteratedFDeriv (𝕜 := ℝ)] at he
  convert! he using 1

private theorem pos_jet {n : ℕ} (l : ℝ) (k : ℕ)
    (U : Matrix (Fin n) (Fin n) ℝ) (v : Fin k → Matrix (Fin n) (Fin n) ℝ) :
    iteratedFDeriv ℝ k (cayleyPosDef l) U v = (1 / (2 * l)) *
      (iteratedFDeriv ℝ k (fun V ↦ (1 + l • V).det) U v -
        iteratedFDeriv ℝ k (fun V ↦ (1 + (-l) • V).det) U v) := by
  have hp := ((detPencil_smooth (n := n) l).of_le
    (by simp : (k : ℕ∞ω) ≤ ⊤)).contDiffAt (x := U)
  have hm := ((detPencil_smooth (n := n) (-l)).of_le
    (by simp : (k : ℕ∞ω) ≤ ⊤)).contDiffAt (x := U)
  have hf : cayleyPosDef (n := n) l = (fun V ↦ (1 / (2 * l)) •
      ((1 + l • V).det - (1 + (-l) • V).det)) := by
    funext V
    simp [cayleyPosDef, sub_eq_add_neg]
  rw [hf, iteratedFDeriv_const_smul_apply' (hp.sub hm),
    fun_iteratedFDeriv_sub_apply hp hm]
  rfl

private theorem neg_jet {n : ℕ} (μ : ℝ) (k : ℕ)
    (U : Matrix (Fin n) (Fin n) ℝ) (v : Fin k → Matrix (Fin n) (Fin n) ℝ) :
    iteratedFDeriv ℝ k (cayleyNegDef μ) U v = (1 / μ) *
      (iteratedFDeriv ℂ k
        (fun V : Matrix (Fin n) (Fin n) ℂ ↦ (1 + (Complex.I * (μ : ℂ)) • V).det)
        (U.map Complex.ofReal) (fun i ↦ (v i).map Complex.ofReal)).im := by
  let f := fun V : Matrix (Fin n) (Fin n) ℝ ↦
    (1 + (Complex.I * (μ : ℂ)) • V.map Complex.ofReal).det
  have hs : ContDiff ℝ k f :=
    (((detPencil_smooth (n := n) (Complex.I * (μ : ℂ))).restrict_scalars ℝ).comp
      (complexify n).contDiff).of_le (by simp)
  change iteratedFDeriv ℝ k ((1 / μ) • (Complex.imCLM ∘ f)) U v = _
  rw [iteratedFDeriv_const_smul_apply (Complex.imCLM.contDiff.comp hs).contDiffAt,
    Complex.imCLM.iteratedFDeriv_comp_left hs.contDiffAt le_rfl]
  change (1 / μ) * (iteratedFDeriv ℝ k f U v).im = _
  rw [show f = (fun V ↦ (1 + (Complex.I * (μ : ℂ)) • V.map Complex.ofReal).det) from rfl,
    complexPencil_jet]

/-- Both real Cayley pencils have trace as their normalized first differential. -/
theorem cayleyPosDef_fderiv_zero {n : ℕ} (l : ℝ) (hl : l ≠ 0)
    (M : Matrix (Fin n) (Fin n) ℝ) : fderiv ℝ (cayleyPosDef l) 0 M = M.trace := by
  have he := pos_jet l 1 0 ![M]
  simp only [iteratedFDeriv_one_apply, Matrix.cons_val_zero, detPencil_fderiv_zero] at he
  rw [he]
  field_simp
  ring

theorem cayleyNegDef_fderiv_zero {n : ℕ} (μ : ℝ) (hμ : μ ≠ 0)
    (M : Matrix (Fin n) (Fin n) ℝ) : fderiv ℝ (cayleyNegDef μ) 0 M = M.trace := by
  have he := neg_jet μ 1 0 ![M]
  have hzero : (0 : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal = 0 := by ext; simp
  have ht : (M.map Complex.ofReal).trace = (M.trace : ℂ) := by
    simp [Matrix.trace, Matrix.diag]
  simp only [iteratedFDeriv_one_apply, Matrix.cons_val_zero, hzero,
    detPencil_fderiv_zero, ht] at he
  simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, one_mul, zero_add, mul_zero] at he
  rw [he]
  field_simp

/-- The canonical defining polynomial has the trace differential for every real parameter. -/
theorem cayleyDef_fderiv_zero {n : ℕ} (c : ℝ) (M : Matrix (Fin n) (Fin n) ℝ)
    (_hM : M.IsSymm) : fderiv ℝ (cayleyDef c) 0 M = M.trace := by
  unfold cayleyDef
  split_ifs with hc hp
  · exact congrArg (fun L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ ↦ L M)
      ((Matrix.traceLinearMap (Fin n) ℝ ℝ).toContinuousLinearMap.fderiv (x := 0))
  · exact cayleyPosDef_fderiv_zero _ (ne_of_gt (Real.sqrt_pos.mpr hp)) M
  · exact cayleyNegDef_fderiv_zero _
      (ne_of_gt (Real.sqrt_pos.mpr (neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hp) hc)))) M

private theorem pos_third {n : ℕ} (l : ℝ) (hl : l ≠ 0)
    (U X Y : Matrix (Fin n) (Fin n) ℝ) (hU : U.trace = 0)
    (hX : X.trace = 0) (hY : Y.trace = 0) :
    iteratedFDeriv ℝ 3 (cayleyPosDef l) 0 ![U, X, Y] =
      l ^ 2 * traceCubePolar X Y U := by
  rw [pos_jet, detPencil_third_zero_traceFree l U X Y hU hX hY,
    detPencil_third_zero_traceFree (-l) U X Y hU hX hY]
  field_simp
  ring

private theorem neg_third {n : ℕ} (μ : ℝ) (hμ : μ ≠ 0)
    (U X Y : Matrix (Fin n) (Fin n) ℝ) (hU : U.trace = 0)
    (hX : X.trace = 0) (hY : Y.trace = 0) :
    iteratedFDeriv ℝ 3 (cayleyNegDef μ) 0 ![U, X, Y] =
      -(μ ^ 2) * traceCubePolar X Y U := by
  have ht (A : Matrix (Fin n) (Fin n) ℝ) : (A.map Complex.ofReal).trace = (A.trace : ℂ) := by
    simp [Matrix.trace, Matrix.diag]
  have hc : traceCubePolar (X.map Complex.ofReal) (Y.map Complex.ofReal)
      (U.map Complex.ofReal) = ((traceCubePolar X Y U : ℝ) : ℂ) := by
    simp [traceCubePolar, Matrix.trace, Matrix.diag, Matrix.mul_apply]
  have hz : (0 : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal = 0 := by ext; simp
  have hv : (fun i : Fin 3 ↦ (![U, X, Y] i).map Complex.ofReal) =
      ![U.map Complex.ofReal, X.map Complex.ofReal, Y.map Complex.ofReal] := by
    ext i; fin_cases i <;> rfl
  rw [neg_jet, hv, hz, detPencil_third_zero_traceFree _ _ _ _
    (by rw [ht, hU]; simp) (by rw [ht, hX]; simp) (by rw [ht, hY]; simp), hc]
  simp only [pow_succ, pow_zero, one_mul, Complex.mul_im, Complex.mul_re,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  field_simp
  ring

/-- The normalized tangential cubic of every Cayley defining polynomial. -/
theorem cayleyDef_third_zero {n : ℕ} (c : ℝ) (U X Y : Matrix (Fin n) (Fin n) ℝ)
    (hU : IsTraceFreeSymm U) (hX : IsTraceFreeSymm X) (hY : IsTraceFreeSymm Y) :
    iteratedFDeriv ℝ 3 (cayleyDef c) 0 ![U, X, Y] = c * traceCubePolar X Y U := by
  unfold cayleyDef
  split_ifs with hc hp
  · subst c
    simp only [zero_mul]
    let tr := (Matrix.traceLinearMap (Fin n) ℝ ℝ).toContinuousLinearMap
    have hd : fderiv ℝ (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A.trace) = fun _ ↦ tr := by
      funext A
      exact tr.fderiv
    have h2 : iteratedFDeriv ℝ 2 (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A.trace) = 0 := by
      funext A
      ext v
      simp [iteratedFDeriv_two_apply, hd]
    rw [iteratedFDeriv_succ_apply_left, h2]
    simp
  · rw [pos_third _ (ne_of_gt (Real.sqrt_pos.mpr hp)) U X Y hU.2 hX.2 hY.2,
      Real.sq_sqrt (le_of_lt hp)]
  · have hn : c < 0 := lt_of_le_of_ne (le_of_not_gt hp) hc
    rw [neg_third _ (ne_of_gt (Real.sqrt_pos.mpr (neg_pos.mpr hn))) U X Y hU.2 hX.2 hY.2,
      Real.sq_sqrt (le_of_lt (neg_pos.mpr hn)), neg_neg]

private theorem splitHessian {n : ℕ} (a b M N : Matrix (Fin n) (Fin n) ℝ) (D l : ℝ) :
    (l * D / 2) * ((a * M).trace * (a * N).trace - (a * M * a * N).trace -
      ((b * M).trace * (b * N).trace - (b * M * b * N).trace)) =
    gaugeHessian ((D / 2) • (a + b)) ((l / 2) • (a - b)) M N +
      ricciHessian ((D / 2) • (a + b)) ((l / 2) • (b - a)) M N := by
  have hcyc (P Q : Matrix (Fin n) (Fin n) ℝ) :
      (P * N * Q * M).trace = (Q * M * P * N).trace := by
    simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (P * N) (Q * M)
  simp only [gaugeHessian, ricciHessian, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_add, Matrix.trace_sub,
    Matrix.trace_smul, smul_eq_mul]
  rw [hcyc a a, hcyc a b, hcyc b a, hcyc b b]
  ring

private theorem pos_decomposable {n : ℕ} (l : ℝ) (hl : l ≠ 0)
    (U : Matrix (Fin n) (Fin n) ℝ) (hU : U.IsSymm)
    (hA : (1 + l • U).det ≠ 0) (hB : (1 + (-l) • U).det ≠ 0)
    (hz : cayleyPosDef l U = 0) :
    ∃ G B S : Matrix (Fin n) (Fin n) ℝ, G.IsSymm ∧ B.IsSymm ∧ S.IsSymm ∧
      (∀ M, M.IsSymm → fderiv ℝ (cayleyPosDef l) U M = (G * M).trace) ∧
      ∀ M N, M.IsSymm → N.IsSymm → iteratedFDeriv ℝ 2 (cayleyPosDef l) U ![M, N] =
        gaugeHessian G B M N + ricciHessian G S M N := by
  let a := (1 + l • U)⁻¹
  let b := (1 + (-l) • U)⁻¹
  let D := (1 + l • U).det
  have ha : a.IsSymm := (Matrix.isSymm_one.add (hU.smul l)).inv
  have hb : b.IsSymm := (Matrix.isSymm_one.add (hU.smul (-l))).inv
  have hd : (1 + (-l) • U).det = D := by
    have he : (1 / (2 * l)) * ((1 + l • U).det - (1 + (-l) • U).det) = 0 := by
      simpa only [cayleyPosDef, neg_smul, sub_eq_add_neg] using hz
    exact (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left
      (one_div_ne_zero (mul_ne_zero (by norm_num) hl)))).symm
  refine ⟨(D / 2) • (a + b), (l / 2) • (a - b), (l / 2) • (b - a),
    (ha.add hb).smul _, (ha.sub hb).smul _, (hb.sub ha).smul _, ?_, ?_⟩
  · intro M _
    have he := pos_jet l 1 U ![M]
    simp only [iteratedFDeriv_one_apply, Matrix.cons_val_zero] at he
    rw [detPencil_fderiv l U M hA, detPencil_fderiv (-l) U M hB, hd] at he
    rw [he]
    change (1 / (2 * l)) * (l * D * (a * M).trace - (-l) * D * (b * M).trace) = _
    simp only [Matrix.smul_mul, Matrix.add_mul, Matrix.trace_smul, Matrix.trace_add,
      smul_eq_mul]
    field_simp
    ring
  · intro M N _ _
    rw [← splitHessian a b M N D l, pos_jet,
      detPencil_second l U M N hA, detPencil_second (-l) U M N hB, hd]
    change (1 / (2 * l)) * (l ^ 2 * D *
      ((a * M).trace * (a * N).trace - (a * M * a * N).trace) - (-l) ^ 2 * D *
        ((b * M).trace * (b * N).trace - (b * M * b * N).trace)) = _
    field_simp

private theorem cmul_re {n : ℕ} (a : Matrix (Fin n) (Fin n) ℂ)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    (a * M.map Complex.ofReal).map Complex.re = a.map Complex.re * M := by
  ext i j
  simp [Matrix.mul_apply, Complex.mul_re]

private theorem cmul_im {n : ℕ} (a : Matrix (Fin n) (Fin n) ℂ)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    (a * M.map Complex.ofReal).map Complex.im = a.map Complex.im * M := by
  ext i j
  simp [Matrix.mul_apply, Complex.mul_im]

private theorem cmul_im_general {n : ℕ} (a b : Matrix (Fin n) (Fin n) ℂ) :
    (a * b).map Complex.im = a.map Complex.re * b.map Complex.im +
      a.map Complex.im * b.map Complex.re := by
  ext i j
  simp [Matrix.mul_apply, Complex.mul_im, Finset.sum_add_distrib]

private theorem complexHessian_im {n : ℕ} (a : Matrix (Fin n) (Fin n) ℂ)
    (M N : Matrix (Fin n) (Fin n) ℝ) :
    ((a * M.map Complex.ofReal).trace * (a * N.map Complex.ofReal).trace -
      (a * M.map Complex.ofReal * a * N.map Complex.ofReal).trace).im =
        gaugeHessian (a.map Complex.re) (a.map Complex.im) M N -
          ricciHessian (a.map Complex.re) (a.map Complex.im) M N := by
  have hr (P : Matrix (Fin n) (Fin n) ℝ) :
      (a * P.map Complex.ofReal).trace.re = (a.map Complex.re * P).trace := by
    simpa [Matrix.trace, Matrix.diag] using congrArg Matrix.trace (cmul_re a P)
  have hi (P : Matrix (Fin n) (Fin n) ℝ) :
      (a * P.map Complex.ofReal).trace.im = (a.map Complex.im * P).trace := by
    simpa [Matrix.trace, Matrix.diag] using congrArg Matrix.trace (cmul_im a P)
  have ht (b : Matrix (Fin n) (Fin n) ℂ) : b.trace.im = (b.map Complex.im).trace := by
    simp [Matrix.trace, Matrix.diag]
  have hs : (a * M.map Complex.ofReal * a * N.map Complex.ofReal).trace.im =
      ((a.map Complex.re * M) * (a.map Complex.im * N) +
        (a.map Complex.im * M) * (a.map Complex.re * N)).trace := by
    rw [Matrix.mul_assoc (a * M.map Complex.ofReal), ht, cmul_im_general,
      cmul_re, cmul_im, cmul_im, cmul_re]
  rw [Complex.sub_im, Complex.mul_im, hr, hr, hi, hi, hs]
  simp only [gaugeHessian, ricciHessian, Matrix.trace_add, Matrix.mul_assoc]
  have hcyc : (a.map Complex.im * (M * (a.map Complex.re * N))).trace =
      (a.map Complex.re * (N * (a.map Complex.im * M))).trace := by
    simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm
      (a.map Complex.im * M) (a.map Complex.re * N)
  rw [hcyc]
  ring

private theorem neg_decomposable {n : ℕ} (μ : ℝ) (hμ : μ ≠ 0)
    (U : Matrix (Fin n) (Fin n) ℝ) (hU : U.IsSymm)
    (hA : (1 + (Complex.I * (μ : ℂ)) • U.map Complex.ofReal).det ≠ 0)
    (hz : cayleyNegDef μ U = 0) :
    ∃ G B S : Matrix (Fin n) (Fin n) ℝ, G.IsSymm ∧ B.IsSymm ∧ S.IsSymm ∧
      (∀ M, M.IsSymm → fderiv ℝ (cayleyNegDef μ) U M = (G * M).trace) ∧
      ∀ M N, M.IsSymm → N.IsSymm → iteratedFDeriv ℝ 2 (cayleyNegDef μ) U ![M, N] =
        gaugeHessian G B M N + ricciHessian G S M N := by
  let z := Complex.I * (μ : ℂ)
  let a := (1 + z • U.map Complex.ofReal)⁻¹
  let D := (1 + z • U.map Complex.ofReal).det.re
  have ha : a.IsSymm := (Matrix.isSymm_one.add ((hU.map _).smul z)).inv
  have hd : (1 + z • U.map Complex.ofReal).det = (D : ℂ) := by
    apply Complex.ext
    · rfl
    · exact (mul_eq_zero.mp hz).resolve_left (one_div_ne_zero hμ)
  refine ⟨D • a.map Complex.re, (-μ) • a.map Complex.im, μ • a.map Complex.im,
    (ha.map _).smul _, (ha.map _).smul _, (ha.map _).smul _, ?_, ?_⟩
  · intro M _
    have he := neg_jet μ 1 U ![M]
    simp only [iteratedFDeriv_one_apply, Matrix.cons_val_zero] at he
    rw [detPencil_fderiv z _ _ hA, hd] at he
    have hr : (a * M.map Complex.ofReal).trace.re = (a.map Complex.re * M).trace := by
      simpa [Matrix.trace, Matrix.diag] using congrArg Matrix.trace (cmul_re a M)
    rw [he]
    change (1 / μ) * (z * (D : ℂ) * (a * M.map Complex.ofReal).trace).im = _
    simp only [z, Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, zero_add, one_mul,
      sub_zero, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, hr]
    field_simp
  · intro M N _ _
    have hv : (fun i : Fin 2 ↦ (![M, N] i).map Complex.ofReal) =
        ![M.map Complex.ofReal, N.map Complex.ofReal] := by
      ext i; fin_cases i <;> rfl
    have hs (w : ℂ) : (z ^ 2 * (D : ℂ) * w).im = -(μ ^ 2) * D * w.im := by
      simp [z, mul_pow, ← Complex.ofReal_pow, Complex.mul_im]
    rw [neg_jet, hv, detPencil_second z _ _ _ hA, hd, hs, complexHessian_im]
    change (1 / μ) * (-(μ ^ 2) * D *
      (gaugeHessian (a.map Complex.re) (a.map Complex.im) M N -
        ricciHessian (a.map Complex.re) (a.map Complex.im) M N)) = _
    simp only [gaugeHessian, ricciHessian, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
    field_simp
    ring

/-- The Cayley Hessian is decomposable along its symmetric zero set near the origin. -/
theorem cayleyDef_decomposable_near_zero {n : ℕ} (hn : 1 ≤ n) (c : ℝ) :
    ∀ᶠ U in 𝓝 (0 : Matrix (Fin n) (Fin n) ℝ), U.IsSymm → cayleyDef c U = 0 →
      ∃ G B S : Matrix (Fin n) (Fin n) ℝ,
        G.IsSymm ∧ B.IsSymm ∧ S.IsSymm ∧ G.trace ≠ 0 ∧
        (∀ M, M.IsSymm → fderiv ℝ (cayleyDef c) U M = (G * M).trace) ∧
        ∀ M N, M.IsSymm → N.IsSymm → iteratedFDeriv ℝ 2 (cayleyDef c) U ![M, N] =
          gaugeHessian G B M N + ricciHessian G S M N := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hc : ContinuousAt
      (fun U : Matrix (Fin n) (Fin n) ℝ ↦ fderiv ℝ (cayleyDef c) U 1) 0 :=
    ((cayleyDef_smooth c).contDiffAt.fderiv_right (m := 1) (by simp)).continuousAt.clm_apply
      continuousAt_const
  have hne := hc.eventually_ne (by
    simpa only [cayleyDef_fderiv_zero c 1 Matrix.isSymm_one, Matrix.trace_one,
      Fintype.card_fin] using hnR)
  suffices ∀ᶠ U in 𝓝 (0 : Matrix (Fin n) (Fin n) ℝ), U.IsSymm → cayleyDef c U = 0 →
      ∃ G B S : Matrix (Fin n) (Fin n) ℝ, G.IsSymm ∧ B.IsSymm ∧ S.IsSymm ∧
        (∀ M, M.IsSymm → fderiv ℝ (cayleyDef c) U M = (G * M).trace) ∧
        ∀ M N, M.IsSymm → N.IsSymm → iteratedFDeriv ℝ 2 (cayleyDef c) U ![M, N] =
          gaugeHessian G B M N + ricciHessian G S M N by
    filter_upwards [this, hne] with U hU hne hsym hz
    obtain ⟨G, B, S, hG, hB, hS, hD, hH⟩ := hU hsym hz
    exact ⟨G, B, S, hG, hB, hS, by simpa only [hD 1 Matrix.isSymm_one,
      Matrix.mul_one] using hne, hD, hH⟩
  by_cases hz : c = 0
  · subst c
    let tr := (Matrix.traceLinearMap (Fin n) ℝ ℝ).toContinuousLinearMap
    have hd : fderiv ℝ (cayleyDef (n := n) 0) = fun _ ↦ tr := by
      unfold cayleyDef
      simp only [↓reduceIte]
      funext U
      exact tr.fderiv
    refine Eventually.of_forall (fun U _ _ ↦ ⟨1, 0, 0, Matrix.isSymm_one,
      Matrix.isSymm_zero, Matrix.isSymm_zero, ?_, ?_⟩)
    · intro M _
      simp [hd, tr]
    · intro M N _ _
      simp [iteratedFDeriv_two_apply, hd, gaugeHessian, ricciHessian]
  · by_cases hp : 0 < c
    · have hF : cayleyDef (n := n) c = cayleyPosDef (Real.sqrt c) := by
        funext U; simp [cayleyDef, hz, hp]
      have hA := (detPencil_smooth (n := n) (Real.sqrt c)).continuous.continuousAt.eventually_ne
        (show (1 + Real.sqrt c • (0 : Matrix (Fin n) (Fin n) ℝ)).det ≠ 0 by simp)
      have hB := (detPencil_smooth (n := n) (-Real.sqrt c)).continuous.continuousAt.eventually_ne
        (show (1 + (-Real.sqrt c) • (0 : Matrix (Fin n) (Fin n) ℝ)).det ≠ 0 by simp)
      filter_upwards [hA, hB] with U hA hB hU hzero
      rw [hF] at hzero ⊢
      exact pos_decomposable _ (ne_of_gt (Real.sqrt_pos.mpr hp)) U hU hA hB hzero
    · have hn : c < 0 := lt_of_le_of_ne (le_of_not_gt hp) hz
      have hF : cayleyDef (n := n) c = cayleyNegDef (Real.sqrt (-c)) := by
        funext U; simp [cayleyDef, hz, hp]
      have hs := ((detPencil_smooth (n := n)
        (Complex.I * (Real.sqrt (-c) : ℂ))).restrict_scalars ℝ).comp (complexify n).contDiff
      have hA := hs.continuous.continuousAt.eventually_ne
        (show (1 + (Complex.I * (Real.sqrt (-c) : ℂ)) • complexify n 0).det ≠ 0 by simp)
      filter_upwards [hA] with U hA hU hzero
      rw [hF] at hzero ⊢
      exact neg_decomposable _ (ne_of_gt (Real.sqrt_pos.mpr (neg_pos.mpr hn))) U hU hA hzero
section Model
variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] (C : TraceFreeChart n E) (hC : ChartComplete C) (hn : 1 ≤ n)

/-- The canonical Cayley graph, with the trace hyperplane represented by the zero function. -/
def cayleyModelGraph (c : ℝ) : E → ℝ :=
  if c = 0 then 0 else Classical.choose (exists_implicit_graph C hC hn
    (cayleyDef_smooth c).contDiffAt (cayleyDef_zero c) (cayleyDef_fderiv_zero c))

@[simp] theorem cayleyModelGraph_zero : cayleyModelGraph C hC hn 0 = 0 := by
  simp [cayleyModelGraph]

private theorem model_spec (c : ℝ) :
    cayleyModelGraph C hC hn c 0 = 0 ∧ fderiv ℝ (cayleyModelGraph C hC hn c) 0 = 0 ∧
      (∀ᶠ y in 𝓝 0, ContDiffAt ℝ ⊤ (cayleyModelGraph C hC hn c) y) ∧
        ∀ᶠ y in 𝓝 0, cayleyDef c (graphLift C (cayleyModelGraph C hC hn c) y) = 0 := by
  by_cases hc : c = 0
  · subst c
    rw [cayleyModelGraph_zero]
    refine ⟨rfl, by simp, Eventually.of_forall (fun _ ↦ contDiffAt_const), ?_⟩
    apply Eventually.of_forall
    intro y
    simp [cayleyDef, graphLift, (C.ι_mem y).2]
  · simp only [cayleyModelGraph, ite_eq_right hc]
    exact Classical.choose_spec (exists_implicit_graph C hC hn
      (cayleyDef_smooth c).contDiffAt (cayleyDef_zero c) (cayleyDef_fderiv_zero c))

theorem cayleyModelGraph_smooth (c : ℝ) :
    ∀ᶠ y in 𝓝 0, ContDiffAt ℝ ⊤ (cayleyModelGraph C hC hn c) y :=
  (model_spec C hC hn c).2.2.1

theorem cayleyModelGraph_solves (c : ℝ) :
    ∀ᶠ y in 𝓝 0, cayleyDef c (graphLift C (cayleyModelGraph C hC hn c) y) = 0 :=
  (model_spec C hC hn c).2.2.2

theorem cayleyModelGraph_normalized (c : ℝ) : Normalized (cayleyModelGraph C hC hn c) := by
  have hs := model_spec C hC hn c
  exact normalized_of_definingFunction C hC hn (hs.2.2.1.self_of_nhds.of_le (by simp))
    ((cayleyDef_smooth c).contDiffAt.of_le (by simp)) hs.1 hs.2.1 hs.2.2.2
    (cayleyDef_fderiv_zero c) (by intros; simp [cayleyDef_second_zero])

theorem cayleyModelGraph_cubicParam (c : ℝ) : CubicParam C (cayleyModelGraph C hC hn c) c :=
  (cubicParam_of_definingFunction C hC (cayleyModelGraph_smooth C hC hn c).self_of_nhds
    ((cayleyDef_smooth c).contDiffAt.of_le (by simp))
    (cayleyModelGraph_normalized C hC hn c) (cayleyModelGraph_solves C hC hn c)
    (cayleyDef_fderiv_zero c) c).mpr (cayleyDef_third_zero c)

/-- The canonical implicit Cayley graphs satisfy the two-flat graph system. -/
theorem cayleyModelGraph_twoFlat (c : ℝ) : TwoFlatGraph C (cayleyModelGraph C hC hn c) := by
  have hs := model_spec C hC hn c
  have ht : Tendsto (graphLift C (cayleyModelGraph C hC hn c)) (𝓝 0) (𝓝 0) := by
    simpa only [graphLift_zero C _ hs.1] using
      (contDiffAt_graphLift C hs.2.2.1.self_of_nhds).continuousAt.tendsto
  apply twoFlatGraph_of_definingFunction C hC hn (cayleyDef_smooth c).contDiffAt
    hs.2.2.1 hs.1 hs.2.1 hs.2.2.2
  filter_upwards [ht.eventually (cayleyDef_decomposable_near_zero hn c), hs.2.2.2]
    with y hy hz
  exact hy (graphLift_isSymm C _ y) hz

theorem cayleyModelGraph_solves_pos {c : ℝ} (hc : 0 < c) :
    ∀ᶠ y in 𝓝 0,
      (1 + Real.sqrt c • graphLift C (cayleyModelGraph C hC hn c) y).det =
        (1 - Real.sqrt c • graphLift C (cayleyModelGraph C hC hn c) y).det := by
  filter_upwards [cayleyModelGraph_solves C hC hn c] with y hy
  have he : (1 / (2 * Real.sqrt c)) *
      ((1 + Real.sqrt c • graphLift C (cayleyModelGraph C hC hn c) y).det -
        (1 - Real.sqrt c • graphLift C (cayleyModelGraph C hC hn c) y).det) = 0 := by
    simpa only [cayleyDef, ite_eq_right (ne_of_gt hc), ite_eq_left hc, cayleyPosDef] using hy
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left
    (one_div_ne_zero (mul_ne_zero (by norm_num) (ne_of_gt (Real.sqrt_pos.mpr hc)))))

theorem cayleyModelGraph_solves_neg {c : ℝ} (hc : c < 0) :
    ∀ᶠ y in 𝓝 0,
      ((1 + (Complex.I * (Real.sqrt (-c) : ℂ)) •
        (graphLift C (cayleyModelGraph C hC hn c) y).map Complex.ofReal).det).im = 0 := by
  filter_upwards [cayleyModelGraph_solves C hC hn c] with y hy
  have he : (1 / Real.sqrt (-c)) *
      ((1 + (Complex.I * (Real.sqrt (-c) : ℂ)) •
        (graphLift C (cayleyModelGraph C hC hn c) y).map Complex.ofReal).det).im = 0 := by
    simpa only [cayleyDef, ite_eq_right (ne_of_lt hc), ite_eq_right (not_lt_of_ge (le_of_lt hc)),
      cayleyNegDef] using hy
  exact (mul_eq_zero.mp he).resolve_left
    (one_div_ne_zero (ne_of_gt (Real.sqrt_pos.mpr (neg_pos.mpr hc))))

end Model
section Classification

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] (C : TraceFreeChart n E)

omit [FiniteDimensional ℝ E] in
private theorem cubicParam_congr {f g : E → ℝ} {c : ℝ} (h : f =ᶠ[𝓝 0] g)
    (hc : CubicParam C g c) : CubicParam C f c := by
  intro U X Y hU hX hY
  rw [(h.iteratedFDeriv ℝ 3).eq_of_nhds]
  exact hc U X Y hU hX hY

/-- The local two-flat classification in dimension at least four. -/
theorem twoFlat_local_classification (hn : 4 ≤ n) (hC : ChartComplete C) {f : E → ℝ}
    (hsf : ∀ᶠ y in 𝓝 0, ContDiffAt ℝ ⊤ f y) (htf : TwoFlatGraph C f)
    (hN : Normalized f) : ∃! c : ℝ, f =ᶠ[𝓝 0] cayleyModelGraph C hC (by omega) c := by
  obtain ⟨c, hc, _⟩ := twoFlat_existsUnique_cubicParam C hn hsf htf hN
  refine ⟨c, twoFlat_germ_unique_of_cubicParam C hn hsf
    (cayleyModelGraph_smooth C hC (by omega) c) htf
    (cayleyModelGraph_twoFlat C hC (by omega) c) hN
    (cayleyModelGraph_normalized C hC (by omega) c) hc
    (cayleyModelGraph_cubicParam C hC (by omega) c), ?_⟩
  intro d hd
  exact cubicParam_unique C hn
    (cubicParam_congr C hd (cayleyModelGraph_cubicParam C hC (by omega) d)) hc

/-- The trace, real determinant pencil, and imaginary determinant pencil alternatives. -/
theorem twoFlat_local_trichotomy (hn : 4 ≤ n) (hC : ChartComplete C) {f : E → ℝ}
    (hsf : ∀ᶠ y in 𝓝 0, ContDiffAt ℝ ⊤ f y) (htf : TwoFlatGraph C f) (hN : Normalized f) :
    f =ᶠ[𝓝 0] 0 ∨
      (∃ c > 0, f =ᶠ[𝓝 0] cayleyModelGraph C hC (by omega) c ∧ ∀ᶠ y in 𝓝 0,
        (1 + Real.sqrt c • graphLift C f y).det =
          (1 - Real.sqrt c • graphLift C f y).det) ∨
      (∃ c > 0, f =ᶠ[𝓝 0] cayleyModelGraph C hC (by omega) (-c) ∧ ∀ᶠ y in 𝓝 0,
        ((1 + (Complex.I * (Real.sqrt c : ℂ)) •
          (graphLift C f y).map Complex.ofReal).det).im = 0) := by
  obtain ⟨c, he, _⟩ := twoFlat_local_classification C hn hC hsf htf hN
  rcases lt_trichotomy c 0 with hc | hc | hc
  · refine Or.inr (Or.inr ⟨-c, neg_pos.mpr hc, by simpa only [neg_neg] using he, ?_⟩)
    filter_upwards [he, cayleyModelGraph_solves_neg C hC (by omega) hc] with y hy hz
    simpa only [graphLift, hy] using hz
  · exact Or.inl (by simpa only [hc, cayleyModelGraph_zero] using he)
  · refine Or.inr (Or.inl ⟨c, hc, he, ?_⟩)
    filter_upwards [he, cayleyModelGraph_solves_pos C hC (by omega) hc] with y hy hz
    simpa only [graphLift, hy] using hz

/-- A normalized defining function with decomposable Hessian has a uniquely classified
implicit graph, including the explicit determinant trichotomy. -/
theorem definingFunction_local_classification (hn : 4 ≤ n) (hC : ChartComplete C)
    {F : Matrix (Fin n) (Fin n) ℝ → ℝ} (hF : ContDiffAt ℝ ⊤ F 0) (hF0 : F 0 = 0)
    (hDF : ∀ M, M.IsSymm → fderiv ℝ F 0 M = M.trace)
    (hD2 : ∀ X Y, IsTraceFreeSymm X → IsTraceFreeSymm Y →
      iteratedFDeriv ℝ 2 F 0 ![X, Y] = 0)
    (hdec : ∀ᶠ U in 𝓝 0, U.IsSymm → F U = 0 → ∃ G B S : Matrix (Fin n) (Fin n) ℝ,
      G.IsSymm ∧ B.IsSymm ∧ S.IsSymm ∧ G.trace ≠ 0 ∧
      (∀ M, M.IsSymm → fderiv ℝ F U M = (G * M).trace) ∧
      ∀ M N, M.IsSymm → N.IsSymm → iteratedFDeriv ℝ 2 F U ![M, N] =
        gaugeHessian G B M N + ricciHessian G S M N) :
    ∃ f : E → ℝ, (∀ᶠ y in 𝓝 0, ContDiffAt ℝ ⊤ f y) ∧ Normalized f ∧ TwoFlatGraph C f ∧
      (∀ᶠ y in 𝓝 0, F (graphLift C f y) = 0) ∧
      (∃! c : ℝ, f =ᶠ[𝓝 0] cayleyModelGraph C hC (by omega) c) ∧
      (f =ᶠ[𝓝 0] 0 ∨
        (∃ c > 0, f =ᶠ[𝓝 0] cayleyModelGraph C hC (by omega) c ∧ ∀ᶠ y in 𝓝 0,
          (1 + Real.sqrt c • graphLift C f y).det =
            (1 - Real.sqrt c • graphLift C f y).det) ∨
        (∃ c > 0, f =ᶠ[𝓝 0] cayleyModelGraph C hC (by omega) (-c) ∧ ∀ᶠ y in 𝓝 0,
          ((1 + (Complex.I * (Real.sqrt c : ℂ)) •
            (graphLift C f y).map Complex.ofReal).det).im = 0)) := by
  obtain ⟨f, hf0, hdf0, hsf, hz⟩ := exists_implicit_graph C hC (by omega) hF hF0 hDF
  have hN := normalized_of_definingFunction C hC (by omega)
    (hsf.self_of_nhds.of_le (by simp)) (hF.of_le (by simp)) hf0 hdf0 hz hDF hD2
  have ht : Tendsto (graphLift C f) (𝓝 0) (𝓝 0) := by
    simpa only [graphLift_zero C f hf0] using
      (contDiffAt_graphLift C hsf.self_of_nhds).continuousAt.tendsto
  have htf : TwoFlatGraph C f := by
    apply twoFlatGraph_of_definingFunction C hC (by omega) hF hsf hf0 hdf0 hz
    filter_upwards [ht.eventually hdec, hz] with y hy hzy
    exact hy (graphLift_isSymm C f y) hzy
  exact ⟨f, hsf, hN, htf, hz, twoFlat_local_classification C hn hC hsf htf hN,
    twoFlat_local_trichotomy C hn hC hsf htf hN⟩

end Classification

/-- The defining-function classification in the standard complete matrix coordinates. -/
theorem definingFunction_local_classification_standard {n : ℕ} (hn : 4 ≤ n)
    {F : Matrix (Fin n) (Fin n) ℝ → ℝ} (hF : ContDiffAt ℝ ⊤ F 0) (hF0 : F 0 = 0)
    (hDF : ∀ M, M.IsSymm → fderiv ℝ F 0 M = M.trace)
    (hD2 : ∀ X Y, IsTraceFreeSymm X → IsTraceFreeSymm Y →
      iteratedFDeriv ℝ 2 F 0 ![X, Y] = 0)
    (hdec : ∀ᶠ U in 𝓝 0, U.IsSymm → F U = 0 → ∃ G B S : Matrix (Fin n) (Fin n) ℝ,
      G.IsSymm ∧ B.IsSymm ∧ S.IsSymm ∧ G.trace ≠ 0 ∧
      (∀ M, M.IsSymm → fderiv ℝ F U M = (G * M).trace) ∧
      ∀ M N, M.IsSymm → N.IsSymm → iteratedFDeriv ℝ 2 F U ![M, N] =
        gaugeHessian G B M N + ricciHessian G S M N) :
    let C := standardTraceFreeChart n (by omega)
    let hC := standardTraceFreeChart_complete n (by omega)
    ∃ f : FKNAnalyticBridge.Vec ℝ (traceFreeDim n) → ℝ,
      (∀ᶠ y in 𝓝 0, ContDiffAt ℝ ⊤ f y) ∧ Normalized f ∧ TwoFlatGraph C f ∧
      (∀ᶠ y in 𝓝 0, F (graphLift C f y) = 0) ∧
      (∃! c : ℝ, f =ᶠ[𝓝 0] cayleyModelGraph C hC (by omega) c) ∧
      (f =ᶠ[𝓝 0] 0 ∨
        (∃ c > 0, f =ᶠ[𝓝 0] cayleyModelGraph C hC (by omega) c ∧ ∀ᶠ y in 𝓝 0,
          (1 + Real.sqrt c • graphLift C f y).det =
            (1 - Real.sqrt c • graphLift C f y).det) ∨
        (∃ c > 0, f =ᶠ[𝓝 0] cayleyModelGraph C hC (by omega) (-c) ∧ ∀ᶠ y in 𝓝 0,
          ((1 + (Complex.I * (Real.sqrt c : ℂ)) •
            (graphLift C f y).map Complex.ofReal).det).im = 0)) :=
  definingFunction_local_classification (standardTraceFreeChart n (by omega)) hn
    (standardTraceFreeChart_complete n (by omega)) hF hF0 hDF hD2 hdec

end IntegrableSystems.HeavenlyLattice.FKNCayleyClassification
