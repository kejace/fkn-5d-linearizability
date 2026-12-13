module

public import Mathlib
public import IntegrableSystems.HeavenlyLattice.FKNGraphCurvature
public import IntegrableSystems.HeavenlyLattice.FKNAnalyticBridge
public import IntegrableSystems.HeavenlyLattice.FKNCurvatureAndDiscriminant
public import IntegrableSystems.HeavenlyLattice.FKNThirdJetObstruction

public section

/-!
# An explicit analytic determinant-one solution

The potential is the sum of the Euclidean quadratic, `x₀³/6`, and
`x₁²/2 * ((1+x₀)⁻¹-1)`. Thus it is precisely
`x₀²/2 + x₀³/6 + x₁²/(2*(1+x₀)) + ∑ᵢ≥₂ xᵢ²/2` near zero.

* `potential_eq` identifies the potential with the requested rational expression.
* `potential_analyticAt` proves analyticity wherever `1+x₀ ≠ 0`.
* `potential_hessian` computes the actual second Frechet derivative, with active
  entries `1+x₀+x₁²/(1+x₀)³`, `-x₁/(1+x₀)²`, and `1/(1+x₀)`.
* `potential_third_zero` identifies the actual cubic jet with `witnessT`, using
  `hessian_metricFirst`. Together with `potential_hessian_zero`, this realizes
  precisely the prescribed identity Hessian and cubic jet (Astra L4/L7).
* `potential_determinantSolution` proves `det(D²u)=1` near zero by an actual block
  determinant calculation, without an existence premise (Astra L4/L7).
* `potential_nonflat` and `analytic_determinant_nonflat` prove non-Ricci curvature
  at zero for this explicit solution in EVERY dimension at least four. They
  compose the proved M5 sign/factor convention with the existing cubic
  obstruction, closing the local determinant-witness existence gap in L4/L7.

Remaining scope: this proves existence of one explicit determinant solution,
not general Cauchy–Kovalevskaya jet realization. General PDE curvature,
symplectic transport, and the global classification are also outside its scope.
-/

noncomputable section

namespace IntegrableSystems.HeavenlyLattice.FKNExplicitDetSolution

open scoped BigOperators Topology ContDiff Matrix.Norms.Elementwise
open Matrix Filter FKNAnalyticBridge FKNGraphCurvature

variable {m : ℕ}

/-- The explicit potential in dimension `2+m`, written using the Euclidean quadratic. -/
@[expose] def potential (m : ℕ) (x : Vec ℝ (2 + m)) : ℝ :=
  (∑ i, x i ^ 2 * (1 / 2)) + x 0 ^ 3 * (1 / 6) +
    x 1 ^ 2 * (1 / 2) * ((1 + x 0)⁻¹ - 1)

/-- The first directional derivative, as an explicit scalar expression. -/
@[expose] def firstFormula (x v : Vec ℝ (2 + m)) : ℝ :=
  (∑ i, x i * v i) + x 0 ^ 2 * (1 / 2) * v 0 +
    x 1 * v 1 * ((1 + x 0)⁻¹ - 1) -
    x 1 ^ 2 * (1 / 2) * ((1 + x 0)⁻¹) ^ 2 * v 0

/-- The Hessian, with the active two by two block and the remaining identity block. -/
@[expose] def hessianFormula (x : Vec ℝ (2 + m)) : Mat ℝ (2 + m) :=
  fun i j ↦ if i = 0 then
      if j = 0 then 1 + x 0 + x 1 ^ 2 * ((1 + x 0)⁻¹) ^ 3
      else if j = 1 then -x 1 * ((1 + x 0)⁻¹) ^ 2 else 0
    else if i = 1 then
      if j = 0 then -x 1 * ((1 + x 0)⁻¹) ^ 2
      else if j = 1 then (1 + x 0)⁻¹ else 0
    else if i = j then 1 else 0

/-- The explicit potential is exactly the rational expression with the remaining
coordinates contributing only independent Euclidean quadratics. -/
theorem potential_eq (x : Vec ℝ (2 + m)) :
    potential m x = x 0 ^ 2 / 2 + x 0 ^ 3 / 6 + x 1 ^ 2 / (2 * (1 + x 0)) +
      ∑ i : Fin m, x (Fin.natAdd 2 i) ^ 2 / 2 := by
  have h0 : Fin.castAdd m (0 : Fin 2) = (0 : Fin (2 + m)) := by
    apply Fin.ext
    rfl
  have h1 : Fin.castAdd m (1 : Fin 2) = (1 : Fin (2 + m)) := by
    apply Fin.ext
    simp [Nat.mod_eq_of_lt (show 1 < 2 + m by omega)]
  unfold potential
  rw [Fin.sum_univ_add, Fin.sum_univ_two, h0, h1]
  simp only [div_eq_mul_inv, _root_.mul_inv_rev, one_mul]
  ring

/-- Analyticity follows from polynomial operations and an inverse away from its pole. -/
theorem potential_analyticAt (x : Vec ℝ (2 + m)) (hx : 1 + x 0 ≠ 0) :
    AnalyticAt ℝ (potential m) x := by
  unfold potential
  have ha (i : Fin (2 + m)) : AnalyticAt ℝ (fun y : Vec ℝ (2 + m) ↦ y i) x :=
    (ContinuousLinearMap.proj i : Vec ℝ (2 + m) →L[ℝ] ℝ).analyticAt x
  exact ((Finset.analyticAt_fun_sum _ (fun i _ ↦ (ha i).pow 2 |>.mul
    analyticAt_const)).add ((ha 0).pow 3 |>.mul analyticAt_const)).add
    (((ha 1).pow 2 |>.mul analyticAt_const).mul
      ((analyticAt_const.add (ha 0)).inv hx |>.sub analyticAt_const))

/-- In particular the explicit potential is analytic at the origin. -/
theorem potential_analyticAt_zero (m : ℕ) : AnalyticAt ℝ (potential m) 0 :=
  potential_analyticAt 0 (by simp)

/-- The nonvanishing denominator holds on an actual neighborhood of the origin. -/
theorem eventually_denominator_ne_zero (m : ℕ) :
    ∀ᶠ x : Vec ℝ (2 + m) in 𝓝 0, 1 + x 0 ≠ 0 := by
  have hc : Continuous (fun x : Vec ℝ (2 + m) ↦ 1 + x 0) := by fun_prop
  exact hc.continuousAt.eventually_ne (by simp)

/-- The two by two determinant is exactly one away from the pole. -/
theorem active_block_det (x y : ℝ) (hx : 1 + x ≠ 0) :
    (1 + x + y ^ 2 * ((1 + x)⁻¹) ^ 3) * (1 + x)⁻¹ -
      (-y * ((1 + x)⁻¹) ^ 2) * (-y * ((1 + x)⁻¹) ^ 2) = 1 := by
  field_simp
  ring

/-- The displayed Hessian at zero is the identity. -/
theorem hessianFormula_zero (m : ℕ) : hessianFormula (0 : Vec ℝ (2 + m)) = 1 := by
  ext i j
  by_cases hi : i = 0 <;> by_cases hi' : i = 1 <;>
    by_cases hj : j = 0 <;> by_cases hj' : j = 1 <;>
    simp_all [hessianFormula, Matrix.one_apply, eq_comm]

/-- The formula really consists of the displayed active block and an identity block. -/
theorem hessianFormula_blocks (x : Vec ℝ (2 + m)) :
    (hessianFormula x).submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks
        !![1 + x 0 + x 1 ^ 2 * ((1 + x 0)⁻¹) ^ 3,
          -x 1 * ((1 + x 0)⁻¹) ^ 2;
          -x 1 * ((1 + x 0)⁻¹) ^ 2, (1 + x 0)⁻¹]
        (0 : Matrix (Fin 2) (Fin m) ℝ) 0 (1 : Mat ℝ m) := by
  have ht (i : Fin m) : 2 + i.val ≠ 1 := by omega
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · fin_cases i <;> fin_cases j <;>
      simp [hessianFormula, Fin.ext_iff, Nat.mod_eq_of_lt (show 1 < 2 + m by omega)]
  · fin_cases i <;> simp (disch := omega) [hessianFormula, Fin.ext_iff, ht,
      Nat.mod_eq_of_lt (show 1 < 2 + m by omega)]
  · fin_cases j <;> simp (disch := omega) [hessianFormula, Fin.ext_iff, ht,
      Nat.mod_eq_of_lt (show 1 < 2 + m by omega)]
  · simp (disch := omega) [hessianFormula, Fin.ext_iff, Matrix.one_apply, ht,
      Nat.mod_eq_of_lt (show 1 < 2 + m by omega)]

/-- Determinant one in every dimension `2+m`, computed from the actual block formula. -/
theorem hessianFormula_det (x : Vec ℝ (2 + m)) (hx : 1 + x 0 ≠ 0) :
    (hessianFormula x).det = 1 := by
  rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv (hessianFormula x),
    hessianFormula_blocks, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one,
    Matrix.det_fin_two]
  exact active_block_det (x 0) (x 1) hx

/-- A scalar inverse chain rule, evaluated in an arbitrary direction. -/
private theorem fderiv_inverse_apply {d : ℕ} (g : Vec ℝ d → ℝ) (x v : Vec ℝ d)
    (hg : DifferentiableAt ℝ g x) (hne : g x ≠ 0) :
    fderiv ℝ (fun y ↦ (g y)⁻¹) x v = -(g x)⁻¹ ^ 2 * fderiv ℝ g x v := by
  rw [show (fun y ↦ (g y)⁻¹) = Inv.inv ∘ g from rfl,
    fderiv_comp x (differentiableAt_inv hne) hg, fderiv_inv]
  simp [ContinuousLinearMap.comp_apply, pow_two]
  ring

/-- Evaluation of the derivative of a coordinate projection. -/
private theorem fderiv_coordinate {d : ℕ} (i : Fin d) (x v : Vec ℝ d) :
    fderiv ℝ (fun y : Vec ℝ d ↦ y i) x v = v i := by
  rw [(hasFDerivAt_apply i x).fderiv]
  rfl

/-- The finite Euclidean quadratic has its usual directional derivative. -/
theorem quadratic_fderiv (x v : Vec ℝ (2 + m)) :
    fderiv ℝ (fun y : Vec ℝ (2 + m) ↦ ∑ i, y i ^ 2 * (1 / 2 : ℝ)) x v =
      ∑ i, x i * v i := by
  simp (disch := fun_prop) only [fderiv_fun_sum, fderiv_fun_mul, fderiv_fun_pow,
    fderiv_coordinate, fderiv_const_apply, sum_apply,
    add_apply, smul_apply, smul_eq_mul,
    zero_apply]
  apply Finset.sum_congr rfl
  intro i _
  norm_num
  ring

/-- Actual first Frechet derivatives of the explicit rational potential. -/
theorem potential_fderiv (x v : Vec ℝ (2 + m)) (hx : 1 + x 0 ≠ 0) :
    fderiv ℝ (potential m) x v = firstFormula x v := by
  unfold potential firstFormula
  simp (disch := first | assumption | fun_prop (disch := assumption)) only
    [fderiv_fun_add, fderiv_fun_sub,
    fderiv_fun_mul, fderiv_fun_pow, fderiv_inverse_apply, fderiv_coordinate,
    fderiv_const_apply, add_apply, sub_apply,
    smul_apply, smul_eq_mul, zero_apply,
    quadratic_fderiv]
  norm_num
  ring

/-- Differentiating the explicit first derivative in a second coordinate direction. -/
theorem firstFormula_fderiv (x : Vec ℝ (2 + m)) (hx : 1 + x 0 ≠ 0)
    (i j : Fin (2 + m)) :
    fderiv ℝ (fun y ↦ firstFormula y (Pi.single j 1)) x (Pi.single i 1) =
      hessianFormula x i j := by
  have hdim : 2 + m ≠ 1 := by omega
  unfold firstFormula
  simp (disch := first | assumption | fun_prop (disch := assumption)) only
    [fderiv_fun_add, fderiv_fun_sub, fderiv_fun_sum, fderiv_fun_mul, fderiv_fun_pow,
      fderiv_inverse_apply, fderiv_coordinate, fderiv_const_apply, sum_apply,
      add_apply, sub_apply, smul_apply, smul_eq_mul, zero_apply]
  simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul]
  by_cases hi : i = 0 <;> by_cases hi' : i = 1 <;>
    by_cases hj : j = 0 <;> by_cases hj' : j = 1 <;>
    simp_all [hessianFormula, eq_comm] <;> field_simp

/-- The computed matrix is the actual second Frechet derivative of the potential. -/
theorem potential_hessian (x : Vec ℝ (2 + m)) (hx : 1 + x 0 ≠ 0) :
    solutionHessian (potential m) x = hessianFormula x := by
  have ha := potential_analyticAt x hx
  ext i j
  have he : (fun y ↦ iteratedFDeriv ℝ 1 (potential m) y ![Pi.single j 1])
      =ᶠ[𝓝 x] (fun y ↦ firstFormula y (Pi.single j 1)) := by
    have hn : ∀ᶠ y in 𝓝 x, 1 + y 0 ≠ 0 := by
      have hc : Continuous (fun y : Vec ℝ (2 + m) ↦ 1 + y 0) := by fun_prop
      exact hc.continuousAt.eventually_ne hx
    filter_upwards [hn] with y hy
    simpa [iteratedFDeriv_one_apply] using potential_fderiv y (Pi.single j 1) hy
  have hv : (Fin.cons (Pi.single i 1) ![Pi.single j 1] : Fin 2 → Vec ℝ (2 + m)) =
      ![Pi.single i 1, Pi.single j 1] := by
    ext k
    fin_cases k <;> rfl
  have hd := fderiv_evaluated_iteratedFDeriv ha 1 ![Pi.single j 1] (Pi.single i 1)
  rw [hv] at hd
  exact hd.symm.trans ((congrArg (fun L : Vec ℝ (2 + m) →L[ℝ] ℝ ↦
    L (Pi.single i 1)) he.fderiv_eq).trans (firstFormula_fderiv x hx i j))

/-- The Hessian formula holds throughout a neighborhood, as required for derivatives of it. -/
theorem potential_hessian_eventually (m : ℕ) :
    solutionHessian (potential m) =ᶠ[𝓝 0] hessianFormula := by
  filter_upwards [eventually_denominator_ne_zero m] with x hx
  exact potential_hessian x hx

/-- The actual Hessian of the explicit potential is the identity at zero. -/
theorem potential_hessian_zero (m : ℕ) : solutionHessian (potential m) 0 = 1 := by
  rw [potential_hessian 0 (by simp), hessianFormula_zero]

/-- The derivative of the upper left Hessian entry at zero. -/
private theorem block00_fderiv (v : Vec ℝ (2 + m)) :
    fderiv ℝ (fun y : Vec ℝ (2 + m) ↦
      1 + y 0 + y 1 ^ 2 * ((1 + y 0)⁻¹) ^ 3) 0 v = v 0 := by
  have hx : 1 + (0 : Vec ℝ (2 + m)) 0 ≠ 0 := by simp
  simp (disch := first | assumption | fun_prop (disch := assumption)) only
    [fderiv_fun_add, fderiv_fun_mul, fderiv_fun_pow, fderiv_inverse_apply,
      fderiv_coordinate, fderiv_const_apply, add_apply, smul_apply, smul_eq_mul, zero_apply]
  norm_num

/-- The derivative of either off-diagonal Hessian entry at zero. -/
private theorem block01_fderiv (v : Vec ℝ (2 + m)) :
    fderiv ℝ (fun y : Vec ℝ (2 + m) ↦ -y 1 * ((1 + y 0)⁻¹) ^ 2) 0 v = -v 1 := by
  have hx : 1 + (0 : Vec ℝ (2 + m)) 0 ≠ 0 := by simp
  simp (disch := first | assumption | fun_prop (disch := assumption)) only
    [fderiv_fun_mul, fderiv_fun_pow, fderiv_fun_neg, fderiv_inverse_apply,
      fderiv_fun_add, fderiv_coordinate, fderiv_const_apply, add_apply, smul_apply,
      neg_apply, smul_eq_mul, zero_apply]
  norm_num

/-- The derivative of the lower right active Hessian entry at zero. -/
private theorem block11_fderiv (v : Vec ℝ (2 + m)) :
    fderiv ℝ (fun y : Vec ℝ (2 + m) ↦ (1 + y 0)⁻¹) 0 v = -v 0 := by
  have hx : 1 + (0 : Vec ℝ (2 + m)) 0 ≠ 0 := by simp
  rw [fderiv_inverse_apply _ _ _ (by fun_prop) hx]
  simp [fderiv_coordinate]

/-- Differentiating the displayed Hessian gives the prescribed cubic at zero. -/
theorem hessianFormula_metricFirst_zero (m : ℕ) :
    metricFirst (hessianFormula (m := m)) 0 =
      FKNThirdJetObstruction.witnessT (K := ℝ) (2 + m) := by
  have hdim : 2 + m ≠ 1 := by omega
  have h0 (i : Fin (2 + m)) : i.val = 0 ↔ i = 0 := by
    simp only [Fin.ext_iff, Fin.val_zero]
  have h1 (i : Fin (2 + m)) : i.val = 1 ↔ i = 1 := by
    simp only [Fin.ext_iff, Fin.val_one',
      Nat.mod_eq_of_lt (show 1 < 2 + m by omega)]
  have h01 : (0 : Fin (2 + m)) ≠ 1 := by
    intro h
    have hv := (h1 0).mpr h
    norm_num only [Fin.val_zero] at hv
  have h10 := Ne.symm h01
  funext i j k
  simp only [FKNThirdJetObstruction.witnessT, h0, h1]
  clear h0 h1
  unfold metricFirst hessianFormula
  by_cases hi : i = 0 <;> by_cases hi' : i = 1 <;>
    by_cases hj : j = 0 <;> by_cases hj' : j = 1 <;>
    simp only [hi, hi', hj, hj', h01, h10, ite_true, ite_false]
  all_goals
    simp -failIfUnchanged only [block00_fderiv, block01_fderiv, block11_fderiv,
      fderiv_const_apply, zero_apply]
    split_ifs <;> simp_all [eq_comm]

/-- The physical third derivative is exactly the existing non-Ricci cubic witness.
The identification uses `hessian_metricFirst`, hence the actual third partials. -/
theorem potential_third_zero (m : ℕ) :
    solutionThird (potential m) 0 = FKNThirdJetObstruction.witnessT (K := ℝ) (2 + m) := by
  have he : metricFirst (solutionHessian (potential m)) 0 = solutionThird (potential m) 0 := by
    funext i j k
    exact hessian_metricFirst (potential_analyticAt_zero m) i j k
  rw [← he, metricFirst_congr (potential_hessian_eventually m), hessianFormula_metricFirst_zero]

/-- A real analytic solution germ of `det(D²u)=1`, obtained by a direct computation. -/
theorem potential_determinantSolution (m : ℕ) : DeterminantSolution (potential m) := by
  refine ⟨potential_analyticAt_zero m, ?_⟩
  filter_upwards [eventually_denominator_ne_zero m] with x hx
  rw [potential_hessian x hx]
  exact hessianFormula_det x hx

/-- The explicit solution has curvature outside the Ricci-type subspace at zero.
The sign and factor come from the already proved graph-curvature theorem. -/
theorem potential_nonflat (hn : 4 ≤ 2 + m) :
    ¬ ∃ S : Mat ℝ (2 + m), S.IsSymm ∧
      metricRiemann (determinantMetric (potential m)) 0 =
        FKNThirdJetObstruction.kulkarniNomizu 1 S := by
  have he : metricRiemann (determinantMetric (potential m)) 0 =
      FKNCurvatureAndDiscriminant.coordinateRiemann
        (FKNThirdJetObstruction.witnessT (2 + m)) (fun _ _ _ _ ↦ 0) := by
    rw [determinant_metricRiemann (potential_determinantSolution m)
      (potential_hessian_zero m), potential_third_zero]
    funext a b c d
    exact (FKNCurvatureAndDiscriminant.coordinateRiemann_hessian
      (FKNThirdJetObstruction.witnessT_symm (2 + m))
      (by intro a b c d; exact ⟨rfl, rfl, rfl⟩) a b c d).symm
  rw [he]
  exact FKNCurvatureAndDiscriminant.coordinateRiemann_witness_not_ricciType hn
    (by intro a b c d; exact ⟨rfl, rfl, rfl⟩)

/-- In every dimension at least four an explicit real analytic determinant-one
solution has identity Hessian and non-Ricci curvature at zero, without CK input. -/
theorem analytic_determinant_nonflat {n : ℕ} (hn : 4 ≤ n) :
    ∃ u : Vec ℝ n → ℝ, DeterminantSolution u ∧ solutionHessian u 0 = 1 ∧
      ¬ ∃ S : Mat ℝ n, S.IsSymm ∧ metricRiemann (determinantMetric u) 0 =
        FKNThirdJetObstruction.kulkarniNomizu 1 S := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ n by omega)
  exact ⟨potential m, potential_determinantSolution m, potential_hessian_zero m,
    potential_nonflat hn⟩

end IntegrableSystems.HeavenlyLattice.FKNExplicitDetSolution
