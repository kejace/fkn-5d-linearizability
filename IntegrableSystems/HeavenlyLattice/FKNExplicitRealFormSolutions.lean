module

public import IntegrableSystems.HeavenlyLattice.FKNRealOrbitClassification
public import IntegrableSystems.HeavenlyLattice.FKNExplicitDetSolution
public import IntegrableSystems.HeavenlyLattice.FKNRealFormsObstruction
import all IntegrableSystems.HeavenlyLattice.FKNRealDescent

public section

/-!
# Explicit real solutions and their symbol metrics

All potentials below are actual scalar functions. Their Hessians and metric
curvatures use Frechet derivatives, not prescribed formal jets. The positive
split potential is the existing rational determinant-one solution. Changing a
spectator quadratic changes the determinant to minus one without changing the
active cubic. The conjugate construction uses a harmonic cubic on two
positive-sign coordinates, with zero Hessian at the origin.

Symbol normalizations are stated explicitly: on the negative determinant level
we use the inverse of the negative adjugate. For a conjugate form the real
cofactor symbol is normalized by the nonzero determinant of its signature.
No general analytic existence principle is used by these constructions.
-/

noncomputable section

namespace IntegrableSystems.HeavenlyLattice.FKNExplicitRealFormSolutions

open scoped BigOperators Topology ContDiff Matrix.Norms.Elementwise
open Matrix Filter FKNAnalyticBridge FKNGraphCurvature FKNRealOrbitClassification
  FKNRealFormsObstruction FKNCurvatureAndDiscriminant FKNThirdJetObstruction

variable {n m : ℕ}

set_option backward.isDefEq.respectTransparency false

/-- The positive split orbit has an unconditional explicit non-Ricci solution. -/
theorem splitPos_analytic_nonflat (hn : 4 ≤ n) :
    ∃ u : Vec ℝ n → ℝ, DeterminantSolution u ∧ solutionHessian u 0 = 1 ∧
      ¬ ∃ S : Mat ℝ n, S.IsSymm ∧ metricRiemann (determinantMetric u) 0 =
        kulkarniNomizu 1 S :=
  FKNExplicitDetSolution.analytic_determinant_nonflat hn

/-- Coordinate projections have their usual directional derivatives. -/
theorem coordinate_fderiv (i : Fin n) (x v : Vec ℝ n) :
    fderiv ℝ (fun y : Vec ℝ n ↦ y i) x v = v i := by
  rw [(hasFDerivAt_apply i x).fderiv]
  rfl

/-- A useful scalar form of the second derivative convention. -/
theorem hessian_entry (u : Vec ℝ n → ℝ) (x : Vec ℝ n)
    (hu : AnalyticAt ℝ u x) (i j : Fin n) :
    solutionHessian u x i j =
      fderiv ℝ (fun y ↦ fderiv ℝ u y (Pi.single j 1)) x (Pi.single i 1) := by
  have h := fderiv_evaluated_iteratedFDeriv hu 1 ![Pi.single j 1] (Pi.single i 1)
  change fderiv ℝ (fun y ↦ iteratedFDeriv ℝ 1 u y ![Pi.single j 1]) x (Pi.single i 1) =
    solutionHessian u x i j at h
  simpa only [iteratedFDeriv_one_apply, Matrix.cons_val_zero] using h.symm

/-- Hessian of a single coordinate square. -/
theorem square_hessian (k : Fin n) (x : Vec ℝ n) :
    solutionHessian (fun y : Vec ℝ n ↦ y k ^ 2) x =
      diagonal (fun i ↦ if i = k then (2 : ℝ) else 0) := by
  have ha : AnalyticAt ℝ (fun y : Vec ℝ n ↦ y k ^ 2) x :=
    (ContinuousLinearMap.proj k : Vec ℝ n →L[ℝ] ℝ).analyticAt x |>.pow 2
  ext i j
  rw [hessian_entry _ _ ha]
  have he : (fun y : Vec ℝ n ↦ fderiv ℝ (fun z : Vec ℝ n ↦ z k ^ 2) y (Pi.single j 1)) =
      fun y ↦ 2 * y k * (Pi.single j 1 : Vec ℝ n) k := by
    funext y
    simp (disch := fun_prop) only [fderiv_fun_pow, coordinate_fderiv, smul_apply, smul_eq_mul]
    ring
  rw [he]
  simp (disch := fun_prop) only [fderiv_fun_mul, fderiv_const_apply, coordinate_fderiv, zero_apply,
    Pi.single_apply, diagonal_apply, smul_apply, smul_eq_mul, add_apply]
  split_ifs <;> simp_all

/-- Reflection of one spectator quadratic. -/
@[expose] def negativePotential (m : ℕ) (k : Fin (2 + m)) (x : Vec ℝ (2 + m)) : ℝ :=
  FKNExplicitDetSolution.potential m x - x k ^ 2

/-- The signature after changing the spectator quadratic. -/
@[expose] def reflectedSigns (k : Fin n) (i : Fin n) : ℝ := if i = k then -1 else 1

/-- The reflected diagonal is a genuine sign pattern. -/
theorem reflectedSigns_isSign (k : Fin n) : IsSignPattern (reflectedSigns k) := by
  intro i
  by_cases h : i = k <;> simp [reflectedSigns, h]

/-- Analyticity holds everywhere that the original rational potential is analytic. -/
theorem negativePotential_analyticAt (k : Fin (2 + m)) (x : Vec ℝ (2 + m))
    (hx : 1 + x 0 ≠ 0) : AnalyticAt ℝ (negativePotential m k) x := by
  exact (FKNExplicitDetSolution.potential_analyticAt x hx).sub
    ((ContinuousLinearMap.proj k : Vec ℝ (2 + m) →L[ℝ] ℝ).analyticAt x |>.pow 2)

/-- The negative potential's actual Hessian is obtained by a constant correction. -/
theorem negativePotential_hessian (k : Fin (2 + m)) (x : Vec ℝ (2 + m))
    (hx : 1 + x 0 ≠ 0) :
    solutionHessian (negativePotential m k) x =
      FKNExplicitDetSolution.hessianFormula x -
        diagonal (fun i ↦ if i = k then (2 : ℝ) else 0) := by
  rw [← FKNExplicitDetSolution.potential_hessian x hx, ← square_hessian k x]
  ext i j
  exact congrArg (fun L : Vec ℝ (2 + m) [×2]→L[ℝ] ℝ ↦
    L ![Pi.single i 1, Pi.single j 1])
    (iteratedFDeriv_sub_apply (FKNExplicitDetSolution.potential_analyticAt x hx).contDiffAt
      (((ContinuousLinearMap.proj k : Vec ℝ (2 + m) →L[ℝ] ℝ).analyticAt x).pow 2).contDiffAt)

/-- For a spectator coordinate the corrected Hessian is a column reflection. -/
theorem negativePotential_hessian_mul (k : Fin (2 + m)) (hk0 : k ≠ 0) (hk1 : k ≠ 1)
    (x : Vec ℝ (2 + m)) (hx : 1 + x 0 ≠ 0) :
    solutionHessian (negativePotential m k) x =
      FKNExplicitDetSolution.hessianFormula x * diagonal (reflectedSigns k) := by
  rw [negativePotential_hessian k x hx]
  ext i j
  simp only [Matrix.mul_diagonal, Matrix.sub_apply, diagonal_apply]
  by_cases hi : i = 0 <;> by_cases hi' : i = 1 <;>
    by_cases hj : j = 0 <;> by_cases hj' : j = 1 <;>
    by_cases hik : i = k <;> by_cases hjk : j = k <;>
    simp_all [FKNExplicitDetSolution.hessianFormula, reflectedSigns, eq_comm]
  norm_num

/-- Flipping one spectator changes the determinant from one to minus one. -/
theorem negativePotential_det (k : Fin (2 + m)) (hk0 : k ≠ 0) (hk1 : k ≠ 1)
    (x : Vec ℝ (2 + m)) (hx : 1 + x 0 ≠ 0) :
    (solutionHessian (negativePotential m k) x).det = -1 := by
  rw [negativePotential_hessian_mul k hk0 hk1 x hx, Matrix.det_mul,
    FKNExplicitDetSolution.hessianFormula_det x hx, one_mul, Matrix.det_diagonal]
  simp [reflectedSigns]

/-- The base Hessian is exactly the reflected identity diagonal. -/
theorem negativePotential_hessian_zero (k : Fin (2 + m)) (hk0 : k ≠ 0) (hk1 : k ≠ 1) :
    solutionHessian (negativePotential m k) 0 = diagonal (reflectedSigns k) := by
  rw [negativePotential_hessian_mul k hk0 hk1 0 (by simp),
    FKNExplicitDetSolution.hessianFormula_zero, Matrix.one_mul]

/-- At determinant minus one the inverse of the negative symbol is the Hessian. -/
theorem inverse_negative_adjugate (U : Mat ℝ n) (hU : U.det = -1) :
    (-U.adjugate)⁻¹ = U := by
  apply Matrix.inv_eq_left_inv
  rw [Matrix.mul_neg, Matrix.mul_adjugate, hU, neg_smul, one_smul, neg_neg]

/-- The normalized negative split metric. -/
@[expose] def negativeMetric (u : Vec ℝ n → ℝ) (x : Vec ℝ n) : Mat ℝ n :=
  (-(solutionHessian u x).adjugate)⁻¹

/-- The normalized negative split metric equals the actual Hessian near zero. -/
theorem negativeMetric_eventuallyEq (k : Fin (2 + m)) (hk0 : k ≠ 0) (hk1 : k ≠ 1) :
    negativeMetric (negativePotential m k) =ᶠ[𝓝 0]
      solutionHessian (negativePotential m k) := by
  filter_upwards [FKNExplicitDetSolution.eventually_denominator_ne_zero m] with x hx
  exact inverse_negative_adjugate _ (negativePotential_det k hk0 hk1 x hx)

/-- A sign diagonal is its own matrix inverse. -/
theorem signDiagonal_inv (ε : Fin n → ℝ) (hε : IsSignPattern ε) :
    (diagonal ε)⁻¹ = diagonal ε := by
  apply Matrix.inv_eq_left_inv
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  rcases hε i with hi | hi <;> simp [hi]

/-- The actual Hessian metric curvature for an arbitrary diagonal signature. -/
theorem metricRiemann_signed_hessian (u : Vec ℝ n → ℝ) (x : Vec ℝ n)
    (hu : AnalyticAt ℝ u x) (ε : Fin n → ℝ) (hε : IsSignPattern ε)
    (hU : solutionHessian u x = diagonal ε) :
    metricRiemann (solutionHessian u) x = fun a b c d ↦
      -(1 / 4 : ℝ) * signedHessianCurv ε (solutionThird u x) a b c d := by
  have hT : metricFirst (solutionHessian u) x = solutionThird u x := by
    funext a b c
    exact hessian_metricFirst hu a b c
  have hD : metricSecond (solutionHessian u) x = solutionFourth u x := by
    funext a b c d
    exact hessian_metricSecond hu a b c d
  funext a b c d
  simp only [metricRiemann, hT, hD, hU, signDiagonal_inv ε hε, diagonal_apply]
  rw [fourth_derivatives_cancel (solutionFourth_symmetric hu)]
  simp only [zero_div, zero_add, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  simp only [christoffelLower_hessian (solutionThird_symmetric hu)]
  unfold signedHessianCurv
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [symmetric3_cycle (solutionThird_symmetric hu) p b c,
    symmetric3_cycle (solutionThird_symmetric hu) p a d,
    symmetric3_cycle (solutionThird_symmetric hu) p b d,
    symmetric3_cycle (solutionThird_symmetric hu) p a c]
  ring

/-- A constant spectator correction leaves the physical cubic jet unchanged. -/
theorem negativePotential_third_zero (k : Fin (2 + m)) :
    solutionThird (negativePotential m k) 0 = witnessT (2 + m) := by
  have ha := negativePotential_analyticAt k 0 (by simp)
  have he : solutionHessian (negativePotential m k) =ᶠ[𝓝 0]
      (fun x ↦ FKNExplicitDetSolution.hessianFormula x -
        diagonal (fun i ↦ if i = k then (2 : ℝ) else 0)) := by
    filter_upwards [FKNExplicitDetSolution.eventually_denominator_ne_zero m] with x hx
    exact negativePotential_hessian k x hx
  have hT : metricFirst (solutionHessian (negativePotential m k)) 0 =
      solutionThird (negativePotential m k) 0 := by
    funext a b c
    exact hessian_metricFirst ha a b c
  rw [← hT, metricFirst_congr he, ← FKNExplicitDetSolution.hessianFormula_metricFirst_zero m]
  funext a b c
  unfold metricFirst
  simp only [Matrix.sub_apply]
  rw [fderiv_fun_sub (by
    unfold FKNExplicitDetSolution.hessianFormula
    split_ifs <;> fun_prop (disch := norm_num)) (differentiableAt_const _)]
  simp

/-- The standard cubic is the two-coordinate signed witness. -/
theorem witnessT_eq_signedCubic (m : ℕ) :
    witnessT (K := ℝ) (2 + m) = signedCubic (0 : Fin (2 + m)) 1 := by
  funext i j k
  simp only [witnessT, signedCubic, Fin.ext_iff, Fin.val_zero, Fin.val_one',
    Nat.mod_eq_of_lt (show 1 < 2 + m by omega)]

/-- Multiplying the signed curvature obstruction by minus one quarter preserves
its non-Ricci property, with the actual metric diagonal kept fixed. -/
theorem scaled_signedCubic_not_ricciType (ε : Fin n → ℝ) (hε : IsSignPattern ε)
    (a b c d : Fin n) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (he : ε a = ε b) :
    ¬ ∃ S : Mat ℝ n, (fun i j k l ↦ -(1 / 4 : ℝ) *
      signedHessianCurv ε (signedCubic a b) i j k l) = kulkarniNomizu (diagonal ε) S := by
  rintro ⟨S, hS⟩
  apply signedCubic_not_ricciType ε hε a b c d hab hac had hbc hbd hcd he
  refine ⟨(-4 : ℝ) • S, ?_⟩
  funext i j k l
  have hh := congrFun (congrFun (congrFun (congrFun hS i) j) k) l
  simp only [kulkarniNomizu, Matrix.smul_apply, smul_eq_mul] at hh ⊢
  linarith

/-- The negative split potential has non-Ricci curvature for its actual
normalized inverse-symbol metric, in every dimension at least four. -/
theorem negativePotential_nonflat (hn : 4 ≤ 2 + m) (k : Fin (2 + m))
    (hk0 : k ≠ 0) (hk1 : k ≠ 1) :
    ¬ ∃ S : Mat ℝ (2 + m), S.IsSymm ∧
      metricRiemann (negativeMetric (negativePotential m k)) 0 =
        kulkarniNomizu (diagonal (reflectedSigns k)) S := by
  rw [metricRiemann_congr (negativeMetric_eventuallyEq k hk0 hk1),
    metricRiemann_signed_hessian _ _ (negativePotential_analyticAt k 0 (by simp))
      _ (reflectedSigns_isSign k) (negativePotential_hessian_zero k hk0 hk1),
    negativePotential_third_zero, witnessT_eq_signedCubic]
  rintro ⟨S, _, hS⟩
  apply scaled_signedCubic_not_ricciType (reflectedSigns k) (reflectedSigns_isSign k)
    (0 : Fin (2 + m)) 1 ⟨2, by omega⟩ ⟨3, by omega⟩
    (by norm_num [Fin.ext_iff, Fin.val_one', Nat.mod_eq_of_lt (show 1 < 2 + m by omega)])
    (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
    (by norm_num [Fin.ext_iff, Fin.val_one', Nat.mod_eq_of_lt (show 1 < 2 + m by omega)])
    (by norm_num [Fin.ext_iff, Fin.val_one', Nat.mod_eq_of_lt (show 1 < 2 + m by omega)])
    (by simp [Fin.ext_iff]) ?_ ⟨S, hS⟩
  simp [reflectedSigns, Ne.symm hk0, Ne.symm hk1]

/-- The negative split level has an unconditional analytic non-Ricci solution.
This works in odd dimensions too, though its orbit index is needed only in
even dimensions. The flipped coordinate is the last spectator coordinate. -/
theorem splitNeg_analytic_nonflat (hn : 4 ≤ n) :
    ∃ u : Vec ℝ n → ℝ, AnalyticAt ℝ u 0 ∧
      (∀ᶠ x in 𝓝 0, (solutionHessian u x).det = -1) ∧
      solutionHessian u 0 = diagonal (reflectedSigns ⟨n - 1, by omega⟩) ∧
      (negativeMetric u =ᶠ[𝓝 0] solutionHessian u) ∧
      ¬ ∃ S : Mat ℝ n, S.IsSymm ∧ metricRiemann (negativeMetric u) 0 =
        kulkarniNomizu (solutionHessian u 0) S := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ n by omega)
  let k : Fin (2 + m) := ⟨2 + m - 1, by omega⟩
  have hk0 : k ≠ 0 := by simp only [k, ne_eq, Fin.ext_iff, Fin.val_zero]; omega
  have hk1 : k ≠ 1 := by
    simp only [k, ne_eq, Fin.ext_iff, Fin.val_one',
      Nat.mod_eq_of_lt (show 1 < 2 + m by omega)]
    omega
  refine ⟨negativePotential m k, negativePotential_analyticAt k 0 (by simp), ?_,
    negativePotential_hessian_zero k hk0 hk1, negativeMetric_eventuallyEq k hk0 hk1, ?_⟩
  · filter_upwards [FKNExplicitDetSolution.eventually_denominator_ne_zero m] with x hx
    exact negativePotential_det k hk0 hk1 x hx
  · rw [negativePotential_hessian_zero k hk0 hk1]
    exact negativePotential_nonflat hn k hk0 hk1

/-- First of the final two coordinates, which are positive in every canonical
signature with `q ≤ n/2` and `n ≥ 4`. -/
@[expose] def activeA (m : ℕ) : Fin (m + 2) := ⟨m, by omega⟩

/-- Second of the final two positive coordinates. -/
@[expose] def activeB (m : ℕ) : Fin (m + 2) := ⟨m + 1, by omega⟩

/-- A harmonic cubic, with all spectator coordinates absent. -/
@[expose] def conjugatePotential (m : ℕ) (x : Vec ℝ (m + 2)) : ℝ :=
  x (activeA m) ^ 3 * (1 / 6) - x (activeA m) * x (activeB m) ^ 2 * (1 / 2)

/-- The explicit trace-free active Hessian block. -/
@[expose] def conjugateHessian (x : Vec ℝ (m + 2)) : Mat ℝ (m + 2) :=
  fun i j ↦ if i = activeA m then
      if j = activeA m then x (activeA m) else if j = activeB m then -x (activeB m) else 0
    else if i = activeB m then
      if j = activeA m then -x (activeB m) else if j = activeB m then -x (activeA m) else 0
    else 0

/-- The cubic is analytic everywhere, including at its zero-Hessian base point. -/
theorem conjugatePotential_analyticAt (x : Vec ℝ (m + 2)) :
    AnalyticAt ℝ (conjugatePotential m) x := by
  have ha (i : Fin (m + 2)) :=
    (ContinuousLinearMap.proj i : Vec ℝ (m + 2) →L[ℝ] ℝ).analyticAt x
  exact ((ha _).pow 3 |>.mul analyticAt_const).sub
    (((ha _).mul ((ha _).pow 2)).mul analyticAt_const)

/-- The displayed active block is the actual Hessian of the polynomial. -/
theorem conjugatePotential_hessian (x : Vec ℝ (m + 2)) :
    solutionHessian (conjugatePotential m) x = conjugateHessian x := by
  ext i j
  rw [hessian_entry _ _ (conjugatePotential_analyticAt x)]
  unfold conjugatePotential
  simp (disch := fun_prop) only [fderiv_fun_sub, fderiv_fun_mul,
    fderiv_fun_pow, coordinate_fderiv, fderiv_const_apply, sub_apply, add_apply,
    smul_apply, smul_eq_mul, zero_apply]
  simp (disch := fun_prop) only [fderiv_fun_add, fderiv_fun_mul,
    fderiv_fun_pow, coordinate_fderiv, fderiv_const_apply, add_apply,
    smul_apply, smul_eq_mul, zero_apply]
  have hab : activeA m ≠ activeB m := by simp [activeA, activeB, Fin.ext_iff]
  by_cases hi : i = activeA m <;> by_cases hi' : i = activeB m <;>
    by_cases hj : j = activeA m <;> by_cases hj' : j = activeB m <;>
    simp_all [conjugateHessian, eq_comm]
  all_goals
    simp (disch := fun_prop) [fderiv_fun_mul, fderiv_fun_pow, coordinate_fderiv,
      Pi.single_apply, eq_comm, *]
  all_goals ring

/-- The solution passes through the zero matrix. -/
theorem conjugatePotential_hessian_zero (m : ℕ) :
    solutionHessian (conjugatePotential m) 0 = 0 := by
  rw [conjugatePotential_hessian]
  ext i j
  simp [conjugateHessian]

/-- The complex matrix whose imaginary determinant defines the equation. -/
@[expose] def conjugateMatrix (m q : ℕ) (x : Vec ℝ (m + 2)) : Mat ℂ (m + 2) :=
  (FKNRealDescent.sigMatrix (m + 2) q).map Complex.ofReal +
    Complex.I • (conjugateHessian x).map Complex.ofReal

/-- Spectator block followed by the explicit two-dimensional active block. -/
theorem conjugateMatrix_blocks (q : ℕ) (hq : q ≤ m) (x : Vec ℝ (m + 2)) :
    (conjugateMatrix m q x).submatrix finSumFinEquiv finSumFinEquiv =
      fromBlocks ((FKNRealDescent.sigMatrix m q).map Complex.ofReal)
        (0 : Matrix (Fin m) (Fin 2) ℂ) 0
        !![1 + Complex.I * (x (activeA m) : ℂ), -Complex.I * (x (activeB m) : ℂ);
          -Complex.I * (x (activeB m) : ℂ), 1 - Complex.I * (x (activeA m) : ℂ)] := by
  have hs (i : Fin m) :
      i.val ≠ m ∧ i.val ≠ m + 1 ∧ m ≠ i.val ∧ m + 1 ≠ i.val := by omega
  have hq' : ¬m < q ∧ ¬m + 1 < q := by omega
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · simp [conjugateMatrix, conjugateHessian, FKNRealDescent.sigMatrix,
      activeA, activeB, Matrix.diagonal_apply, Fin.ext_iff, hs]
  · fin_cases j <;> simp [conjugateMatrix, conjugateHessian, FKNRealDescent.sigMatrix,
      activeA, activeB, Fin.ext_iff, hs]
  · fin_cases i <;> simp [conjugateMatrix, conjugateHessian, FKNRealDescent.sigMatrix,
      activeA, activeB, Fin.ext_iff, hs]
  · fin_cases i <;> fin_cases j <;> simp [conjugateMatrix, conjugateHessian,
      FKNRealDescent.sigMatrix, activeA, activeB, Fin.ext_iff, hq', sub_eq_add_neg]

/-- The complete determinant is real and never vanishes; its active factor is
`1+a²+b²`, so no shifted base point or rational potential is needed. -/
theorem conjugateMatrix_det (q : ℕ) (hq : q ≤ m) (x : Vec ℝ (m + 2)) :
    (conjugateMatrix m q x).det = ((FKNRealDescent.sigMatrix m q).det : ℂ) *
      ((1 + x (activeA m) ^ 2 + x (activeB m) ^ 2 : ℝ) : ℂ) := by
  rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv (conjugateMatrix m q x),
    conjugateMatrix_blocks q hq, Matrix.det_fromBlocks_zero₂₁]
  have hd := Complex.ofRealHom.map_det (FKNRealDescent.sigMatrix m q)
  change ((FKNRealDescent.sigMatrix m q).det : ℂ) =
    ((FKNRealDescent.sigMatrix m q).map Complex.ofReal).det at hd
  rw [← hd, Matrix.det_fin_two]
  congr 1
  apply Complex.ext <;>
    norm_num [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, pow_two]

/-- The cubic solves the exact canonical conjugate equation everywhere. -/
theorem conjugatePotential_solution (q : ℕ) (hq : q ≤ m) (x : Vec ℝ (m + 2)) :
    FKNRealDescent.conjForm (m + 2) q (solutionHessian (conjugatePotential m) x) = 0 := by
  rw [conjugatePotential_hessian]
  change (conjugateMatrix m q x).det.im = 0
  rw [conjugateMatrix_det q hq, ← Complex.ofReal_mul, Complex.ofReal_im]


/-- Exact variation in a single matrix entry identifies the symbol with the
real cofactor matrix. This calculation is before restriction to symmetric
matrices, so off-diagonal differentiation carries no hidden factor of two. -/
theorem conjForm_updateRow (n q : ℕ) (U : Mat ℝ n) (i j : Fin n) (t : ℝ) :
    FKNRealDescent.conjForm n q (U.updateRow i (U i + t • Pi.single j 1)) =
      FKNRealDescent.conjForm n q U + t *
        (((FKNRealDescent.sigMatrix n q).map Complex.ofReal +
          Complex.I • U.map Complex.ofReal).adjugate j i).re := by
  let A := (FKNRealDescent.sigMatrix n q).map Complex.ofReal + Complex.I • U.map Complex.ofReal
  have he : (FKNRealDescent.sigMatrix n q).map Complex.ofReal +
      Complex.I • (U.updateRow i (U i + t • Pi.single j 1)).map Complex.ofReal =
        A.updateRow i (A i + (Complex.I * (t : ℂ)) • Pi.single j 1) := by
    ext r c
    by_cases hr : r = i <;> by_cases hc : c = j <;>
      simp [A, Matrix.updateRow_apply, hr, hc, Complex.ofReal_add, smul_eq_mul]
    ring
  unfold FKNRealDescent.conjForm
  rw [he, Matrix.det_updateRow_add, Matrix.updateRow_eq_self,
    Matrix.det_updateRow_smul, ← Matrix.adjugate_apply]
  simp [A, Complex.add_im, Complex.mul_im]

/-- The real cofactor coefficient is the actual derivative of `conjForm`
along a matrix entry, evaluated at the original matrix. -/
theorem conjForm_entry_deriv (n q : ℕ) (U : Mat ℝ n) (i j : Fin n) :
    deriv (fun t : ℝ ↦ FKNRealDescent.conjForm n q
      (U.updateRow i (U i + t • Pi.single j 1))) 0 =
      (((FKNRealDescent.sigMatrix n q).map Complex.ofReal +
        Complex.I • U.map Complex.ofReal).adjugate j i).re := by
  simp_rw [conjForm_updateRow]
  simp

/-- Adjugate as determinant times inverse, for nonsingular complex matrices. -/
theorem adjugate_eq_det_smul_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : A.det ≠ 0) :
    A.adjugate = A.det • A⁻¹ := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv, smul_smul, mul_inv_cancel₀ hA, one_smul]

/-- Adjugate of a block diagonal matrix with nonsingular blocks. -/
theorem adjugate_block_diagonal (A : Mat ℂ m) (B : Mat ℂ 2)
    (hA : A.det ≠ 0) (hB : B.det ≠ 0) :
    (fromBlocks A (0 : Matrix (Fin m) (Fin 2) ℂ) 0 B).adjugate =
      fromBlocks (B.det • A.adjugate) 0 0 (A.det • B.adjugate) := by
  have huA : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hA)
  have huB : IsUnit B := (Matrix.isUnit_iff_isUnit_det B).mpr (isUnit_iff_ne_zero.mpr hB)
  rw [adjugate_eq_det_smul_inv
    (fromBlocks A (0 : Matrix (Fin m) (Fin 2) ℂ) 0 B) (by
      rw [Matrix.det_fromBlocks_zero₂₁]; exact mul_ne_zero hA hB),
    Matrix.inv_fromBlocks_zero₂₁_of_isUnit_iff A 0 B (iff_of_true huA huB),
    Matrix.det_fromBlocks_zero₂₁, Matrix.inv_def A, Matrix.inv_def B]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv] <;> field_simp [hA, hB]

/-- The square radius which controls both the symbol and the metric. -/
@[expose] def radius (x : Vec ℝ (m + 2)) : ℝ :=
  1 + x (activeA m) ^ 2 + x (activeB m) ^ 2

/-- The radius is strictly positive globally. -/
theorem radius_pos (x : Vec ℝ (m + 2)) : 0 < radius x := by
  unfold radius
  positivity

/-- The cofactor symbol for `conjForm`, normalized by a fixed nonzero real
constant. This is a constant change of defining section. -/
@[expose] def conjugateSymbol (m q : ℕ) (x : Vec ℝ (m + 2)) : Mat ℝ (m + 2) :=
  (FKNRealDescent.sigMatrix m q).det⁻¹ •
    (conjugateMatrix m q x).adjugate.map Complex.re

/-- The computed symbol entries are actual matrix-entry derivatives of the
canonical equation, multiplied by one fixed nonzero real normalization. -/
theorem conjugateSymbol_entry_deriv (q : ℕ) (x : Vec ℝ (m + 2)) (i j : Fin (m + 2)) :
    conjugateSymbol m q x i j = (FKNRealDescent.sigMatrix m q).det⁻¹ *
      deriv (fun t : ℝ ↦ FKNRealDescent.conjForm (m + 2) q
        ((solutionHessian (conjugatePotential m) x).updateRow j
          (solutionHessian (conjugatePotential m) x j + t • Pi.single i 1))) 0 := by
  rw [conjForm_entry_deriv, conjugatePotential_hessian]
  rfl

/-- The explicit diagonal entries of the normalized cofactor symbol. -/
@[expose] def conjugateSymbolDiagonal (q : ℕ) (x : Vec ℝ (m + 2)) (i : Fin (m + 2)) : ℝ :=
  if i.val < m then (if i.val < q then -1 else 1) * radius x else 1

/-- Entry form of the canonical signature, without unfolding its determinant. -/
theorem sigMatrix_entry (n q : ℕ) (i j : Fin n) :
    FKNRealDescent.sigMatrix n q i j = if i = j then (if i.val < q then -1 else 1) else 0 := by
  simp only [FKNRealDescent.sigMatrix, Matrix.diagonal_apply]

/-- The conjugate cofactor symbol is diagonal on the entire polynomial solution. -/
theorem conjugateSymbol_eq (q : ℕ) (hq : q ≤ m) (x : Vec ℝ (m + 2)) :
    conjugateSymbol m q x = diagonal (conjugateSymbolDiagonal q x) := by
  let D := (FKNRealDescent.sigMatrix m q).map Complex.ofReal
  let B : Mat ℂ 2 :=
    !![1 + Complex.I * (x (activeA m) : ℂ), -Complex.I * (x (activeB m) : ℂ);
      -Complex.I * (x (activeB m) : ℂ), 1 - Complex.I * (x (activeA m) : ℂ)]
  have hd : D.det = ((FKNRealDescent.sigMatrix m q).det : ℂ) := by
    exact (Complex.ofRealHom.map_det _).symm
  have hd0 : (FKNRealDescent.sigMatrix m q).det ≠ 0 := FKNRealDescent.sigMatrix_det_ne_zero m q
  have hD0 : D.det ≠ 0 := hd ▸ Complex.ofReal_ne_zero.mpr hd0
  have hB : B.det = (radius x : ℂ) := by
    rw [Matrix.det_fin_two]
    apply Complex.ext <;>
      norm_num [B, radius, Complex.mul_re, Complex.mul_im, Complex.sub_re,
        Complex.sub_im, pow_two]
  have hB0 : B.det ≠ 0 := hB ▸ Complex.ofReal_ne_zero.mpr (ne_of_gt (radius_pos x))
  have hDs : D * D = 1 := by
    change (FKNRealDescent.sigMatrix m q).map Complex.ofRealHom *
      (FKNRealDescent.sigMatrix m q).map Complex.ofRealHom = 1
    rw [← Matrix.map_mul, FKNRealDescent.sigMatrix_sq_eq_one]
    simp
  have hDa : D.adjugate = D.det • D := by
    have hh := congrArg (fun M ↦ M * D) (Matrix.adjugate_mul D)
    simpa only [Matrix.mul_assoc, hDs, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul] using hh
  have he : (conjugateMatrix m q x).adjugate.submatrix finSumFinEquiv finSumFinEquiv =
      fromBlocks (B.det • D.adjugate) 0 0 (D.det • B.adjugate) := by
    rw [← Matrix.adjugate_submatrix_equiv_self, conjugateMatrix_blocks q hq]
    exact adjugate_block_diagonal D B hD0 hB0
  rw [hDa, hd, hB, Matrix.adjugate_fin_two_of] at he
  ext i j
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  change (FKNRealDescent.sigMatrix m q).det⁻¹ *
    (((conjugateMatrix m q x).adjugate.submatrix finSumFinEquiv finSumFinEquiv) i j).re = _
  rw [he]
  rcases i with i | i <;> rcases j with j | j
  · by_cases hij : i = j
    · subst j
      simp [conjugateSymbolDiagonal, D, sigMatrix_entry, i.isLt,
        Complex.mul_re, Complex.mul_im]
      split_ifs <;> field_simp [hd0]
    · have hijv : i.val ≠ j.val := by exact fun h ↦ hij (Fin.ext h)
      simp [D, sigMatrix_entry, Fin.ext_iff, hijv]
  · have hi0 : i.val ≠ m := by omega
    have hi1 : i.val ≠ m + 1 := by omega
    fin_cases j <;> simp [Fin.ext_iff, hi0, hi1]
  · have hj0 : j.val ≠ m := by omega
    have hj1 : j.val ≠ m + 1 := by omega
    fin_cases i <;> simp [Fin.ext_iff, Ne.symm hj0, Ne.symm hj1]
  · fin_cases i <;> fin_cases j <;>
      simp [conjugateSymbolDiagonal, Fin.ext_iff, Complex.mul_re, Complex.mul_im, hd0]

/-- The normalized inverse-symbol metric on the conjugate solution. -/
@[expose] def conjugateMetric (m q : ℕ) (x : Vec ℝ (m + 2)) : Mat ℝ (m + 2) :=
  (conjugateSymbol m q x)⁻¹

/-- A closed formula for that inverse metric. -/
@[expose] def conjugateMetricFormula (q : ℕ) (x : Vec ℝ (m + 2)) : Mat ℝ (m + 2) :=
  diagonal (fun i ↦ if i.val < m then (if i.val < q then -1 else 1) * (radius x)⁻¹ else 1)

/-- The inverse-symbol metric is the displayed rational diagonal everywhere. -/
theorem conjugateMetric_eq (q : ℕ) (hq : q ≤ m) (x : Vec ℝ (m + 2)) :
    conjugateMetric m q x = conjugateMetricFormula q x := by
  rw [conjugateMetric, conjugateSymbol_eq q hq]
  apply Matrix.inv_eq_left_inv
  rw [conjugateMetricFormula, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst j
    have hr : radius x ≠ 0 := ne_of_gt (radius_pos x)
    by_cases hi : i.val < m <;> by_cases hq' : i.val < q <;>
      simp [conjugateSymbolDiagonal, hi, hq', hr]
  · simp [hij]

/-- The metric at the base point is precisely the canonical signature. -/
theorem conjugateMetric_zero (q : ℕ) (hq : q ≤ m) :
    conjugateMetric m q 0 = FKNRealDescent.sigMatrix (m + 2) q := by
  rw [conjugateMetric_eq q hq]
  ext i j
  by_cases hi : i.val < m
  · simp [conjugateMetricFormula, FKNRealDescent.sigMatrix, Matrix.diagonal_apply, radius, hi]
  · have hiq : ¬i.val < q := by omega
    simp [conjugateMetricFormula, FKNRealDescent.sigMatrix, Matrix.diagonal_apply, radius, hi, hiq]

/-- The base metric is nondegenerate in every canonical signature. -/
theorem conjugateMetric_nondegenerate (q : ℕ) (hq : q ≤ m) :
    (conjugateMetric m q 0).det ≠ 0 := by
  rw [conjugateMetric_zero q hq]
  exact FKNRealDescent.sigMatrix_det_ne_zero _ _

/-- Directional inverse rule used in the rational metric calculation. -/
theorem inverse_fderiv (f : Vec ℝ n → ℝ) (x v : Vec ℝ n)
    (hf : DifferentiableAt ℝ f x) (hne : f x ≠ 0) :
    fderiv ℝ (fun y ↦ (f y)⁻¹) x v = -(f x)⁻¹ ^ 2 * fderiv ℝ f x v := by
  rw [show (fun y ↦ (f y)⁻¹) = Inv.inv ∘ f from rfl,
    fderiv_comp x (differentiableAt_inv hne) hf, fderiv_inv]
  simp [ContinuousLinearMap.comp_apply, pow_two]
  ring

/-- Both the positive radius and its reciprocal are analytic everywhere. -/
theorem reciprocalRadius_analyticAt (x : Vec ℝ (m + 2)) :
    AnalyticAt ℝ (fun y : Vec ℝ (m + 2) ↦ (radius y)⁻¹) x := by
  have hp (k : Fin (m + 2)) :=
    (ContinuousLinearMap.proj k : Vec ℝ (m + 2) →L[ℝ] ℝ).analyticAt x
  exact ((analyticAt_const.add ((hp _).pow 2)).add ((hp _).pow 2)).inv
    (ne_of_gt (radius_pos x))

/-- First derivative of the reciprocal radius in an arbitrary direction. -/
theorem reciprocalRadius_fderiv (x v : Vec ℝ (m + 2)) :
    fderiv ℝ (fun y : Vec ℝ (m + 2) ↦ (radius y)⁻¹) x v =
      -(radius x)⁻¹ ^ 2 * (2 * x (activeA m) * v (activeA m) +
        2 * x (activeB m) * v (activeB m)) := by
  rw [inverse_fderiv _ _ _ (by unfold radius; fun_prop) (ne_of_gt (radius_pos x))]
  congr 1
  unfold radius
  simp (disch := fun_prop) only [fderiv_fun_add, fderiv_fun_pow, fderiv_const_apply,
    coordinate_fderiv, zero_apply, add_apply, smul_apply, smul_eq_mul]
  ring

/-- The reciprocal radius has zero gradient at the origin. -/
theorem reciprocalRadius_first_zero (v : Vec ℝ (m + 2)) :
    fderiv ℝ (fun y : Vec ℝ (m + 2) ↦ (radius y)⁻¹) 0 v = 0 := by
  rw [reciprocalRadius_fderiv]
  simp

/-- Its true second derivative at zero is minus twice the active Euclidean form. -/
theorem reciprocalRadius_second_zero (i j : Fin (m + 2)) :
    iteratedFDeriv ℝ 2 (fun y : Vec ℝ (m + 2) ↦ (radius y)⁻¹) 0
      ![Pi.single i 1, Pi.single j 1] =
      -2 * ((Pi.single i 1 : Vec ℝ (m + 2)) (activeA m) *
        (Pi.single j 1 : Vec ℝ (m + 2)) (activeA m) +
        (Pi.single i 1 : Vec ℝ (m + 2)) (activeB m) *
        (Pi.single j 1 : Vec ℝ (m + 2)) (activeB m)) := by
  have ha := reciprocalRadius_analyticAt (0 : Vec ℝ (m + 2))
  have hi := ha.differentiableAt
  have hr : DifferentiableAt ℝ (radius (m := m)) 0 := by unfold radius; fun_prop
  change solutionHessian (fun y : Vec ℝ (m + 2) ↦ (radius y)⁻¹) 0 i j = _
  rw [hessian_entry _ _ ha]
  simp_rw [reciprocalRadius_fderiv]
  simp (disch := fun_prop) only
    [fderiv_fun_mul, fderiv_fun_neg, fderiv_fun_pow,
      fderiv_fun_add, fderiv_const_apply, coordinate_fderiv, add_apply, neg_apply,
      smul_apply, smul_eq_mul, zero_apply]
  norm_num [radius]
  ring

/-- The full first metric derivative vanishes at the zero-Hessian base point. -/
theorem conjugateMetric_first_zero (q : ℕ) (hq : q ≤ m) :
    metricFirst (conjugateMetric m q) 0 = 0 := by
  rw [show conjugateMetric m q = conjugateMetricFormula q from
    funext (conjugateMetric_eq q hq)]
  funext a b c
  simp only [metricFirst, conjugateMetricFormula, diagonal_apply]
  split_ifs <;> simp [fderiv_fun_neg, reciprocalRadius_first_zero]

/-- The complete second metric derivative at zero, computed from the actual metric. -/
theorem conjugateMetric_second_zero (q : ℕ) (hq : q ≤ m) (a b c d : Fin (m + 2)) :
    metricSecond (conjugateMetric m q) 0 a b c d =
      if a = b ∧ a.val < m then (if a.val < q then -1 else 1) *
        (-2 * ((Pi.single c 1 : Vec ℝ (m + 2)) (activeA m) *
          (Pi.single d 1 : Vec ℝ (m + 2)) (activeA m) +
          (Pi.single c 1 : Vec ℝ (m + 2)) (activeB m) *
          (Pi.single d 1 : Vec ℝ (m + 2)) (activeB m))) else 0 := by
  rw [show conjugateMetric m q = conjugateMetricFormula q from
    funext (conjugateMetric_eq q hq)]
  by_cases hab : a = b
  · subst b
    simp only [metricSecond, conjugateMetricFormula, Matrix.diagonal_apply_eq, true_and]
    split_ifs <;> simp [reciprocalRadius_second_zero,
      ← Pi.neg_def, iteratedFDeriv_neg_apply,
      iteratedFDeriv_const_of_ne (by decide : 2 ≠ 0)]
  · simp [metricSecond, conjugateMetricFormula, hab,
      iteratedFDeriv_const_of_ne (by decide : 2 ≠ 0)]

/-- At this base point the Christoffel contribution vanishes, leaving precisely
the second-derivative part of the actual coordinate curvature. -/
theorem conjugateMetric_riemann (q : ℕ) (hq : q ≤ m) (a b c d : Fin (m + 2)) :
    metricRiemann (conjugateMetric m q) 0 a b c d =
      (metricSecond (conjugateMetric m q) 0 a d b c +
        metricSecond (conjugateMetric m q) 0 b c a d -
        metricSecond (conjugateMetric m q) 0 a c b d -
        metricSecond (conjugateMetric m q) 0 b d a c) / 2 := by
  simp [metricRiemann, conjugateMetric_first_zero q hq, christoffelLower]

/-- The explicit conjugate solution has non-Ricci curvature at zero. Two active
and two spectator directions violate signed sectional balance. -/
theorem conjugatePotential_nonflat (hm : 2 ≤ m) (q : ℕ) (hq : q ≤ m) :
    ¬ ∃ S : Mat ℝ (m + 2), S.IsSymm ∧
      metricRiemann (conjugateMetric m q) 0 =
        kulkarniNomizu (conjugateMetric m q 0) S := by
  rintro ⟨S, _, hS⟩
  rw [conjugateMetric_zero q hq] at hS
  let ε := FKNSignatureOrdering.standardSigns (m + 2) q
  have hε : IsSignPattern ε := FKNSignatureOrdering.standardSigns_isSign q
  change metricRiemann (conjugateMetric m q) 0 = kulkarniNomizu (diagonal ε) S at hS
  let a := activeA m
  let b := activeB m
  let c : Fin (m + 2) := ⟨0, by omega⟩
  let d : Fin (m + 2) := ⟨1, by omega⟩
  have hab : a ≠ b := by simp [a, b, activeA, activeB, Fin.ext_iff]
  have hac : a ≠ c := by simp only [a, c, activeA, ne_eq, Fin.ext_iff]; omega
  have hbd : b ≠ d := by simp only [b, d, activeB, ne_eq, Fin.ext_iff]; omega
  have hcd : c ≠ d := by simp [c, d]
  have hb := signed_ricci_balance ε hε S a b c d hab hac hbd hcd
  rw [← hS] at hb
  simp_rw [conjugateMetric_riemann q hq, conjugateMetric_second_zero q hq] at hb
  have hm_ne : m ≠ 0 ∧ m ≠ 1 := by omega
  have hm_lt : 0 < m ∧ 1 < m := by omega
  have hq' : ¬m < q ∧ ¬m + 1 < q := by omega
  by_cases hq0 : 0 < q <;> by_cases hq1 : 1 < q <;>
    norm_num [ε, FKNSignatureOrdering.standardSigns, a, b, c, d, activeA, activeB,
      Pi.single_apply, Fin.ext_iff, hm_ne, hm_lt, hq', eq_comm, hq0, hq1] at hb

/-- The actual metric attached to each canonical real determinant equation.
The conjugate cofactor symbol is multiplied by a fixed nonzero signature
determinant before inversion; no variable conformal transport is used. -/
@[expose] def realOrbitMetric (o : RealDetOrbit n) (u : Vec ℝ n → ℝ)
    (x : Vec ℝ n) : Mat ℝ n :=
  match o with
  | .splitPos => determinantMetric u x
  | .splitNeg _ => negativeMetric u x
  | .conjugate q _ =>
    ((FKNRealDescent.sigMatrix (n - 2) q).det⁻¹ •
      ((FKNRealDescent.sigMatrix n q).map Complex.ofReal +
        Complex.I • (solutionHessian u x).map Complex.ofReal).adjugate.map Complex.re)⁻¹

/-- In the conjugate construction the uniform metric is the computed metric. -/
theorem realOrbitMetric_conjugate (q : ℕ) (hq : q ≤ (m + 2) / 2) :
    realOrbitMetric (.conjugate q hq) (conjugatePotential m) = conjugateMetric m q := by
  funext x
  have he : m + 2 - 2 = m := by omega
  simp only [realOrbitMetric, conjugatePotential_hessian, conjugateMetric, conjugateSymbol,
    conjugateMatrix]
  rw [he]

/-- Every canonical real determinant orbit in dimension at least four has an
explicit analytic solution with nondegenerate symbol and non-Ricci curvature
at zero. All PDE and curvature statements concern actual derivatives. -/
theorem real_orbit_analytic_nonflat (hn : 4 ≤ n) (o : RealDetOrbit n) :
    ∃ u : Vec ℝ n → ℝ, AnalyticAt ℝ u 0 ∧
      (∀ᶠ x in 𝓝 0, canonicalGraphEq o (solutionHessian u x)) ∧
      (realOrbitMetric o u 0).det ≠ 0 ∧
      ¬ ∃ S : Mat ℝ n, S.IsSymm ∧ metricRiemann (realOrbitMetric o u) 0 =
        kulkarniNomizu (realOrbitMetric o u 0) S := by
  cases o with
  | splitPos =>
    obtain ⟨u, hu, hU, hR⟩ := splitPos_analytic_nonflat hn
    have hg : determinantMetric u 0 = 1 :=
      (determinantMetric_eventuallyEq hu).eq_of_nhds.trans hU
    refine ⟨u, hu.1, hu.2, ?_, ?_⟩
    · simp [realOrbitMetric, hg]
    · change ¬ ∃ S : Mat ℝ n, S.IsSymm ∧ metricRiemann (determinantMetric u) 0 =
        kulkarniNomizu (determinantMetric u 0) S
      simpa only [hg] using hR
  | splitNeg _ =>
    obtain ⟨u, hu, hdet, _, hg, hR⟩ := splitNeg_analytic_nonflat hn
    have hM : negativeMetric u 0 = solutionHessian u 0 := hg.eq_of_nhds
    refine ⟨u, hu, hdet, ?_, ?_⟩
    · simp [realOrbitMetric, hM, hdet.self_of_nhds]
    · change ¬ ∃ S : Mat ℝ n, S.IsSymm ∧ metricRiemann (negativeMetric u) 0 =
        kulkarniNomizu (negativeMetric u 0) S
      simpa only [hM] using hR
  | conjugate q hq =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by omega)
    have hqm : q ≤ m := by omega
    refine ⟨conjugatePotential m, conjugatePotential_analyticAt 0, ?_, ?_, ?_⟩
    · exact Filter.Eventually.of_forall (conjugatePotential_solution q hqm)
    · rw [realOrbitMetric_conjugate]
      exact conjugateMetric_nondegenerate q hqm
    · rw [realOrbitMetric_conjugate]
      exact conjugatePotential_nonflat (by omega) q hqm

end IntegrableSystems.HeavenlyLattice.FKNExplicitRealFormSolutions
