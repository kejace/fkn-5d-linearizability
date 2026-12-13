module

public import Mathlib
public import IntegrableSystems.HeavenlyLattice.FKNRationalChartOrder

/-!
# Intrinsic symmetric line order in Lagrangian frame charts

* `enm1_symmetricOrderAtLeast_iff`: in characteristic zero, for `n ≥ 3`,
  the adjugate trace at a symmetric matrix has symmetric line order at least
  `n - 1` exactly at zero. Only symmetric directions are tested (Astra L5).
  `enm1_not_symmetricOrderAtLeast_n_zero` supplies the matching upper bound
  at zero for `n ≥ 1`, so its symmetric line order is exactly `n - 1`.
* `chartSection_symmetricOrderAtLeast_iff`: every threshold is invariant
  under an overlapping rational transition between symmetric shear charts.
  The proof retains the full rational arc in truncated polynomial rings;
  an explicit projection onto symmetric matrices supplies its polynomial
  identity principle (the symmetric-direction part of Astra L5/M4).
* `global_frame_symmetricOrderAtLeast_iff`: the original homogeneous frame
  section, including its constant frame determinant, has the same symmetric
  line order in any two valid symmetric shear charts (Astra L5/M4).
* `Linfty_unique_symmetric_every_covering_chart`: for any Lagrangian frame
  over a characteristic-zero field and `n ≥ 3`, in every valid symmetric
  shear chart the pulled-back trace section has symmetric line order at
  least `n - 1` if and only if the first projection `X` is zero (Astra L5).
  `symmetric_ambient_highOrder_iff` identifies the symmetric and ambient
  tests at precisely this threshold on these actual frame charts.

Scope: the order predicate below is precisely the polynomial-on-lines test
restricted to symmetric directions. The inputs are the ordinary frame rank,
isotropy, symmetric shear, and nonzero chart denominator. No identification
with scheme multiplicity, projective-closure density, or real descent is
asserted; those parts of Astra L5/M4 remain separate obligations.
-/

public section

namespace IntegrableSystems.HeavenlyLattice.FKNSymmetricChartOrder

open Matrix Polynomial FKNLagrangianCharts FKNLagrangianChartsGlobal
  FKNRationalChartOrder

noncomputable section

variable {n : ℕ} {K : Type*} [Field K]

/-- Order tested only on affine lines with symmetric direction matrices. -/
@[expose] def symmetricOrderAtLeast (f : Matrix (Fin n) (Fin n) K → K)
    (B : Matrix (Fin n) (Fin n) K) (k : ℕ) : Prop :=
  ∀ W, W.IsSymm → ∃ p : K[X], RepresentsLine f B W p ∧ ∀ j < k, p.coeff j = 0

/-- The ambient matrix test implies the symmetric-direction test. -/
theorem orderAtLeast_implies_symmetricOrderAtLeast
    (f : Matrix (Fin n) (Fin n) K → K) (B : Matrix (Fin n) (Fin n) K) (k : ℕ)
    (h : orderAtLeast f B k) : symmetricOrderAtLeast f B k :=
  fun W _ ↦ h W

/-- Coefficient vanishing is equivalently divisibility of each symmetric restriction. -/
theorem symmetricOrderAtLeast_iff_dvd
    (f : Matrix (Fin n) (Fin n) K → K) (B : Matrix (Fin n) (Fin n) K) (k : ℕ) :
    symmetricOrderAtLeast f B k ↔
      ∀ W, W.IsSymm → ∃ p : K[X], RepresentsLine f B W p ∧ X ^ k ∣ p := by
  simp only [symmetricOrderAtLeast, Polynomial.X_pow_dvd_iff]

/-- A weaker threshold follows by restricting the coefficient range. -/
theorem symmetricOrderAtLeast_mono
    (f : Matrix (Fin n) (Fin n) K → K) (B : Matrix (Fin n) (Fin n) K)
    {j k : ℕ} (hjk : j ≤ k) (h : symmetricOrderAtLeast f B k) :
    symmetricOrderAtLeast f B j := by
  intro W hW
  obtain ⟨p, hp, hc⟩ := h W hW
  exact ⟨p, hp, fun i hi ↦ hc i (lt_of_lt_of_le hi hjk)⟩

/-- Copy the upper triangle to the lower triangle. This projection is defined
over any coefficient type and commutes with all coefficient maps. -/
@[expose] def symmetricPart {R : Type*} (V : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n) (Fin n) R :=
  fun i j ↦ if i ≤ j then V i j else V j i

/-- The projected matrix is symmetric, without division by two. -/
theorem symmetricPart_isSymm {R : Type*} (V : Matrix (Fin n) (Fin n) R) :
    (symmetricPart V).IsSymm := by
  ext i j
  dsimp [symmetricPart]
  rcases lt_trichotomy i j with h | h | h
  · simp [le_of_lt h, not_le_of_gt h]
  · subst j; rfl
  · simp [le_of_lt h, not_le_of_gt h]

/-- The projection fixes exactly the symmetric matrices. -/
theorem symmetricPart_eq {R : Type*} (V : Matrix (Fin n) (Fin n) R)
    (hV : V.IsSymm) : symmetricPart V = V := by
  ext i j
  simp only [symmetricPart]
  split
  · rfl
  · exact congrFun (congrFun hV.eq i) j

/-- Projection commutes with coefficient maps. -/
theorem symmetricPart_map {R A : Type*} (V : Matrix (Fin n) (Fin n) R) (f : R → A) :
    symmetricPart (V.map f) = (symmetricPart V).map f := by
  ext i j
  simp only [symmetricPart, Matrix.map_apply]
  split <;> rfl

/-- Projection commutes with addition. -/
theorem symmetricPart_add {R : Type*} [Add R] (V W : Matrix (Fin n) (Fin n) R) :
    symmetricPart (V + W) = symmetricPart V + symmetricPart W := by
  ext i j
  simp only [symmetricPart, Matrix.add_apply]
  split <;> rfl

/-- Projection commutes with scalar multiplication, including nilpotent scalars. -/
theorem symmetricPart_smul {R : Type*} [Mul R] (t : R)
    (V : Matrix (Fin n) (Fin n) R) : symmetricPart (t • V) = t • symmetricPart V := by
  ext i j
  simp only [symmetricPart, Matrix.smul_apply, smul_eq_mul]
  split <;> rfl

/-- Symmetric order is ambient order after the explicit linear projection. -/
theorem symmetricOrderAtLeast_projection
    (f : Matrix (Fin n) (Fin n) K → K) (B : Matrix (Fin n) (Fin n) K)
    (hB : B.IsSymm) (k : ℕ) :
    symmetricOrderAtLeast f B k ↔ orderAtLeast (fun V ↦ f (symmetricPart V)) B k := by
  constructor
  · intro h W
    obtain ⟨p, hp, hc⟩ := h (symmetricPart W) (symmetricPart_isSymm W)
    refine ⟨p, ?_, hc⟩
    intro t
    simpa only [symmetricPart_add, symmetricPart_smul, symmetricPart_eq B hB] using hp t
  · intro h W hW
    obtain ⟨p, hp, hc⟩ := h W
    refine ⟨p, ?_, hc⟩
    intro t
    simpa only [symmetricPart_add, symmetricPart_smul, symmetricPart_eq B hB,
      symmetricPart_eq W hW] using hp t

/-- Pull back a polynomial by the upper-triangle projection. -/
@[expose] def symmetricPolynomial (p : MvPolynomial (Fin n × Fin n) K) :
    MvPolynomial (Fin n × Fin n) K :=
  p.rename (fun ij ↦ if ij.1 ≤ ij.2 then ij else (ij.2, ij.1))

/-- Polynomial substitution really evaluates on the projected matrix. -/
theorem symmetricPolynomial_eval {R : Type*} [CommRing R]
    (p : MvPolynomial (Fin n × Fin n) K) (f : K →+* R)
    (V : Matrix (Fin n) (Fin n) R) :
    (symmetricPolynomial p).eval₂ f (fun ij ↦ V ij.1 ij.2) =
      p.eval₂ f (fun ij ↦ symmetricPart V ij.1 ij.2) := by
  rw [symmetricPolynomial, MvPolynomial.eval₂_rename]
  congr 1
  funext ij
  dsimp [symmetricPart]
  split <;> rfl

/-- Actual evaluation of the polynomial restriction to a matrix line. -/
theorem linePolynomial_eval_matrix (p : MvPolynomial (Fin n × Fin n) K)
    (B W : Matrix (Fin n) (Fin n) K) (t : K) :
    (linePolynomial p (fun ij ↦ B ij.1 ij.2) (fun ij ↦ W ij.1 ij.2)).eval t =
      p.eval₂ (RingHom.id K) (fun ij ↦ (B + t • W) ij.1 ij.2) := by
  change (Polynomial.evalRingHom t) _ = _
  rw [linePolynomial, MvPolynomial.hom_eval₂]
  congr 1
  · ext a; simp
  · funext ij
    simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact mul_comm _ _

/-- Projecting the argument gives a polynomial representative on every ambient line. -/
theorem symmetricPolynomial_represents (S B W : Matrix (Fin n) (Fin n) K) :
    RepresentsLine (fun V ↦ chartSection S (symmetricPart V)) B W
      (linePolynomial (symmetricPolynomial (sectionPolynomial S))
        (fun ij ↦ B ij.1 ij.2) (fun ij ↦ W ij.1 ij.2)) := by
  intro t
  rw [linePolynomial_eval_matrix, symmetricPolynomial_eval, sectionPolynomial_eval]
  have hs : S.map (RingHom.id K) = S := by ext i j; rfl
  rw [hs]

variable [Infinite K]

/-- Symmetric line vanishing extends to projected directions in every jet algebra. -/
theorem eval_symmetric_nilpotent_arc {R : Type*} [CommRing R]
    (S B : Matrix (Fin n) (Fin n) K) (hB : B.IsSymm) (k : ℕ)
    (h : symmetricOrderAtLeast (chartSection S) B k)
    (f : K →+* R) (t : R) (ht : t ^ k = 0) (E : Matrix (Fin n) (Fin n) R) :
    chartSection (S.map f) (B.map f + t • symmetricPart E) = 0 := by
  have hproj := (symmetricOrderAtLeast_projection (chartSection S) B hB k).mp h
  have hd : ∀ w : (Fin n × Fin n) → K, X ^ k ∣
      linePolynomial (symmetricPolynomial (sectionPolynomial S))
        (fun ij ↦ B ij.1 ij.2) w := by
    intro w
    obtain ⟨p, hp, hc⟩ := hproj (fun i j ↦ w (i, j))
    have he := hp.unique (symmetricPolynomial_represents S B (fun i j ↦ w (i, j)))
    rw [← he]
    exact Polynomial.X_pow_dvd_iff.mpr hc
  have hh := eval_nilpotent_arc (symmetricPolynomial (sectionPolynomial S))
    (fun ij ↦ B ij.1 ij.2) k hd f t ht (fun ij ↦ E ij.1 ij.2)
  change (symmetricPolynomial (sectionPolynomial S)).eval₂ f
    (fun ij ↦ (B.map f + t • E) ij.1 ij.2) = 0 at hh
  rw [symmetricPolynomial_eval, sectionPolynomial_eval, symmetricPart_add,
    symmetricPart_smul, symmetricPart_map, symmetricPart_eq B hB] at hh
  exact hh

omit [Infinite K] in
/-- Symmetric rational shear coordinates remain symmetric over arbitrary
commutative rings as soon as the chart determinant is a unit. -/
theorem symmetric_rational_coordinate {R : Type*} [CommRing R]
    (A U : Matrix (Fin n) (Fin n) R) (hA : A.IsSymm) (hU : U.IsSymm)
    (hD : IsUnit (1 + A * U).det) : (U * (1 + A * U)⁻¹).IsSymm := by
  let D := 1 + A * U
  have hc : Dᵀ * U = U * D := by
    simp only [D, Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_mul,
      hA.eq, hU.eq, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_assoc]
  change (U * D⁻¹)ᵀ = U * D⁻¹
  rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hU.eq]
  calc
    Dᵀ⁻¹ * U = Dᵀ⁻¹ * (U * D) * D⁻¹ := by
      simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv D hD, Matrix.mul_one]
    _ = Dᵀ⁻¹ * (Dᵀ * U) * D⁻¹ := by rw [hc]
    _ = U * D⁻¹ := by
      rw [← Matrix.mul_assoc Dᵀ⁻¹ Dᵀ, Matrix.nonsing_inv_mul Dᵀ
        (D.isUnit_det_transpose hD), Matrix.one_mul]

/-- Symmetric order is preserved by the full nonlinear rational transition.
The source and target bases and both shears are symmetric; the denominator
is only required to be nonzero at the base point. -/
theorem chartSection_symmetricOrder_transport
    (S T B C : Matrix (Fin n) (Fin n) K)
    (hs : S.IsSymm) (hz : T.IsSymm) (hB : B.IsSymm) (hC : C.IsSymm)
    (hbase : B * (1 + (S - T) * C) = C)
    (hD₀ : (1 + (S - T) * C).det ≠ 0) (k : ℕ)
    (h : symmetricOrderAtLeast (chartSection S) B k) :
    symmetricOrderAtLeast (chartSection T) C k := by
  rw [symmetricOrderAtLeast_iff_dvd]
  intro W hW
  let f : K →+* Jet (K := K) k := (jetMap k).comp Polynomial.C
  let t : Jet (K := K) k := jetMap (K := K) k (Polynomial.X : K[X])
  let b := B.map f
  let c := C.map f
  let s := S.map f
  let z := T.map f
  let v := W.map f
  let U := c + t • v
  let D := 1 + (s - z) * U
  let Dp : Matrix (Fin n) (Fin n) K[X] :=
    1 + (S - T).map Polynomial.C * (C.map Polynomial.C + (Polynomial.X : K[X]) • W.map Polynomial.C)
  have hev (a : K) : Dp.map (Polynomial.evalRingHom a) =
      1 + (S - T) * (C + a • W) := by
    change (Polynomial.evalRingHom a).mapMatrix Dp = _
    dsimp [Dp]
    rw [map_add, map_one, map_mul]
    congr 2
    · ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Polynomial.coe_evalRingHom,
        Polynomial.eval_C]
    · ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul, Polynomial.coe_evalRingHom, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  have hconst : Dp.det.eval 0 ≠ 0 := by
    have hh := (Polynomial.evalRingHom (0 : K)).map_det Dp
    change Dp.det.eval 0 = (Dp.map (Polynomial.evalRingHom 0)).det at hh
    rw [hev] at hh
    rw [hh]
    simpa only [zero_smul, add_zero] using hD₀
  have hmap : Dp.map (jetMap k) = D := by
    change (jetMap k).mapMatrix Dp = D
    dsimp [Dp, D, U, s, z, c, t, v, f]
    rw [map_add, map_one, map_mul]
    congr 2
    · ext i j
      simp [RingHom.mapMatrix_apply, Matrix.map_apply]
  have hD : IsUnit D.det := by
    have hh := jetMap_isUnit k Dp.det hconst
    have hm := (jetMap (K := K) k).map_det Dp
    change jetMap k Dp.det = (Dp.map (jetMap k)).det at hm
    rwa [hm, hmap] at hh
  have hb : b * (1 + (s - z) * c) = c := by
    have hh := congrArg (Matrix.map · f) hbase
    simpa [b, s, z, c, Matrix.map_mul, Matrix.map_add, Matrix.map_sub, Matrix.map_one] using hh
  let E := (v - b * (s - z) * v) * D⁻¹
  have harc : U * D⁻¹ = b + t • E := rational_arc b c (s - z) v t hb hD
  have hU : U.IsSymm := (hC.map f).add ((hW.map f).smul t)
  have hV : (U * D⁻¹).IsSymm :=
    symmetric_rational_coordinate (s - z) U ((hs.map f).sub (hz.map f)) hU hD
  have he : b + t • symmetricPart E = U * D⁻¹ := by
    calc
      b + t • symmetricPart E = symmetricPart (b + t • E) := by
        rw [symmetricPart_add, symmetricPart_smul, symmetricPart_eq b (hB.map f)]
      _ = U * D⁻¹ := by rw [← harc, symmetricPart_eq _ hV]
  have hzero : chartSection s (U * D⁻¹) = 0 := by
    have hh := eval_symmetric_nilpotent_arc S B hB k h f t (jetMap_X_pow k) E
    change chartSection s (b + t • symmetricPart E) = 0 at hh
    rwa [he] at hh
  have hout : chartSection z U = 0 := by
    rw [chartSection_transport s z U hD, hzero, mul_zero]
  refine ⟨_, sectionPolynomial_represents T C W, ?_⟩
  apply (jetMap_eq_zero_iff k _).mp
  have hh := linePolynomial_jet k T C W
  change jetMap k _ = chartSection z U at hh
  exact hh.trans hout

omit [Infinite K] in
/-- Multiplying by a nonzero constant preserves the symmetric line test. -/
theorem symmetricOrderAtLeast_const_mul_iff
    (f : Matrix (Fin n) (Fin n) K → K) (B : Matrix (Fin n) (Fin n) K)
    (k : ℕ) (a : K) (ha : a ≠ 0) :
    symmetricOrderAtLeast (fun V ↦ a * f V) B k ↔ symmetricOrderAtLeast f B k := by
  constructor
  · intro h W hW
    obtain ⟨p, hp, hc⟩ := h W hW
    refine ⟨C a⁻¹ * p, ?_, ?_⟩
    · intro t
      rw [Polynomial.eval_mul, Polynomial.eval_C, hp t, ← mul_assoc, inv_mul_cancel₀ ha,
        one_mul]
    · intro j hj
      rw [Polynomial.coeff_C_mul, hc j hj, mul_zero]
  · intro h W hW
    obtain ⟨p, hp, hc⟩ := h W hW
    refine ⟨C a * p, ?_, ?_⟩
    · intro t
      rw [Polynomial.eval_mul, Polynomial.eval_C, hp t]
    · intro j hj
      rw [Polynomial.coeff_C_mul, hc j hj, mul_zero]

/-- The adjugate-trace witness only requires symmetric directions. -/
theorem enm1_symmetricOrderAtLeast_iff [CharZero K] (hn : 3 ≤ n)
    (B : Matrix (Fin n) (Fin n) K) (hB : B.IsSymm) :
    symmetricOrderAtLeast FKNRealDescent.enm1 B (n - 1) ↔ B = 0 := by
  constructor
  · intro h
    apply FKNRealDescent.directional_deriv_enm1_zero_imp_zero hn B hB
    intro W hW
    obtain ⟨p, hp, hc⟩ := h W hW
    have he := hp.unique (enm1Line_eval B W)
    have hh := hc (n - 2) (by omega)
    rw [he, enm1Line_coeff_pred (by omega)] at hh
    exact hh
  · rintro rfl
    exact orderAtLeast_implies_symmetricOrderAtLeast _ _ _ enm1_orderAtLeast_zero

/-- The identity direction gives the matching upper bound at infinity. -/
theorem enm1_not_symmetricOrderAtLeast_n_zero [CharZero K] (hn : 1 ≤ n) :
    ¬ symmetricOrderAtLeast (FKNRealDescent.enm1 (K := K))
      (0 : Matrix (Fin n) (Fin n) K) n := by
  intro h
  obtain ⟨p, hp, hc⟩ := h 1 Matrix.isSymm_one
  have he := hp.unique (enm1Line_eval 0 1)
  have hh := hc (n - 1) (by omega)
  rw [he, enm1Line_zero] at hh
  have hval : FKNRealDescent.enm1 (1 : Matrix (Fin n) (Fin n) K) = (n : K) := by
    rw [enm1_eq_det_mul_trace_inv _ (by simp)]
    simp
  simp only [coeff_C_mul, coeff_X_pow_self, mul_one, hval] at hh
  exact (Nat.cast_ne_zero.mpr (by omega : n ≠ 0)) hh

/-- Every symmetric shear transition preserves symmetric line order at all
thresholds, including nonzero-trace shears and singular base matrices. -/
theorem chartSection_symmetricOrderAtLeast_iff
    (S T B : Matrix (Fin n) (Fin n) K)
    (hs : S.IsSymm) (ht : T.IsSymm) (hB : B.IsSymm)
    (hA : (1 + (T - S) * B).det ≠ 0) (k : ℕ) :
    symmetricOrderAtLeast (chartSection S) B k ↔
      symmetricOrderAtLeast (chartSection T) (shearCoord (T - S) B) k := by
  obtain ⟨hd, hb, hc⟩ := transition_overlap S T B hA
  have hC : (shearCoord (T - S) B).IsSymm :=
    symmetric_rational_coordinate (T - S) B (ht.sub hs) hB hA.isUnit
  exact ⟨chartSection_symmetricOrder_transport S T B _ hs ht hB hC hb hd k,
    chartSection_symmetricOrder_transport T S _ B ht hs hC hB hc hA k⟩

/-- A trace-free symmetric shear preserves the symmetric-direction order of
the adjugate trace under its actual rational coordinate map. -/
theorem enm1_symmetricOrderAtLeast_shear_iff
    (S B : Matrix (Fin n) (Fin n) K) (hs : S.IsSymm) (hB : B.IsSymm)
    (ht : S.trace = 0) (hA : (1 + S * B).det ≠ 0) (k : ℕ) :
    symmetricOrderAtLeast FKNRealDescent.enm1 B k ↔
      symmetricOrderAtLeast FKNRealDescent.enm1 (shearCoord S B) k := by
  have hh := chartSection_symmetricOrderAtLeast_iff 0 S B Matrix.isSymm_zero hs hB
    (by simpa using hA) k
  have hzero : chartSection (0 : Matrix (Fin n) (Fin n) K) = FKNRealDescent.enm1 :=
    funext (fun V ↦ chartSection_traceFree 0 V (by simp))
  have he : chartSection S = FKNRealDescent.enm1 :=
    funext (fun V ↦ chartSection_traceFree S V ht)
  simpa only [sub_zero, hzero, he] using hh

omit [Infinite K] in
/-- The frame-basis normalization contributes just its nonzero determinant,
so it preserves the restricted line test as well. -/
theorem pulledBack_symmetricOrderAtLeast_iff
    (S A B : Matrix (Fin n) (Fin n) K) (hA : InInverseChart A) (k : ℕ) :
    symmetricOrderAtLeast (pulledBackTraceSection S A) B k ↔
      symmetricOrderAtLeast (chartSection S) B k := by
  have he : pulledBackTraceSection S A = fun V ↦ A.det * chartSection S V := by
    funext V
    have hh := traceSection_reframe V (1 - S * V) A
    simpa only [pulledBackTraceSection, chartSection, traceSection, Matrix.sub_mul,
      Matrix.one_mul, Matrix.mul_assoc] using hh
  rw [he]
  exact symmetricOrderAtLeast_const_mul_iff _ B k A.det hA

/-- Actual Lagrangian frame charts have identical symmetric line orders on
every overlap. The two bases are symmetric by isotropy, rather than by an
additional coordinate hypothesis. -/
theorem global_frame_symmetricOrderAtLeast_iff
    (X Y S T : Matrix (Fin n) (Fin n) K) (hF : IsLagrangianFrame X Y)
    (hs : S.IsSymm) (ht : T.IsSymm)
    (hS : InInverseChart (Y + S * X)) (hT : InInverseChart (Y + T * X)) (k : ℕ) :
    symmetricOrderAtLeast (pulledBackTraceSection S (Y + S * X))
        (inverseCoord X (Y + S * X)) k ↔
      symmetricOrderAtLeast (pulledBackTraceSection T (Y + T * X))
        (inverseCoord X (Y + T * X)) k := by
  rw [pulledBack_symmetricOrderAtLeast_iff S _ _ hS k,
    pulledBack_symmetricOrderAtLeast_iff T _ _ hT k]
  obtain ⟨hd, he⟩ := frame_chart_transition X Y S T hS hT
  rw [he]
  exact chartSection_symmetricOrderAtLeast_iff S T _ hs ht
    (inverseCoord_isSymm X _ (shear_preserves_frame X Y S hF hs).1 hS) hd k

/-- In a valid trace-free symmetric chart, high symmetric line order
characterizes the frame with zero first projection. -/
theorem Linfty_unique_symmetric_traceFree_chart [CharZero K] (hn : 3 ≤ n)
    (X Y S : Matrix (Fin n) (Fin n) K) (hF : IsLagrangianFrame X Y)
    (hs : S.IsSymm) (ht : S.trace = 0) (hS : InInverseChart (Y + S * X)) :
    symmetricOrderAtLeast (pulledBackTraceSection S (Y + S * X))
      (inverseCoord X (Y + S * X)) (n - 1) ↔ X = 0 := by
  rw [pulledBack_symmetricOrderAtLeast_iff S _ _ hS (n - 1)]
  have he : chartSection S = FKNRealDescent.enm1 :=
    funext (fun V ↦ chartSection_traceFree S V ht)
  rw [he]
  exact (enm1_symmetricOrderAtLeast_iff hn _
    (inverseCoord_isSymm X _ (shear_preserves_frame X Y S hF hs).1 hS)).trans
      (inverseCoord_zero_iff X _ hS)

/-- Intrinsic symmetric-direction high order singles out infinity in every
valid symmetric shear chart, with no trace restriction on that chart's shear. -/
theorem Linfty_unique_symmetric_every_covering_chart [CharZero K] (hn : 3 ≤ n)
    (X Y : Matrix (Fin n) (Fin n) K) (hF : IsLagrangianFrame X Y)
    (S : Matrix (Fin n) (Fin n) K) (hs : S.IsSymm)
    (hS : InInverseChart (Y + S * X)) :
    symmetricOrderAtLeast (pulledBackTraceSection S (Y + S * X))
      (inverseCoord X (Y + S * X)) (n - 1) ↔ X = 0 := by
  obtain ⟨T, ht, htr, hT⟩ := exists_traceFree_shear_into_inverseChart (by omega) X Y hF
  exact (global_frame_symmetricOrderAtLeast_iff X Y S T hF hs ht hS hT (n - 1)).trans
    (Linfty_unique_symmetric_traceFree_chart hn X Y T hF ht htr hT)

/-- At the uniqueness threshold, the intrinsic symmetric line test and the
ambient matrix line test agree on every actual symmetric frame chart. -/
theorem symmetric_ambient_highOrder_iff [CharZero K] (hn : 3 ≤ n)
    (X Y : Matrix (Fin n) (Fin n) K) (hF : IsLagrangianFrame X Y)
    (S : Matrix (Fin n) (Fin n) K) (hs : S.IsSymm)
    (hS : InInverseChart (Y + S * X)) :
    symmetricOrderAtLeast (pulledBackTraceSection S (Y + S * X))
        (inverseCoord X (Y + S * X)) (n - 1) ↔
      orderAtLeast (pulledBackTraceSection S (Y + S * X))
        (inverseCoord X (Y + S * X)) (n - 1) := by
  exact (Linfty_unique_symmetric_every_covering_chart hn X Y hF S hs hS).trans
    (Linfty_unique_every_covering_chart hn X Y hF S hS).symm

end
end IntegrableSystems.HeavenlyLattice.FKNSymmetricChartOrder
