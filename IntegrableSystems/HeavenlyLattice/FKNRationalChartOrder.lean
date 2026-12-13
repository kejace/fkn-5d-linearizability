module

public import Mathlib
public import IntegrableSystems.HeavenlyLattice.FKNLagrangianChartsGlobal

/-!
# Order of the trace section under rational frame-chart changes

* `eval_nilpotent_arc`: over an infinite field, vanishing of all line
  coefficients below `k` implies vanishing on every arc in every commutative
  algebra whose parameter has `k`th power zero. Polynomial identities, rather
  than differentiability or a linear approximation, give the implication.
* `chartSection_transport`: the actual normalized frame `(V, I - S V)`
  transforms to `(U, I - T U)` by right multiplication by
  `D = I + (S - T) U`. Its section changes by exactly `det D`, over any
  commutative ring, including truncated polynomial rings.
* `chartSection_orderAtLeast_iff`: for every threshold `k`, the two polynomial
  equations have the same order at points related by the full rational map
  `B ↦ B (I + (T - S) B)⁻¹`. Only nonvanishing of the chart denominator at
  the base point is required. This closes the nonlinear coordinate-order
  substep of Astra L5/M4; arbitrary, possibly nonzero-trace shears are allowed.
* `enm1_orderAtLeast_shear_iff`: for trace-free shears this specializes to the
  adjugate-trace equation in the imported inverse chart.
* `global_frame_orderAtLeast_iff`: the original frame-section equations
  `pulledBackTraceSection` have identical order on every overlap of the
  sheared inverse charts used by `FKNLagrangianChartsGlobal`. The constant
  frame-basis determinant is also accounted for.
* `Linfty_unique_every_covering_chart`: for a full-rank Lagrangian frame in
  characteristic zero and `n ≥ 3`, every valid sheared inverse chart has order
  at least `n - 1` precisely when `X = 0`. Thus the imported global covering
  and uniqueness result no longer depends on the selected covering chart.

Scope: order is exactly the imported polynomial-on-lines test on **all** matrix
directions. Symmetric shears give the actual Lagrangian graph charts; the
algebra proves the stronger ambient-matrix identities without symmetry. This
module closes invariance for the nonlinear overlaps of that covering atlas.
It does not identify this ambient order with scheme multiplicity on the
symmetric-matrix subspace, prove projective-closure density, or assert real
Galois descent. Those are separate obligations in Astra L5/M4.
-/

public section

namespace IntegrableSystems.HeavenlyLattice.FKNRationalChartOrder

open Matrix Polynomial FKNLagrangianCharts FKNLagrangianChartsGlobal

noncomputable section

variable {K : Type*} [Field K]

/-- Polynomial restriction to a line, with arbitrary variable index set. -/
@[expose] def linePolynomial {σ : Type*} (p : MvPolynomial σ K)
    (b w : σ → K) : K[X] :=
  p.eval₂ Polynomial.C (fun i ↦ Polynomial.C (b i) + Polynomial.X * Polynomial.C (w i))

/-- A line with independent indeterminate direction coordinates. -/
@[expose] def universalLine {σ : Type*} (p : MvPolynomial σ K)
    (b : σ → K) : (MvPolynomial σ K)[X] :=
  p.eval₂ (Polynomial.C.comp MvPolynomial.C)
    (fun i ↦ Polynomial.C (MvPolynomial.C (b i)) +
      Polynomial.X * Polynomial.C (MvPolynomial.X i))

/-- Specializing the universal direction gives the ordinary line polynomial. -/
theorem universalLine_map {σ : Type*} (p : MvPolynomial σ K) (b w : σ → K) :
    (universalLine p b).map (MvPolynomial.eval w) = linePolynomial p b w := by
  have hh : (Polynomial.mapRingHom (MvPolynomial.eval w)).comp
      (MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
        (fun i ↦ Polynomial.C (MvPolynomial.C (b i)) +
          Polynomial.X * Polynomial.C (MvPolynomial.X i))) =
      MvPolynomial.eval₂Hom Polynomial.C
        (fun i ↦ Polynomial.C (b i) + Polynomial.X * Polynomial.C (w i)) := by
    ext <;> simp
  exact DFunLike.congr_fun hh p

/-- Line vanishing over an infinite field is a universal polynomial identity. -/
theorem universalLine_dvd [Infinite K] {σ : Type*} (p : MvPolynomial σ K)
    (b : σ → K) (k : ℕ) (h : ∀ w, Polynomial.X ^ k ∣ linePolynomial p b w) :
    Polynomial.X ^ k ∣ universalLine p b := by
  rw [Polynomial.X_pow_dvd_iff]
  intro j hj
  apply MvPolynomial.funext
  intro w
  have hc := (Polynomial.X_pow_dvd_iff.mp (h w)) j hj
  rw [← universalLine_map, Polynomial.coeff_map] at hc
  exact hc

/-- Universal specialization allows directions in any commutative algebra.
In particular this retains every nonlinear term in a truncated rational arc. -/
theorem universalLine_specialize {σ R : Type*} [CommRing R]
    (p : MvPolynomial σ K) (b : σ → K) (f : K →+* R) (t : R) (w : σ → R) :
    Polynomial.eval₂ (MvPolynomial.eval₂Hom f w) t (universalLine p b) =
      p.eval₂ f (fun i ↦ f (b i) + t * w i) := by
  have hh : (Polynomial.eval₂RingHom (MvPolynomial.eval₂Hom f w) t).comp
      (MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
        (fun i ↦ Polynomial.C (MvPolynomial.C (b i)) +
          Polynomial.X * Polynomial.C (MvPolynomial.X i))) =
      MvPolynomial.eval₂Hom f (fun i ↦ f (b i) + t * w i) := by
    ext <;> simp
    exact mul_comm _ _
  exact DFunLike.congr_fun hh p

/-- All line coefficients below `k` vanish also along every nilpotent arc.
The directions here are unrestricted elements of the target algebra. -/
theorem eval_nilpotent_arc [Infinite K] {σ R : Type*} [CommRing R]
    (p : MvPolynomial σ K) (b : σ → K) (k : ℕ)
    (h : ∀ w, Polynomial.X ^ k ∣ linePolynomial p b w)
    (f : K →+* R) (t : R) (ht : t ^ k = 0) (w : σ → R) :
    p.eval₂ f (fun i ↦ f (b i) + t * w i) = 0 := by
  obtain ⟨q, hq⟩ := universalLine_dvd p b k h
  rw [← universalLine_specialize p b f t w, hq]
  simp [ht]

/-- The algebra of jets of length `k`, used only to prove polynomial divisibility. -/
@[expose] def Jet (k : ℕ) := (Polynomial K) ⧸ (Ideal.span ({(Polynomial.X : Polynomial K) ^ k} : Set (Polynomial K)))

instance (k : ℕ) : CommRing (Jet (K := K) k) :=
  inferInstanceAs (CommRing ((Polynomial K) ⧸ (Ideal.span ({(Polynomial.X : Polynomial K) ^ k} : Set (Polynomial K)))))

/-- Quotient map into the jet algebra. -/
@[expose] def jetMap (k : ℕ) : K[X] →+* Jet (K := K) k :=
  Ideal.Quotient.mk _

/-- The jet parameter is nilpotent to precisely the required threshold. -/
theorem jetMap_X_pow (k : ℕ) : (jetMap (K := K) k Polynomial.X) ^ k = 0 := by
  rw [← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

/-- Vanishing in the jet algebra is exactly the original coefficient test. -/
theorem jetMap_eq_zero_iff (k : ℕ) (p : K[X]) :
    jetMap (K := K) k p = 0 ↔ Polynomial.X ^ k ∣ p := by
  exact Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

/-- Every polynomial denominator nonzero at the base point is a unit in jets.
No invertibility away from the base point is assumed. -/
theorem jetMap_isUnit (k : ℕ) (p : K[X]) (hp : p.eval 0 ≠ 0) :
    IsUnit (jetMap (K := K) k p) := by
  obtain ⟨q, hq⟩ := Polynomial.X_dvd_sub_C (p := p)
  have he : p = Polynomial.C (p.coeff 0) + Polynomial.X * q := by
    rw [← hq]
    abel
  rw [he, map_add, map_mul]
  apply IsNilpotent.isUnit_add_left_of_commute
  · refine ⟨k, ?_⟩
    rw [mul_pow, jetMap_X_pow, zero_mul]
  · apply IsUnit.map _
    apply IsUnit.map _
    exact (show p.coeff 0 ≠ 0 by simpa only [Polynomial.coeff_zero_eq_eval_zero] using hp).isUnit
  · exact Commute.all _ _

variable {n : ℕ}

/-- The original trace section in the inverse chart after shear `S`.
The normalized frame is `(V, I - S V)`. -/
@[expose] def chartSection {R : Type*} [CommRing R]
    (S V : Matrix (Fin n) (Fin n) R) : R :=
  (V.adjugate * (1 - S * V)).trace

/-- The generic matrix used to construct the actual section polynomial. -/
@[expose] def variableMatrix : Matrix (Fin n) (Fin n)
    (MvPolynomial (Fin n × Fin n) K) := fun i j ↦ MvPolynomial.X (i, j)

/-- Polynomial defining the trace frame section in a sheared inverse chart. -/
@[expose] def sectionPolynomial (S : Matrix (Fin n) (Fin n) K) :
    MvPolynomial (Fin n × Fin n) K :=
  chartSection (S.map MvPolynomial.C) variableMatrix

/-- The section is natural under coefficient homomorphisms, even in jet rings. -/
theorem chartSection_map {R A : Type*} [CommRing R] [CommRing A]
    (f : R →+* A) (S V : Matrix (Fin n) (Fin n) R) :
    f (chartSection S V) = chartSection (S.map f) (V.map f) := by
  have ha : V.adjugate.map f = (V.map f).adjugate := f.map_adjugate V
  change f (V.adjugate * (1 - S * V)).trace =
    ((V.map f).adjugate * (1 - S.map f * V.map f)).trace
  rw [AddMonoidHom.map_trace f, Matrix.map_mul, ha,
    Matrix.map_sub, Matrix.map_one, Matrix.map_mul] <;> simp

/-- Evaluation of the constructed polynomial is the actual frame equation. -/
theorem sectionPolynomial_eval {R : Type*} [CommRing R]
    (f : K →+* R) (S : Matrix (Fin n) (Fin n) K)
    (V : Matrix (Fin n) (Fin n) R) :
    (sectionPolynomial S).eval₂ f (fun ij ↦ V ij.1 ij.2) =
      chartSection (S.map f) V := by
  rw [sectionPolynomial, ← MvPolynomial.coe_eval₂Hom, chartSection_map]
  congr 1 <;> ext i j <;> simp [variableMatrix, Matrix.map_apply]

/-- The line polynomial for the chart section is genuinely its restriction. -/
theorem sectionPolynomial_represents (S B W : Matrix (Fin n) (Fin n) K) :
    RepresentsLine (chartSection S) B W
      (linePolynomial (sectionPolynomial S) (fun ij ↦ B ij.1 ij.2)
        (fun ij ↦ W ij.1 ij.2)) := by
  intro t
  change (Polynomial.evalRingHom t) _ = _
  rw [linePolynomial, MvPolynomial.hom_eval₂]
  have hi : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id K := by
    ext a
    simp
  rw [hi]
  have hs : S.map (RingHom.id K) = S := by ext i j; rfl
  have hh := sectionPolynomial_eval (RingHom.id K) S (B + t • W)
  rw [hs] at hh
  simpa only [Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul] using hh

/-- Order of the section is equivalent to divisibility of its actual line polynomials. -/
theorem chartSection_order_iff [Infinite K] (S B : Matrix (Fin n) (Fin n) K) (k : ℕ) :
    orderAtLeast (chartSection S) B k ↔
      ∀ w : (Fin n × Fin n) → K,
        Polynomial.X ^ k ∣ linePolynomial (sectionPolynomial S)
          (fun ij ↦ B ij.1 ij.2) w := by
  rw [orderAtLeast_iff_dvd]
  constructor
  · intro h w
    obtain ⟨p, hp, hd⟩ := h (fun i j ↦ w (i, j))
    rw [hp.unique (sectionPolynomial_represents S B (fun i j ↦ w (i, j)))] at hd
    exact hd
  · intro h W
    exact ⟨_, sectionPolynomial_represents S B W, h (fun ij ↦ W ij.1 ij.2)⟩

/-- Homogeneous trace sections have determinant character under reframing.
This identity is valid over arbitrary commutative rings, in particular jet rings. -/
theorem frameSection_reframe {R : Type*} [CommRing R]
    (X Y P : Matrix (Fin n) (Fin n) R) :
    ((X * P).adjugate * (Y * P)).trace = P.det * (X.adjugate * Y).trace := by
  rw [Matrix.adjugate_mul_distrib]
  have he : P.adjugate * X.adjugate * (Y * P) =
      P.adjugate * (X.adjugate * Y) * P := by simp only [Matrix.mul_assoc]
  rw [he, Matrix.trace_mul_cycle, Matrix.mul_adjugate, Matrix.smul_mul,
    Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]

/-- Exact chart transport of the section, including all nonlinear terms.
The inverse is taken only when its determinant is a unit. -/
theorem chartSection_transport {R : Type*} [CommRing R]
    (S T U : Matrix (Fin n) (Fin n) R)
    (hD : IsUnit (1 + (S - T) * U).det) :
    chartSection T U = (1 + (S - T) * U).det *
      chartSection S (U * (1 + (S - T) * U)⁻¹) := by
  let D := 1 + (S - T) * U
  let V := U * D⁻¹
  have hv : V * D = U := by
    dsimp [V, D]
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hD, Matrix.mul_one]
  have hy : (1 - S * V) * D = 1 - T * U := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hv]
    dsimp [D]
    noncomm_ring
  have hh := frameSection_reframe V (1 - S * V) D
  rw [hv, hy] at hh
  exact hh

/-- An inverse-chart transition carries a target affine arc into a source arc
with the same nilpotent parameter. This is an exact matrix identity. -/
theorem rational_arc {R : Type*} [CommRing R]
    (B C R₀ W : Matrix (Fin n) (Fin n) R) (t : R)
    (hbase : B * (1 + R₀ * C) = C)
    (hD : IsUnit (1 + R₀ * (C + t • W)).det) :
    (C + t • W) * (1 + R₀ * (C + t • W))⁻¹ =
      B + t • ((W - B * R₀ * W) * (1 + R₀ * (C + t • W))⁻¹) := by
  let D := 1 + R₀ * (C + t • W)
  have he : C + t • W = B * D + t • (W - B * R₀ * W) := by
    dsimp [D]
    rw [Matrix.mul_add R₀, Matrix.mul_smul, ← add_assoc,
      Matrix.mul_add B, hbase, Matrix.mul_smul, smul_sub]
    simp only [Matrix.mul_assoc]
    abel
  change (C + t • W) * D⁻¹ = B + t • ((W - B * R₀ * W) * D⁻¹)
  conv_lhs => rw [he]
  rw [ Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hD, Matrix.mul_one]

/-- Evaluation and the defining quotient map agree on line polynomials. -/
theorem linePolynomial_jet (k : ℕ) (S C W : Matrix (Fin n) (Fin n) K) :
    jetMap (K := K) k
      (linePolynomial (sectionPolynomial S) (fun ij ↦ C ij.1 ij.2)
        (fun ij ↦ W ij.1 ij.2)) =
      chartSection (S.map ((jetMap k).comp Polynomial.C))
        (C.map ((jetMap k).comp Polynomial.C) +
          jetMap (K := K) k (Polynomial.X : K[X]) • W.map ((jetMap k).comp Polynomial.C)) := by
  rw [linePolynomial, MvPolynomial.hom_eval₂]
  simpa only [RingHom.comp_apply, map_add, map_mul, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.map_apply] using
    sectionPolynomial_eval ((jetMap k).comp Polynomial.C) S
      (C.map ((jetMap k).comp Polynomial.C) +
        jetMap (K := K) k (Polynomial.X : K[X]) • W.map ((jetMap k).comp Polynomial.C))

/-- A source section vanishing to order `k` vanishes on a rational target arc.
The hypotheses specify only the chart overlap and matching base coordinates. -/
theorem chartSection_order_transport [Infinite K]
    (S T B C : Matrix (Fin n) (Fin n) K)
    (hbase : B * (1 + (S - T) * C) = C)
    (hD₀ : (1 + (S - T) * C).det ≠ 0) (k : ℕ)
    (h : orderAtLeast (chartSection S) B k) :
    orderAtLeast (chartSection T) C k := by
  rw [chartSection_order_iff] at h ⊢
  intro w
  let W : Matrix (Fin n) (Fin n) K := fun i j ↦ w (i, j)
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
  have hzero : chartSection s (U * D⁻¹) = 0 := by
    rw [harc]
    have hh := eval_nilpotent_arc (sectionPolynomial S)
      (fun ij ↦ B ij.1 ij.2) k h f t (jetMap_X_pow k) (fun ij ↦ E ij.1 ij.2)
    change (sectionPolynomial S).eval₂ f (fun ij ↦ (b + t • E) ij.1 ij.2) = 0 at hh
    rw [sectionPolynomial_eval] at hh
    exact hh
  have hout : chartSection z U = 0 := by
    rw [chartSection_transport s z U hD, hzero, mul_zero]
  apply (jetMap_eq_zero_iff k _).mp
  have hh := linePolynomial_jet k T C W
  change jetMap k _ = chartSection z U at hh
  exact hh.trans hout

/-- The rational transition has an invertible reverse denominator and satisfies
both exact frame-coordinate reconstruction equations. -/
theorem transition_overlap (S T B : Matrix (Fin n) (Fin n) K)
    (hA : (1 + (T - S) * B).det ≠ 0) :
    let C := shearCoord (T - S) B
    (1 + (S - T) * C).det ≠ 0 ∧
      B * (1 + (S - T) * C) = C ∧ C * (1 + (T - S) * B) = B := by
  let A := 1 + (T - S) * B
  let C := shearCoord (T - S) B
  have hc : C * A = B := by
    change B * A⁻¹ * A = B
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hA.isUnit, Matrix.mul_one]
  have hd : (1 + (S - T) * C) * A = 1 := by
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc, hc]
    dsimp [A]
    noncomm_ring
  have he : 1 + (S - T) * C = A⁻¹ := by
    have hh := congrArg (fun M ↦ M * A⁻¹) hd
    simpa only [Matrix.mul_assoc, Matrix.mul_nonsing_inv A hA.isUnit,
      Matrix.mul_one, Matrix.one_mul] using hh
  refine ⟨?_, ?_, hc⟩
  · rw [he]
    exact (Matrix.isUnit_nonsing_inv_det A hA.isUnit).ne_zero
  · rw [he]
    rfl

/-- Full nonlinear invariance of order, at every threshold, for the actual
trace section in two sheared inverse frame charts. Only overlap is required;
no linearization, formal-coordinate hypothesis, or vanishing hypothesis is used. -/
theorem chartSection_orderAtLeast_iff [Infinite K]
    (S T B : Matrix (Fin n) (Fin n) K)
    (hA : (1 + (T - S) * B).det ≠ 0) (k : ℕ) :
    orderAtLeast (chartSection S) B k ↔
      orderAtLeast (chartSection T) (shearCoord (T - S) B) k := by
  obtain ⟨hd, hb, hc⟩ := transition_overlap S T B hA
  exact ⟨chartSection_order_transport S T B _ hb hd k,
    chartSection_order_transport T S _ B hc hA k⟩

/-- The section used here is exactly the section pulled back in the global
covering module, for normalized second projection equal to the identity. -/
theorem chartSection_eq_pulledBack (S V : Matrix (Fin n) (Fin n) K) :
    chartSection S V = pulledBackTraceSection S 1 V := by
  simp only [pulledBackTraceSection, Matrix.mul_one]
  rfl

/-- A trace-free shear has the standard adjugate-trace equation on its whole
inverse chart, including every singular first projection. -/
theorem chartSection_traceFree (S V : Matrix (Fin n) (Fin n) K)
    (ht : S.trace = 0) : chartSection S V = FKNRealDescent.enm1 V := by
  rw [chartSection_eq_pulledBack, pulledBackTraceSection_eq S 1 V ht]
  · rw [Matrix.det_one, one_mul]
  · simp [InInverseChart]

/-- For a trace-free shear, the standard inverse-chart equation has the same
order at the two points related by the full rational transformation. -/
theorem enm1_orderAtLeast_shear_iff [Infinite K]
    (S B : Matrix (Fin n) (Fin n) K) (ht : S.trace = 0)
    (hA : (1 + S * B).det ≠ 0) (k : ℕ) :
    orderAtLeast FKNRealDescent.enm1 B k ↔
      orderAtLeast FKNRealDescent.enm1 (shearCoord S B) k := by
  have hh := chartSection_orderAtLeast_iff (0 : Matrix (Fin n) (Fin n) K) S B
    (by simpa using hA) k
  have hzero : chartSection (0 : Matrix (Fin n) (Fin n) K) = FKNRealDescent.enm1 :=
    funext (fun V ↦ chartSection_traceFree 0 V (by simp))
  have hs : chartSection S = FKNRealDescent.enm1 :=
    funext (fun V ↦ chartSection_traceFree S V ht)
  simpa only [sub_zero, hzero, hs] using hh

/-- Coordinates of an actual frame in any two sheared inverse charts are
related by the rational transition with its denominator nonzero. -/
theorem frame_chart_transition (X Y S T : Matrix (Fin n) (Fin n) K)
    (hS : InInverseChart (Y + S * X)) (hT : InInverseChart (Y + T * X)) :
    (1 + (T - S) * inverseCoord X (Y + S * X)).det ≠ 0 ∧
      inverseCoord X (Y + T * X) =
        shearCoord (T - S) (inverseCoord X (Y + S * X)) := by
  have he : (Y + S * X) + (T - S) * X = Y + T * X := by noncomm_ring
  have hf : Y + T * X =
      (1 + (T - S) * inverseCoord X (Y + S * X)) * (Y + S * X) := by
    simp only [inverseCoord, Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hS.isUnit, Matrix.mul_one]
    noncomm_ring
  constructor
  · have hh := congrArg Matrix.det hf
    rw [Matrix.det_mul] at hh
    intro hz
    exact hT (by rw [hz, zero_mul] at hh; exact hh)
  · simpa only [he] using inverseCoord_shear X (Y + S * X) (T - S) hS

/-- Every overlap of actual sheared frame charts gives identical orders of the
same homogeneous trace section. Symmetry is unnecessary for this stronger
ambient-matrix result; symmetric shears restrict to Lagrangian charts. -/
theorem frame_chart_orderAtLeast_iff [Infinite K]
    (X Y S T : Matrix (Fin n) (Fin n) K)
    (hS : InInverseChart (Y + S * X)) (hT : InInverseChart (Y + T * X)) (k : ℕ) :
    orderAtLeast (chartSection S) (inverseCoord X (Y + S * X)) k ↔
      orderAtLeast (chartSection T) (inverseCoord X (Y + T * X)) k := by
  obtain ⟨hd, he⟩ := frame_chart_transition X Y S T hS hT
  rw [he]
  exact chartSection_orderAtLeast_iff S T _ hd k

/-- The constant frame-basis normalization in the global module also preserves
order for arbitrary shears, with no trace-free assumption. -/
theorem pulledBack_orderAtLeast_iff [Infinite K]
    (S A B : Matrix (Fin n) (Fin n) K) (hA : InInverseChart A) (k : ℕ) :
    orderAtLeast (pulledBackTraceSection S A) B k ↔
      orderAtLeast (chartSection S) B k := by
  have he : pulledBackTraceSection S A = fun V ↦ A.det * chartSection S V := by
    funext V
    have hh := traceSection_reframe V (1 - S * V) A
    simpa only [pulledBackTraceSection, chartSection, traceSection, Matrix.sub_mul,
      Matrix.one_mul, Matrix.mul_assoc] using hh
  rw [he]
  apply orderAtLeast_mul_unit_iff
  · intro W
    exact ⟨_, sectionPolynomial_represents S B W⟩
  · intro W
    exact ⟨Polynomial.C A.det, fun _ ↦ Polynomial.eval_C⟩
  · exact hA

/-- Order of the original pulled-back frame section is invariant on every
nonlinear overlap of the global covering charts. This is the coordinate-order
bridge left open by `FKNLagrangianChartsGlobal`. -/
theorem global_frame_orderAtLeast_iff [Infinite K]
    (X Y S T : Matrix (Fin n) (Fin n) K)
    (hS : InInverseChart (Y + S * X)) (hT : InInverseChart (Y + T * X)) (k : ℕ) :
    orderAtLeast (pulledBackTraceSection S (Y + S * X))
        (inverseCoord X (Y + S * X)) k ↔
      orderAtLeast (pulledBackTraceSection T (Y + T * X))
        (inverseCoord X (Y + T * X)) k := by
  rw [pulledBack_orderAtLeast_iff S _ _ hS k, pulledBack_orderAtLeast_iff T _ _ hT k]
  exact frame_chart_orderAtLeast_iff X Y S T hS hT k

/-- At the base coordinate the pulled-back polynomial evaluates to the original
homogeneous frame section, with no cancellation or density argument. -/
theorem pulledBack_at_frame (X Y S : Matrix (Fin n) (Fin n) K)
    (hS : InInverseChart (Y + S * X)) :
    pulledBackTraceSection S (Y + S * X) (inverseCoord X (Y + S * X)) =
      traceSection X Y := by
  obtain ⟨hx, hy⟩ := sheared_inverseChart_reconstruct X Y S hS
  change traceSection (inverseCoord X (Y + S * X) * (Y + S * X))
    ((Y + S * X) - S * (inverseCoord X (Y + S * X) * (Y + S * X))) = _
  rw [hx, hy]

/-- Specialization to actual Lagrangian frames and symmetric shears. Both
coordinates are symmetric, and their actual local equations have equal order. -/
theorem lagrangian_frame_chart_order [Infinite K]
    (X Y S T : Matrix (Fin n) (Fin n) K) (hF : IsLagrangianFrame X Y)
    (hs : S.IsSymm) (ht : T.IsSymm)
    (hS : InInverseChart (Y + S * X)) (hT : InInverseChart (Y + T * X)) (k : ℕ) :
    (inverseCoord X (Y + S * X)).IsSymm ∧
      (inverseCoord X (Y + T * X)).IsSymm ∧
      (orderAtLeast (pulledBackTraceSection S (Y + S * X))
          (inverseCoord X (Y + S * X)) k ↔
        orderAtLeast (pulledBackTraceSection T (Y + T * X))
          (inverseCoord X (Y + T * X)) k) := by
  exact ⟨inverseCoord_isSymm X _ (shear_preserves_frame X Y S hF hs).1 hS,
    inverseCoord_isSymm X _ (shear_preserves_frame X Y T hF ht).1 hT,
    global_frame_orderAtLeast_iff X Y S T hS hT k⟩

/-- Global uniqueness in every chart of the covering atlas. The chart is any
valid shear chart, rather than the particular trace-free shear selected by the
covering proof. The equivalence uses the full nonlinear overlap theorem. -/
theorem Linfty_unique_every_covering_chart [Infinite K] [CharZero K]
    (hn : 3 ≤ n) (X Y : Matrix (Fin n) (Fin n) K)
    (hF : IsLagrangianFrame X Y) (S : Matrix (Fin n) (Fin n) K)
    (hS : InInverseChart (Y + S * X)) :
    orderAtLeast (pulledBackTraceSection S (Y + S * X))
      (inverseCoord X (Y + S * X)) (n - 1) ↔ X = 0 := by
  obtain ⟨T, _, _, hT, _, _, horder⟩ := Linfty_unique_global hn X Y hF
  exact (global_frame_orderAtLeast_iff X Y S T hS hT (n - 1)).trans horder

end
end IntegrableSystems.HeavenlyLattice.FKNRationalChartOrder
