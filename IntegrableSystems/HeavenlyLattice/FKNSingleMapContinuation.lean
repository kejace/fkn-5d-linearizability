module

public import IntegrableSystems.HeavenlyLattice.FKNModelComparison
public import IntegrableSystems.HeavenlyLattice.FKNLagrangianChartsGlobal

/-!
# Single-map continuation across overlapping charts

This module upgrades the local germ and single-chart results of `FKNProlongationODE`,
`FKNModelComparison` and `FKNLagrangianChartsGlobal` to statements on connected sets.

* **Symplectic chart maps.** `SymplecticBlock n` is a block matrix `[[A, B], [C, D]]` with
  `Aᵀ C = Cᵀ A`, `Bᵀ D = Dᵀ B`, `Aᵀ D - Cᵀ B = 1`. These blocks form a group. They act on
  frames by `(X, Y) ↦ (C Y + D X, A Y + B X)` (`preserves_lagrangianFrame`) and on finite
  coordinates by `mobiusMap g U = (A U + B)(C U + D)⁻¹`. The results here prove that
  `mobiusMap` has an open domain, preserves symmetry, is analytic, and satisfies the
  cocycle and inverse laws. The shears, inverse-chart shears, congruences and the chart swap
  of `FKNLagrangianCharts` are explicit blocks.
* **Rigidity.** `eqOn_of_eqOn_open` is the identity principle. `mobiusMap_eqOn_of_chart` and
  `mobiusMap_eqOn_graph` continue an equality of chart maps along analytic
  parametrizations. `mobiusMap_eq_of_eqOn_open` proves that two chart maps that agree on the
  symmetric matrices of a nonempty open set differ only by a sign `c` with `c² = 1`.
  Consequently they agree on their whole common domain (`mobiusMap_eq_everywhere`).
  `projective_hyperplane_rigidity` continues the trace section of `g · (1, U)` along a
  connected analytic graph hypersurface.
* **Single-map continuation.** `single_map_continuation_connected` is the clopen argument.
  `single_symplectic_map_of_locally_symplectic` applies it: if a map is locally symplectic
  fractional-linear on a preconnected `O ∩ Sym_n(ℝ)`, then one block gives it everywhere.
  `global_model_continuation` and its trace, Cayley and pulled-back instances continue a local
  model of a connected analytic hypersurface piece. `gtFormalTest_linearizes_connected`
  (`n ≥ 5`) extends GT linearization to the connected component of `0` in
  `Ω ∩ {trace-free symmetric}`. `Linfty_unique_symplectic` and
  `Linfty_order_chart_independent` (`n ≥ 3`) restate the global inverse-chart covering in
  symplectic terms and show that the `L_∞` criterion does not depend on the chart.

Scope: the sign rigidity is proved for open subsets of all of `Sym_n(ℝ)`. A stabilizer
classification on the trace or determinant hypersurfaces alone is not claimed. On a
hypersurface, the results claim analytic continuation of a given model only.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.HeavenlyLattice.FKNSingleMapContinuation

open Matrix Filter
open scoped Topology Matrix.Norms.Elementwise

variable {n : ℕ}

section Entrywise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- Entrywise real analyticity of a matrix-valued map at a point. -/
def EntryAnalyticAt (G : E → Matrix (Fin n) (Fin n) 𝔸) (x : E) : Prop :=
  ∀ i j, AnalyticAt ℝ (fun y ↦ G y i j) x

theorem entryAnalyticAt_iff (G : E → Matrix (Fin n) (Fin n) 𝔸) (x : E) :
    EntryAnalyticAt G x ↔ AnalyticAt ℝ G x :=
  ⟨fun h ↦ AnalyticAt.pi fun i ↦ AnalyticAt.pi fun j ↦ h i j,
    fun h i j ↦ analyticAt_pi_iff.mp (analyticAt_pi_iff.mp h i) j⟩

theorem EntryAnalyticAt.const (M : Matrix (Fin n) (Fin n) 𝔸) (x : E) :
    EntryAnalyticAt (fun _ ↦ M) x := fun _ _ ↦ analyticAt_const

theorem entryAnalyticAt_id (U : Matrix (Fin n) (Fin n) ℝ) :
    EntryAnalyticAt (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M) U :=
  (entryAnalyticAt_iff _ _).mpr analyticAt_id

theorem EntryAnalyticAt.add {G H : E → Matrix (Fin n) (Fin n) 𝔸} {x : E}
    (hG : EntryAnalyticAt G x) (hH : EntryAnalyticAt H x) :
    EntryAnalyticAt (fun y ↦ G y + H y) x := fun i j ↦ by
  simpa only [Matrix.add_apply] using (hG i j).fun_add (hH i j)

theorem EntryAnalyticAt.mul {G H : E → Matrix (Fin n) (Fin n) 𝔸} {x : E}
    (hG : EntryAnalyticAt G x) (hH : EntryAnalyticAt H x) :
    EntryAnalyticAt (fun y ↦ G y * H y) x := fun i j ↦ by
  simp only [Matrix.mul_apply]
  exact Finset.analyticAt_fun_sum _ fun k _ ↦ (hG i k).fun_mul (hH k j)

theorem EntryAnalyticAt.det {G : E → Matrix (Fin n) (Fin n) 𝔸} {x : E}
    (hG : EntryAnalyticAt G x) : AnalyticAt ℝ (fun y ↦ (G y).det) x := by
  simp only [Matrix.det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ ↦ analyticAt_const.fun_mul
    (Finset.analyticAt_fun_prod _ fun i _ ↦ hG _ _)

theorem EntryAnalyticAt.adjugate {G : E → Matrix (Fin n) (Fin n) 𝔸} {x : E}
    (hG : EntryAnalyticAt G x) : EntryAnalyticAt (fun y ↦ (G y).adjugate) x := by
  intro i j
  simp only [Matrix.adjugate_apply]
  refine EntryAnalyticAt.det fun k l ↦ ?_
  simp only [Matrix.updateRow_apply]
  split_ifs
  exacts [analyticAt_const, hG k l]

theorem EntryAnalyticAt.inv {G : E → Matrix (Fin n) (Fin n) ℝ} {x : E}
    (hG : EntryAnalyticAt G x) (hx : (G x).det ≠ 0) :
    EntryAnalyticAt (fun y ↦ (G y)⁻¹) x := by
  intro i j
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  exact (hG.det.inv hx).fun_mul (hG.adjugate i j)

theorem EntryAnalyticAt.const_smul {G : E → Matrix (Fin n) (Fin n) 𝔸} {x : E} (a : 𝔸)
    (hG : EntryAnalyticAt G x) : EntryAnalyticAt (fun y ↦ a • G y) x := fun i j ↦ by
  simpa only [Matrix.smul_apply, smul_eq_mul] using analyticAt_const.fun_mul (hG i j)

theorem EntryAnalyticAt.transpose {G : E → Matrix (Fin n) (Fin n) 𝔸} {x : E}
    (hG : EntryAnalyticAt G x) : EntryAnalyticAt (fun y ↦ (G y)ᵀ) x :=
  fun i j ↦ hG j i

theorem EntryAnalyticAt.trace {G : E → Matrix (Fin n) (Fin n) 𝔸} {x : E}
    (hG : EntryAnalyticAt G x) : AnalyticAt ℝ (fun y ↦ (G y).trace) x := by
  simp only [Matrix.trace, Matrix.diag]
  exact Finset.analyticAt_fun_sum _ fun i _ ↦ hG i i

theorem EntryAnalyticAt.sub {G H : E → Matrix (Fin n) (Fin n) 𝔸} {x : E}
    (hG : EntryAnalyticAt G x) (hH : EntryAnalyticAt H x) :
    EntryAnalyticAt (fun y ↦ G y - H y) x := fun i j ↦ by
  simpa only [Matrix.sub_apply] using (hG i j).fun_sub (hH i j)

theorem EntryAnalyticAt.comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : F → Matrix (Fin n) (Fin n) 𝔸} {φ : E → F} {x : E}
    (hG : EntryAnalyticAt G (φ x)) (hφ : AnalyticAt ℝ φ x) :
    EntryAnalyticAt (fun y ↦ G (φ y)) x := fun i j ↦ (hG i j).comp hφ

end Entrywise


/-! ### Symplectic blocks and fractional-linear chart maps -/

/-- Real `n × n` square matrices. -/
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

/-- The standard symplectic form on `ℝⁿ ⊕ ℝⁿ`. -/
def symplecticJ (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks 0 1 (-1) 0

/-- The block form of `Mᵀ J M = J` for `M = [[A, B], [C, D]]`. -/
theorem fromBlocks_symplectic_iff (A B C D : Mat n) :
    (Matrix.fromBlocks A B C D)ᵀ * symplecticJ n * Matrix.fromBlocks A B C D = symplecticJ n ↔
      Aᵀ * C = Cᵀ * A ∧ Bᵀ * D = Dᵀ * B ∧ Aᵀ * D - Cᵀ * B = 1 := by
  rw [Matrix.fromBlocks_transpose, symplecticJ, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj]
  simp only [Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg, zero_add, add_zero,
    Matrix.neg_mul]
  constructor
  · rintro ⟨h1, h2, -, h4⟩
    refine ⟨(neg_add_eq_zero.mp h1).symm, (neg_add_eq_zero.mp h4).symm, ?_⟩
    rw [← h2]; abel
  · rintro ⟨h1, h2, h3⟩
    have h3' : Dᵀ * A - Bᵀ * C = 1 := by
      simpa only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.transpose_one] using congrArg Matrix.transpose h3
    refine ⟨neg_add_eq_zero.mpr h1.symm, ?_, ?_, neg_add_eq_zero.mpr h2.symm⟩
    · rw [← h3]; abel
    · rw [← h3']; abel

/-- A real symplectic matrix in `n × n` block form `[[A, B], [C, D]]`, acting on
stacked frames `(Y; X)` and on finite chart coordinates `U = Y X⁻¹`. -/
structure SymplecticBlock (n : ℕ) where
  A : Mat n
  B : Mat n
  C : Mat n
  D : Mat n
  AC : Aᵀ * C = Cᵀ * A
  BD : Bᵀ * D = Dᵀ * B
  AD : Aᵀ * D - Cᵀ * B = 1

namespace SymplecticBlock

/-- The transposed form `Dᵀ A - Bᵀ C = 1` of the condition `AD`. -/
private theorem DA (g : SymplecticBlock n) : g.Dᵀ * g.A - g.Bᵀ * g.C = 1 := by
  simpa only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_one] using congrArg Matrix.transpose g.AD

/-- The underlying `2n × 2n` matrix. -/
def toMat (g : SymplecticBlock n) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks g.A g.B g.C g.D

theorem toMat_symplectic (g : SymplecticBlock n) :
    g.toMatᵀ * symplecticJ n * g.toMat = symplecticJ n :=
  (fromBlocks_symplectic_iff _ _ _ _).mpr ⟨g.AC, g.BD, g.AD⟩

/-- Build a block from a `2n × 2n` matrix preserving `J`. -/
def ofMat (A B C D : Mat n)
    (h : (Matrix.fromBlocks A B C D)ᵀ * symplecticJ n * Matrix.fromBlocks A B C D =
      symplecticJ n) : SymplecticBlock n :=
  let h' := (fromBlocks_symplectic_iff A B C D).mp h
  ⟨A, B, C, D, h'.1, h'.2.1, h'.2.2⟩

theorem toMat_injective {g h : SymplecticBlock n} (e : g.toMat = h.toMat) : g = h := by
  obtain ⟨hA, hB, hC, hD⟩ := Matrix.fromBlocks_inj.mp e
  cases g; cases h
  simp_all

instance : One (SymplecticBlock n) :=
  ⟨⟨1, 0, 0, 1, by simp, by simp, by simp⟩⟩

private theorem mul_symplectic (g h : SymplecticBlock n) :
    (g.toMat * h.toMat)ᵀ * symplecticJ n * (g.toMat * h.toMat) = symplecticJ n := by
  rw [Matrix.transpose_mul]
  calc h.toMatᵀ * g.toMatᵀ * symplecticJ n * (g.toMat * h.toMat)
      = h.toMatᵀ * (g.toMatᵀ * symplecticJ n * g.toMat) * h.toMat := by
        simp only [Matrix.mul_assoc]
    _ = symplecticJ n := by rw [toMat_symplectic, toMat_symplectic]

/-- Composition of symplectic blocks (block matrix multiplication). -/
instance : Mul (SymplecticBlock n) :=
  ⟨fun g h ↦ ofMat (g.A * h.A + g.B * h.C) (g.A * h.B + g.B * h.D)
    (g.C * h.A + g.D * h.C) (g.C * h.B + g.D * h.D) (by
      have := mul_symplectic g h
      rwa [toMat, toMat, Matrix.fromBlocks_multiply] at this)⟩

/-- The symplectic inverse `[[Dᵀ, -Bᵀ], [-Cᵀ, Aᵀ]]`. -/
def invMat (g : SymplecticBlock n) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks g.Dᵀ (-g.Bᵀ) (-g.Cᵀ) g.Aᵀ

theorem invMat_mul (g : SymplecticBlock n) : g.invMat * g.toMat = 1 := by
  have := g.DA
  rw [invMat, toMat, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  simp only [Matrix.neg_mul]
  congr 1
  · rw [g.BD, add_neg_cancel]
  · rw [g.AC, neg_add_cancel]
  · rw [neg_add_eq_sub, g.AD]

theorem mul_invMat (g : SymplecticBlock n) : g.toMat * g.invMat = 1 :=
  mul_eq_one_comm.mp g.invMat_mul

instance : Inv (SymplecticBlock n) :=
  ⟨fun g ↦ ofMat g.Dᵀ (-g.Bᵀ) (-g.Cᵀ) g.Aᵀ (by
    change g.invMatᵀ * symplecticJ n * g.invMat = symplecticJ n
    calc g.invMatᵀ * symplecticJ n * g.invMat
        = g.invMatᵀ * (g.toMatᵀ * symplecticJ n * g.toMat) * g.invMat := by
          rw [toMat_symplectic]
      _ = (g.toMat * g.invMat)ᵀ * symplecticJ n * (g.toMat * g.invMat) := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = symplecticJ n := by
          rw [mul_invMat, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one])⟩

@[simp] theorem one_A : (1 : SymplecticBlock n).A = 1 := rfl
@[simp] theorem one_B : (1 : SymplecticBlock n).B = 0 := rfl
@[simp] theorem one_C : (1 : SymplecticBlock n).C = 0 := rfl
@[simp] theorem one_D : (1 : SymplecticBlock n).D = 1 := rfl
@[simp] theorem mul_A (g h : SymplecticBlock n) : (g * h).A = g.A * h.A + g.B * h.C := rfl
@[simp] theorem mul_B (g h : SymplecticBlock n) : (g * h).B = g.A * h.B + g.B * h.D := rfl
@[simp] theorem mul_C (g h : SymplecticBlock n) : (g * h).C = g.C * h.A + g.D * h.C := rfl
@[simp] theorem mul_D (g h : SymplecticBlock n) : (g * h).D = g.C * h.B + g.D * h.D := rfl
@[simp] theorem inv_A (g : SymplecticBlock n) : g⁻¹.A = g.Dᵀ := rfl
@[simp] theorem inv_B (g : SymplecticBlock n) : g⁻¹.B = -g.Bᵀ := rfl
@[simp] theorem inv_C (g : SymplecticBlock n) : g⁻¹.C = -g.Cᵀ := rfl
@[simp] theorem inv_D (g : SymplecticBlock n) : g⁻¹.D = g.Aᵀ := rfl

theorem toMat_mul (g h : SymplecticBlock n) : (g * h).toMat = g.toMat * h.toMat := by
  rw [toMat, toMat, toMat, Matrix.fromBlocks_multiply]; rfl

theorem toMat_one : (1 : SymplecticBlock n).toMat = 1 := Matrix.fromBlocks_one

theorem toMat_inv (g : SymplecticBlock n) : g⁻¹.toMat = g.invMat := rfl

theorem inv_mul_cancel (g : SymplecticBlock n) : g⁻¹ * g = 1 :=
  toMat_injective (by rw [toMat_mul, toMat_inv, invMat_mul, toMat_one])

theorem mul_inv_cancel (g : SymplecticBlock n) : g * g⁻¹ = 1 :=
  toMat_injective (by rw [toMat_mul, toMat_inv, mul_invMat, toMat_one])

theorem mul_assoc (g h k : SymplecticBlock n) : g * h * k = g * (h * k) :=
  toMat_injective (by simp only [toMat_mul, Matrix.mul_assoc])

theorem one_mul (g : SymplecticBlock n) : 1 * g = g :=
  toMat_injective (by rw [toMat_mul, toMat_one, Matrix.one_mul])

theorem mul_one (g : SymplecticBlock n) : g * 1 = g :=
  toMat_injective (by rw [toMat_mul, toMat_one, Matrix.mul_one])

/-- Symplectic blocks form a group under block multiplication. -/
instance : Group (SymplecticBlock n) where
  mul_assoc := mul_assoc
  one_mul := one_mul
  mul_one := mul_one
  inv_mul_cancel := inv_mul_cancel

/-- The action on frames: `(X, Y) ↦ (C Y + D X, A Y + B X)`, i.e. `g` acts on `(Y; X)`. -/
def frameAct (g : SymplecticBlock n) (X Y : Mat n) : Mat n × Mat n :=
  (g.C * Y + g.D * X, g.A * Y + g.B * X)

/-- Symplectic blocks preserve isotropy `(Xᵀ Y)ᵀ = Xᵀ Y` of frames. -/
theorem frameAct_isotropic (g : SymplecticBlock n) (X Y : Mat n) (h : (Xᵀ * Y).IsSymm) :
    ((g.frameAct X Y).1ᵀ * (g.frameAct X Y).2).IsSymm := by
  have hXY : Yᵀ * X = Xᵀ * Y := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose] using h.eq
  have key : (g.frameAct X Y).1ᵀ * (g.frameAct X Y).2 -
      ((g.frameAct X Y).1ᵀ * (g.frameAct X Y).2)ᵀ =
      Yᵀ * (g.Cᵀ * g.A - g.Aᵀ * g.C) * Y + Yᵀ * (g.Cᵀ * g.B - g.Aᵀ * g.D) * X +
        Xᵀ * (g.Dᵀ * g.A - g.Bᵀ * g.C) * Y + Xᵀ * (g.Dᵀ * g.B - g.Bᵀ * g.D) * X := by
    simp only [frameAct, Matrix.transpose_add, Matrix.transpose_mul,
      Matrix.transpose_transpose]
    noncomm_ring
  rw [show g.Cᵀ * g.A - g.Aᵀ * g.C = 0 by rw [g.AC, sub_self],
    show g.Cᵀ * g.B - g.Aᵀ * g.D = -1 by rw [← g.AD]; abel, g.DA,
    show g.Dᵀ * g.B - g.Bᵀ * g.D = 0 by rw [g.BD, sub_self]] at key
  simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul,
    zero_add, add_zero, hXY, neg_add_cancel] at key
  exact (sub_eq_zero.mp key).symm

/-- **Lagrangian frames are preserved** by the symplectic action, in the convention of
`FKNLagrangianCharts.IsLagrangianFrame` (isotropy and full rank of `fromRows X Y`). -/
theorem preserves_lagrangianFrame (g : SymplecticBlock n) (X Y : Mat n)
    (hF : FKNLagrangianCharts.IsLagrangianFrame X Y) :
    FKNLagrangianCharts.IsLagrangianFrame (g.frameAct X Y).1 (g.frameAct X Y).2 := by
  refine ⟨g.frameAct_isotropic X Y hF.1, ?_⟩
  let P : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := Matrix.fromBlocks g.D g.C g.B g.A
  let Q : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
    Matrix.fromBlocks g.Aᵀ (-g.Cᵀ) (-g.Bᵀ) g.Dᵀ
  have hQP : Q * P = 1 := by
    simp only [Q, P, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one, Matrix.neg_mul]
    congr 1
    · exact (sub_eq_add_neg _ _).symm.trans g.AD
    · rw [g.AC, add_neg_cancel]
    · rw [g.BD, neg_add_cancel]
    · rw [neg_add_eq_sub, g.DA]
  have hP : P.det ≠ 0 := fun h0 ↦ by
    simpa [h0] using congrArg Matrix.det hQP
  have he : Matrix.fromRows (g.frameAct X Y).1 (g.frameAct X Y).2 =
      P * Matrix.fromRows X Y := by
    simp [P, frameAct, Matrix.fromBlocks_mul_fromRows, add_comm]
  rw [he, Matrix.rank_mul_eq_right_of_det_ne_zero P _ hP]
  exact hF.2

/-- The denominator `C U + D` of the fractional-linear map. -/
def denom (g : SymplecticBlock n) (U : Mat n) : Mat n := g.C * U + g.D

/-- The numerator `A U + B` of the fractional-linear map. -/
def numer (g : SymplecticBlock n) (U : Mat n) : Mat n := g.A * U + g.B

end SymplecticBlock

open SymplecticBlock

/-- The fractional-linear chart map `U ↦ (A U + B)(C U + D)⁻¹`. -/
def mobiusMap (g : SymplecticBlock n) (U : Mat n) : Mat n := g.numer U * (g.denom U)⁻¹

/-- Its natural domain `det (C U + D) ≠ 0`. -/
def mobiusDomain (g : SymplecticBlock n) : Set (Mat n) := {U | (g.denom U).det ≠ 0}

/-- On frames `(1, U)` the action is the fractional-linear map in finite coordinates. -/
theorem finiteCoord_frameAct (g : SymplecticBlock n) (U : Mat n) :
    FKNLagrangianCharts.finiteCoord (g.frameAct 1 U).1 (g.frameAct 1 U).2 = mobiusMap g U := by
  simp [FKNLagrangianCharts.finiteCoord, frameAct, mobiusMap, numer, denom]

theorem mobiusMap_mul_denom {g : SymplecticBlock n} {U : Mat n} (hU : U ∈ mobiusDomain g) :
    mobiusMap g U * g.denom U = g.numer U := by
  rw [mobiusMap, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (Ne.isUnit hU), Matrix.mul_one]

/-- **Symmetry**: symplectic fractional-linear maps send symmetric matrices to symmetric
matrices on their domain. -/
theorem mobiusMap_isSymm (g : SymplecticBlock n) {U : Mat n} (hU : U.IsSymm)
    (hD : U ∈ mobiusDomain g) : (mobiusMap g U).IsSymm := by
  rw [← finiteCoord_frameAct]
  refine FKNLagrangianCharts.finiteCoord_isSymm _ _ (g.frameAct_isotropic 1 U ?_) ?_
  · simpa only [Matrix.transpose_one, Matrix.one_mul] using hU
  · simpa [FKNLagrangianCharts.InFiniteChart, frameAct, mobiusDomain, denom] using hD

theorem entryAnalyticAt_denom (g : SymplecticBlock n) (U : Mat n) :
    EntryAnalyticAt g.denom U :=
  ((EntryAnalyticAt.const _ U).mul (entryAnalyticAt_id U)).add (EntryAnalyticAt.const _ U)

theorem entryAnalyticAt_numer (g : SymplecticBlock n) (U : Mat n) :
    EntryAnalyticAt g.numer U :=
  ((EntryAnalyticAt.const _ U).mul (entryAnalyticAt_id U)).add (EntryAnalyticAt.const _ U)

theorem continuous_det_denom (g : SymplecticBlock n) :
    Continuous fun U ↦ (g.denom U).det :=
  continuous_iff_continuousAt.mpr fun U ↦ (entryAnalyticAt_denom g U).det.continuousAt

theorem mobiusDomain_isOpen (g : SymplecticBlock n) : IsOpen (mobiusDomain g) :=
  isOpen_ne.preimage (continuous_det_denom g)

theorem entryAnalyticAt_mobiusMap (g : SymplecticBlock n) {U : Mat n}
    (hU : U ∈ mobiusDomain g) : EntryAnalyticAt (mobiusMap g) U :=
  (entryAnalyticAt_numer g U).mul ((entryAnalyticAt_denom g U).inv hU)

/-- **Analyticity**: the chart map is real-analytic on its open domain. -/
theorem mobiusMap_analyticAt (g : SymplecticBlock n) {U : Mat n}
    (hU : U ∈ mobiusDomain g) : AnalyticAt ℝ (mobiusMap g) U :=
  (entryAnalyticAt_iff _ _).mp (entryAnalyticAt_mobiusMap g hU)

theorem mobiusMap_analyticOnNhd (g : SymplecticBlock n) :
    AnalyticOnNhd ℝ (mobiusMap g) (mobiusDomain g) := fun _ hU ↦ mobiusMap_analyticAt g hU

theorem denom_mul (g h : SymplecticBlock n) {U : Mat n} (hU : U ∈ mobiusDomain h) :
    (g * h).denom U = g.denom (mobiusMap h U) * h.denom U := by
  have e := mobiusMap_mul_denom hU
  simp only [denom, numer] at e ⊢
  rw [Matrix.add_mul, Matrix.mul_assoc, e]
  simp only [mul_C, mul_D, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
  abel

theorem numer_mul (g h : SymplecticBlock n) {U : Mat n} (hU : U ∈ mobiusDomain h) :
    (g * h).numer U = g.numer (mobiusMap h U) * h.denom U := by
  have e := mobiusMap_mul_denom hU
  simp only [denom, numer] at e ⊢
  rw [Matrix.add_mul, Matrix.mul_assoc, e]
  simp only [mul_A, mul_B, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
  abel

/-- Domain of a composite, on the domain of the first map applied. -/
theorem mem_mobiusDomain_mul_iff (g h : SymplecticBlock n) {U : Mat n}
    (hU : U ∈ mobiusDomain h) : U ∈ mobiusDomain (g * h) ↔ mobiusMap h U ∈ mobiusDomain g := by
  simp only [mobiusDomain, Set.mem_ofPred_eq, denom_mul g h hU, Matrix.det_mul]
  exact ⟨fun h' h0 ↦ h' (by rw [h0, zero_mul]), fun h' ↦ mul_ne_zero h' hU⟩

/-- **Cocycle law** for the fractional-linear chart maps. -/
theorem mobiusMap_mul (g h : SymplecticBlock n) {U : Mat n} (hU : U ∈ mobiusDomain h) :
    mobiusMap (g * h) U = mobiusMap g (mobiusMap h U) := by
  rw [mobiusMap, numer_mul g h hU, denom_mul g h hU, Matrix.mul_inv_rev, Matrix.mul_assoc,
    ← Matrix.mul_assoc (h.denom U), Matrix.mul_nonsing_inv _ (Ne.isUnit hU), Matrix.one_mul]
  rfl

@[simp] theorem mobiusMap_one (U : Mat n) : mobiusMap 1 U = U := by
  simp [mobiusMap, numer, denom]

theorem one_mem_mobiusDomain (U : Mat n) : U ∈ mobiusDomain (1 : SymplecticBlock n) := by
  simp [mobiusDomain, denom]

/-- The image of the domain of `g` lies in the domain of `g⁻¹`. -/
theorem mobiusMap_mem_domain_inv (g : SymplecticBlock n) {U : Mat n}
    (hU : U ∈ mobiusDomain g) : mobiusMap g U ∈ mobiusDomain g⁻¹ :=
  (mem_mobiusDomain_mul_iff g⁻¹ g hU).mp (by rw [inv_mul_cancel]; exact one_mem_mobiusDomain U)

/-- **Inverse law**: `g⁻¹` undoes `g` on the domain of `g`. -/
theorem mobiusMap_inv (g : SymplecticBlock n) {U : Mat n} (hU : U ∈ mobiusDomain g) :
    mobiusMap g⁻¹ (mobiusMap g U) = U := by
  rw [← mobiusMap_mul g⁻¹ g hU, inv_mul_cancel, mobiusMap_one]

theorem mobiusMap_inv' (g : SymplecticBlock n) {V : Mat n} (hV : V ∈ mobiusDomain g⁻¹) :
    mobiusMap g (mobiusMap g⁻¹ V) = V := by
  simpa only [inv_inv] using mobiusMap_inv g⁻¹ hV

/-! #### The `FKNLagrangianCharts` moves as symplectic blocks -/

/-- The finite-chart shear `(X, Y) ↦ (X, Y + S X)`, for symmetric `S`. -/
def shear (S : Mat n) (hS : S.IsSymm) : SymplecticBlock n :=
  ⟨1, S, 0, 1, by simp, by simpa using hS.eq, by simp⟩

theorem frameAct_shear (S : Mat n) (hS : S.IsSymm) (X Y : Mat n) :
    (shear S hS).frameAct X Y = (X, Y + S * X) := by
  simp [shear, frameAct]

theorem mobiusMap_shear (S : Mat n) (hS : S.IsSymm) (U : Mat n) :
    mobiusMap (shear S hS) U = U + S ∧ U ∈ mobiusDomain (shear S hS) := by
  simp [shear, mobiusMap, mobiusDomain, numer, denom]

/-- A trace-free shear preserves the finite-chart trace equation exactly. -/
theorem trace_mobiusMap_shear (S : Mat n) (hS : S.IsSymm) (ht : S.trace = 0) (U : Mat n) :
    (mobiusMap (shear S hS) U).trace = U.trace := by
  rw [(mobiusMap_shear S hS U).1, FKNLagrangianCharts.trace_shear U S ht]

/-- The inverse-chart transition `V ↦ V (1 + S V)⁻¹` of a shear. -/
def lowerShear (S : Mat n) (hS : S.IsSymm) : SymplecticBlock n :=
  ⟨1, 0, S, 1, by simpa using hS.eq.symm, by simp, by simp⟩

theorem mobiusMap_lowerShear (S : Mat n) (hS : S.IsSymm) (V : Mat n) :
    mobiusMap (lowerShear S hS) V = FKNLagrangianCharts.shearCoord S V := by
  simp [lowerShear, mobiusMap, numer, denom, FKNLagrangianCharts.shearCoord, add_comm]

/-- The inverse coordinates of a sheared frame are moved by the symplectic block
`lowerShear S`; together with `frameAct_shear` both chart transitions are symplectic. -/
theorem inverseCoord_shear_mobius (X Y S : Mat n) (hS : S.IsSymm)
    (hY : FKNLagrangianCharts.InInverseChart Y) :
    FKNLagrangianCharts.inverseCoord X (Y + S * X) =
      mobiusMap (lowerShear S hS) (FKNLagrangianCharts.inverseCoord X Y) := by
  rw [mobiusMap_lowerShear, FKNLagrangianCharts.inverseCoord_shear X Y S hY]

/-- Congruence `U ↦ P U Pᵀ` by an invertible `P`. -/
def congruence (P : Mat n) (hP : P.det ≠ 0) : SymplecticBlock n :=
  ⟨P, 0, 0, (Pᵀ)⁻¹, by simp, by simp, by
    rw [Matrix.transpose_zero, Matrix.zero_mul, sub_zero,
      Matrix.mul_nonsing_inv _ (by rw [Matrix.det_transpose]; exact Ne.isUnit hP)]⟩

theorem mobiusMap_congruence (P : Mat n) (hP : P.det ≠ 0) (U : Mat n) :
    mobiusMap (congruence P hP) U = P * U * Pᵀ := by
  have hu : IsUnit Pᵀ.det := by rw [Matrix.det_transpose]; exact Ne.isUnit hP
  simp [congruence, mobiusMap, numer, denom, Matrix.nonsing_inv_nonsing_inv _ hu]

/-- The chart swap `U ↦ -U⁻¹` between the finite and inverse charts. -/
def chartSwap (n : ℕ) : SymplecticBlock n :=
  ⟨0, 1, -1, 0, by simp, by simp, by simp⟩

theorem mobiusMap_chartSwap {U : Mat n} (hU : U.det ≠ 0) :
    mobiusMap (chartSwap n) U = -U⁻¹ := by
  have h : (-U)⁻¹ = -U⁻¹ :=
    Matrix.inv_eq_left_inv (by rw [neg_mul_neg, Matrix.nonsing_inv_mul _ (Ne.isUnit hU)])
  simp [chartSwap, mobiusMap, numer, denom, h]

/-! ### Identity principle and rigidity of symplectic chart maps -/

section Identity

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **Identity principle on open subsets**: real-analytic maps agreeing on a nonempty open
subset of a preconnected set agree on the whole set. -/
theorem eqOn_of_eqOn_open {F G : E → W} {Ω V : Set E} (hF : AnalyticOnNhd ℝ F Ω)
    (hG : AnalyticOnNhd ℝ G Ω) (hΩ : IsPreconnected Ω) (hV : IsOpen V) (hVΩ : V ⊆ Ω)
    (hne : V.Nonempty) (h : Set.EqOn F G V) : Set.EqOn F G Ω := by
  obtain ⟨x, hx⟩ := hne
  exact hF.eqOn_of_preconnected_of_eventuallyEq hG hΩ (hVΩ hx)
    (Filter.eventuallyEq_of_mem (hV.mem_nhds hx) h)

/-- **Continuation of symplectic chart maps along an analytic parametrization**: two
fractional-linear chart maps agreeing on the image of a nonempty open subset of a
preconnected parameter domain agree on the image of the whole domain. Applied to graph
parametrizations this is the hypersurface-level version. -/
theorem mobiusMap_eqOn_of_chart (g₁ g₂ : SymplecticBlock n) {φ : E → Mat n} {Ω V : Set E}
    (hφ : AnalyticOnNhd ℝ φ Ω) (hΩ : IsPreconnected Ω)
    (hdom : ∀ y ∈ Ω, φ y ∈ mobiusDomain g₁ ∧ φ y ∈ mobiusDomain g₂)
    (hV : IsOpen V) (hVΩ : V ⊆ Ω) (hne : V.Nonempty)
    (h : ∀ y ∈ V, mobiusMap g₁ (φ y) = mobiusMap g₂ (φ y)) :
    ∀ y ∈ Ω, mobiusMap g₁ (φ y) = mobiusMap g₂ (φ y) :=
  eqOn_of_eqOn_open (F := fun y ↦ mobiusMap g₁ (φ y)) (G := fun y ↦ mobiusMap g₂ (φ y))
    (fun y hy ↦ (mobiusMap_analyticAt g₁ (hdom y hy).1).comp (hφ y hy))
    (fun y hy ↦ (mobiusMap_analyticAt g₂ (hdom y hy).2).comp (hφ y hy)) hΩ hV hVΩ hne h

end Identity

section Graph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Graph parametrizations `y ↦ C.ι y + f y • 1` of hypersurfaces are analytic where `f` is. -/
theorem analyticAt_graphLift (C : FKNSecondJetProlongation.TraceFreeChart n E) {f : E → ℝ} {y : E}
    (hf : AnalyticAt ℝ f y) : AnalyticAt ℝ (FKNModelComparison.graphLift C f) y := by
  have hι : AnalyticAt ℝ (fun y ↦ C.ι y) y := (LinearMap.toContinuousLinearMap C.ι).analyticAt y
  exact hι.add (hf.smul analyticAt_const)

/-- Hypersurface-level continuation for chart maps over an analytic graph. -/
theorem mobiusMap_eqOn_graph (C : FKNSecondJetProlongation.TraceFreeChart n E) (g₁ g₂ : SymplecticBlock n)
    {f : E → ℝ} {Ω V : Set E} (hf : AnalyticOnNhd ℝ f Ω) (hΩ : IsPreconnected Ω)
    (hdom : ∀ y ∈ Ω, FKNModelComparison.graphLift C f y ∈ mobiusDomain g₁ ∧
      FKNModelComparison.graphLift C f y ∈ mobiusDomain g₂)
    (hV : IsOpen V) (hVΩ : V ⊆ Ω) (hne : V.Nonempty)
    (h : ∀ y ∈ V, mobiusMap g₁ (FKNModelComparison.graphLift C f y) =
      mobiusMap g₂ (FKNModelComparison.graphLift C f y)) :
    ∀ y ∈ Ω, mobiusMap g₁ (FKNModelComparison.graphLift C f y) =
      mobiusMap g₂ (FKNModelComparison.graphLift C f y) :=
  mobiusMap_eqOn_of_chart g₁ g₂ (fun y hy ↦ analyticAt_graphLift C (hf y hy)) hΩ hdom hV hVΩ
    hne h

/-- The trace section of the frame `g · (1, U)` as a function of `U`; it is a polynomial,
defined at every matrix, including off the chart domain of `g`. -/
def pulledTraceSection (g : SymplecticBlock n) (U : Mat n) : ℝ :=
  FKNLagrangianCharts.traceSection (g.frameAct 1 U).1 (g.frameAct 1 U).2

theorem analyticAt_pulledTraceSection (g : SymplecticBlock n) (U : Mat n) :
    AnalyticAt ℝ (pulledTraceSection g) U := by
  have hX : EntryAnalyticAt (fun U : Mat n ↦ (g.frameAct 1 U).1) U := by
    rw [show (fun U : Mat n ↦ (g.frameAct 1 U).1) = g.denom by funext U; simp [frameAct, denom]]
    exact entryAnalyticAt_denom g U
  have hY : EntryAnalyticAt (fun U : Mat n ↦ (g.frameAct 1 U).2) U := by
    rw [show (fun U : Mat n ↦ (g.frameAct 1 U).2) = g.numer by funext U; simp [frameAct, numer]]
    exact entryAnalyticAt_numer g U
  exact (hX.adjugate.mul hY).trace

theorem pulledTraceSection_one (U : Mat n) : pulledTraceSection 1 U = U.trace := by
  simp [pulledTraceSection, frameAct, FKNLagrangianCharts.traceSection]

/-- **Projective hyperplane rigidity**: if the trace section of the frames `g · (1, U(y))`
vanishes on a nonempty open part of a connected analytic graph hypersurface, it vanishes
on the whole connected chart. -/
theorem projective_hyperplane_rigidity (C : FKNSecondJetProlongation.TraceFreeChart n E)
    (g : SymplecticBlock n) {f : E → ℝ} {Ω V : Set E} (hf : AnalyticOnNhd ℝ f Ω)
    (hΩ : IsPreconnected Ω) (hV : IsOpen V) (hVΩ : V ⊆ Ω) (hne : V.Nonempty)
    (h : ∀ y ∈ V, pulledTraceSection g (FKNModelComparison.graphLift C f y) = 0) :
    ∀ y ∈ Ω, pulledTraceSection g (FKNModelComparison.graphLift C f y) = 0 :=
  eqOn_of_eqOn_open (G := fun _ ↦ (0 : ℝ))
    (fun y hy ↦ (analyticAt_pulledTraceSection g _).comp (analyticAt_graphLift C (hf y hy)))
    (fun _ _ ↦ analyticAt_const) hΩ hV hVΩ hne h

/-- For `g = 1` the rigidity says: a graph over a trace-free chart lying in the trace
hyperplane on a nonempty open set is the trace hyperplane on the whole connected chart. -/
theorem graph_flat_of_open (C : FKNSecondJetProlongation.TraceFreeChart n E) (hn : 1 ≤ n)
    {f : E → ℝ} {Ω V : Set E} (hf : AnalyticOnNhd ℝ f Ω) (hΩ : IsPreconnected Ω)
    (hV : IsOpen V) (hVΩ : V ⊆ Ω) (hne : V.Nonempty) (h : ∀ y ∈ V, f y = 0) :
    ∀ y ∈ Ω, f y = 0 := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have key := projective_hyperplane_rigidity C 1 hf hΩ hV hVΩ hne (fun y hy ↦ by
    rw [pulledTraceSection_one, FKNModelComparison.trace_graphLift, h y hy, mul_zero])
  intro y hy
  have := key y hy
  rw [pulledTraceSection_one, FKNModelComparison.trace_graphLift] at this
  exact (mul_eq_zero.mp this).resolve_left hnR

end Graph

/-- A matrix commuting with every symmetric matrix is scalar. -/
theorem eq_smul_one_of_commute_symm {A : Mat n} (h : ∀ U : Mat n, U.IsSymm → A * U = U * A)
    (k : Fin n) : A = A k k • 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij
    by_cases hik : i = k
    · subst hik; simp
    · have hs : (Matrix.single i k (1 : ℝ) + Matrix.single k i 1).IsSymm := by
        simp [Matrix.IsSymm, Matrix.transpose_add, add_comm]
      have e := congrFun₂ (h _ hs) i k
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply,
        Matrix.mul_single_apply_same, Matrix.single_mul_apply_same] at e
      rw [Matrix.mul_single_apply_of_ne (hbj := Ne.symm hik),
        Matrix.single_mul_apply_of_ne (h := hik)] at e
      simpa using e
  · have hs : (Matrix.single j j (1 : ℝ)).IsSymm := by simp [Matrix.IsSymm]
    have e := congrFun₂ (h _ hs) i j
    rw [Matrix.mul_single_apply_same, Matrix.single_mul_apply_of_ne (h := hij)] at e
    simpa [hij] using e

/-- **Fixed-point rigidity**: a symplectic chart map that fixes every symmetric matrix of a
nonempty open set (relative to the symmetric matrices) is `± 1`. -/
theorem symplectic_eq_sign_of_fix_open {g : SymplecticBlock n} {O : Set (Mat n)}
    (hO : IsOpen O) (hne : ∃ U ∈ O, U.IsSymm)
    (hfix : ∀ U ∈ O, U.IsSymm → U ∈ mobiusDomain g ∧ mobiusMap g U = U) :
    ∃ c : ℝ, c ^ 2 = 1 ∧ g.A = c • 1 ∧ g.B = 0 ∧ g.C = 0 ∧ g.D = c • 1 := by
  -- the polynomial identity `A U + B = U (C U + D)` on the open set, through `M ↦ M + Mᵀ`
  let P : Mat n → Mat n := fun M ↦ g.numer (M + Mᵀ) - (M + Mᵀ) * g.denom (M + Mᵀ)
  have hPan : AnalyticOnNhd ℝ P Set.univ := by
    intro M _
    have hs : EntryAnalyticAt (fun M : Mat n ↦ M + Mᵀ) M :=
      (entryAnalyticAt_id M).add (entryAnalyticAt_id M).transpose
    exact (entryAnalyticAt_iff _ _).mp
      ((((EntryAnalyticAt.const g.A M).mul hs).add (EntryAnalyticAt.const g.B M)).sub
        (hs.mul (((EntryAnalyticAt.const g.C M).mul hs).add (EntryAnalyticAt.const g.D M))))
  have hcont : Continuous fun M : Mat n ↦ M + Mᵀ := continuous_id.add continuous_id.matrix_transpose
  obtain ⟨U₀, hU₀, hU₀s⟩ := hne
  have hhalf (U : Mat n) (hU : U.IsSymm) : (1 / 2 : ℝ) • U + ((1 / 2 : ℝ) • U)ᵀ = U := by
    rw [Matrix.transpose_smul, hU.eq, ← add_smul]; norm_num
  have hP0 := eqOn_of_eqOn_open (G := fun _ ↦ (0 : Mat n)) hPan (fun _ _ ↦ analyticAt_const)
    isPreconnected_univ (hO.preimage hcont) (Set.subset_univ _)
    ⟨(1 / 2 : ℝ) • U₀, by rw [Set.mem_preimage, hhalf U₀ hU₀s]; exact hU₀⟩ (by
      intro M hM
      have hs : (M + Mᵀ).IsSymm := by
        simp [Matrix.IsSymm, Matrix.transpose_add, add_comm]
      obtain ⟨hd, hm⟩ := hfix _ hM hs
      have e := mobiusMap_mul_denom hd
      rw [hm] at e
      simp only [P, e, sub_self])
  have hid (U : Mat n) (hU : U.IsSymm) : g.numer U = U * g.denom U := by
    have := hP0 (Set.mem_univ ((1 / 2 : ℝ) • U))
    simp only [P, hhalf U hU] at this
    exact sub_eq_zero.mp this
  have hB : g.B = 0 := by simpa [numer, denom] using hid 0 Matrix.isSymm_zero
  have h1 : g.A = g.C + g.D := by simpa [numer, denom, hB] using hid 1 Matrix.isSymm_one
  have h2 := hid ((2 : ℝ) • 1) (Matrix.isSymm_one.smul _)
  simp only [numer, denom, hB, add_zero, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    Matrix.one_mul, smul_add, smul_smul] at h2
  have hC : g.C = 0 := by
    rw [h1, smul_add] at h2
    have h4 : ((2 * 2 : ℝ) - 2) • g.C = 0 := by rw [sub_smul, ← add_right_cancel h2, sub_self]
    exact (smul_eq_zero.mp h4).resolve_left (by norm_num)
  have hAD : g.A = g.D := by rw [h1, hC, zero_add]
  have hcomm (U : Mat n) (hU : U.IsSymm) : g.A * U = U * g.A := by
    simpa [numer, denom, hB, hC, ← hAD] using hid U hU
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    exact ⟨1, by norm_num, Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _,
      Subsingleton.elim _ _⟩
  · let k : Fin n := ⟨0, hn⟩
    have hA := eq_smul_one_of_commute_symm hcomm k
    refine ⟨g.A k k, ?_, hA, hB, hC, hAD ▸ hA⟩
    have e := congrFun₂ g.AD k k
    rw [← hAD, hC, hA] at e
    simpa [sq] using e

/-- **Rigidity of symplectic fractional-linear maps on open subsets of `Sym_n(ℝ)`**: two
chart maps agreeing on the symmetric matrices of a nonempty open set differ by a sign. -/
theorem mobiusMap_eq_of_eqOn_open {g₁ g₂ : SymplecticBlock n} {O : Set (Mat n)}
    (hO : IsOpen O) (hne : ∃ U ∈ O, U.IsSymm)
    (h : ∀ U ∈ O, U.IsSymm → U ∈ mobiusDomain g₁ ∧ U ∈ mobiusDomain g₂ ∧
      mobiusMap g₁ U = mobiusMap g₂ U) :
    ∃ c : ℝ, c ^ 2 = 1 ∧ g₁.A = c • g₂.A ∧ g₁.B = c • g₂.B ∧ g₁.C = c • g₂.C ∧
      g₁.D = c • g₂.D := by
  obtain ⟨c, hc, hA, hB, hC, hD⟩ := symplectic_eq_sign_of_fix_open (g := g₂⁻¹ * g₁) hO hne
    (by
      intro U hU hs
      obtain ⟨h1, h2, he⟩ := h U hU hs
      have hm : mobiusMap g₁ U ∈ mobiusDomain g₂⁻¹ := he ▸ mobiusMap_mem_domain_inv g₂ h2
      refine ⟨(mem_mobiusDomain_mul_iff _ _ h1).mpr hm, ?_⟩
      rw [mobiusMap_mul _ _ h1, he, mobiusMap_inv g₂ h2])
  have hk : (g₂⁻¹ * g₁).toMat = c • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) := by
    rw [toMat, hA, hB, hC, hD, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, smul_zero]
  have e : g₁.toMat = g₂.toMat * (g₂⁻¹ * g₁).toMat := by
    rw [← toMat_mul, mul_inv_cancel_left]
  rw [hk, Matrix.mul_smul, Matrix.mul_one, toMat, toMat, Matrix.fromBlocks_smul] at e
  exact ⟨c, hc, Matrix.fromBlocks_inj.mp e⟩

/-- Consequently the two chart maps have the same domain and agree on all of it. -/
theorem mobiusMap_eq_everywhere {g₁ g₂ : SymplecticBlock n} {O : Set (Mat n)}
    (hO : IsOpen O) (hne : ∃ U ∈ O, U.IsSymm)
    (h : ∀ U ∈ O, U.IsSymm → U ∈ mobiusDomain g₁ ∧ U ∈ mobiusDomain g₂ ∧
      mobiusMap g₁ U = mobiusMap g₂ U) :
    mobiusDomain g₁ = mobiusDomain g₂ ∧ ∀ U, mobiusMap g₁ U = mobiusMap g₂ U := by
  obtain ⟨c, hc, hA, hB, hC, hD⟩ := mobiusMap_eq_of_eqOn_open hO hne h
  have hc0 : c ≠ 0 := by rintro rfl; norm_num at hc
  have hden (U : Mat n) : g₁.denom U = c • g₂.denom U := by
    simp [denom, hC, hD, smul_add]
  have hnum (U : Mat n) : g₁.numer U = c • g₂.numer U := by
    simp [numer, hA, hB, smul_add]
  refine ⟨?_, fun U ↦ ?_⟩
  · ext U
    simp [mobiusDomain, hden, hc0]
  · by_cases hU : (g₂.denom U).det = 0
    · have h0 : (g₁.denom U).det = 0 := by rw [hden, Matrix.det_smul, hU, mul_zero]
      rw [mobiusMap, mobiusMap,
        Matrix.nonsing_inv_apply_not_isUnit _ (by rw [h0]; exact not_isUnit_zero),
        Matrix.nonsing_inv_apply_not_isUnit _ (by rw [hU]; exact not_isUnit_zero),
        Matrix.mul_zero, Matrix.mul_zero]
    · let _ := invertibleOfNonzero hc0
      rw [mobiusMap, mobiusMap, hden, hnum, Matrix.inv_smul (k := c) (h := Ne.isUnit hU), Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, mul_invOf_self, one_smul]

/-! ### Single-map continuation on connected atlases -/

/-- **Single-map continuation (clopen argument).** On a preconnected nonempty space, if every
point has an open neighbourhood identified with some model, and identifications on open sets
with a nonempty overlap use the same model, then exactly one model works near every point. -/
theorem single_map_continuation_connected {M Model : Type*} [TopologicalSpace M]
    [PreconnectedSpace M] [Nonempty M] (Good : Set M → Model → Prop)
    (hloc : ∀ x : M, ∃ V : Set M, IsOpen V ∧ x ∈ V ∧ ∃ m, Good V m)
    (hrigid : ∀ V₁ V₂ m₁ m₂, IsOpen V₁ → IsOpen V₂ → (V₁ ∩ V₂).Nonempty →
      Good V₁ m₁ → Good V₂ m₂ → m₁ = m₂) :
    ∃! m : Model, ∀ x : M, ∃ V : Set M, IsOpen V ∧ x ∈ V ∧ Good V m := by
  obtain ⟨V₀, hV₀, hx₀, m₀, hm₀⟩ := hloc (Classical.arbitrary M)
  let S : Set M := {x | ∃ V : Set M, IsOpen V ∧ x ∈ V ∧ Good V m₀}
  have hSo : IsOpen S := by
    refine isOpen_iff_forall_mem_open.mpr fun x hx ↦ ?_
    obtain ⟨V, hV, hxV, hg⟩ := hx
    exact ⟨V, fun y hy ↦ ⟨V, hV, hy, hg⟩, hV, hxV⟩
  have hSc : IsClosed S := by
    refine isOpen_compl_iff.mp (isOpen_iff_forall_mem_open.mpr fun x hx ↦ ?_)
    obtain ⟨V, hV, hxV, m, hm⟩ := hloc x
    refine ⟨V, fun y hyV hyS ↦ hx ?_, hV, hxV⟩
    obtain ⟨W, hW, hyW, hg⟩ := hyS
    have := hrigid V W m m₀ hV hW ⟨y, hyV, hyW⟩ hm hg
    exact ⟨V, hV, hxV, this ▸ hm⟩
  have hS := IsClopen.eq_univ ⟨hSc, hSo⟩ ⟨_, V₀, hV₀, hx₀, hm₀⟩
  refine ⟨m₀, fun x ↦ (hS ▸ Set.mem_univ x : x ∈ S), fun m hm ↦ ?_⟩
  obtain ⟨V, hV, hxV, hg⟩ := hm (Classical.arbitrary M)
  obtain ⟨W, hW, hxW, hg₀⟩ := (hS ▸ Set.mem_univ (Classical.arbitrary M) :
    Classical.arbitrary M ∈ S)
  exact hrigid V W m m₀ hV hW ⟨_, hxV, hxW⟩ hg hg₀

/-- **Single symplectic chart map on a connected open piece of `Sym_n(ℝ)`.** If a map `T` is
given near every point of `M = O ∩ Sym_n(ℝ)` by some symplectic fractional-linear map, and
`M` is preconnected, then one symplectic block gives `T` on all of `M`. -/
theorem single_symplectic_map_of_locally_symplectic {O : Set (Mat n)} (hO : IsOpen O)
    (hM : IsPreconnected {U : Mat n | U ∈ O ∧ U.IsSymm}) (hne : ∃ U ∈ O, U.IsSymm)
    (T : Mat n → Mat n)
    (hloc : ∀ U ∈ O, U.IsSymm → ∃ W : Set (Mat n), IsOpen W ∧ U ∈ W ∧
      ∃ g : SymplecticBlock n, ∀ V ∈ W, V ∈ O → V.IsSymm →
        V ∈ mobiusDomain g ∧ T V = mobiusMap g V) :
    ∃ g : SymplecticBlock n, ∀ U ∈ O, U.IsSymm → U ∈ mobiusDomain g ∧ T U = mobiusMap g U := by
  let M := {U : Mat n | U ∈ O ∧ U.IsSymm}
  have : PreconnectedSpace M := Subtype.preconnectedSpace hM
  obtain ⟨U₀, hU₀, hs₀⟩ := hne
  have : Nonempty M := ⟨⟨U₀, hU₀, hs₀⟩⟩
  let Good : Set M → Set (Mat n) × (Mat n → Mat n) → Prop := fun V m ↦
    ∃ g : SymplecticBlock n, mobiusDomain g = m.1 ∧ mobiusMap g = m.2 ∧
      ∀ x ∈ V, (x : Mat n) ∈ m.1 ∧ T x = m.2 x
  obtain ⟨m, hm, -⟩ := single_map_continuation_connected Good
    (fun x ↦ by
      obtain ⟨W, hW, hxW, g, hg⟩ := hloc x.1 x.2.1 x.2.2
      exact ⟨Subtype.val ⁻¹' W, hW.preimage continuous_subtype_val, hxW,
        (mobiusDomain g, mobiusMap g), g, rfl, rfl, fun y hy ↦ hg y hy y.2.1 y.2.2⟩)
    (by
      rintro V₁ V₂ ⟨D₁, f₁⟩ ⟨D₂, f₂⟩ hV₁ hV₂ ⟨x, hx₁, hx₂⟩ ⟨g₁, rfl, rfl, h₁⟩ ⟨g₂, rfl, rfl, h₂⟩
      obtain ⟨W₁, hW₁, rfl⟩ := isOpen_induced_iff.mp hV₁
      obtain ⟨W₂, hW₂, rfl⟩ := isOpen_induced_iff.mp hV₂
      obtain ⟨hD, hf⟩ := mobiusMap_eq_everywhere (g₁ := g₁) (g₂ := g₂)
        ((hW₁.inter hW₂).inter hO) ⟨x, ⟨⟨hx₁, hx₂⟩, x.2.1⟩, x.2.2⟩ (by
          rintro U ⟨⟨hU₁, hU₂⟩, hUO⟩ hUs
          obtain ⟨d₁, t₁⟩ := h₁ ⟨U, hUO, hUs⟩ hU₁
          obtain ⟨d₂, t₂⟩ := h₂ ⟨U, hUO, hUs⟩ hU₂
          exact ⟨d₁, d₂, t₁.symm.trans t₂⟩)
      simp only [hD, funext hf])
  obtain ⟨-, -, -, g, hD, hf, -⟩ := hm ⟨U₀, hU₀, hs₀⟩
  refine ⟨g, fun U hU hs ↦ ?_⟩
  obtain ⟨W, -, hUW, g', hD', hf', hg'⟩ := hm ⟨U, hU, hs⟩
  rw [hD, hf]
  exact hg' _ hUW

/-! #### Connected analytic hypersurfaces and global models -/

/-- A connected real-analytic piece of the hypersurface `{F = 0}`: a preconnected parameter
domain with an analytic parametrization into the zero set. -/
structure AnalyticHypersurfacePiece (n : ℕ) (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] (F : Mat n → ℝ) where
  dom : Set E
  isPreconnected : IsPreconnected dom
  param : E → Mat n
  analytic : AnalyticOnNhd ℝ param dom
  onF : ∀ y ∈ dom, F (param y) = 0

section Hypersurface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Mat n → ℝ}

/-- **Global model continuation**: if a connected analytic hypersurface piece of `{F = 0}`
lies in the zero set of an analytic model `P` over a nonempty open part of its parameter
domain, then `F` and `P` vanish together on the whole piece. -/
theorem global_model_continuation (M : AnalyticHypersurfacePiece n E F) (P : Mat n → ℝ)
    (hP : ∀ y ∈ M.dom, AnalyticAt ℝ P (M.param y)) {V : Set E} (hV : IsOpen V)
    (hVM : V ⊆ M.dom) (hne : V.Nonempty) (hloc : ∀ y ∈ V, P (M.param y) = 0) :
    ∀ y ∈ M.dom, F (M.param y) = 0 ∧ P (M.param y) = 0 := by
  have h := eqOn_of_eqOn_open (F := fun y ↦ P (M.param y)) (G := fun _ ↦ (0 : ℝ))
    (fun y hy ↦ (hP y hy).comp (M.analytic y hy)) (fun _ _ ↦ analyticAt_const)
    M.isPreconnected hV hVM hne hloc
  exact fun y hy ↦ ⟨M.onF y hy, h hy⟩

/-- **Global trace linearization**: a connected analytic hypersurface piece that lies in the
hyperplane `tr (U - U₀) = 0` on a nonempty open part lies in it everywhere. -/
theorem global_trace_linearization_of_connected (M : AnalyticHypersurfacePiece n E F)
    (U₀ : Mat n) {V : Set E} (hV : IsOpen V) (hVM : V ⊆ M.dom) (hne : V.Nonempty)
    (hloc : ∀ y ∈ V, (M.param y - U₀).trace = 0) :
    ∀ y ∈ M.dom, F (M.param y) = 0 ∧ (M.param y - U₀).trace = 0 :=
  global_model_continuation M (fun U ↦ (U - U₀).trace)
    (fun _ _ ↦ ((entryAnalyticAt_id _).sub (EntryAnalyticAt.const U₀ _)).trace) hV hVM hne hloc

theorem analyticAt_cayleyDef (c : ℝ) (U : Mat n) :
    AnalyticAt ℝ (FKNModelComparison.cayleyDef (n := n) c) U := by
  have hid := entryAnalyticAt_id U
  unfold FKNModelComparison.cayleyDef
  split_ifs
  · exact hid.trace
  · unfold FKNModelComparison.cayleyPosDef
    exact analyticAt_const.fun_mul
      (((EntryAnalyticAt.const 1 U).add (hid.const_smul _)).det.fun_sub
        ((EntryAnalyticAt.const 1 U).sub (hid.const_smul _)).det)
  · unfold FKNModelComparison.cayleyNegDef
    have hmap : EntryAnalyticAt (fun V : Mat n ↦ V.map Complex.ofReal) U := fun i j ↦
      Complex.ofRealCLM.analyticAt _ |>.comp (hid i j)
    have hdet := ((EntryAnalyticAt.const 1 U).add (hmap.const_smul
      (Complex.I * (Real.sqrt (-c) : ℂ)))).det
    exact analyticAt_const.fun_mul ((Complex.imCLM.analyticAt _).comp hdet)

private theorem analyticAt_cayleyDef_sub (c : ℝ) (U₀ U : Mat n) :
    AnalyticAt ℝ (fun U ↦ FKNModelComparison.cayleyDef (n := n) c (U - U₀)) U :=
  (analyticAt_cayleyDef c _).comp
    ((entryAnalyticAt_iff _ _).mp ((entryAnalyticAt_id _).sub (EntryAnalyticAt.const U₀ _)))

/-- **Global Cayley continuation**: the same for the canonical Cayley determinant model
`cayleyDef c (U - U₀)` of cubic parameter `c`. -/
theorem global_cayley_continuation_of_connected (M : AnalyticHypersurfacePiece n E F)
    (c : ℝ) (U₀ : Mat n) {V : Set E} (hV : IsOpen V) (hVM : V ⊆ M.dom) (hne : V.Nonempty)
    (hloc : ∀ y ∈ V, FKNModelComparison.cayleyDef c (M.param y - U₀) = 0) :
    ∀ y ∈ M.dom, F (M.param y) = 0 ∧ FKNModelComparison.cayleyDef c (M.param y - U₀) = 0 :=
  global_model_continuation M (fun U ↦ FKNModelComparison.cayleyDef c (U - U₀))
    (fun _ _ ↦ analyticAt_cayleyDef_sub c U₀ _) hV hVM hne hloc

/-- **Symplectically pulled-back models**: for an everywhere-analytic model `Q` and a
symplectic block `g` whose chart domain contains the piece, `Q ∘ mobiusMap g` continues
from a nonempty open part to the whole piece. -/
theorem global_pulledBack_continuation_of_connected (M : AnalyticHypersurfacePiece n E F)
    (g : SymplecticBlock n) (Q : Mat n → ℝ) (hQ : ∀ U, AnalyticAt ℝ Q U)
    (hdom : ∀ y ∈ M.dom, M.param y ∈ mobiusDomain g) {V : Set E} (hV : IsOpen V)
    (hVM : V ⊆ M.dom) (hne : V.Nonempty) (hloc : ∀ y ∈ V, Q (mobiusMap g (M.param y)) = 0) :
    ∀ y ∈ M.dom, F (M.param y) = 0 ∧ Q (mobiusMap g (M.param y)) = 0 :=
  global_model_continuation M (fun U ↦ Q (mobiusMap g U))
    (fun y hy ↦ (hQ _).comp (mobiusMap_analyticAt g (hdom y hy))) hV hVM hne hloc

/-- The pulled-back Cayley model `cayleyDef c (mobiusMap g U - U₀)`. -/
theorem global_pulledBack_cayley_of_connected (M : AnalyticHypersurfacePiece n E F)
    (g : SymplecticBlock n) (c : ℝ) (U₀ : Mat n)
    (hdom : ∀ y ∈ M.dom, M.param y ∈ mobiusDomain g) {V : Set E} (hV : IsOpen V)
    (hVM : V ⊆ M.dom) (hne : V.Nonempty)
    (hloc : ∀ y ∈ V, FKNModelComparison.cayleyDef c (mobiusMap g (M.param y) - U₀) = 0) :
    ∀ y ∈ M.dom, F (M.param y) = 0 ∧
      FKNModelComparison.cayleyDef c (mobiusMap g (M.param y) - U₀) = 0 :=
  global_pulledBack_continuation_of_connected M g (fun U ↦ FKNModelComparison.cayleyDef c (U - U₀))
    (fun _ ↦ analyticAt_cayleyDef_sub c U₀ _) hdom hV hVM hne hloc

end Hypersurface

/-! #### End-to-end GT linearization on connected trace-free components (`n ≥ 5`) -/

/-- **Global GT linearizability**: if `F` is real-analytic on `Ω ∋ 0`, normalized at `0`
(`F 0 = 0`, `DF(0) = tr` on symmetric matrices, `D²F(0) = 0` on trace-free symmetric
matrices) and passes the complex formal GT test, then `F` vanishes on the whole connected
component of `0` in `Ω ∩ {trace-free symmetric}`. -/
theorem gtFormalTest_linearizes_connected (hn : 5 ≤ n) {F : Mat n → ℝ} {Ω : Set (Mat n)}
    (h0 : (0 : Mat n) ∈ Ω) (hFan : ∀ U ∈ Ω, AnalyticAt ℝ F U) (hF0 : F 0 = 0)
    (hDF : ∀ M, M.IsSymm → fderiv ℝ F 0 M = M.trace)
    (hD2F : ∀ X Y, FKNProlongation.IsTraceFreeSymm X → FKNProlongation.IsTraceFreeSymm Y →
      iteratedFDeriv ℝ 2 F 0 ![X, Y] = 0)
    {data : Mat n → FKNGTDerivation.TaylorData ℂ n}
    (test : FKNAnalyticBridge.GTFormalTest data)
    (hreal : FKNModelComparison.RealTaylorFamily F data) :
    ∀ U ∈ connectedComponentIn (Ω ∩ {U | FKNProlongation.IsTraceFreeSymm U}) 0, F U = 0 := by
  let C := FKNModelComparison.standardTraceFreeChart n (by omega)
  have hC := FKNModelComparison.standardTraceFreeChart_complete n (by omega)
  have hloc := FKNModelComparison.gtFormalTest_linearizes_standard hn
    (hFan 0 h0).contDiffAt hF0 hDF hD2F test hreal
  let T := connectedComponentIn (Ω ∩ {U | FKNProlongation.IsTraceFreeSymm U}) 0
  have hT : T ⊆ Ω ∩ {U | FKNProlongation.IsTraceFreeSymm U} := connectedComponentIn_subset _ _
  have h0T : (0 : Mat n) ∈ T :=
    mem_connectedComponentIn ⟨h0, Matrix.isSymm_zero, Matrix.trace_zero _ _⟩
  have hπ : Continuous C.π := LinearMap.continuous_of_finiteDimensional _
  have hS : IsPreconnected (C.π '' T) :=
    isPreconnected_connectedComponentIn.image _ hπ.continuousOn
  have hιπ : ∀ U ∈ T, C.ι (C.π U) = U := fun U hU ↦ hC U (hT hU).2
  have hG : AnalyticOnNhd ℝ (fun y ↦ F (C.ι y)) (C.π '' T) := by
    rintro _ ⟨U, hU, rfl⟩
    exact (show AnalyticAt ℝ F (C.ι (C.π U)) by rw [hιπ U hU]; exact hFan U (hT hU).1).comp
      ((LinearMap.toContinuousLinearMap C.ι).analyticAt _)
  have hEq := hG.eqOn_of_preconnected_of_eventuallyEq (g := fun _ ↦ (0 : ℝ))
    (fun _ _ ↦ analyticAt_const) hS ⟨0, h0T, map_zero _⟩ hloc
  intro U hU
  simpa only [hιπ U hU] using hEq ⟨U, hU, rfl⟩

/-! #### Global Grassmannian chart covering (`n ≥ 3`) -/

/-- **Grassmannian chart covering via symplectic blocks**: every real Lagrangian frame is
moved by the explicit symplectic trace-free shear `shear S` into the inverse chart; the frame
stays Lagrangian, the trace section is unchanged, the pulled-back section equals
`det(Y + S X) · enm1 V`, the inverse-chart transition is the symplectic map `lowerShear S`,
and order `≥ n - 1` at the new inverse coordinate holds exactly at `L_∞` (`X = 0`). -/
theorem Linfty_unique_symplectic (hn : 3 ≤ n) (X Y : Mat n)
    (hF : FKNLagrangianCharts.IsLagrangianFrame X Y) :
    ∃ (S : Mat n) (hS : S.IsSymm), S.trace = 0 ∧
      (shear S hS).frameAct X Y = (X, Y + S * X) ∧
      FKNLagrangianCharts.IsLagrangianFrame ((shear S hS).frameAct X Y).1
        ((shear S hS).frameAct X Y).2 ∧
      FKNLagrangianCharts.InInverseChart ((shear S hS).frameAct X Y).2 ∧
      FKNLagrangianCharts.traceSection X (Y + S * X) = FKNLagrangianCharts.traceSection X Y ∧
      (∀ V, FKNLagrangianChartsGlobal.pulledBackTraceSection S (Y + S * X) V =
        (Y + S * X).det * FKNRealDescent.enm1 V) ∧
      (FKNLagrangianCharts.InInverseChart Y →
        FKNLagrangianCharts.inverseCoord X (Y + S * X) =
          mobiusMap (lowerShear S hS) (FKNLagrangianCharts.inverseCoord X Y)) ∧
      (FKNLagrangianCharts.orderAtLeast
        (FKNLagrangianChartsGlobal.pulledBackTraceSection S (Y + S * X))
        (FKNLagrangianCharts.inverseCoord X (Y + S * X)) (n - 1) ↔ X = 0) := by
  obtain ⟨S, hS, ht, hA, he, hp, ho⟩ := FKNLagrangianChartsGlobal.Linfty_unique_global hn X Y hF
  have hfr := frameAct_shear S hS X Y
  refine ⟨S, hS, ht, hfr, (shear S hS).preserves_lagrangianFrame X Y hF, ?_, he, hp,
    fun hY ↦ inverseCoord_shear_mobius X Y S hS hY, ho⟩
  rw [hfr]; exact hA

/-- **Chart independence of the `L_∞` criterion**: for any two trace-free symmetric shears
into inverse charts, the order test at threshold `n - 1` gives the same answer. -/
theorem Linfty_order_chart_independent (hn : 3 ≤ n) (X Y S₁ S₂ : Mat n)
    (hF : FKNLagrangianCharts.IsLagrangianFrame X Y) (hS₁ : S₁.IsSymm) (hS₂ : S₂.IsSymm)
    (ht₁ : S₁.trace = 0) (ht₂ : S₂.trace = 0)
    (hA₁ : FKNLagrangianCharts.InInverseChart (Y + S₁ * X))
    (hA₂ : FKNLagrangianCharts.InInverseChart (Y + S₂ * X)) :
    FKNLagrangianCharts.orderAtLeast
        (FKNLagrangianChartsGlobal.pulledBackTraceSection S₁ (Y + S₁ * X))
        (FKNLagrangianCharts.inverseCoord X (Y + S₁ * X)) (n - 1) ↔
      FKNLagrangianCharts.orderAtLeast
        (FKNLagrangianChartsGlobal.pulledBackTraceSection S₂ (Y + S₂ * X))
        (FKNLagrangianCharts.inverseCoord X (Y + S₂ * X)) (n - 1) := by
  have h₁ := (FKNLagrangianChartsGlobal.pulledBackTraceSection_orderAtLeast_iff S₁ _ _ ht₁ hA₁
    (n - 1)).trans (FKNLagrangianCharts.Linfty_unique_highOrder hn X Y S₁ hF hS₁ ht₁ hA₁).2
  have h₂ := (FKNLagrangianChartsGlobal.pulledBackTraceSection_orderAtLeast_iff S₂ _ _ ht₂ hA₂
    (n - 1)).trans (FKNLagrangianCharts.Linfty_unique_highOrder hn X Y S₂ hF hS₂ ht₂ hA₂).2
  exact h₁.trans h₂.symm

end IntegrableSystems.HeavenlyLattice.FKNSingleMapContinuation
