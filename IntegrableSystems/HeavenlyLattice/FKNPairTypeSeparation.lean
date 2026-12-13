module

public import Mathlib
public import IntegrableSystems.HeavenlyLattice.FKNInertiaTransport
public import IntegrableSystems.HeavenlyLattice.FKNSplitLevelNormalization

public section

/-!
# Split and exchanged determinant pairs are inequivalent over the reals

The zero-locus comparison here is global on all full-rank complex Lagrangian
frames, including frames outside the graph chart. Transport is by pullback.

Main results, with exact scope (the pair-type separation part of Astra L5/M4):

* `reference_planes_distinct` derives distinctness from invertible transport of
  the two coordinate planes, in every positive dimension.
* `splitPair_mul_real` and `exchangedPair_mul_real` show that real symplectic
  pullback preserves each conjugation type of the actual reference planes.
* `splitPair_of_real_zero_transport` and `exchangedPair_of_real_zero_transport`
  derive invariance from equality of global complex zero loci for `n ≥ 3`.
  The unordered matching is a conclusion of the imported identifiability theorem.
* `no_real_zero_transport_split_exchanged` and its reverse exclude any real
  symplectic equivalence between a split and an exchanged presentation for `n ≥ 3`.

* `exists_negative_level_presentation` constructs the negative level by a complex
  block scaling with determinant `i`, and proves its homogeneous section identity.
* `no_real_zero_transport_split_sign_exchanged` specializes separation to both
  actual real split levels `±1`, on all complex Lagrangian frames (Astra L1/L5/M4).

No gap remains in these statements. They require neither proportionality of sections nor an assumed
ordered matching. They do not extend equality of real zero sets or equality of
local germs to the global complex zero locus. Such extension is outside their scope.
-/

namespace IntegrableSystems.HeavenlyLattice.FKNPairTypeSeparation

open Matrix FKNGlobalDetPair FKNDetOrbitPair FKNDetPairGalois
  FKNExchangedPairForm FKNSplitRealPair FKNInertiaTransport FKNSplitLevelNormalization

noncomputable section

variable {n : ℕ}

set_option backward.isDefEq.respectTransparency false

/-- Both actual reference planes are individually fixed by conjugation. -/
@[expose] def SplitPair (g : symplecticGroup (Fin n) ℂ) : Prop :=
  conjugatePlane (firstReference g) = firstReference g ∧
    conjugatePlane (secondReference g) = secondReference g

/-- Conjugation interchanges the two actual reference planes. -/
@[expose] def ExchangedPair (g : symplecticGroup (Fin n) ℂ) : Prop :=
  conjugatePlane (firstReference g) = secondReference g

/-- Equality of the global complex determinant zero loci under real pullback. -/
@[expose] def RealZeroTransport (g h : symplecticGroup (Fin n) ℂ)
    (r : symplecticGroup (Fin n) ℝ) : Prop :=
  ∀ F : Frame ℂ n, IsLagrangian F →
    (sectionValue (g.val * ((complexSymplectic r).val * F)) = 0 ↔
      sectionValue (h.val * F) = 0)

/-- Conjugation fixes every complexified real rectangular matrix. -/
theorem conjugateMatrix_complexMatrix {ι κ : Type*} (A : Matrix ι κ ℝ) :
    conjugateMatrix (complexMatrix A) = complexMatrix A := by
  ext i j
  simp [conjugateMatrix, complexMatrix]

/-- A complexified real symplectic map is fixed by conjugation. -/
theorem conjugateSymplectic_complexSymplectic (r : symplecticGroup (Fin n) ℝ) :
    conjugateSymplectic (complexSymplectic r) = complexSymplectic r := by
  apply Subtype.ext
  exact conjugateMatrix_complexMatrix r.val

/-- Real matrices commute with vector conjugation in the ambient coordinates. -/
theorem real_planeAction_commutes_conjugation (r : symplecticGroup (Fin n) ℝ)
    (z : Ambient n) :
    conjugateVector (planeAction (complexSymplectic r) z) =
      planeAction (complexSymplectic r) (conjugateVector z) := by
  rw [conjugateVector_planeAction, conjugateSymplectic_complexSymplectic]

/-- Conjugation commutes with real transport of every complex subspace. -/
theorem conjugatePlane_map_real (r : symplecticGroup (Fin n) ℝ)
    (W : Submodule ℂ (Ambient n)) :
    conjugatePlane (W.map (planeAction (complexSymplectic r)).toLinearMap) =
      (conjugatePlane W).map (planeAction (complexSymplectic r)).toLinearMap := by
  rw [conjugatePlane_map, conjugateSymplectic_complexSymplectic]

/-- An invertible ambient action cannot identify distinct subspaces. -/
theorem plane_map_injective (g : symplecticGroup (Fin n) ℂ) :
    Function.Injective (fun W : Submodule ℂ (Ambient n) ↦
      W.map (planeAction g).toLinearMap) :=
  Submodule.map_injective_of_injective (planeAction g).injective

/-- The actual reference planes are distinct; no distinctness premise is needed. -/
theorem reference_planes_distinct (hn : 0 < n) (g : symplecticGroup (Fin n) ℂ) :
    firstReference g ≠ secondReference g := by
  intro he
  have hp : (firstPlane : Submodule ℂ (Ambient n)) = secondPlane :=
    plane_map_injective g⁻¹ he
  let j : Fin n := ⟨0, hn⟩
  have hx : (Pi.single j (1 : ℂ), (0 : Fin n → ℂ)) ∈
      (firstPlane : Submodule ℂ (Ambient n)) := by simp
  rw [hp, mem_secondPlane] at hx
  have hh := congrFun hx j
  simp at hh

/-- The first plane of a pullback is transported by the inverse real map. -/
theorem firstReference_mul_real (g : symplecticGroup (Fin n) ℂ)
    (r : symplecticGroup (Fin n) ℝ) :
    firstReference (g * complexSymplectic r) =
      (firstReference g).map (planeAction (complexSymplectic r⁻¹)).toLinearMap := by
  simp only [firstReference, _root_.mul_inv_rev, complexSymplectic_inv,
    map_planeAction_mul]

/-- The same inverse real map transports the second plane. -/
theorem secondReference_mul_real (g : symplecticGroup (Fin n) ℂ)
    (r : symplecticGroup (Fin n) ℝ) :
    secondReference (g * complexSymplectic r) =
      (secondReference g).map (planeAction (complexSymplectic r⁻¹)).toLinearMap := by
  simp only [secondReference, _root_.mul_inv_rev, complexSymplectic_inv,
    map_planeAction_mul]

/-- Being fixed by conjugation is invariant under invertible real transport. -/
theorem fixed_plane_map_real_iff (r : symplecticGroup (Fin n) ℝ)
    (W : Submodule ℂ (Ambient n)) :
    conjugatePlane (W.map (planeAction (complexSymplectic r)).toLinearMap) =
      W.map (planeAction (complexSymplectic r)).toLinearMap ↔ conjugatePlane W = W := by
  rw [conjugatePlane_map_real]
  exact (plane_map_injective (complexSymplectic r)).eq_iff

/-- Both fixed-plane conditions are preserved by real pullback. -/
theorem splitPair_mul_real (g : symplecticGroup (Fin n) ℂ)
    (r : symplecticGroup (Fin n) ℝ) :
    SplitPair (g * complexSymplectic r) ↔ SplitPair g := by
  simp only [SplitPair, firstReference_mul_real, secondReference_mul_real,
    fixed_plane_map_real_iff]

/-- The exchange condition is preserved by real pullback. -/
theorem exchangedPair_mul_real (g : symplecticGroup (Fin n) ℂ)
    (r : symplecticGroup (Fin n) ℝ) :
    ExchangedPair (g * complexSymplectic r) ↔ ExchangedPair g := by
  unfold ExchangedPair
  rw [firstReference_mul_real, secondReference_mul_real, conjugatePlane_map_real]
  exact (plane_map_injective (complexSymplectic r⁻¹)).eq_iff

/-- The other exchange equality follows from conjugation being an involution. -/
theorem exchangedPair_reverse (g : symplecticGroup (Fin n) ℂ) :
    ExchangedPair g ↔ conjugatePlane (secondReference g) = firstReference g := by
  unfold ExchangedPair
  constructor <;> intro he
  · have hh := congrArg conjugatePlane he
    simpa only [conjugatePlane_involutive] using hh.symm
  · have hh := congrArg conjugatePlane he
    simpa only [conjugatePlane_involutive] using hh.symm

/-- Fixed and exchanged are mutually exclusive for actual positive-dimensional pairs. -/
theorem splitPair_not_exchangedPair (hn : 0 < n) (g : symplecticGroup (Fin n) ℂ)
    (hs : SplitPair g) : ¬ ExchangedPair g := by
  intro he
  exact reference_planes_distinct hn g (hs.1.symm.trans he)

/-- Global zero transport preserves split type, allowing the intrinsic pair to swap. -/
theorem splitPair_of_real_zero_transport (hn : 3 ≤ n)
    (g h : symplecticGroup (Fin n) ℂ) (r : symplecticGroup (Fin n) ℝ)
    (hz : RealZeroTransport g h r) : SplitPair g ↔ SplitPair h := by
  rw [← splitPair_mul_real g r]
  rcases reference_matching_of_real_zero_transport hn g h r hz with hp | hp
  · simp only [SplitPair, hp.1, hp.2]
  · simp only [SplitPair, hp.1, hp.2, and_comm]

/-- Global zero transport preserves exchange type without an ordered-pair premise. -/
theorem exchangedPair_of_real_zero_transport (hn : 3 ≤ n)
    (g h : symplecticGroup (Fin n) ℂ) (r : symplecticGroup (Fin n) ℝ)
    (hz : RealZeroTransport g h r) : ExchangedPair g ↔ ExchangedPair h := by
  rw [← exchangedPair_mul_real g r]
  rcases reference_matching_of_real_zero_transport hn g h r hz with hp | hp
  · simp only [ExchangedPair, hp.1, hp.2]
  · rw [ExchangedPair, hp.1, hp.2]
    exact (exchangedPair_reverse h).symm

/-- No real symplectic map equates the global complex zero loci of a split
presentation and an exchanged presentation, for `n ≥ 3`. -/
theorem no_real_zero_transport_split_exchanged (hn : 3 ≤ n)
    (g h : symplecticGroup (Fin n) ℂ) (hs : SplitPair g) (he : ExchangedPair h) :
    ¬ ∃ r : symplecticGroup (Fin n) ℝ, RealZeroTransport g h r := by
  rintro ⟨r, hz⟩
  have hh := (splitPair_of_real_zero_transport hn g h r hz).mp hs
  exact splitPair_not_exchangedPair (by omega) h hh he

/-- The obstruction also excludes real transport in the reverse direction. -/
theorem no_real_zero_transport_exchanged_split (hn : 3 ≤ n)
    (g h : symplecticGroup (Fin n) ℂ) (he : ExchangedPair g) (hs : SplitPair h) :
    ¬ ∃ r : symplecticGroup (Fin n) ℝ, RealZeroTransport g h r := by
  rintro ⟨r, hz⟩
  have hh := (exchangedPair_of_real_zero_transport hn g h r hz).mp he
  exact splitPair_not_exchangedPair (by omega) h hs hh

/-- Every real symplectic presentation has individually fixed reference planes. -/
theorem splitPair_complexSymplectic (r : symplecticGroup (Fin n) ℝ) :
    SplitPair (complexSymplectic r) := by
  simp only [SplitPair, firstReference, secondReference, ← complexSymplectic_inv,
    conjugatePlane_map_real, conjugatePlane_firstPlane, conjugatePlane_secondPlane,
    and_self]

/-- In particular the actual level `det Y - det X = 0` is split. -/
theorem splitPair_one : SplitPair (1 : symplecticGroup (Fin n) ℂ) := by
  simpa only [complexSymplectic_one] using
    splitPair_complexSymplectic (1 : symplecticGroup (Fin n) ℝ)

/-- Complex block scaling, defined from a nonsingular block rather than from
an asserted identity of sections. -/
@[expose] def complexBlockScale (A : Mat ℂ n) (hA : IsUnit A.det) :
    symplecticGroup (Fin n) ℂ :=
  ⟨fromBlocks A 0 0 A⁻¹.transpose, by
    apply SymplecticGroup.mem_iff'.2
    rw [Matrix.fromBlocks_transpose, Matrix.J, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply]
    simp [← Matrix.transpose_mul, Matrix.nonsing_inv_mul A hA]⟩

/-- The homogeneous section identity for complex block scaling holds on all
frames, without any rank assumption or invertibility of a projection. -/
theorem sectionValue_complexBlockScale (A : Mat ℂ n) (hA : IsUnit A.det)
    (F : Frame ℂ n) :
    sectionValue ((complexBlockScale A hA).val * F) =
      A.det⁻¹ * levelSection (A.det ^ 2) F := by
  rw [← Matrix.fromRows_toRows F]
  simp only [complexBlockScale, Matrix.fromBlocks_mul_fromRows,
    Matrix.zero_mul, zero_add, add_zero, sectionValue, levelSection,
    Matrix.toRows₂_fromRows, Matrix.toRows₁_fromRows, Matrix.det_mul,
    Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
  field_simp [hA.ne_zero]

/-- Every nonsingular complex block scaling has the standard reference planes;
the conclusion is derived by cancelling its invertible action on subspaces. -/
theorem complexBlockScale_reference_planes (A : Mat ℂ n) (hA : IsUnit A.det) :
    firstReference (complexBlockScale A hA) = firstPlane ∧
      secondReference (complexBlockScale A hA) = secondPlane := by
  let g := complexBlockScale A hA
  obtain ⟨hp, hq⟩ := diagonal_preserves_planes g A A⁻¹.transpose rfl
  constructor
  · have hh := congrArg (fun W : Submodule ℂ (Ambient n) ↦
      W.map (planeAction g⁻¹).toLinearMap) hp
    simpa only [firstReference, g, ← map_planeAction_mul, inv_mul_cancel,
      map_planeAction_one] using hh.symm
  · have hh := congrArg (fun W : Submodule ℂ (Ambient n) ↦
      W.map (planeAction g⁻¹).toLinearMap) hq
    simpa only [secondReference, g, ← map_planeAction_mul, inv_mul_cancel,
      map_planeAction_one] using hh.symm

/-- Complex block scaling changes coefficients but keeps the reference pair split. -/
theorem splitPair_complexBlockScale (A : Mat ℂ n) (hA : IsUnit A.det) :
    SplitPair (complexBlockScale A hA) := by
  obtain ⟨hp, hq⟩ := complexBlockScale_reference_planes A hA
  simp only [SplitPair, hp, hq, conjugatePlane_firstPlane,
    conjugatePlane_secondPlane, and_self]

/-- Scaling just one coordinate by `i` gives an actual symplectic presentation
of the negative determinant level, with a split reference pair. -/
theorem exists_negative_level_presentation (hn : 0 < n) :
    ∃ g : symplecticGroup (Fin n) ℂ, SplitPair g ∧
      ∀ F : Frame ℂ n,
        sectionValue (g.val * F) = -Complex.I * levelSection (-1) F := by
  classical
  let j : Fin n := ⟨0, hn⟩
  let A : Mat ℂ n := diagonal (fun i ↦ if i = j then Complex.I else 1)
  have hd : A.det = Complex.I := by simp [A, Matrix.det_diagonal]
  have hu : IsUnit A.det := by
    rw [hd]
    exact isUnit_iff_ne_zero.mpr Complex.I_ne_zero
  refine ⟨complexBlockScale A hu, splitPair_complexBlockScale A hu, ?_⟩
  intro F
  rw [sectionValue_complexBlockScale, hd]
  simp

/-- Each actual normalized real split level is represented on the entire
complex frame space by a presentation whose pair is split. -/
theorem exists_split_sign_presentation (hn : 0 < n) (e : ℝ)
    (he : e = 1 ∨ e = -1) :
    ∃ g : symplecticGroup (Fin n) ℂ, SplitPair g ∧
      ∀ F : Frame ℂ n, sectionValue (g.val * F) = 0 ↔ levelSection (e : ℂ) F = 0 := by
  rcases he with rfl | rfl
  · refine ⟨1, splitPair_one, ?_⟩
    intro F
    simp only [OneMemClass.coe_one, Matrix.one_mul, Complex.ofReal_one,
      sectionValue, levelSection, one_mul]
  · obtain ⟨g, hg, hsec⟩ := exists_negative_level_presentation (n := n) hn
    refine ⟨g, hg, ?_⟩
    intro F
    rw [hsec]
    simp

/-- Neither actual split sign is globally equivalent to an exchanged
presentation by a real symplectic map, on all complex Lagrangian frames. -/
theorem no_real_zero_transport_split_sign_exchanged (hn : 3 ≤ n)
    (e : ℝ) (he : e = 1 ∨ e = -1)
    (h : symplecticGroup (Fin n) ℂ) (hex : ExchangedPair h) :
    ¬ ∃ r : symplecticGroup (Fin n) ℝ,
      ∀ F : Frame ℂ n, IsLagrangian F →
        (levelSection (e : ℂ) ((complexSymplectic r).val * F) = 0 ↔
          sectionValue (h.val * F) = 0) := by
  obtain ⟨g, hg, hsec⟩ := exists_split_sign_presentation (n := n) (by omega) e he
  rintro ⟨r, hz⟩
  apply no_real_zero_transport_split_exchanged hn g h hg hex
  refine ⟨r, ?_⟩
  intro F hF
  exact (hsec ((complexSymplectic r).val * F)).trans (hz F hF)

end

end IntegrableSystems.HeavenlyLattice.FKNPairTypeSeparation
