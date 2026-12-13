module

public import IntegrableSystems.HeavenlyLattice.FKNGlobalRealNormalForms
public import IntegrableSystems.HeavenlyLattice.FKNCanonicalInertia
public import IntegrableSystems.HeavenlyLattice.FKNPairTypeSeparation
public import IntegrableSystems.HeavenlyLattice.FKNEvenSignSeparation

public section

/-!
# Global real determinant orbits

The index records one positive split orbit, one negative split orbit in even
dimension, and the conjugate orbits indexed by the minority inertia. Equivalence
means equality on all full-rank complex Lagrangian frames after pullback by a
real symplectic map. It is not equality of real points or of local germs.

`real_det_orbit_classification` gives existence and uniqueness for every
conjugation-invariant complex determinant presentation in dimension at least
three. `real_det_orbit_classification_with_graphs` retains the same map for the
actual real graph equation. The finite cardinalities count these global orbits.
No assertion about analytic solutions or conformal transport is made here.
-/

namespace IntegrableSystems.HeavenlyLattice.FKNRealOrbitClassification

open Matrix FKNGlobalDetPair FKNDetOrbitPair FKNDetPairGalois
  FKNSplitLevelNormalization FKNExchangedPairForm FKNExchangedComplexSection
  FKNSignatureOrdering FKNGlobalRealNormalForms FKNCanonicalInertia
  FKNPairTypeSeparation FKNSplitRealPair FKNExchangedPhase FKNExchangedRealBasis

noncomputable section

variable {n : ℕ}

set_option backward.isDefEq.respectTransparency false

/-- The canonical real determinant orbit parameters. -/
inductive RealDetOrbit (n : ℕ) where
  | splitPos
  | splitNeg (heven : Even n)
  | conjugate (q : ℕ) (hq : q ≤ n / 2)
  deriving DecidableEq

/-- A finite encoding retaining the parity condition on the negative level. -/
@[expose] def orbitEncoding (n : ℕ) :
    RealDetOrbit n ≃ Unit ⊕ (PLift (Even n) ⊕ Fin (n / 2 + 1)) where
  toFun
    | .splitPos => .inl ()
    | .splitNeg he => .inr (.inl ⟨he⟩)
    | .conjugate q hq => .inr (.inr ⟨q, by omega⟩)
  invFun
    | .inl _ => .splitPos
    | .inr (.inl he) => .splitNeg he.down
    | .inr (.inr q) => .conjugate q.val (by omega)
  left_inv o := by cases o <;> rfl
  right_inv o := by rcases o with u | (he | q) <;> rfl

instance : Fintype (RealDetOrbit n) := Fintype.ofEquiv _ (orbitEncoding n).symm

/-- Even dimensions have two split orbits and `n/2+1` conjugate orbits. -/
theorem card_realDetOrbit_even (he : Even n) :
    Fintype.card (RealDetOrbit n) = n / 2 + 3 := by
  have h : Fintype.card (PLift (Even n)) = 1 := by
    exact Fintype.card_eq_one_iff.mpr ⟨⟨he⟩, fun _ ↦ rfl⟩
  rw [Fintype.card_congr (orbitEncoding n), Fintype.card_sum,
    Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, h]
  omega

/-- Odd dimensions have one split orbit and `n/2+1` conjugate orbits. -/
theorem card_realDetOrbit_odd (ho : Odd n) :
    Fintype.card (RealDetOrbit n) = n / 2 + 2 := by
  have h : Fintype.card (PLift (Even n)) = 0 := by
    let : IsEmpty (PLift (Even n)) := ⟨fun e ↦ (Nat.not_even_iff_odd.mpr ho) e.down⟩
    exact Fintype.card_eq_zero
  rw [Fintype.card_congr (orbitEncoding n), Fintype.card_sum,
    Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, h]
  omega

/-- The homogeneous canonical equation, including singular graph projections. -/
@[expose] def canonicalZeroSet : RealDetOrbit n → Set (Frame ℂ n)
  | .splitPos => {F | levelSection 1 F = 0}
  | .splitNeg _ => {F | levelSection (-1) F = 0}
  | .conjugate q _ => {F | positiveIncidence (standardSigns n q) F -
      negativeIncidence (standardSigns n q) F = 0}

/-- The real graph equation in the canonical chart. Symmetry is supplied by
the graph comparison theorem, rather than built into this predicate. -/
@[expose] def canonicalGraphEq : RealDetOrbit n → Mat ℝ n → Prop
  | .splitPos, U => U.det = 1
  | .splitNeg _, U => U.det = -1
  | .conjugate q _, U => FKNRealDescent.conjForm n q U = 0

/-- The canonical global equation restricts to the stated real graph equation. -/
theorem canonical_graph_iff (o : RealDetOrbit n) (U : Mat ℝ n) :
    complexMatrix (fromRows 1 U) ∈ canonicalZeroSet o ↔ canonicalGraphEq o U := by
  cases o with
  | splitPos => exact real_level_graph_zero_iff 1 U
  | splitNeg _ => simpa only [canonicalZeroSet, canonicalGraphEq,
      Set.mem_ofPred_eq, Complex.ofReal_neg, Complex.ofReal_one] using real_level_graph_zero_iff (-1) U
  | conjugate q _ => exact real_incidence_graph_zero_iff q U

/-- Global zero-set pullback on complex Lagrangian frames. -/
@[expose] def ZeroTransport (Z W : Set (Frame ℂ n))
    (r : symplecticGroup (Fin n) ℝ) : Prop :=
  ∀ F, IsLagrangian F → ((complexSymplectic r).val * F ∈ Z ↔ F ∈ W)

/-- Global real symplectic equivalence. -/
@[expose] def RealEquivalent (Z W : Set (Frame ℂ n)) : Prop :=
  ∃ r, ZeroTransport Z W r

/-- Composition is in pullback order. -/
theorem zeroTransport_trans {Z W V : Set (Frame ℂ n)}
    {r s : symplecticGroup (Fin n) ℝ}
    (hr : ZeroTransport Z W r) (hs : ZeroTransport W V s) :
    ZeroTransport Z V (r * s) := by
  intro F hF
  simpa only [complexSymplectic_mul, Submonoid.coe_mul, Matrix.mul_assoc] using
    (hr _ (lagrangian_symplectic (complexSymplectic s) F hF)).trans (hs F hF)

/-- A global pullback can be inverted without chart-invertibility assumptions. -/
theorem zeroTransport_symm {Z W : Set (Frame ℂ n)}
    {r : symplecticGroup (Fin n) ℝ} (hr : ZeroTransport Z W r) :
    ZeroTransport W Z r⁻¹ := by
  intro F hF
  simpa only [complexSymplectic_inv, ← Matrix.mul_assoc, ← Submonoid.coe_mul,
    mul_inv_cancel, Submonoid.coe_one, Matrix.one_mul] using
    (hr _ (lagrangian_symplectic (complexSymplectic r⁻¹) F hF)).symm

/-- Global equivalence is symmetric. -/
theorem realEquivalent_symm {Z W : Set (Frame ℂ n)}
    (h : RealEquivalent Z W) : RealEquivalent W Z := by
  obtain ⟨r, hr⟩ := h
  exact ⟨r⁻¹, zeroTransport_symm hr⟩

/-- The two split signs are distinct under complex-frame equivalence. -/
theorem split_sign_separation (hn : 3 ≤ n) (he : Even n) :
    ¬ RealEquivalent (canonicalZeroSet (.splitNeg he))
      (canonicalZeroSet (.splitPos : RealDetOrbit n)) := by
  rintro ⟨r, hr⟩
  apply FKNEvenSignSeparation.even_signs_distinct_on_graphs hn he r
  intro U hU
  have hh := (hr _ (complex_graph_lagrangian U hU)).symm
  have hlevel (e : ℝ) (F : Frame ℝ n) :
      levelSection (e : ℂ) (complexMatrix F) = 0 ↔ levelSection e F = 0 := by
    have hm := levelSection_map Complex.ofRealHom e F
    change levelSection (e : ℂ) (complexMatrix F) = ((levelSection e F : ℝ) : ℂ) at hm
    rw [hm, Complex.ofReal_eq_zero]
  change (levelSection (1 : ℂ) (complexMatrix (fromRows 1 U)) = 0 ↔
    levelSection (-1 : ℂ) ((complexSymplectic r).val * complexMatrix (fromRows 1 U)) = 0) at hh
  rw [complexSymplectic_val, ← complexMatrix_mul] at hh
  have hp := hlevel 1 (fromRows 1 U)
  have hm := hlevel (-1) (r.val * fromRows 1 U)
  simp only [Complex.ofReal_one, Complex.ofReal_neg] at hp hm
  exact hp.symm.trans (hh.trans hm)

/-- Each split sign is distinct from every conjugate parameter. -/
theorem split_conjugate_separation (hn : 3 ≤ n) (e : ℝ)
    (he : e = 1 ∨ e = -1) (q : ℕ) :
    ¬ RealEquivalent {F | levelSection (e : ℂ) F = 0}
      {F | positiveIncidence (standardSigns n q) F -
        negativeIncidence (standardSigns n q) F = 0} := by
  obtain ⟨g, c, S, hc, _, hg, _, _, hex, _⟩ :=
    exists_canonical_presentation (n := n) (by omega) q
  rintro ⟨r, hr⟩
  apply no_real_zero_transport_split_sign_exchanged hn e he g hex
  refine ⟨r, fun F hF ↦ ?_⟩
  rw [hg]
  simpa only [ZeroTransport, Set.mem_ofPred_eq, mul_eq_zero, hc, false_or] using hr F hF

/-- All canonical parameters are pairwise distinct as global real orbits. -/
theorem canonical_orbit_unique (hn : 3 ≤ n) (o p : RealDetOrbit n)
    (h : RealEquivalent (canonicalZeroSet o) (canonicalZeroSet p)) : o = p := by
  cases o with
  | splitPos =>
    cases p with
    | splitPos => rfl
    | splitNeg he => exact False.elim (split_sign_separation hn he (realEquivalent_symm h))
    | conjugate q _ => exact False.elim (split_conjugate_separation hn 1 (Or.inl rfl) q h)
  | splitNeg he =>
    cases p with
    | splitPos => exact False.elim (split_sign_separation hn he h)
    | splitNeg _ => rfl
    | conjugate q _ => exact False.elim (split_conjugate_separation hn (-1) (Or.inr rfl) q (by simpa only [canonicalZeroSet, Complex.ofReal_neg, Complex.ofReal_one] using h))
  | conjugate q hq =>
    cases p with
    | splitPos => exact False.elim (split_conjugate_separation hn 1 (Or.inl rfl) q (realEquivalent_symm h))
    | splitNeg _ => exact False.elim (split_conjugate_separation hn (-1) (Or.inr rfl) q (by simpa only [canonicalZeroSet, Complex.ofReal_neg, Complex.ofReal_one] using realEquivalent_symm h))
    | conjugate q' hq' =>
      congr 1
      exact canonical_inertia_unique_of_exists hn q q' hq hq' h

/-- Existence retains one and the same real map on all complex Lagrangian
frames and on actual real symmetric graph frames. -/
theorem real_det_orbit_exists_with_graphs (hn : 3 ≤ n)
    (g : symplecticGroup (Fin n) ℂ)
    (hzero : ∀ F : Frame ℂ n, IsLagrangian F →
      (sectionValue (g.val * conjugateFrame F) = 0 ↔ sectionValue (g.val * F) = 0)) :
    ∃ (o : RealDetOrbit n) (s : symplecticGroup (Fin n) ℝ),
      ZeroTransport {F | sectionValue (g.val * F) = 0} (canonicalZeroSet o) s ∧
      ∀ U : Mat ℝ n, U.IsSymm →
        (sectionValue (g.val * complexMatrix (s.val * (fromRows 1 U : Frame ℝ n))) = 0 ↔
          canonicalGraphEq o U) := by
  obtain ⟨s, hs⟩ := global_real_normal_forms_with_graphs hn g hzero
  rcases hs with ⟨e, he, ho, hz, hg⟩ | ⟨q, hq, hz, hg⟩
  · rcases he with rfl | rfl
    · exact ⟨.splitPos, s, fun F hF ↦ by
        simpa only [canonicalZeroSet, Set.mem_ofPred_eq, Matrix.mul_assoc,
          Complex.ofReal_one, Complex.ofReal_neg] using hz F hF, hg⟩
    · have he : Even n := by
        by_contra h
        have hh := ho (Nat.not_even_iff_odd.mp h)
        norm_num at hh
      exact ⟨.splitNeg he, s, fun F hF ↦ by
        simpa only [canonicalZeroSet, Set.mem_ofPred_eq, Matrix.mul_assoc,
          Complex.ofReal_one, Complex.ofReal_neg] using hz F hF, hg⟩
  · exact ⟨.conjugate q hq, s, fun F hF ↦ by
      simpa only [canonicalZeroSet, Set.mem_ofPred_eq, Matrix.mul_assoc,
          Complex.ofReal_one, Complex.ofReal_neg] using hz F hF, hg⟩

/-- Every conjugation-invariant determinant presentation in dimension at least
three belongs to a unique global real determinant orbit. -/
theorem real_det_orbit_classification (hn : 3 ≤ n)
    (g : symplecticGroup (Fin n) ℂ)
    (hzero : ∀ F : Frame ℂ n, IsLagrangian F →
      (sectionValue (g.val * conjugateFrame F) = 0 ↔ sectionValue (g.val * F) = 0)) :
    ∃! o : RealDetOrbit n,
      RealEquivalent {F | sectionValue (g.val * F) = 0} (canonicalZeroSet o) := by
  obtain ⟨o, s, hs, _⟩ := real_det_orbit_exists_with_graphs hn g hzero
  refine ⟨o, ⟨s, hs⟩, ?_⟩
  rintro p ⟨r, hr⟩
  exact canonical_orbit_unique hn p o ⟨r⁻¹ * s,
    zeroTransport_trans (zeroTransport_symm hr) hs⟩

/-- The unique orbit can be found with graph transport by the same map. -/
theorem real_det_orbit_classification_with_graphs (hn : 3 ≤ n)
    (g : symplecticGroup (Fin n) ℂ)
    (hzero : ∀ F : Frame ℂ n, IsLagrangian F →
      (sectionValue (g.val * conjugateFrame F) = 0 ↔ sectionValue (g.val * F) = 0)) :
    ∃! o : RealDetOrbit n, ∃ s : symplecticGroup (Fin n) ℝ,
      ZeroTransport {F | sectionValue (g.val * F) = 0} (canonicalZeroSet o) s ∧
      ∀ U : Mat ℝ n, U.IsSymm →
        (sectionValue (g.val * complexMatrix (s.val * (fromRows 1 U : Frame ℝ n))) = 0 ↔
          canonicalGraphEq o U) := by
  obtain ⟨o, s, hs, hg⟩ := real_det_orbit_exists_with_graphs hn g hzero
  refine ⟨o, ⟨s, hs, hg⟩, ?_⟩
  rintro p ⟨r, hr, _⟩
  exact canonical_orbit_unique hn p o ⟨r⁻¹ * s,
    zeroTransport_trans (zeroTransport_symm hr) hs⟩

/-- Every index is represented by an actual complex symplectic determinant
presentation, rather than merely a formally specified equation. -/
theorem canonical_presentation_exists (hn : 0 < n) (o : RealDetOrbit n) :
    ∃ g : symplecticGroup (Fin n) ℂ, ∀ F : Frame ℂ n,
      sectionValue (g.val * F) = 0 ↔ F ∈ canonicalZeroSet o := by
  cases o with
  | splitPos =>
    obtain ⟨g, _, hg⟩ := exists_split_sign_presentation hn 1 (Or.inl rfl)
    exact ⟨g, fun F ↦ by simpa only [canonicalZeroSet, Set.mem_ofPred_eq,
      Complex.ofReal_one] using hg F⟩
  | splitNeg _ =>
    obtain ⟨g, _, hg⟩ := exists_split_sign_presentation hn (-1) (Or.inr rfl)
    exact ⟨g, fun F ↦ by simpa only [canonicalZeroSet, Set.mem_ofPred_eq,
      Complex.ofReal_neg, Complex.ofReal_one] using hg F⟩
  | conjugate q _ =>
    obtain ⟨g, c, _, hc, _, hg, _⟩ := exists_canonical_presentation hn q
    exact ⟨g, fun F ↦ by simp only [hg, canonicalZeroSet, Set.mem_ofPred_eq,
      mul_eq_zero, hc, false_or]⟩

end

end IntegrableSystems.HeavenlyLattice.FKNRealOrbitClassification
