module

public import Mathlib
public import IntegrableSystems.HeavenlyLattice.FKNExchangedComplexSection
public import IntegrableSystems.HeavenlyLattice.FKNSignatureOrdering
public import IntegrableSystems.HeavenlyLattice.FKNInertiaTransport

public section

/-!
# Canonical inertia of the complexified incidence difference

The convention is `hermitianGram L = i • (Lᴴ J L)`, where `J = [0,-I; I,0]`.
The presentation constructor orders its reference planes as negative graph,
positive graph. Consequently the first frame normalizes to `-ε`, rather than `ε`.

Main results (the signature-invariance part of Astra L5/M4):

* `hermitianGram_positiveGraph` and `hermitianGram_negativeGraph` compute the
  actual graph Gram matrices as `2 • diag ε` and `-2 • diag ε`, for every real
  diagonal, without assuming its entries are signs.
* `normalized_positiveGraph` and `normalized_negativeGraph` use the explicit
  invertible real scale `1 / sqrt 2` to obtain the sign diagonals `ε` and `-ε`.
* `exchange_of_graph_ranges` derives conjugate exchange from the two actual
  reference graph ranges; exchange is not an extra input to the construction.
* `exists_exchanged_incidence_presentation` constructs a complex symplectic
  presentation, its nonzero coefficient, both graph ranges, conjugate exchange,
  and an invertible normalization of its actual first inverse frame. Its only
  inputs are positive dimension and a diagonal of real signs.
* `exists_canonical_presentation` specializes that construction to the standard
  signs with `q` negative entries. It is exposed for subsequent classification.
* `canonical_inertia_unique` proves `q = q'` for `n ≥ 3`, `q,q' ≤ n / 2`, from
  real symplectic equivalence of the global complex zero sets of the actual
  incidence differences. The hypothesis ranges over all full-rank complex
  Lagrangian frames; neither reference matching nor inertia is assumed.
* `canonical_inertia_unique_of_exists` packages the same conclusion when the
  real symplectic equivalence is given existentially.

There is no remaining gap in these statements. They do not extend real-point
zero-set equality or local germ equivalence to global complex zero-set equality,
and they do not assert the analytic PDE bridges or the entire real orbit list.
-/

namespace IntegrableSystems.HeavenlyLattice.FKNCanonicalInertia

open Matrix FKNGlobalDetPair FKNDetOrbitPair FKNDetPairGalois
  FKNExchangedPairForm FKNSplitRealPair FKNExchangedRealBasis FKNExchangedPhase
  FKNHermitianInertia FKNExchangedComplexSection FKNSignatureOrdering FKNInertiaTransport

noncomputable section

variable {n : ℕ}

set_option backward.isDefEq.respectTransparency false

/-- The complex sign matrix is the Hermitian sign diagonal. -/
theorem complexSign_eq_signDiagonal (ε : Fin n → ℝ) :
    complexSign ε = signDiagonal ε := rfl

/-- The positive graph has Gram matrix twice its real diagonal. -/
theorem hermitianGram_positiveGraph (ε : Fin n → ℝ) :
    hermitianGram (positiveGraph ε) = (2 : ℂ) • signDiagonal ε := by
  have hc : (complexSign ε).conjTranspose = complexSign ε := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [complexSign, Matrix.conjTranspose_apply]
    · simp [complexSign, Matrix.conjTranspose_apply, hij, Ne.symm hij]
  simp [hermitianGram, positiveGraph,
    Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose, hc, Matrix.J,
    Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromRows, smul_add, smul_smul]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, complexSign_eq_signDiagonal]
  ring

/-- The negative graph has the opposite Gram matrix, including the factor two. -/
theorem hermitianGram_negativeGraph (ε : Fin n → ℝ) :
    hermitianGram (negativeGraph ε) = (-2 : ℂ) • signDiagonal ε := by
  have htwo : (starRingEnd ℂ) (2 : ℂ) = 2 := by
    have h : (2 : ℂ) = 1 + 1 := by norm_num
    rw [h]
    simp only [map_add, map_one]
  rw [← conjugate_positiveGraph, hermitianGram_conjugateFrame,
    hermitianGram_positiveGraph]
  ext i j
  by_cases hij : i = j <;>
    norm_num [conjugateMatrix, signDiagonal, hij, htwo]

/-- A real scalar column change multiplies the Gram matrix by its square. -/
theorem hermitianGram_real_scale (L : Frame ℂ n) (a : ℝ) :
    hermitianGram (L * ((a : ℂ) • (1 : Mat ℂ n))) =
      ((a : ℂ) * (a : ℂ)) • hermitianGram L := by
  have ha : star (a : ℂ) = (a : ℂ) := by simp
  rw [hermitianGram_mul]
  simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, ha,
    Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]

/-- The explicit nonsingular column scale used for both standard graphs. -/
@[expose] def graphScale (n : ℕ) : Mat ℂ n :=
  (spectralScale 2 : ℂ) • 1

/-- The normalization is invertible in every dimension. -/
theorem graphScale_isUnit : IsUnit (graphScale n) := by
  exact isUnit_smul_matrix _
    (Complex.ofReal_ne_zero.mpr (spectralScale_ne_zero 2 (by norm_num))) 1 isUnit_one

/-- The real normalization scalar has square one half. -/
theorem graphScale_scalar :
    (spectralScale 2 : ℂ) * (spectralScale 2 : ℂ) * 2 = 1 := by
  have h := spectralScale_normalize 2 (by norm_num)
  norm_num at h
  have hc := congrArg Complex.ofReal h
  push_cast at hc
  linear_combination hc

/-- The positive graph normalizes to the original real diagonal. -/
theorem normalized_positiveGraph (ε : Fin n → ℝ) :
    hermitianGram (positiveGraph ε * graphScale n) = signDiagonal ε := by
  rw [graphScale, hermitianGram_real_scale, hermitianGram_positiveGraph,
    smul_smul, graphScale_scalar, one_smul]

/-- The negative graph normalizes to the negated real diagonal. -/
theorem normalized_negativeGraph (ε : Fin n → ℝ) :
    hermitianGram (negativeGraph ε * graphScale n) = signDiagonal (-ε) := by
  rw [graphScale, hermitianGram_real_scale, hermitianGram_negativeGraph,
    smul_smul, mul_neg, graphScale_scalar, signDiagonal_neg, neg_one_smul]

/-- Conjugation of actual vector ranges agrees with conjugation of frames. -/
theorem conjugate_frame_range (L : Frame ℂ n) :
    conjugateVector '' Set.range (frameVector L) =
      Set.range (frameVector (conjugateFrame L)) := by
  ext z
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨(fun i ↦ starRingEnd ℂ (x i)), conjugate_frameVector L x⟩
  · rintro ⟨x, rfl⟩
    refine ⟨frameVector L (fun i ↦ starRingEnd ℂ (x i)), Set.mem_range_self _, ?_⟩
    simpa only [map_star, starRingEnd_apply, star_star] using
      (conjugate_frameVector L (fun i ↦ starRingEnd ℂ (x i))).symm

/-- Exchange follows from graph ranges, without a separate geometric hypothesis. -/
theorem exchange_of_graph_ranges (g : symplecticGroup (Fin n) ℂ) (ε : Fin n → ℝ)
    (hfirst : (firstReference g : Set (Ambient n)) =
      Set.range (frameVector (negativeGraph ε)))
    (hsecond : (secondReference g : Set (Ambient n)) =
      Set.range (frameVector (positiveGraph ε))) :
    conjugatePlane (firstReference g) = secondReference g := by
  apply SetLike.coe_injective
  rw [conjugatePlane_coe, hfirst, conjugate_frame_range, conjugate_negativeGraph, hsecond]

/-- The first inverse frame inherits an explicit graph normalization by an
invertible change of columns derived from equality of actual ranges. -/
theorem firstFrame_normalization_of_negative_range
    (g : symplecticGroup (Fin n) ℂ) (ε : Fin n → ℝ)
    (hfirst : (firstReference g : Set (Ambient n)) =
      Set.range (frameVector (negativeGraph ε))) :
    ∃ S : Mat ℂ n, IsUnit S ∧
      hermitianGram (firstFrame g * S) = signDiagonal (-ε) := by
  obtain ⟨C, hC, he⟩ := frames_same_range_right_unit (firstFrame g) (negativeGraph ε)
    (standardGraphs_lagrangian ε).2.1 (by rw [firstFrame_range, hfirst])
  refine ⟨C * graphScale n, hC.mul graphScale_isUnit, ?_⟩
  rw [← Matrix.mul_assoc, ← he, normalized_negativeGraph]

/-- A genuine incidence presentation with exchanged reference pair and known
inertia. The section coefficient and the normalizing matrix are constructed. -/
theorem exists_exchanged_incidence_presentation (hn : 0 < n) (ε : Fin n → ℝ)
    (hε : IsSign ε) :
    ∃ (g : symplecticGroup (Fin n) ℂ) (c : ℂ) (S : Mat ℂ n),
      c ≠ 0 ∧ IsUnit S ∧
      (∀ F : Frame ℂ n, sectionValue (g.val * F) =
        c * (positiveIncidence ε F - negativeIncidence ε F)) ∧
      (firstReference g : Set (Ambient n)) = Set.range (frameVector (negativeGraph ε)) ∧
      (secondReference g : Set (Ambient n)) = Set.range (frameVector (positiveGraph ε)) ∧
      conjugatePlane (firstReference g) = secondReference g ∧
      hermitianGram (firstFrame g * S) = signDiagonal (-ε) := by
  obtain ⟨g, c, hc, hf, hfirst, hsecond⟩ :=
    exists_incidence_difference_presentation hn ε hε
  obtain ⟨S, hS, hs⟩ := firstFrame_normalization_of_negative_range g ε hfirst
  exact ⟨g, c, S, hc, hS, hf, hfirst, hsecond,
    exchange_of_graph_ranges g ε hfirst hsecond, hs⟩

/-- Canonical presentations have both actual graph ranges and exchanged pairs.
No bound on `q` is needed for this construction. -/
theorem exists_canonical_presentation (hn : 0 < n) (q : ℕ) :
    ∃ (g : symplecticGroup (Fin n) ℂ) (c : ℂ) (S : Mat ℂ n),
      c ≠ 0 ∧ IsUnit S ∧
      (∀ F : Frame ℂ n, sectionValue (g.val * F) =
        c * (positiveIncidence (standardSigns n q) F -
          negativeIncidence (standardSigns n q) F)) ∧
      (firstReference g : Set (Ambient n)) =
        Set.range (frameVector (negativeGraph (standardSigns n q))) ∧
      (secondReference g : Set (Ambient n)) =
        Set.range (frameVector (positiveGraph (standardSigns n q))) ∧
      conjugatePlane (firstReference g) = secondReference g ∧
      hermitianGram (firstFrame g * S) = signDiagonal (-standardSigns n q) := by
  exact exists_exchanged_incidence_presentation hn _ (standardSigns_isSign q)

/-- The canonical parameter is the smaller count even with the presentation's
reversed first-plane convention. -/
theorem min_counts_neg_standardSigns (q : ℕ) (hq : q ≤ n / 2) :
    min (positiveCount (-standardSigns n q)) (negativeCount (-standardSigns n q)) = q := by
  have hn := negativeCount_standardSigns q (hq.trans (Nat.div_le_self n 2))
  have hc := counts_add (standardSigns n q) (standardSigns_isSign q)
  rw [positiveCount_neg, negativeCount_neg, hn]
  apply min_eq_left
  omega

/-- Real symplectic equivalence of the global complex incidence-difference
zero sets forces equality of the canonical signature parameters. -/
theorem canonical_inertia_unique (hn : 3 ≤ n) (q q' : ℕ)
    (hq : q ≤ n / 2) (hq' : q' ≤ n / 2) (r : symplecticGroup (Fin n) ℝ)
    (hzero : ∀ F : Frame ℂ n, IsLagrangian F →
      (positiveIncidence (standardSigns n q) ((complexSymplectic r).val * F) -
        negativeIncidence (standardSigns n q) ((complexSymplectic r).val * F) = 0 ↔
      positiveIncidence (standardSigns n q') F -
        negativeIncidence (standardSigns n q') F = 0)) :
    q = q' := by
  obtain ⟨g, c, S, hc, hS, hg, _, _, _, hs⟩ :=
    exists_canonical_presentation (n := n) (by omega) q
  obtain ⟨h, d, T, hd, hT, hh, _, _, hex, ht⟩ :=
    exists_canonical_presentation (n := n) (by omega) q'
  have hz (F : Frame ℂ n) (hF : IsLagrangian F) :
      sectionValue (g.val * ((complexSymplectic r).val * F)) = 0 ↔
        sectionValue (h.val * F) = 0 := by
    rw [hg, hh]
    simpa only [mul_eq_zero, hc, hd, false_or] using hzero F hF
  have he := min_counts_of_real_zero_transport hn g h r hex hz S T
    (-standardSigns n q) (-standardSigns n q') hS hT
    (isSign_neg _ (standardSigns_isSign q)) (isSign_neg _ (standardSigns_isSign q')) hs ht
  rwa [min_counts_neg_standardSigns q hq, min_counts_neg_standardSigns q' hq'] at he

/-- Existential equivalence gives the same invariant, with no chosen
presentation, ordered-pair correspondence, or signature hypothesis. -/
theorem canonical_inertia_unique_of_exists (hn : 3 ≤ n) (q q' : ℕ)
    (hq : q ≤ n / 2) (hq' : q' ≤ n / 2)
    (hequiv : ∃ r : symplecticGroup (Fin n) ℝ,
      ∀ F : Frame ℂ n, IsLagrangian F →
        (positiveIncidence (standardSigns n q) ((complexSymplectic r).val * F) -
          negativeIncidence (standardSigns n q) ((complexSymplectic r).val * F) = 0 ↔
        positiveIncidence (standardSigns n q') F -
          negativeIncidence (standardSigns n q') F = 0)) :
    q = q' := by
  obtain ⟨r, hr⟩ := hequiv
  exact canonical_inertia_unique hn q q' hq hq' r hr

end

end IntegrableSystems.HeavenlyLattice.FKNCanonicalInertia
