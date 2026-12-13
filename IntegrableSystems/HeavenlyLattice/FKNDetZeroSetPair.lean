module

public import Mathlib
public import IntegrableSystems.HeavenlyLattice.FKNDetGraphRigidity
public import IntegrableSystems.HeavenlyLattice.FKNFrameDensity
public import IntegrableSystems.HeavenlyLattice.FKNDetPairGalois

public section

/-!
# Global zero sets determine determinant sections and their reference pairs

All global statements concern the actual determinant section
`sectionValue (g.val * F)` on full-rank Lagrangian frames. Over any
characteristic-zero field and for `n ≥ 3`, the main results are:

* `sections_proportional_of_zero_sets`: identical zero sets give a single
  nonzero scalar on every Lagrangian frame, including singular graph projections.
  The proof uses `g * h⁻¹`, graph rigidity, and polynomial frame density.
* `sections_proportional_of_zero_inclusion`: even one-sided inclusion suffices.
  Graph vanishing gives a possibly zero scalar; an actual nonzero evaluation
  excludes zero. These two results close the global zero-set-to-section bridge
  for symplectic determinant presentations in Astra L5/M4.
* `zero_sets_determine_reference_pair` and `zero_inclusion_determines_reference_pair`:
  those geometric hypotheses determine the same unordered reference pair of
  actual submodules (determinant-pair identifiability in L5/M4).
* `reference_pair_stable_of_zero_set_conjugation` and
  `reference_planes_fixed_or_exchanged_of_zero_set_conjugation`: over `ℂ`,
  conjugation invariance of the zero set alone gives conjugation stability and
  the fixed/exchanged alternative. No reality of section values is assumed.
* `exists_real_rescaling_of_zero_set_conjugation`: the same zero-set hypothesis
  gives a nonzero complex rescaling equivariant under conjugation on all frames.
  Its scalar is constructed from `1 + conj c`, or `I` in the exceptional case,
  after proving `c * conj c = 1`. This closes the projective-reality input to
  the determinant-pair descent of L5/M4. On conjugation-fixed frames its values
  are real, as stated by `real_values_on_fixed_frames`.

There is no gap in these global statements. They concern presentations already
given by symplectic maps; they do not classify arbitrary incidence presentations,
assert equality from a local germ, or give real symplectic normal forms. The
rescaling is complex, with no assertion of a preferred real normalization.
-/

namespace IntegrableSystems.HeavenlyLattice.FKNDetZeroSetPair

open Matrix FKNGlobalDetPair FKNDetGraphRigidity FKNDetPairGalois

noncomputable section

variable {K : Type*} [Field K] {n : ℕ}

/-- The determinant section on a graph has its usual affine equation. -/
theorem sectionValue_graph (U : Mat K n) :
    sectionValue (fromRows 1 U) = U.det - 1 := by
  simp [sectionValue]

/-- Pulling back the zero graph supplies an evaluation equal to minus one. -/
theorem exists_sectionValue_neg_one (hn : 0 < n)
    (g : symplecticGroup (Fin n) K) :
    ∃ F : Frame K n, IsLagrangian F ∧ sectionValue (g.val * F) = -1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨g⁻¹.val * fromRows 1 0,
    lagrangian_symplectic g⁻¹ _ (lagrangian_graph _ Matrix.isSymm_zero), ?_⟩
  have hi : g.val * g⁻¹.val = 1 := congrArg Subtype.val (mul_inv_cancel g)
  rw [← Matrix.mul_assoc, hi, Matrix.one_mul, sectionValue_graph, Matrix.det_zero]
  ring

/-- Every symplectic determinant pullback is nonzero somewhere on the frame variety. -/
theorem exists_sectionValue_ne_zero (hn : 0 < n)
    (g : symplecticGroup (Fin n) K) :
    ∃ F : Frame K n, IsLagrangian F ∧ sectionValue (g.val * F) ≠ 0 := by
  obtain ⟨F, hF, he⟩ := exists_sectionValue_neg_one hn g
  exact ⟨F, hF, by rw [he]; exact neg_ne_zero.mpr one_ne_zero⟩

variable [CharZero K]

/-- Extend relative graph proportionality and then undo the change of frames. -/
theorem sections_proportional_of_relative_graphs
    (g h : symplecticGroup (Fin n) K) (c : K)
    (hgraph : ∀ U : Mat K n, U.IsSymm →
      sectionValue ((g * h⁻¹).val * fromRows 1 U) = c * (U.det - 1)) :
    ∀ F : Frame K n, IsLagrangian F →
      sectionValue (g.val * F) = c * sectionValue (h.val * F) := by
  have hall := FKNFrameDensity.pullback_sections_proportional (g * h⁻¹) 1 c
    (fun U hU ↦ by
      change sectionValue ((g * h⁻¹).val * (fromRows 1 U : Frame K n)) =
        c * sectionValue ((1 : Big K n) * (fromRows 1 U : Frame K n))
      rw [Matrix.one_mul, sectionValue_graph]
      exact hgraph U hU)
  intro F hF
  have he := hall (h.val * F) (lagrangian_symplectic h F hF)
  have hi : h⁻¹.val * h.val = 1 := congrArg Subtype.val (inv_mul_cancel h)
  change sectionValue (g.val * h⁻¹.val * (h.val * F)) =
    c * sectionValue (1 * (h.val * F)) at he
  rw [Matrix.one_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc h⁻¹.val h.val F, hi, Matrix.one_mul] at he
  exact he

/-- Global equality of zero sets gives global proportionality with one nonzero
scalar. This is an equality of functions on all Lagrangian frames. -/
theorem sections_proportional_of_zero_sets (hn : 3 ≤ n)
    (g h : symplecticGroup (Fin n) K)
    (hzero : ∀ F : Frame K n, IsLagrangian F →
      (sectionValue (g.val * F) = 0 ↔ sectionValue (h.val * F) = 0)) :
    ∃ c : K, c ≠ 0 ∧ ∀ F : Frame K n, IsLagrangian F →
      sectionValue (g.val * F) = c * sectionValue (h.val * F) := by
  have hi : h.val * h⁻¹.val = 1 := congrArg Subtype.val (mul_inv_cancel h)
  have hgraph (U : Mat K n) (hU : U.IsSymm) :
      sectionValue ((g * h⁻¹).val * fromRows 1 U) = 0 ↔ U.det = 1 := by
    have he := hzero (h⁻¹.val * fromRows 1 U)
      (lagrangian_symplectic h⁻¹ _ (lagrangian_graph U hU))
    change sectionValue (g.val * h⁻¹.val * (fromRows 1 U : Frame K n)) = 0 ↔ U.det = 1
    rw [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc h.val, hi, Matrix.one_mul, sectionValue_graph,
      sub_eq_zero] at he
    exact he
  obtain ⟨c, hc, hsections⟩ := graph_section_rigidity hn (g * h⁻¹) hgraph
  exact ⟨c, hc, sections_proportional_of_relative_graphs g h c hsections⟩

/-- Inclusion of the zero set of `h` in that of `g` already implies nonzero
global proportionality, without a reverse-inclusion hypothesis. -/
theorem sections_proportional_of_zero_inclusion (hn : 3 ≤ n)
    (g h : symplecticGroup (Fin n) K)
    (hzero : ∀ F : Frame K n, IsLagrangian F →
      sectionValue (h.val * F) = 0 → sectionValue (g.val * F) = 0) :
    ∃ c : K, c ≠ 0 ∧ ∀ F : Frame K n, IsLagrangian F →
      sectionValue (g.val * F) = c * sectionValue (h.val * F) := by
  have hn' : 0 < n := by omega
  let c := -graphSection (g * h⁻¹).val 0
  have hi : h.val * h⁻¹.val = 1 := congrArg Subtype.val (mul_inv_cancel h)
  have hv (U : Mat K n) (hU : U.IsSymm) (hd : U.det = 1) :
      graphSection (g * h⁻¹).val U = 0 := by
    have he := hzero (h⁻¹.val * fromRows 1 U)
      (lagrangian_symplectic h⁻¹ _ (lagrangian_graph U hU))
    change sectionValue (g.val * h⁻¹.val * (fromRows 1 U : Frame K n)) = 0
    rw [Matrix.mul_assoc]
    apply he
    rw [← Matrix.mul_assoc, hi, Matrix.one_mul, sectionValue_graph, hd, sub_self]
  have hp := sections_proportional_of_relative_graphs g h c
    (fun U hU ↦ graphSection_eq_of_vanishing hn' (g * h⁻¹).val hv U hU)
  refine ⟨c, ?_, hp⟩
  obtain ⟨F, hF, hne⟩ := exists_sectionValue_ne_zero hn' g
  intro hc
  exact hne (by simpa only [hc, zero_mul] using hp F hF)

omit [CharZero K] in
/-- A global proportionality coefficient is unique, by evaluation at a nonzero frame. -/
theorem section_scalar_unique (hn : 0 < n)
    (g h : symplecticGroup (Fin n) K) (a b : K)
    (ha : ∀ F : Frame K n, IsLagrangian F →
      sectionValue (g.val * F) = a * sectionValue (h.val * F))
    (hb : ∀ F : Frame K n, IsLagrangian F →
      sectionValue (g.val * F) = b * sectionValue (h.val * F)) : a = b := by
  obtain ⟨F, hF, hne⟩ := exists_sectionValue_ne_zero hn h
  exact mul_right_cancel₀ hne ((ha F hF).symm.trans (hb F hF))

omit [CharZero K] in
/-- Nonzero proportionality gives identical zero sets, over all Lagrangian frames. -/
theorem zero_sets_of_sections_proportional
    (g h : symplecticGroup (Fin n) K) (c : K) (hc : c ≠ 0)
    (hp : ∀ F : Frame K n, IsLagrangian F →
      sectionValue (g.val * F) = c * sectionValue (h.val * F)) :
    ∀ F : Frame K n, IsLagrangian F →
      (sectionValue (g.val * F) = 0 ↔ sectionValue (h.val * F) = 0) := by
  intro F hF
  rw [hp F hF, mul_eq_zero]
  simp only [hc, false_or]

/-- The one-sided geometric hypothesis forces equality of zero sets. -/
theorem zero_sets_equal_of_inclusion (hn : 3 ≤ n)
    (g h : symplecticGroup (Fin n) K)
    (hzero : ∀ F : Frame K n, IsLagrangian F →
      sectionValue (h.val * F) = 0 → sectionValue (g.val * F) = 0) :
    ∀ F : Frame K n, IsLagrangian F →
      (sectionValue (g.val * F) = 0 ↔ sectionValue (h.val * F) = 0) := by
  obtain ⟨c, hc, hp⟩ := sections_proportional_of_zero_inclusion hn g h hzero
  exact zero_sets_of_sections_proportional g h c hc hp

/-- Global zero-set equality determines the unordered reference pair. -/
theorem zero_sets_determine_reference_pair (hn : 3 ≤ n)
    (g h : symplecticGroup (Fin n) K)
    (hzero : ∀ F : Frame K n, IsLagrangian F →
      (sectionValue (g.val * F) = 0 ↔ sectionValue (h.val * F) = 0)) :
    pairImage g⁻¹ = pairImage h⁻¹ := by
  obtain ⟨c, hc, hp⟩ := sections_proportional_of_zero_sets hn g h hzero
  exact FKNFrameDensity.presentation_pair_unique hn g h c hc
    (fun U hU ↦ hp _ (lagrangian_graph U hU))

/-- Global one-sided zero-set inclusion determines that same reference pair. -/
theorem zero_inclusion_determines_reference_pair (hn : 3 ≤ n)
    (g h : symplecticGroup (Fin n) K)
    (hzero : ∀ F : Frame K n, IsLagrangian F →
      sectionValue (h.val * F) = 0 → sectionValue (g.val * F) = 0) :
    pairImage g⁻¹ = pairImage h⁻¹ :=
  zero_sets_determine_reference_pair hn g h (zero_sets_equal_of_inclusion hn g h hzero)

/-! ## Conjugation invariance of the global complex zero set -/

/-- Zero-set conjugation invariance implies proportionality to the conjugate
presentation, without any premise about reality of section values. -/
theorem conjugate_sections_proportional_of_zero_set (hn : 3 ≤ n)
    (g : symplecticGroup (Fin n) ℂ)
    (hzero : ∀ F : Frame ℂ n, IsLagrangian F →
      (sectionValue (g.val * conjugateFrame F) = 0 ↔ sectionValue (g.val * F) = 0)) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ F : Frame ℂ n, IsLagrangian F →
      sectionValue (g.val * F) = c * sectionValue ((conjugateSymplectic g).val * F) := by
  apply sections_proportional_of_zero_sets hn g (conjugateSymplectic g)
  intro F hF
  rw [← conjugate_pullback_section]
  simpa only [map_eq_zero] using (hzero F hF).symm

/-- The intrinsic reference pair is conjugation-stable from its zero set alone. -/
theorem reference_pair_stable_of_zero_set_conjugation (hn : 3 ≤ n)
    (g : symplecticGroup (Fin n) ℂ)
    (hzero : ∀ F : Frame ℂ n, IsLagrangian F →
      (sectionValue (g.val * conjugateFrame F) = 0 ↔ sectionValue (g.val * F) = 0)) :
    conjugatePlane '' pairImage g⁻¹ = pairImage g⁻¹ := by
  obtain ⟨c, hc, hp⟩ := conjugate_sections_proportional_of_zero_set hn g hzero
  have he := FKNFrameDensity.presentation_pair_unique hn g (conjugateSymplectic g) c hc
    (fun U hU ↦ hp _ (lagrangian_graph U hU))
  rw [conjugatePlane_pairImage, conjugateSymplectic_inv, he]

/-- Conjugation either fixes the two actual reference submodules individually
or exchanges them; reality of the section is a conclusion, not an input. -/
theorem reference_planes_fixed_or_exchanged_of_zero_set_conjugation (hn : 3 ≤ n)
    (g : symplecticGroup (Fin n) ℂ)
    (hzero : ∀ F : Frame ℂ n, IsLagrangian F →
      (sectionValue (g.val * conjugateFrame F) = 0 ↔ sectionValue (g.val * F) = 0)) :
    let P := FKNDetOrbitPair.firstPlane.map (planeAction g⁻¹).toLinearMap
    let Q := FKNDetOrbitPair.secondPlane.map (planeAction g⁻¹).toLinearMap
    (conjugatePlane P = P ∧ conjugatePlane Q = Q) ∨
      (conjugatePlane P = Q ∧ conjugatePlane Q = P) := by
  have he := reference_pair_stable_of_zero_set_conjugation hn g hzero
  rw [pairImage, Set.image_pair, Set.pair_eq_pair_iff] at he
  exact he

/-- Applying coefficient conjugation twice forces the section multiplier to
have norm one. The nonzero evaluation is derived from symplecticity. -/
theorem conjugate_section_scalar_norm_one (hn : 0 < n)
    (g : symplecticGroup (Fin n) ℂ) (c : ℂ)
    (hp : ∀ F : Frame ℂ n, IsLagrangian F →
      sectionValue (g.val * F) = c * sectionValue ((conjugateSymplectic g).val * F)) :
    c * starRingEnd ℂ c = 1 := by
  obtain ⟨F, hF, hne⟩ := exists_sectionValue_ne_zero hn g
  have he := congrArg (starRingEnd ℂ)
    (hp (conjugateFrame F) (conjugateFrame_lagrangian F hF))
  simp only [map_mul, conjugate_pullback_section, conjugateSymplectic_involutive] at he
  apply mul_right_cancel₀ hne
  calc
    (c * starRingEnd ℂ c) * sectionValue (g.val * F) =
        c * sectionValue ((conjugateSymplectic g).val * F) := by rw [he, mul_assoc]
    _ = 1 * sectionValue (g.val * F) := by rw [← hp F hF, one_mul]

/-- Elementary complex Hilbert 90, with an explicit exceptional-case witness. -/
theorem exists_conjugate_ratio (c : ℂ) (hc : c * starRingEnd ℂ c = 1) :
    ∃ a : ℂ, a ≠ 0 ∧ starRingEnd ℂ a / a = c := by
  by_cases ha : 1 + starRingEnd ℂ c = 0
  · have he : c = -1 := by
      have hh := congrArg (starRingEnd ℂ) ha
      simp only [map_add, map_one, starRingEnd_self_apply, map_zero] at hh
      linear_combination hh
    refine ⟨Complex.I, Complex.I_ne_zero, ?_⟩
    apply (div_eq_iff Complex.I_ne_zero).mpr
    simp [he]
  · refine ⟨1 + starRingEnd ℂ c, ha, (div_eq_iff ha).mpr ?_⟩
    simp only [map_add, map_one, starRingEnd_self_apply]
    linear_combination -hc

/-- A conjugation-invariant zero set has a nonzero complex rescaling that
commutes with conjugation on every Lagrangian frame. -/
theorem exists_real_rescaling_of_zero_set_conjugation (hn : 3 ≤ n)
    (g : symplecticGroup (Fin n) ℂ)
    (hzero : ∀ F : Frame ℂ n, IsLagrangian F →
      (sectionValue (g.val * conjugateFrame F) = 0 ↔ sectionValue (g.val * F) = 0)) :
    ∃ a : ℂ, a ≠ 0 ∧ ∀ F : Frame ℂ n, IsLagrangian F →
      a * sectionValue (g.val * conjugateFrame F) =
        starRingEnd ℂ (a * sectionValue (g.val * F)) := by
  obtain ⟨c, _, hp⟩ := conjugate_sections_proportional_of_zero_set hn g hzero
  obtain ⟨a, ha, hac⟩ := exists_conjugate_ratio c
    (conjugate_section_scalar_norm_one (by omega) g c hp)
  refine ⟨a, ha, ?_⟩
  intro F hF
  have he := congrArg (starRingEnd ℂ) (hp F hF)
  rw [map_mul, ← conjugate_pullback_section, starRingEnd_self_apply] at he
  rw [map_mul, he, ← mul_assoc]
  congr 1
  have hh := (div_eq_iff ha).mp hac
  calc
    a = (c * starRingEnd ℂ c) * a := by
      rw [conjugate_section_scalar_norm_one (by omega) g c hp, one_mul]
    _ = starRingEnd ℂ a * starRingEnd ℂ c := by rw [hh]; ring

/-- The same rescaling has real values on all conjugation-fixed Lagrangian frames. -/
theorem real_values_on_fixed_frames (hn : 3 ≤ n)
    (g : symplecticGroup (Fin n) ℂ)
    (hzero : ∀ F : Frame ℂ n, IsLagrangian F →
      (sectionValue (g.val * conjugateFrame F) = 0 ↔ sectionValue (g.val * F) = 0)) :
    ∃ a : ℂ, a ≠ 0 ∧ ∀ F : Frame ℂ n, IsLagrangian F → conjugateFrame F = F →
      (a * sectionValue (g.val * F)).im = 0 := by
  obtain ⟨a, ha, hp⟩ := exists_real_rescaling_of_zero_set_conjugation hn g hzero
  refine ⟨a, ha, ?_⟩
  intro F hF hfixed
  have he := hp F hF
  rw [hfixed] at he
  have hh := congrArg Complex.im he
  simp only [Complex.conj_im] at hh
  linarith

end

end IntegrableSystems.HeavenlyLattice.FKNDetZeroSetPair
