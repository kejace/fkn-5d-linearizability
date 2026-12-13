module

public import Mathlib
public import IntegrableSystems.HeavenlyLattice.FKNGlobalDetPair

public section

/-!
# Rigidity of the determinant section in the symmetric graph chart

Main theorems, all over a characteristic-zero field:

* `separatelyAffine_product_rigidity`: a separately affine function on a finite
  nonempty coordinate space that vanishes on `∏ xᵢ = k`, with `k ≠ 0`, equals
  `(-f 0 / k) * (∏ xᵢ - k)` everywhere. This supplies the elementary polynomial
  rigidity step for the graph-chart portion of Astra L5/M4.
* `symmetric_congruence_diagonal`: every symmetric matrix, including a singular
  one, is an invertible congruence of a diagonal matrix. Together with
  `separatelyAffine_congruence`, this supplies the all-symmetric-matrices bridge
  used for L5/M4, over arbitrary characteristic-zero fields.
* `graphSection_eq_of_vanishing`: for `n > 0` and any ambient matrix `M`, if its
  actual pullback section vanishes at every symmetric determinant-one matrix,
  then on every symmetric `U` it equals `-graphSection M 0 * (U.det - 1)`.
  This closes the graph-chart vanishing-to-proportionality step in L5/M4.
* `graph_section_rigidity`: for `n ≥ 3` and a symplectic `g`, equality of its
  graph-section zero set with `det U = 1` implies one nonzero scalar multiplier
  on all symmetric matrices. This closes the graph-chart equality-of-zero-sets
  bridge in Astra L5/M4.

Separate affinity is derived from determinant multilinearity after reframing
by the inverse transpose of the congruence matrix. No divisor, density,
diagonalizability, or section-proportionality premise is added. There is no
remaining gap in the stated graph-chart result. Extension from graph frames
to all Lagrangian frames is outside this module's scope.
-/

namespace IntegrableSystems.HeavenlyLattice.FKNDetGraphRigidity

open Matrix FKNGlobalDetPair

noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A function is affine in each coordinate with the other coordinates fixed. -/
@[expose] def SeparatelyAffine (f : (ι → K) → K) : Prop :=
  ∀ x i, ∃ a b : K, ∀ t, f (Function.update x i t) = a * t + b

omit [CharZero K] [Fintype ι] in
/-- Normalized interpolation on one coordinate line. -/
theorem SeparatelyAffine.interpolate {f : (ι → K) → K} (hf : SeparatelyAffine f)
    (x : ι → K) (i : ι) (t : K) :
    f (Function.update x i t) = f (Function.update x i 0) +
      t * (f (Function.update x i 1) - f (Function.update x i 0)) := by
  obtain ⟨a, b, h⟩ := hf x i
  rw [h, h, h]
  ring

omit [CharZero K] [Fintype ι] in
/-- Separate affinity is preserved by subtraction. -/
theorem SeparatelyAffine.sub {f g : (ι → K) → K}
    (hf : SeparatelyAffine f) (hg : SeparatelyAffine g) :
    SeparatelyAffine (fun x ↦ f x - g x) := by
  intro x i
  obtain ⟨a, b, ha⟩ := hf x i
  obtain ⟨c, d, hc⟩ := hg x i
  refine ⟨a - c, b - d, fun t ↦ ?_⟩
  dsimp only
  rw [ha, hc]
  ring

/-- A separately affine function vanishing on the coordinate torus vanishes everywhere. -/
theorem SeparatelyAffine.eq_zero_of_torus {f : (ι → K) → K}
    (hf : SeparatelyAffine f) (hz : ∀ x, (∀ i, x i ≠ 0) → f x = 0) :
    ∀ x, f x = 0 := by
  classical
  have h : ∀ s : Finset ι, ∀ x, (∀ i, i ∉ s → x i ≠ 0) → f x = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro x hx; exact hz x (fun i ↦ hx i (by simp))
    | @insert i s hi ih =>
      intro x hx
      have he (t : K) (ht : t ≠ 0) : f (Function.update x i t) = 0 := by
        apply ih
        intro j hj
        by_cases hji : j = i
        · subst j; simpa using ht
        · simpa [Function.update_of_ne hji] using hx j (by simp [hj, hji])
      obtain ⟨a, b, ha⟩ := hf x i
      have h1 := he 1 one_ne_zero
      have h2 := he 2 (by norm_num)
      rw [ha] at h1 h2
      have hself := ha (x i)
      rw [Function.update_eq_self] at hself
      linear_combination hself + (2 - x i) * h1 + (x i - 1) * h2
  intro x
  exact h Finset.univ x (by simp)

/-- Two separately affine functions agreeing on the torus agree everywhere. -/
theorem SeparatelyAffine.ext_torus {f g : (ι → K) → K}
    (hf : SeparatelyAffine f) (hg : SeparatelyAffine g)
    (h : ∀ x, (∀ i, x i ≠ 0) → f x = g x) : f = g := by
  funext x
  exact sub_eq_zero.mp ((hf.sub hg).eq_zero_of_torus
    (fun y hy ↦ sub_eq_zero.mpr (h y hy)) x)

omit [CharZero K] in
/-- The product of the coordinates, with a constant affine rescaling. -/
theorem separatelyAffine_product (a b : K) :
    SeparatelyAffine (fun x : ι → K ↦ a * (∏ i, x i) + b) := by
  intro x i
  refine ⟨a * (∏ j ∈ Finset.univ.erase i, x j), b, fun t ↦ ?_⟩
  dsimp only
  rw [Finset.prod_update_of_mem (Finset.mem_univ i)]
  simp only [Finset.sdiff_singleton_eq_erase]
  ring

/-- A bilinear polynomial vanishing on a nonzero product level has no pure linear terms. -/
theorem bilinear_product_level (a b c d k : K) (hk : k ≠ 0)
    (h : ∀ s t : K, s * t = k → a * s * t + b * s + c * t + d = 0) :
    b = 0 ∧ c = 0 ∧ a * k + d = 0 := by
  have h1 := h 1 k (by ring)
  have hm := h (-1) (-k) (by ring)
  have h2 := h 2 (k / 2) (by ring)
  have hb : b = 0 := by linear_combination (2 / 3 : K) * h2 - h1 / 2 - hm / 6
  have hc : c = 0 := by
    have hck : c * k = 0 := by linear_combination (h1 - hm) / 2 - hb
    exact (mul_eq_zero.mp hck).resolve_right hk
  exact ⟨hb, hc, by linear_combination h1 - hb - k * hc⟩

omit [CharZero K] [Fintype ι] in
/-- Fixing one coordinate preserves separate affinity in the remaining coordinates. -/
theorem SeparatelyAffine.update {f : (ι → K) → K} (hf : SeparatelyAffine f)
    (i : ι) (t : K) : SeparatelyAffine (fun x ↦ f (Function.update x i t)) := by
  intro x j
  by_cases hji : j = i
  · subst j
    exact ⟨0, f (Function.update x i t), by simp⟩
  · obtain ⟨a, b, ha⟩ := hf (Function.update x i t) j
    refine ⟨a, b, fun u ↦ ?_⟩
    dsimp only
    rw [Function.update_comm hji]
    exact ha u

omit [CharZero K] [Fintype ι] in
/-- Every two-coordinate restriction has the usual bilinear polynomial expansion. -/
theorem SeparatelyAffine.bilinear {f : (ι → K) → K} (hf : SeparatelyAffine f)
    (x : ι → K) (i j : ι) (hij : i ≠ j) :
    ∃ a b c d : K, ∀ s t : K,
      f (Function.update (Function.update x i s) j t) =
        a * s * t + b * s + c * t + d := by
  let q (s t : K) := f (Function.update (Function.update x j t) i s)
  refine ⟨q 1 1 - q 1 0 - q 0 1 + q 0 0, q 1 0 - q 0 0,
    q 0 1 - q 0 0, q 0 0, fun s t ↦ ?_⟩
  rw [hf.interpolate _ j t, Function.update_comm hij s 0 x,
    Function.update_comm hij s 1 x, hf.interpolate _ i s, hf.interpolate _ i s]
  dsimp only [q]
  ring

/-- On a zero coordinate slice, a nonzero product-level vanishing condition
forces independence of each other coordinate. -/
theorem SeparatelyAffine.zero_slice_update {f : (ι → K) → K}
    (hf : SeparatelyAffine f) (k : K) (hk : k ≠ 0)
    (hz : ∀ x, (∏ i, x i) = k → f x = 0)
    (i j : ι) (hij : i ≠ j) (x : ι → K) (t : K) :
    f (Function.update (Function.update x i 0) j t) =
      f (Function.update (Function.update x i 0) j 0) := by
  have heq : (fun y ↦ f (Function.update (Function.update y i 0) j t)) =
      (fun y ↦ f (Function.update (Function.update y i 0) j 0)) := by
    apply SeparatelyAffine.ext_torus ((hf.update j t).update i 0)
      ((hf.update j 0).update i 0)
    intro y hy
    let r : K := ∏ l ∈ (Finset.univ.erase j).erase i, y l
    have hr : r ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun l _ ↦ hy l)
    have hp (s u : K) : (∏ l, Function.update (Function.update y i s) j u l) =
        s * u * r := by
      rw [Finset.prod_update_of_mem (Finset.mem_univ j)]
      simp only [Finset.sdiff_singleton_eq_erase]
      rw [Finset.prod_update_of_mem (by simp [hij])]
      simp only [Finset.sdiff_singleton_eq_erase]
      dsimp only [r]
      ring
    obtain ⟨a, b, c, d, hq⟩ := hf.bilinear y i j hij
    have hlevel : ∀ s u : K, s * u = k / r → a * s * u + b * s + c * u + d = 0 := by
      intro s u hsu
      rw [← hq]
      apply hz
      rw [hp, hsu, div_mul_cancel₀ _ hr]
    obtain ⟨_, hc, _⟩ := bilinear_product_level a b c d (k / r) (div_ne_zero hk hr) hlevel
    simp only [hq, mul_zero, zero_mul, add_zero, zero_add, hc]
  exact congrFun heq x

/-- The same product-level condition makes every coordinate-zero slice constant,
with its value fixed by evaluation at the origin. -/
theorem SeparatelyAffine.zero_slice {f : (ι → K) → K}
    (hf : SeparatelyAffine f) (k : K) (hk : k ≠ 0)
    (hz : ∀ x, (∏ i, x i) = k → f x = 0) (i : ι) (x : ι → K) :
    f (Function.update x i 0) = f 0 := by
  have h : ∀ s : Finset ι, ∀ y : ι → K,
      (∀ j, j ∉ s → y j = 0) → y i = 0 → f y = f 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro y hy _
      have he : y = 0 := funext (fun j ↦ hy j (by simp))
      rw [he]
    | @insert j s hj ih =>
      intro y hy hyi
      have he : f y = f (Function.update y j 0) := by
        by_cases hij : i = j
        · subst j
          rw [← hyi, Function.update_eq_self]
        · have hi : Function.update y i 0 = y := Function.update_eq_self_iff.mpr hyi.symm
          simpa only [hi, Function.update_eq_self] using
            hf.zero_slice_update k hk hz i j hij y (y j)
      rw [he]
      apply ih
      · intro l hl
        by_cases hlj : l = j
        · subst l; simp
        · simpa [hlj] using hy l (by simp [hl, hlj])
      · by_cases hij : i = j
        · subst j; simp
        · simpa [hij] using hyi
  exact h Finset.univ (Function.update x i 0) (by simp) (by simp)

/-- Separate affinity and vanishing on a nonzero product level force a scalar
multiple of the product equation, including at zero coordinates. -/
theorem separatelyAffine_product_rigidity {f : (ι → K) → K}
    (hf : SeparatelyAffine f) (i : ι) (k : K) (hk : k ≠ 0)
    (hz : ∀ x, (∏ j, x j) = k → f x = 0) (x : ι → K) :
    f x = (-f 0 / k) * ((∏ j, x j) - k) := by
  have heq : f = (fun y ↦ (-f 0 / k) * (∏ j, y j) + f 0) := by
    apply SeparatelyAffine.ext_torus hf (separatelyAffine_product _ _)
    intro y hy
    let r : K := ∏ j ∈ Finset.univ.erase i, y j
    have hr : r ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ ↦ hy j)
    have hp : (∏ j, y j) = y i * r :=
      (Finset.mul_prod_erase Finset.univ y (Finset.mem_univ i)).symm
    obtain ⟨a, b, ha⟩ := hf y i
    have hb : b = f 0 := by
      simpa only [ha, mul_zero, zero_add] using hf.zero_slice k hk hz i y
    have hroot : a * (k / r) + b = 0 := by
      rw [← ha]
      apply hz
      rw [Finset.prod_update_of_mem (Finset.mem_univ i)]
      simp only [Finset.sdiff_singleton_eq_erase, r, div_mul_cancel₀ _ hr]
    have hak : a * k + b * r = 0 := by
      have hh := congrArg (fun z : K ↦ z * r) hroot
      simpa only [add_mul, mul_assoc, div_mul_cancel₀ _ hr, zero_mul] using hh
    have ha' : a = -f 0 * r / k := by
      apply (eq_div_iff hk).mpr
      rw [hb] at hak
      linear_combination hak
    have hs := ha (y i)
    rw [Function.update_eq_self, ha', hb] at hs
    rw [hs, hp]
    ring
  rw [congrFun heq x]
  field_simp
  ring

omit [CharZero K] [Fintype ι] in
/-- Constant multiplication preserves separate affinity. -/
theorem SeparatelyAffine.mul_const {f : (ι → K) → K}
    (hf : SeparatelyAffine f) (c : K) : SeparatelyAffine (fun x ↦ f x * c) := by
  intro x i
  obtain ⟨a, b, ha⟩ := hf x i
  refine ⟨a * c, b * c, fun t ↦ ?_⟩
  dsimp only
  rw [ha]
  ring

omit [CharZero K] in
/-- Multilinearity of the determinant gives separate affinity for a column pencil. -/
theorem separatelyAffine_det_pencil (A B : Matrix ι ι K) :
    SeparatelyAffine (fun t ↦ (A + B * diagonal t).det) := by
  intro x i
  let M := A + B * diagonal x
  refine ⟨(updateCol M i (fun r ↦ B r i)).det,
    (updateCol M i (fun r ↦ A r i)).det, fun t ↦ ?_⟩
  have hm : A + B * diagonal (Function.update x i t) =
      updateCol M i ((fun r ↦ A r i) + t • (fun r ↦ B r i)) := by
    ext r j
    by_cases hji : j = i
    · subst j
      simp [Matrix.mul_diagonal, mul_comm]
    · simp [M, Matrix.mul_diagonal, hji]
  dsimp only
  rw [hm, Matrix.det_updateCol_add, Matrix.det_updateCol_smul]
  ring

variable {n : ℕ}

/-- The actual pullback section evaluated on a symmetric graph frame. -/
@[expose] def graphSection (M : Big K n) (U : Mat K n) : K :=
  sectionValue (M * fromRows 1 U)

omit [CharZero K] in
/-- Changing the column frame multiplies the homogeneous section by its determinant. -/
theorem sectionValue_right_mul (F : Frame K n) (P : Mat K n) :
    sectionValue (F * P) = sectionValue F * P.det := by
  change (F.toRows₂ * P).det - (F.toRows₁ * P).det = _
  rw [Matrix.det_mul, Matrix.det_mul, sectionValue]
  ring

omit [CharZero K] in
/-- A section on a frame whose columns depend on separate parameters is separately affine. -/
theorem separatelyAffine_frame (M : Big K n) (A B : Mat K n) :
    SeparatelyAffine (fun t ↦ sectionValue (M * fromRows A (B * diagonal t))) := by
  have he (t : Fin n → K) : sectionValue (M * fromRows A (B * diagonal t)) =
      (M.toBlocks₂₁ * A + (M.toBlocks₂₂ * B) * diagonal t).det -
        (M.toBlocks₁₁ * A + (M.toBlocks₁₂ * B) * diagonal t).det := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks M]
    simp only [Matrix.fromBlocks_mul_fromRows, sectionValue,
      Matrix.toRows₂_fromRows, Matrix.toRows₁_fromRows, Matrix.mul_assoc]
  simp_rw [he]
  exact (separatelyAffine_det_pencil _ _).sub (separatelyAffine_det_pencil _ _)

omit [CharZero K] in
/-- Reframing makes separate affinity available on every invertible congruence family. -/
theorem separatelyAffine_congruence (M : Big K n) (P : Mat K n) (hP : P.det ≠ 0) :
    SeparatelyAffine (fun t ↦ graphSection M (P * diagonal t * P.transpose)) := by
  have hp : IsUnit P.transpose.det := by simpa using (isUnit_iff_ne_zero.mpr hP)
  have he (t : Fin n → K) : graphSection M (P * diagonal t * P.transpose) =
      sectionValue (M * fromRows P.transpose⁻¹ (P * diagonal t)) * P.det := by
    rw [← Matrix.det_transpose P, ← sectionValue_right_mul,
      Matrix.mul_assoc M (fromRows P.transpose⁻¹ (P * diagonal t)) P.transpose,
      Matrix.fromRows_mul, Matrix.nonsing_inv_mul _ hp]
    rfl
  simp_rw [he]
  exact (separatelyAffine_frame M P.transpose⁻¹ P).mul_const P.det

/-- Every symmetric matrix over a characteristic-zero field is congruent to a
diagonal matrix, including singular symmetric matrices. -/
theorem symmetric_congruence_diagonal (U : Mat K n) (hU : U.IsSymm) :
    ∃ P : Mat K n, P.det ≠ 0 ∧ ∃ t : Fin n → K, U = P * diagonal t * P.transpose := by
  let : Invertible (2 : K) := invertibleOfNonzero (by norm_num)
  have hex := LinearMap.BilinForm.exists_orthogonal_basis
    (LinearMap.BilinForm.isSymm_iff.mp (Matrix.isSymm_toBilin'_iff_isSymm.mpr hU))
  have hdim : Module.finrank K (Fin n → K) = n := by simp
  rw [hdim] at hex
  obtain ⟨b, hb⟩ := hex
  let e := Pi.basisFun K (Fin n)
  let Q : Mat K n := e.toMatrix b
  let R : Mat K n := b.toMatrix e
  let t : Fin n → K := fun i ↦ U.toBilin' (b i) (b i)
  have hd : Q.transpose * U * Q = diagonal t := by
    calc
      Q.transpose * U * Q = U.toBilin'.toMatrix b := by
        simpa only [Q, e, LinearMap.BilinForm.toMatrix_basisFun,
          LinearMap.BilinForm.toMatrix'_toBilin'] using
          (LinearMap.BilinForm.toMatrix_mul_basis_toMatrix e b U.toBilin')
      _ = diagonal t := by
        ext i j
        by_cases hij : i = j
        · subst j; simp [t, LinearMap.BilinForm.toMatrix_apply]
        · simp [hij, LinearMap.BilinForm.toMatrix_apply, hb hij]
  have hQR : Q * R = 1 := Module.Basis.toMatrix_mul_toMatrix_flip e b
  have hR : R.det ≠ 0 := Matrix.det_ne_zero_of_left_inverse hQR
  refine ⟨R.transpose, by simpa only [Matrix.det_transpose] using hR, t, ?_⟩
  rw [Matrix.transpose_transpose, ← hd]
  calc
    U = (Q * R).transpose * U * (Q * R) := by rw [hQR]; simp
    _ = R.transpose * (Q.transpose * U * Q) * R := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]

omit [CharZero K] in
/-- Congruence of a diagonal matrix is symmetric. -/
theorem congruence_diagonal_isSymm (P : Mat K n) (t : Fin n → K) :
    (P * diagonal t * P.transpose).IsSymm := by
  unfold Matrix.IsSymm
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.diagonal_transpose, Matrix.mul_assoc]

omit [CharZero K] in
/-- The determinant on a congruence-diagonal family is a nonzero product level
when the congruence matrix is invertible. -/
theorem congruence_diagonal_det (P : Mat K n) (t : Fin n → K) :
    (P * diagonal t * P.transpose).det = P.det ^ 2 * ∏ i, t i := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]
  ring

/-- Vanishing on the determinant-one locus already forces proportionality on
every symmetric matrix. The coefficient is fixed by the value at the origin;
this assertion also allows the identically zero pullback section. -/
theorem graphSection_eq_of_vanishing (hn : 0 < n) (M : Big K n)
    (hz : ∀ U : Mat K n, U.IsSymm → U.det = 1 → graphSection M U = 0)
    (U : Mat K n) (hU : U.IsSymm) :
    graphSection M U = -graphSection M 0 * (U.det - 1) := by
  obtain ⟨P, hP, t, rfl⟩ := symmetric_congruence_diagonal U hU
  have hk : (P.det ^ 2)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ hP)
  have hv (x : Fin n → K) (hx : (∏ j, x j) = (P.det ^ 2)⁻¹) :
      graphSection M (P * diagonal x * P.transpose) = 0 := by
    apply hz _ (congruence_diagonal_isSymm P x)
    rw [congruence_diagonal_det, hx, mul_inv_cancel₀ (pow_ne_zero _ hP)]
  have hh := separatelyAffine_product_rigidity (separatelyAffine_congruence M P hP)
    (⟨0, hn⟩ : Fin n) (P.det ^ 2)⁻¹ hk hv t
  simp only [Matrix.diagonal_zero', Matrix.mul_zero, Matrix.zero_mul] at hh
  rw [hh, congruence_diagonal_det]
  field_simp [hP]

/-- Equality of the actual section's graph-chart zero set with `det U = 1`
forces one nonzero proportionality constant on all symmetric matrices (Astra L5/M4). -/
theorem graph_section_rigidity (hn : 3 ≤ n) (g : symplecticGroup (Fin n) K)
    (hg : ∀ U : Mat K n, U.IsSymm →
      (sectionValue (g.val * fromRows 1 U) = 0 ↔ U.det = 1)) :
    ∃ c : K, c ≠ 0 ∧ ∀ U : Mat K n, U.IsSymm →
      sectionValue (g.val * fromRows 1 U) = c * (U.det - 1) := by
  have hn' : 0 < n := by omega
  have : Nonempty (Fin n) := ⟨⟨0, hn'⟩⟩
  have h0 : graphSection g.val 0 ≠ 0 := by
    intro hzero
    have hd := (hg 0 Matrix.isSymm_zero).mp hzero
    exact zero_ne_one (by simpa only [Matrix.det_zero] using hd)
  refine ⟨-graphSection g.val 0, neg_ne_zero.mpr h0, fun U hU ↦ ?_⟩
  exact graphSection_eq_of_vanishing hn' g.val
    (fun V hV hd ↦ (hg V hV).mpr hd) U hU

end

end IntegrableSystems.HeavenlyLattice.FKNDetGraphRigidity
