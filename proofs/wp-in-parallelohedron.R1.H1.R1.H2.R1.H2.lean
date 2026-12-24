import OMAReductions.R_wp_in_parallelohedron_R1_H1_R1_H2_R1

/-!
3D Fedorov / Venkov-McMullen Theorem:
Every three-dimensional parallelohedron is a zonotope.

Self-contained proof in four stages:
1. Polar-body H-representation and facet structure for full-dimensional convex polytopes.
2. Central symmetry of P via Minkowski's convex body theorem and a self-contained
   multiplicative Brunn-Minkowski slicing inequality with equality analysis via the centroid.
3. Central symmetry of every 2D facet of P via the periodic face-union equality U = V
   and an interior/exterior 1D edge-length balance + 2D peeling induction.
4. 3D zonotope peeling induction on extreme points: every 3D convex polytope whose exposed
   faces are all centrally symmetric is a finite Minkowski sum of line segments.
-/

namespace OMA_Parallelohedron_H2

open Set Module MeasureTheory Filter OMA.S_wp_in_parallelohedron
open scoped RealInnerProductSpace BigOperators Pointwise Topology ENNReal

/-! ### Section 1: Elementary Convexity, Support Functions, Exposed Faces, Frames -/

private lemma exists_orthonormalBasis_with_first {d : ℕ}
    (v : EuclideanSpace ℝ (Fin (d + 1))) (hv : ‖v‖ = 1) :
    ∃ b : OrthonormalBasis (Fin (d + 1)) ℝ (EuclideanSpace ℝ (Fin (d + 1))), b 0 = v := by
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = Fintype.card (Fin (d + 1)) := by
    rw [finrank_euclideanSpace, Fintype.card_fin]
  let i0 : Fin (d + 1) := 0
  have horth : Orthonormal ℝ (({i0} : Set (Fin (d + 1))).domRestrict (fun _ : Fin (d + 1) => v)) := by
    rw [orthonormal_iff_ite]
    intro a b
    have ha : a = ⟨i0, mem_singleton i0⟩ := Subtype.ext (mem_singleton_iff.mp a.2)
    have hb : b = ⟨i0, mem_singleton i0⟩ := Subtype.ext (mem_singleton_iff.mp b.2)
    subst ha hb
    simp [hv]
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq hcard
  exact ⟨b, hb i0 (mem_singleton i0)⟩

private lemma exists_unit_of_ne_zero {d : ℕ} {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) :
    ∃ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 ∧ v = ‖v‖ • u ∧ u = ‖v‖⁻¹ • v := by
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  refine ⟨‖v‖⁻¹ • v, ?_, ?_, rfl⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvn.ne']
  · rw [smul_smul, mul_inv_cancel₀ hvn.ne', one_smul]

private lemma convex_comb_mem_Icc {a b r₁ r₂ : ℝ} (hab : a ≤ b)
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hr12 : r₁ + r₂ = 1) :
    r₁ * a + r₂ * b ∈ Icc a b :=
  ⟨by have h1 := mul_nonneg hr₂ (sub_nonneg.mpr hab)
      have h2 : r₁ * a + r₂ * a = a := by linear_combination a * hr12
      linarith,
   by have h1 := mul_nonneg hr₁ (sub_nonneg.mpr hab)
      have h2 : r₁ * b + r₂ * b = b := by linear_combination b * hr12
      linarith⟩

private lemma eq_of_convex_comb_eq_max {x y c r₁ r₂ : ℝ}
    (hx : x ≤ c) (hy : y ≤ c) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hr12 : r₁ + r₂ = 1) (hsum : r₁ * x + r₂ * y = c) :
    x = c ∧ y = c := by
  have hc : r₁ * c + r₂ * c = c := by linear_combination c * hr12
  constructor
  · by_contra hne
    have hlt : x < c := lt_of_le_of_ne hx hne
    have h1 := mul_lt_mul_of_pos_left hlt hr₁
    have h2 := mul_le_mul_of_nonneg_left hy hr₂.le
    linarith
  · by_contra hne
    have hlt : y < c := lt_of_le_of_ne hy hne
    have h1 := mul_le_mul_of_nonneg_left hx hr₁.le
    have h2 := mul_lt_mul_of_pos_left hlt hr₂
    linarith

private lemma seg_convex_comb {d : ℕ} (base e : EuclideanSpace ℝ (Fin d))
    {a b r₁ r₂ : ℝ} (hr12 : r₁ + r₂ = 1) :
    r₁ • (base + a • e) + r₂ • (base + b • e) = base + (r₁ * a + r₂ * b) • e := by
  have h1 : (r₁ + r₂) • base = base := by rw [hr12, one_smul]
  rw [smul_add, smul_add, smul_smul r₁ a e, smul_smul r₂ b e]
  calc r₁ • base + (r₁ * a) • e + (r₂ • base + (r₂ * b) • e)
      = (r₁ + r₂) • base + (r₁ * a + r₂ * b) • e := by rw [add_smul, add_smul]; abel
    _ = base + (r₁ * a + r₂ * b) • e := by rw [h1]

private lemma mem_segment_of_mem_Icc_line {d : ℕ} (base e : EuclideanSpace ℝ (Fin d))
    {a b s : ℝ} (hab : a ≤ b) (hs : s ∈ Icc a b) :
    base + s • e ∈ segment ℝ (base + a • e) (base + b • e) := by
  by_cases hEq : a = b
  · have hsa : s = a := le_antisymm (hEq ▸ hs.2) hs.1
    rw [hsa]; exact left_mem_segment ℝ _ _
  · have hlt : a < b := lt_of_le_of_ne hab hEq
    refine ⟨(b - s) / (b - a), (s - a) / (b - a),
      div_nonneg (by linarith [hs.2]) (by linarith),
      div_nonneg (by linarith [hs.1]) (by linarith),
      by field_simp [(sub_pos.mpr hlt).ne']; ring, ?_⟩
    rw [seg_convex_comb base e (by field_simp [(sub_pos.mpr hlt).ne']; ring)]
    congr 2; field_simp [(sub_pos.mpr hlt).ne']; ring

private lemma convex_combo_mem_interior {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} (hP : Convex ℝ P) {x y : E} (hx : x ∈ P) (hy : y ∈ interior P)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (1 - t) • x + t • y ∈ interior P := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hy ⊢
  obtain ⟨r, hr, hball⟩ := hy
  refine ⟨t * r, mul_pos ht0 hr, fun z hz => ?_⟩
  have hy' : y + t⁻¹ • (z - ((1 - t) • x + t • y)) ∈ Metric.ball y r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr ht0)]
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hmul : t⁻¹ * ‖z - ((1 - t) • x + t • y)‖ < t⁻¹ * (t * r) :=
      mul_lt_mul_of_pos_left hz (inv_pos.mpr ht0)
    rwa [← mul_assoc, inv_mul_cancel₀ ht0.ne', one_mul] at hmul
  have hmem := hP hx (hball hy') (by linarith : 0 ≤ 1 - t) ht0.le (by ring)
  have heq : (1 - t) • x + t • (y + t⁻¹ • (z - ((1 - t) • x + t • y))) = z := by
    rw [smul_add, smul_smul, mul_inv_cancel₀ ht0.ne', one_smul]
    abel
  rwa [heq] at hmem

private lemma closure_interior_of_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} (hP : Convex ℝ P) (hclosed : IsClosed P) (hint : (interior P).Nonempty) :
    closure (interior P) = P := by
  refine Subset.antisymm (closure_minimal interior_subset hclosed) fun x hx => ?_
  obtain ⟨y, hy⟩ := hint
  rw [Metric.mem_closure_iff]
  intro ε hε
  let M := ‖y - x‖ + 1
  have hM : 0 < M := by positivity
  let t := min (1 : ℝ) (ε / (2 * M))
  have ht0 : 0 < t := lt_min zero_lt_one (div_pos hε (by linarith))
  have ht1 : t ≤ 1 := min_le_left _ _
  refine ⟨(1 - t) • x + t • y, convex_combo_mem_interior hP hx hy ht0 ht1, ?_⟩
  rw [dist_eq_norm]
  have hsub : x - ((1 - t) • x + t • y) = -(t • (y - x)) := by
    rw [sub_smul, one_smul, smul_sub]
    abel
  rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
  have htle : t ≤ ε / (2 * M) := min_le_right _ _
  calc t * ‖y - x‖ ≤ (ε / (2 * M)) * M :=
        mul_le_mul htle (by dsimp [M]; linarith) (norm_nonneg _) (by positivity)
    _ = ε / 2 := by field_simp [hM.ne']
    _ < ε := half_lt_self hε

private lemma smul_subset_interior_of_zero_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} (hP : Convex ℝ P) (h0 : (0 : E) ∈ interior P) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    r • P ⊆ interior P := by
  rintro _ ⟨x, hx, rfl⟩
  have h := convex_combo_mem_interior hP hx h0 (by linarith : 0 < 1 - r) (by linarith : 1 - r ≤ 1)
  simpa using h

private lemma convex_translate {E : Type*} [AddCommGroup E] [Module ℝ E]
    {P : Set E} (hP : Convex ℝ P) (c : E) :
    Convex ℝ ((fun x => c + x) '' P) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
  refine ⟨a • x + b • y, hP hx hy ha hb hab, ?_⟩
  have hc1 : (a + b) • c = c := by rw [hab, one_smul]
  rw [smul_add, smul_add]
  calc c + (a • x + b • y) = (a + b) • c + (a • x + b • y) := by rw [hc1]
    _ = a • c + a • x + (b • c + b • y) := by rw [add_smul]; abel

private lemma isCompact_segment' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : E) : IsCompact (segment ℝ a b) := by
  rw [segment_eq_image' ℝ a b]
  exact isCompact_Icc.image (continuous_const.add (continuous_id.smul continuous_const))

private lemma isometry_add_left' {E : Type*} [NormedAddCommGroup E] (c : E) :
    Isometry (fun x : E => c + x) := by
  rw [isometry_iff_dist_eq]
  intro x y
  simp [dist_eq_norm]

private lemma interior_neg_eq {E : Type*} [AddCommGroup E] [TopologicalSpace E] [ContinuousNeg E]
    (s : Set E) : interior (-s) = -(interior s) := by
  let h : E ≃ₜ E := ⟨Equiv.neg E, continuous_neg, continuous_neg⟩
  have h1 : h '' s = -s := by
    ext x; simp only [mem_image, Set.mem_neg]
    exact ⟨fun ⟨y, hy, hEq⟩ => by
        have hxy : -x = y := by change -y = x at hEq; rw [← hEq, neg_neg]
        rw [hxy]; exact hy,
      fun hx => ⟨-x, hx, neg_neg x⟩⟩
  have h2 : h '' interior s = -(interior s) := by
    ext x; simp only [mem_image, Set.mem_neg]
    exact ⟨fun ⟨y, hy, hEq⟩ => by
        have hxy : -x = y := by change -y = x at hEq; rw [← hEq, neg_neg]
        rw [hxy]; exact hy,
      fun hx => ⟨-x, hx, neg_neg x⟩⟩
  rw [← h1, ← h2]
  exact (h.image_interior s).symm

private lemma interior_add_left_image {E : Type*} [AddGroup E] [TopologicalSpace E] [ContinuousAdd E]
    (c : E) (s : Set E) : interior ((fun x => c + x) '' s) = (fun x => c + x) '' interior s :=
  ((Homeomorph.addLeft c).image_interior s).symm

private lemma closure_add_left_image {E : Type*} [AddGroup E] [TopologicalSpace E] [ContinuousAdd E]
    (c : E) (s : Set E) : closure ((fun x => c + x) '' s) = (fun x => c + x) '' closure s :=
  ((Homeomorph.addLeft c).image_closure s).symm

private lemma basis_in_spanning_set' {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (hS : Submodule.span ℝ S = ⊤) :
    ∃ b : Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)), ∀ j, b j ∈ S := by
  classical
  let B := (linearIndepOn_empty ℝ id).extend (empty_subset S)
  let b : Basis B ℝ (EuclideanSpace ℝ (Fin d)) := Basis.ofSpan (le_of_eq hS.symm)
  let _ : Finite B := b.linearIndependent.finite
  let _ : Fintype B := Fintype.ofFinite B
  have hb : ∀ i, b i ∈ S := fun i => Basis.ofSpan_subset _ (mem_range_self i)
  have hcard : Fintype.card B = d := by
    rw [← Module.finrank_eq_card_basis b, finrank_euclideanSpace, Fintype.card_fin]
  let e := Fintype.equivFinOfCardEq hcard
  exact ⟨b.reindex e, fun j => by simpa using hb (e.symm j)⟩

private lemma inner_zero_of_spanning' {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : Submodule.span ℝ S = ⊤) {x : EuclideanSpace ℝ (Fin d)}
    (hx : ∀ s ∈ S, ⟪x, s⟫ = 0) : x = 0 := by
  have h : x ∈ (Submodule.span ℝ S)ᗮ := (Submodule.mem_orthogonal' _ _).mpr fun s hs =>
    (Submodule.span_le (p := (innerₗ (EuclideanSpace ℝ (Fin d)) x).ker)).mpr
      (fun z hz => LinearMap.mem_ker.mpr (hx z hz)) hs
  rwa [hS, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at h

/-- Support function of a set in Euclidean space. -/
private noncomputable def supportFn {d : ℕ} (P : Set (EuclideanSpace ℝ (Fin d)))
    (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup ((fun x => ⟪v, x⟫) '' P)

private lemma supportFn_attained {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}
    (hcomp : IsCompact P) (hne : P.Nonempty) (v : EuclideanSpace ℝ (Fin d)) :
    ∃ x ∈ P, ⟪v, x⟫ = supportFn P v := by
  have hcont : ContinuousOn (fun x => ⟪v, x⟫) P :=
    (continuous_const.inner continuous_id).continuousOn
  obtain ⟨x, hxP, hmax⟩ := hcomp.exists_isMaxOn hne hcont
  refine ⟨x, hxP, ?_⟩
  unfold supportFn
  symm
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt (hne.image _) ?_ ?_
  · rintro _ ⟨y, hyP, rfl⟩
    exact hmax hyP
  · intro w hw
    exact ⟨⟪v, x⟫, ⟨x, hxP, rfl⟩, hw⟩

private lemma inner_le_supportFn {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}
    (hcomp : IsCompact P) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ P)
    (v : EuclideanSpace ℝ (Fin d)) :
    ⟪v, x⟫ ≤ supportFn P v := by
  have hne : P.Nonempty := ⟨x, hx⟩
  obtain ⟨y, hyP, hy⟩ := supportFn_attained hcomp hne v
  have hbd : BddAbove ((fun z => ⟪v, z⟫) '' P) :=
    (hcomp.image (continuous_const.inner continuous_id)).bddAbove
  exact le_csSup hbd ⟨x, hx, rfl⟩

private lemma supportFn_le_iff {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}
    (hcomp : IsCompact P) (hne : P.Nonempty) (v : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    supportFn P v ≤ c ↔ ∀ x ∈ P, ⟪v, x⟫ ≤ c := by
  constructor
  · intro h x hx
    exact (inner_le_supportFn hcomp hx v).trans h
  · intro h
    obtain ⟨x, hxP, hx⟩ := supportFn_attained hcomp hne v
    rw [← hx]
    exact h x hxP

private lemma mem_iff_forall_inner_le_supportFn {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}
    (hcomp : IsCompact P) (hconv : Convex ℝ P) (hne : P.Nonempty)
    (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ P ↔ ∀ v : EuclideanSpace ℝ (Fin d), ⟪v, x⟫ ≤ supportFn P v := by
  constructor
  · intro hx v
    exact inner_le_supportFn hcomp hx v
  · intro hx
    by_contra hnot
    obtain ⟨g, c, hgc, hcx⟩ := geometric_hahn_banach_closed_point hconv hcomp.isClosed hnot
    let v := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm g
    have hvg : ∀ y, ⟪v, y⟫ = g y := fun _ => InnerProductSpace.toDual_symm_apply
    have hsup : supportFn P v ≤ c :=
      (supportFn_le_iff hcomp hne v c).mpr fun y hy => by
        rw [hvg]; exact (hgc y hy).le
    have hle := hx v
    rw [hvg] at hle
    linarith

private lemma eq_of_supportFn_eq {d : ℕ} {A B : Set (EuclideanSpace ℝ (Fin d))}
    (hA : IsCompact A) (hAc : Convex ℝ A) (hAne : A.Nonempty)
    (hB : IsCompact B) (hBc : Convex ℝ B) (hBne : B.Nonempty)
    (h : ∀ v, supportFn A v = supportFn B v) : A = B := by
  ext x
  rw [mem_iff_forall_inner_le_supportFn hA hAc hAne,
    mem_iff_forall_inner_le_supportFn hB hBc hBne]
  simp_rw [h]

private lemma supportFn_add {d : ℕ} {A B : Set (EuclideanSpace ℝ (Fin d))}
    (hA : IsCompact A) (hAne : A.Nonempty) (hB : IsCompact B) (hBne : B.Nonempty)
    (v : EuclideanSpace ℝ (Fin d)) :
    supportFn (A + B) v = supportFn A v + supportFn B v := by
  have hAB : IsCompact (A + B) := hA.add hB
  have hABne : (A + B).Nonempty := hAne.add hBne
  obtain ⟨a, ha, ha_eq⟩ := supportFn_attained hA hAne v
  obtain ⟨b, hb, hb_eq⟩ := supportFn_attained hB hBne v
  apply le_antisymm
  · rw [supportFn_le_iff hAB hABne]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    rw [inner_add_right]
    exact add_le_add (inner_le_supportFn hA hx v) (inner_le_supportFn hB hy v)
  · rw [← ha_eq, ← hb_eq, ← inner_add_right]
    exact inner_le_supportFn hAB (Set.add_mem_add ha hb) v

private lemma supportFn_neg {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : IsCompact A) (hAne : A.Nonempty) (v : EuclideanSpace ℝ (Fin d)) :
    supportFn (-A) v = supportFn A (-v) := by
  have hneg : IsCompact (-A) := hA.neg
  have hne : (-A).Nonempty := hAne.neg
  apply le_antisymm
  · rw [supportFn_le_iff hneg hne]
    intro x hx
    have h := inner_le_supportFn hA (Set.mem_neg.mp hx) (-v)
    simpa [inner_neg_right, inner_neg_left] using h
  · rw [supportFn_le_iff hA hAne]
    intro x hx
    have h := inner_le_supportFn hneg (Set.neg_mem_neg.mpr hx) v
    simpa [inner_neg_right, inner_neg_left] using h

private lemma supportFn_vadd {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : IsCompact A) (hAne : A.Nonempty) (c v : EuclideanSpace ℝ (Fin d)) :
    supportFn ((fun x => c + x) '' A) v = ⟪v, c⟫ + supportFn A v := by
  have hsc : ({c} : Set (EuclideanSpace ℝ (Fin d))) + A = (fun x => c + x) '' A := by
    ext y; simp
  rw [← hsc, supportFn_add isCompact_singleton (singleton_nonempty c) hA hAne]
  congr 1
  unfold supportFn
  simp

private lemma supportFn_symm_segment {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    supportFn (segment ℝ (-u) u) v = |⟪v, u⟫| := by
  have hcomp : IsCompact (segment ℝ (-u) u) := isCompact_segment' (-u) u
  have hne : (segment ℝ (-u) u).Nonempty := ⟨-u, left_mem_segment ℝ (-u) u⟩
  apply le_antisymm
  · rw [supportFn_le_iff hcomp hne]
    rintro x ⟨a, b, ha, hb, hab, rfl⟩
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, inner_neg_right]
    have h1 : a * -⟪v, u⟫ + b * ⟪v, u⟫ = (b - a) * ⟪v, u⟫ := by ring
    rw [h1]
    calc (b - a) * ⟪v, u⟫ ≤ |(b - a) * ⟪v, u⟫| := le_abs_self _
      _ = |b - a| * |⟪v, u⟫| := abs_mul _ _
      _ ≤ 1 * |⟪v, u⟫| := mul_le_mul_of_nonneg_right
          (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _)
      _ = |⟪v, u⟫| := one_mul _
  · by_cases h : 0 ≤ ⟪v, u⟫
    · rw [abs_of_nonneg h]
      exact inner_le_supportFn hcomp (right_mem_segment ℝ (-u) u) v
    · rw [abs_of_neg (lt_of_not_ge h)]
      have hm := inner_le_supportFn hcomp (left_mem_segment ℝ (-u) u) v
      simpa [inner_neg_right] using hm

/-- The exposed face of `P` in direction `v`. -/
private noncomputable def exposedFace {d : ℕ} (P : Set (EuclideanSpace ℝ (Fin d)))
    (v : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x ∈ P | ⟪v, x⟫ = supportFn P v}

private lemma exposedFace_nonempty {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}
    (hcomp : IsCompact P) (hne : P.Nonempty) (v : EuclideanSpace ℝ (Fin d)) :
    (exposedFace P v).Nonempty := by
  obtain ⟨x, hxP, hx⟩ := supportFn_attained hcomp hne v
  exact ⟨x, hxP, hx⟩

private lemma exposedFace_isCompact {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}
    (hcomp : IsCompact P) (v : EuclideanSpace ℝ (Fin d)) :
    IsCompact (exposedFace P v) := by
  refine hcomp.of_isClosed_subset ?_ (fun _ hx => hx.1)
  exact hcomp.isClosed.inter (isClosed_eq (continuous_const.inner continuous_id) continuous_const)

private lemma exposedFace_convex {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}
    (hconv : Convex ℝ P) (v : EuclideanSpace ℝ (Fin d)) :
    Convex ℝ (exposedFace P v) := by
  intro x hx y hy a b ha hb hab
  refine ⟨hconv hx.1 hy.1 ha hb hab, ?_⟩
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hx.2, hy.2, ← add_mul,
    hab, one_mul]

private lemma exposedFace_add {d : ℕ} {A B : Set (EuclideanSpace ℝ (Fin d))}
    (hA : IsCompact A) (hAne : A.Nonempty) (hB : IsCompact B) (hBne : B.Nonempty)
    (v : EuclideanSpace ℝ (Fin d)) :
    exposedFace (A + B) v = exposedFace A v + exposedFace B v := by
  ext z
  simp only [exposedFace, Set.mem_ofPred_eq, Set.mem_add]
  constructor
  · rintro ⟨⟨a, ha, b, hb, rfl⟩, hEq⟩
    rw [supportFn_add hA hAne hB hBne, inner_add_right] at hEq
    have h1 := inner_le_supportFn hA ha v
    have h2 := inner_le_supportFn hB hb v
    exact ⟨a, ⟨ha, by linarith⟩, b, ⟨hb, by linarith⟩, rfl⟩
  · rintro ⟨a, ⟨ha, hae⟩, b, ⟨hb, hbe⟩, rfl⟩
    refine ⟨⟨a, ha, b, hb, rfl⟩, ?_⟩
    rw [inner_add_right, supportFn_add hA hAne hB hBne, hae, hbe]

private lemma exposedFace_extremePoints_subset {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}
    (hcomp : IsCompact P) (v : EuclideanSpace ℝ (Fin d)) :
    (exposedFace P v).extremePoints ℝ ⊆ P.extremePoints ℝ := by
  intro x hx
  refine mem_extremePoints_iff_forall_segment.mpr ⟨hx.1.1, fun y hy z hz hxyz => ?_⟩
  obtain ⟨a, b, ha, hb, hab, heq⟩ := hxyz
  have h1 := inner_le_supportFn hcomp hy v
  have h2 := inner_le_supportFn hcomp hz v
  have hsum : a * ⟪v, y⟫ + b * ⟪v, z⟫ = supportFn P v := by
    have := hx.1.2
    rw [← heq, inner_add_right, real_inner_smul_right, real_inner_smul_right] at this
    exact this
  by_cases ha0 : a = 0
  · subst ha0
    have hb1 : b = 1 := by linarith
    subst hb1
    simp only [zero_smul, one_smul, zero_add] at heq
    exact Or.inr heq
  · by_cases hb0 : b = 0
    · subst hb0
      have ha1 : a = 1 := by linarith
      subst ha1
      simp only [zero_smul, one_smul, add_zero] at heq
      exact Or.inl heq
    · have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hb' : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
      have heqs := eq_of_convex_comb_eq_max h1 h2 ha' hb' hab hsum
      have hyF : y ∈ exposedFace P v := ⟨hy, heqs.1⟩
      have hzF : z ∈ exposedFace P v := ⟨hz, heqs.2⟩
      exact (mem_extremePoints_iff_forall_segment.mp hx).2 y hyF z hzF ⟨a, b, ha, hb, hab, heq⟩

private lemma exposedFace_singleton_mem_extremePoints {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}
    (hcomp : IsCompact P) {v x : EuclideanSpace ℝ (Fin d)}
    (hF : exposedFace P v = {x}) :
    x ∈ P.extremePoints ℝ := by
  have hx : x ∈ (exposedFace P v).extremePoints ℝ := by
    rw [hF, extremePoints_singleton]; rfl
  exact exposedFace_extremePoints_subset hcomp v hx

/-- Central symmetry of a set in Euclidean space. -/
private def IsCentSymm {d : ℕ} (P : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ c : EuclideanSpace ℝ (Fin d), ∀ x, x ∈ P ↔ (2 : ℝ) • c - x ∈ P

private lemma isCentSymm_iff_supportFn {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}
    (hcomp : IsCompact P) (hconv : Convex ℝ P) (hne : P.Nonempty) :
    IsCentSymm P ↔ ∃ c : EuclideanSpace ℝ (Fin d),
      ∀ v, supportFn P v - ⟪v, c⟫ = supportFn P (-v) - ⟪-v, c⟫ := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, fun v => ?_⟩
    have hset : P = (fun y => (2 : ℝ) • c + y) '' (-P) := by
      ext x
      simp only [mem_image, Set.mem_neg]
      constructor
      · intro hx
        refine ⟨x - (2 : ℝ) • c, ?_, by abel⟩
        have := (hc x).mp hx
        simpa [sub_eq_add_neg, neg_add, add_comm] using this
      · rintro ⟨y, hy, rfl⟩
        apply (hc _).mpr
        have hEq : (2 : ℝ) • c - ((2 : ℝ) • c + y) = -y := by abel
        rwa [hEq]
    have hsup : supportFn P v = ⟪v, (2 : ℝ) • c⟫ + supportFn P (-v) := by
      conv_lhs => rw [hset]
      rw [supportFn_vadd hcomp.neg hne.neg, supportFn_neg hcomp hne]
    rw [hsup, real_inner_smul_right, inner_neg_left]
    ring
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    have hset : P = (fun y => (2 : ℝ) • c + y) '' (-P) := by
      apply eq_of_supportFn_eq hcomp hconv hne
        (hcomp.neg.image (continuous_const_add ((2 : ℝ) • c)))
        (convex_translate hconv.neg ((2 : ℝ) • c))
        (hne.neg.image _)
      intro v
      rw [supportFn_vadd hcomp.neg hne.neg, supportFn_neg hcomp hne, real_inner_smul_right]
      have hcv := hc v
      rw [inner_neg_left] at hcv
      linarith
    intro x
    constructor
    · intro hx
      rw [hset] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      have hEq : (2 : ℝ) • c - ((2 : ℝ) • c + y) = -y := by abel
      rw [hEq]
      exact hy
    · intro hx
      rw [hset]
      refine ⟨x - (2 : ℝ) • c, ?_, by abel⟩
      simpa [sub_eq_add_neg, neg_add, add_comm] using hx

private lemma isCentSymm_of_add_centSymm {d : ℕ} {A B : Set (EuclideanSpace ℝ (Fin d))}
    (hA : IsCompact A) (hAc : Convex ℝ A) (hAne : A.Nonempty)
    (hB : IsCompact B) (hBc : Convex ℝ B) (hBne : B.Nonempty)
    (hAB : IsCentSymm (A + B)) (hBs : IsCentSymm B) :
    IsCentSymm A := by
  obtain ⟨c, hc⟩ := (isCentSymm_iff_supportFn (hA.add hB) (hAc.add hBc) (hAne.add hBne)).mp hAB
  obtain ⟨cB, hcB⟩ := (isCentSymm_iff_supportFn hB hBc hBne).mp hBs
  rw [isCentSymm_iff_supportFn hA hAc hAne]
  refine ⟨c - cB, fun v => ?_⟩
  have h1 := hc v
  have h2 := hcB v
  rw [supportFn_add hA hAne hB hBne v, supportFn_add hA hAne hB hBne (-v)] at h1
  rw [inner_sub_right, inner_sub_right]
  linarith

private lemma isCentSymm_segment {d : ℕ} (a b : EuclideanSpace ℝ (Fin d)) :
    IsCentSymm (segment ℝ a b) := by
  refine ⟨(2⁻¹ : ℝ) • (a + b), fun x => ?_⟩
  have h2 : (2 : ℝ) • ((2⁻¹ : ℝ) • (a + b)) = a + b := by
    rw [smul_smul]; norm_num
  rw [h2]
  constructor
  · rintro ⟨s, t, hs, ht, hst, rfl⟩
    refine ⟨t, s, ht, hs, by linarith, ?_⟩
    calc t • a + s • b = (s + t) • a + (s + t) • b - (s • a + t • b) := by
          rw [add_smul, add_smul]; abel
      _ = (a + b) - (s • a + t • b) := by rw [hst, one_smul, one_smul]
  · rintro ⟨s, t, hs, ht, hst, hEq⟩
    refine ⟨t, s, ht, hs, by linarith, ?_⟩
    have hx : x = (a + b) - (s • a + t • b) := by
      rw [hEq]; abel
    rw [hx]
    calc t • a + s • b = (s + t) • a + (s + t) • b - (s • a + t • b) := by
          rw [add_smul, add_smul]; abel
      _ = (a + b) - (s • a + t • b) := by rw [hst, one_smul, one_smul]

private lemma isCentSymm_vadd {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}
    (hP : IsCentSymm P) (t : EuclideanSpace ℝ (Fin d)) :
    IsCentSymm ((fun x => t + x) '' P) := by
  obtain ⟨c, hc⟩ := hP
  refine ⟨t + c, fun x => ?_⟩
  simp only [mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨(2 : ℝ) • c - y, (hc y).mp hy, ?_⟩
    rw [smul_add, two_smul ℝ t, two_smul ℝ c]; abel
  · rintro ⟨y, hy, hEq⟩
    refine ⟨(2 : ℝ) • c - y, (hc y).mp hy, ?_⟩
    have hx : x = (2 : ℝ) • (t + c) - (t + y) := by rw [hEq]; abel
    rw [hx, smul_add, two_smul ℝ t, two_smul ℝ c]; abel

private lemma isCentSymm_linearIsometry_image {d₁ d₂ : ℕ}
    (L : EuclideanSpace ℝ (Fin d₁) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d₂))
    {P : Set (EuclideanSpace ℝ (Fin d₁))} (hP : IsCentSymm P) :
    IsCentSymm (L '' P) := by
  obtain ⟨c, hc⟩ := hP
  refine ⟨L c, fun x => ?_⟩
  simp only [mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨(2 : ℝ) • c - y, (hc y).mp hy, ?_⟩
    rw [map_sub, map_smul]
  · rintro ⟨y, hy, hEq⟩
    refine ⟨(2 : ℝ) • c - y, (hc y).mp hy, ?_⟩
    have hx : x = (2 : ℝ) • L c - L y := by rw [hEq]; abel
    rw [hx, map_sub, map_smul]

private lemma exposedFace_convexHull_filter {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d)))
    (_hne : S.Nonempty) (v : EuclideanSpace ℝ (Fin d)) :
    exposedFace (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) v =
      convexHull ℝ ((S.filter (fun s => ⟪v, s⟫ = supportFn (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) v)) :
        Set (EuclideanSpace ℝ (Fin d))) := by
  classical
  set P := convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))
  have hcomp : IsCompact P := S.finite_toSet.isCompact_convexHull ℝ
  have hconv : Convex ℝ P := convex_convexHull ℝ _
  apply Subset.antisymm
  · intro x hx
    have hxP : x ∈ P := hx.1
    dsimp [P] at hxP
    rw [convexHull_eq] at hxP
    obtain ⟨ι, t, w, z, hw0, hw1, hzS, rfl⟩ := hxP
    have hsup : ∀ i ∈ t, ⟪v, z i⟫ ≤ supportFn P v := fun i hi =>
      inner_le_supportFn hcomp (subset_convexHull ℝ _ (hzS i hi)) v
    have hsum_eq : ∑ i ∈ t, w i * ⟪v, z i⟫ = supportFn P v := by
      have h := hx.2
      rw [t.centerMass_eq_of_sum_1 z hw1, inner_sum] at h
      simpa [real_inner_smul_right] using h
    have hzero : ∀ i ∈ t, 0 < w i → ⟪v, z i⟫ = supportFn P v := by
      intro i hi hwi
      by_contra hlt
      have hstrict : ⟪v, z i⟫ < supportFn P v := lt_of_le_of_ne (hsup i hi) hlt
      have hlt_sum : ∑ j ∈ t, w j * ⟪v, z j⟫ < ∑ j ∈ t, w j * supportFn P v :=
        Finset.sum_lt_sum (fun j hj => mul_le_mul_of_nonneg_left (hsup j hj) (hw0 j hj))
          ⟨i, hi, mul_lt_mul_of_pos_left hstrict hwi⟩
      rw [← Finset.sum_mul, hw1, one_mul] at hlt_sum
      linarith
    rw [t.centerMass_eq_of_sum_1 z hw1]
    let t' := t.filter (fun i => 0 < w i)
    have hsum_w : ∑ i ∈ t', w i = 1 := by
      rw [← hw1]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi hni => ?_
      have hle : w i ≤ 0 := not_lt.mp (fun h => hni (Finset.mem_filter.mpr ⟨hi, h⟩))
      linarith [hw0 i hi]
    have hsum_z : ∑ i ∈ t, w i • z i = ∑ i ∈ t', w i • z i := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi hni => ?_
      have hle : w i ≤ 0 := not_lt.mp (fun h => hni (Finset.mem_filter.mpr ⟨hi, h⟩))
      have hwz : w i = 0 := le_antisymm hle (hw0 i hi)
      simp [hwz]
    rw [hsum_z]
    refine (convex_convexHull ℝ _).sum_mem (fun i hi => hw0 i (Finset.mem_filter.mp hi).1)
      hsum_w (fun i hi => ?_)
    have hi' := Finset.mem_filter.mp hi
    apply subset_convexHull ℝ
    rw [Finset.mem_coe, Finset.mem_filter]
    exact ⟨Finset.mem_coe.mp (hzS i hi'.1), hzero i hi'.1 hi'.2⟩
  · refine convexHull_min ?_ (exposedFace_convex hconv v)
    intro s hs
    rw [Finset.mem_coe, Finset.mem_filter] at hs
    exact ⟨subset_convexHull ℝ _ (Finset.mem_coe.mpr hs.1), hs.2⟩

/-! ### Section 2: Polar Body and H-Representation of Full-Dimensional Polytopes -/

private def polarBody {d : ℕ} (P : Set (EuclideanSpace ℝ (Fin d))) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {w | ∀ x ∈ P, ⟪w, x⟫ ≤ 1}

private lemma polarBody_eq_finset {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d))) :
    polarBody (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) = {w | ∀ s ∈ S, ⟪w, s⟫ ≤ 1} := by
  ext w
  simp only [polarBody, Set.mem_ofPred_eq]
  constructor
  · intro h s hs
    exact h s (subset_convexHull ℝ _ (Finset.mem_coe.mpr hs))
  · intro h x hx
    have hsub : convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))) ⊆ {y | ⟪w, y⟫ ≤ 1} := by
      refine convexHull_min (fun s hs => h s (Finset.mem_coe.mp hs)) ?_
      intro a ha b hb s t hs ht hst
      simp only [Set.mem_ofPred_eq, inner_add_right, real_inner_smul_right] at ha hb ⊢
      nlinarith
    exact hsub hx

private lemma polarBody_convex {d : ℕ} (P : Set (EuclideanSpace ℝ (Fin d))) :
    Convex ℝ (polarBody P) := by
  intro u hu v hv a b ha hb hab x hx
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have h1 := hu x hx
  have h2 := hv x hx
  nlinarith

private lemma polarBody_isCompact {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior P) :
    IsCompact (polarBody P) := by
  have hclosed : IsClosed (polarBody P) := by
    have : polarBody P = ⋂ x ∈ P, {w | ⟪w, x⟫ ≤ 1} := by ext w; simp [polarBody]
    rw [this]
    exact isClosed_biInter fun x _ =>
      isClosed_le (continuous_id.inner continuous_const) continuous_const
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at h0
  obtain ⟨r, hr, hball⟩ := h0
  refine Metric.isCompact_of_isClosed_isBounded hclosed ?_
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨2 / r, fun w hw => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  by_cases hw0 : w = 0
  · subst hw0; simp; positivity
  · have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have hmem : ((r / 2) / ‖w‖) • w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos (half_pos hr) hwn), div_mul_cancel₀ _ hwn.ne']
      linarith
    have hle := hw _ (hball hmem)
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq] at hle
    have hcalc : (r / 2) / ‖w‖ * ‖w‖ ^ 2 = (r / 2) * ‖w‖ := by field_simp [hwn.ne']
    rw [hcalc] at hle
    rw [le_div_iff₀ hr]
    linarith

private lemma polarBody_extreme_active_span {d : ℕ}
    (S : Finset (EuclideanSpace ℝ (Fin d)))
    {w : EuclideanSpace ℝ (Fin d)}
    (hw : w ∈ (polarBody (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))).extremePoints ℝ) :
    Submodule.span ℝ {s : EuclideanSpace ℝ (Fin d) | s ∈ S ∧ ⟪w, s⟫ = 1} = ⊤ := by
  classical
  let A : Set (EuclideanSpace ℝ (Fin d)) := {s | s ∈ S ∧ ⟪w, s⟫ = 1}
  by_contra hne
  have hne' : (Submodule.span ℝ A)ᗮ ≠ ⊥ := mt Submodule.orthogonal_eq_bot_iff.mp hne
  obtain ⟨z, hz, hz0⟩ := ((Submodule.span ℝ A)ᗮ.ne_bot_iff).mp hne'
  have horth : ∀ s ∈ S, ⟪w, s⟫ = 1 → ⟪z, s⟫ = 0 := fun s hs hws =>
    (Submodule.mem_orthogonal' _ _).mp hz _ (Submodule.subset_span ⟨hs, hws⟩)
  have hpol_eq := polarBody_eq_finset S
  have hwS : ∀ s ∈ S, ⟪w, s⟫ ≤ 1 := by
    have := hw.1
    rw [hpol_eq] at this
    exact this
  have hnhds : ∀ᶠ t : ℝ in 𝓝 0,
      w + t • z ∈ polarBody (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) ∧
      w - t • z ∈ polarBody (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) := by
    rw [hpol_eq]
    have hall : ∀ s ∈ S, ∀ᶠ t : ℝ in 𝓝 0, ⟪w + t • z, s⟫ ≤ 1 ∧ ⟪w - t • z, s⟫ ≤ 1 := by
      intro s hs
      by_cases hws : ⟪w, s⟫ = 1
      · exact Eventually.of_forall fun t => by
          simp [inner_add_left, inner_sub_left, real_inner_smul_left, horth s hs hws, hws]
      · have hlt : ⟪w, s⟫ < 1 := lt_of_le_of_ne (hwS s hs) hws
        have hp : Continuous (fun t : ℝ => ⟪w + t • z, s⟫) :=
          (continuous_const.add (continuous_id.smul continuous_const)).inner continuous_const
        have hm : Continuous (fun t : ℝ => ⟪w - t • z, s⟫) :=
          (continuous_const.sub (continuous_id.smul continuous_const)).inner continuous_const
        have hp' := hp.continuousAt.eventually_mem
          (Iio_mem_nhds (show ⟪w + (0 : ℝ) • z, s⟫ < 1 by simpa using hlt))
        have hm' := hm.continuousAt.eventually_mem
          (Iio_mem_nhds (show ⟪w - (0 : ℝ) • z, s⟫ < 1 by simpa using hlt))
        exact (hp'.and hm').mono fun _ ht => ⟨ht.1.le, ht.2.le⟩
    have hfin := (Filter.eventually_all_finset S).mpr hall
    exact hfin.mono fun t ht => ⟨fun s hs => (ht s hs).1, fun s hs => (ht s hs).2⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  have ht : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos (half_pos hε)]
    linarith
  have ⟨hp, hm⟩ := hball ht
  have hmid : midpoint ℝ (w + (ε / 2) • z) (w - (ε / 2) • z) = w := by
    rw [midpoint_eq_smul_add,
      show w + (ε / 2) • z + (w - (ε / 2) • z) = w + w by abel,
      ← two_smul ℝ w, smul_smul]
    norm_num
  have hseg_mid : w ∈ segment ℝ (w + (ε / 2) • z) (w - (ε / 2) • z) := by
    have hm' := midpoint_mem_segment (𝕜 := ℝ) (w + (ε / 2) • z) (w - (ε / 2) • z)
    rwa [hmid] at hm'
  have heq := (mem_extremePoints_iff_forall_segment.mp hw).2 _ hp _ hm hseg_mid
  apply hz0
  have hnz : (ε / 2 : ℝ) ≠ 0 := (half_pos hε).ne'
  rcases heq with h | h
  · exact (smul_eq_zero.mp (add_eq_left.mp h)).resolve_left hnz
  · exact (smul_eq_zero.mp (sub_eq_self.mp h)).resolve_left hnz

private lemma polarBody_extremePoints_finite {d : ℕ}
    (S : Finset (EuclideanSpace ℝ (Fin d))) :
    ((polarBody (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))).extremePoints ℝ).Finite := by
  classical
  let E := (polarBody (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))).extremePoints ℝ
  have hchoose : ∀ w : E, ∃ f : Fin d → S,
      Submodule.span ℝ (range (fun j => (f j : EuclideanSpace ℝ (Fin d)))) = ⊤ ∧
      ∀ j, ⟪(w : EuclideanSpace ℝ (Fin d)), (f j : EuclideanSpace ℝ (Fin d))⟫ = 1 := by
    intro w
    obtain ⟨b, hb⟩ := basis_in_spanning_set' _ (polarBody_extreme_active_span S w.2)
    refine ⟨fun j => ⟨b j, (hb j).1⟩, ?_, fun j => (hb j).2⟩
    simp [b.span_eq]
  choose f hfspan hf1 using hchoose
  have hinj : Function.Injective f := by
    intro w₁ w₂ hEq
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply inner_zero_of_spanning' (hfspan w₁)
    rintro _ ⟨j, rfl⟩
    rw [inner_sub_left, hf1 w₁ j, hEq, hf1 w₂ j, sub_self]
  exact Set.finite_coe_iff.mp (Finite.of_injective f hinj)

private lemma mem_iff_forall_polar_extreme {d : ℕ}
    {S W : Finset (EuclideanSpace ℝ (Fin d))}
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))))
    (hW : (W : Set (EuclideanSpace ℝ (Fin d))) = (polarBody (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))).extremePoints ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))) ↔ ∀ w ∈ W, ⟪w, x⟫ ≤ 1 := by
  set P := convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))
  have hcomp : IsCompact P := S.finite_toSet.isCompact_convexHull ℝ
  have hconv : Convex ℝ P := convex_convexHull ℝ _
  constructor
  · intro hx w hw
    have hwP : w ∈ polarBody P := (hW ▸ Finset.mem_coe.mpr hw).1
    exact hwP x hx
  · intro hx
    by_contra hnot
    obtain ⟨g, c, hgc, hcx⟩ := geometric_hahn_banach_closed_point hconv hcomp.isClosed hnot
    have hc : 0 < c := by
      have := hgc 0 (interior_subset h0)
      simpa using this
    let u := c⁻¹ • (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm g
    have hu_inner : ∀ y, ⟪u, y⟫ = c⁻¹ * g y := fun y => by
      dsimp [u]
      rw [real_inner_smul_left, InnerProductSpace.toDual_symm_apply]
    have huP : u ∈ polarBody P := fun y hy => by
      rw [hu_inner]
      have := (hgc y hy).le
      rw [← div_eq_inv_mul, div_le_one hc]
      exact this
    have hux : 1 < ⟪u, x⟫ := by
      rw [hu_inner, ← div_eq_inv_mul, one_lt_div hc]
      exact hcx
    let H : Set (EuclideanSpace ℝ (Fin d)) := {w | ⟪w, x⟫ ≤ 1}
    have hHclosed : IsClosed H :=
      isClosed_le (continuous_id.inner continuous_const) continuous_const
    have hHconv : Convex ℝ H := fun a ha b hb s t hs ht hst => by
      simp only [H, Set.mem_ofPred_eq, inner_add_left, real_inner_smul_left] at ha hb ⊢
      nlinarith
    have hsub : (polarBody P).extremePoints ℝ ⊆ H := fun w hw => by
      exact hx w (Finset.mem_coe.mp (hW.symm ▸ hw))
    have hpol_sub : polarBody P ⊆ H := by
      rw [← closure_convexHull_extremePoints (polarBody_isCompact h0) (polarBody_convex P)]
      exact closure_minimal (convexHull_min hsub hHconv) hHclosed
    exact absurd (hpol_sub huP) (not_le.mpr hux)

private lemma polar_extreme_ne_zero {d : ℕ} (hd : 0 < d)
    {S W : Finset (EuclideanSpace ℝ (Fin d))}
    (hW : (W : Set (EuclideanSpace ℝ (Fin d))) = (polarBody (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))).extremePoints ℝ)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ W) :
    w ≠ 0 := by
  intro hw0
  subst hw0
  have hsp := polarBody_extreme_active_span S (hW ▸ Finset.mem_coe.mpr hw)
  have hemp : {s : EuclideanSpace ℝ (Fin d) | s ∈ S ∧ ⟪(0 : EuclideanSpace ℝ (Fin d)), s⟫ = 1} = ∅ := by
    ext s; simp
  rw [hemp, Submodule.span_empty] at hsp
  have h0 : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = 0 := by
    rw [← finrank_top, ← hsp, finrank_bot]
  rw [finrank_euclideanSpace, Fintype.card_fin] at h0
  omega

private lemma polar_extreme_supportFn_eq_one {d : ℕ} (hd : 0 < d)
    {S W : Finset (EuclideanSpace ℝ (Fin d))}
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))))
    (hW : (W : Set (EuclideanSpace ℝ (Fin d))) = (polarBody (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))).extremePoints ℝ)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ W) :
    supportFn (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) w = 1 := by
  set P := convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))
  have hcomp : IsCompact P := S.finite_toSet.isCompact_convexHull ℝ
  have hne : P.Nonempty := ⟨0, interior_subset h0⟩
  apply le_antisymm
  · rw [supportFn_le_iff hcomp hne]
    exact fun x hx => (mem_iff_forall_polar_extreme h0 hW x).mp hx w hw
  · obtain ⟨b, hb⟩ := basis_in_spanning_set' _ (polarBody_extreme_active_span S
      (hW ▸ Finset.mem_coe.mpr hw))
    have hs := hb ⟨0, hd⟩
    have hmem : b ⟨0, hd⟩ ∈ P := subset_convexHull ℝ _ (Finset.mem_coe.mpr hs.1)
    rw [← hs.2]
    exact inner_le_supportFn hcomp hmem w

private lemma mem_interior_iff_forall_polar_extreme {d : ℕ} (hd : 0 < d)
    {S W : Finset (EuclideanSpace ℝ (Fin d))}
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))))
    (hW : (W : Set (EuclideanSpace ℝ (Fin d))) = (polarBody (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))).extremePoints ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) ↔ ∀ w ∈ W, ⟪w, x⟫ < 1 := by
  set P := convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))
  constructor
  · intro hx w hw
    have hle := (mem_iff_forall_polar_extreme h0 hW x).mp (interior_subset hx) w hw
    refine lt_of_le_of_ne hle fun heq => ?_
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx
    obtain ⟨r, hr, hball⟩ := hx
    have hw0 := polar_extreme_ne_zero hd hW hw
    have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have hy : x + ((r / 2) / ‖w‖) • w ∈ Metric.ball x r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos (half_pos hr) hwn), div_mul_cancel₀ _ hwn.ne']
      linarith
    have hle' := (mem_iff_forall_polar_extreme h0 hW _).mp (hball hy) w hw
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, heq] at hle'
    have hpos : 0 < (r / 2) / ‖w‖ * ‖w‖ ^ 2 := by positivity
    linarith
  · intro hx
    let U : Set (EuclideanSpace ℝ (Fin d)) := ⋂ w ∈ W, {y | ⟪w, y⟫ < 1}
    have hUopen : IsOpen U := isOpen_biInter_finset fun w _ =>
      isOpen_lt (continuous_const.inner continuous_id) continuous_const
    have hUsub : U ⊆ P := fun y hy => by
      rw [mem_iff_forall_polar_extreme h0 hW]
      intro w hw
      exact (mem_iInter₂.mp hy w hw).le
    have hxU : x ∈ U := mem_iInter₂.mpr fun w hw => hx w hw
    exact mem_interior.mpr ⟨U, hUsub, hUopen, hxU⟩

private def facetRelint {d : ℕ} (W : Finset (EuclideanSpace ℝ (Fin d)))
    (w : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ⟪w, x⟫ = 1 ∧ ∀ w' ∈ W, w' ≠ w → ⟪w', x⟫ < 1}

private lemma facetRelint_nonempty {d : ℕ} (hd : 0 < d)
    {S W : Finset (EuclideanSpace ℝ (Fin d))}
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))))
    (hW : (W : Set (EuclideanSpace ℝ (Fin d))) = (polarBody (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))).extremePoints ℝ)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ W) :
    (facetRelint W w).Nonempty := by
  classical
  let A := S.filter (fun s => ⟪w, s⟫ = 1)
  have hsp := polarBody_extreme_active_span S (hW ▸ Finset.mem_coe.mpr hw)
  have hAeq : (A : Set (EuclideanSpace ℝ (Fin d))) = {s | s ∈ S ∧ ⟪w, s⟫ = 1} := by
    ext s; simp [A]
  have hAne : A.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hemp : {s : EuclideanSpace ℝ (Fin d) | s ∈ S ∧ ⟪w, s⟫ = 1} = ∅ := by
      rw [← hAeq, h, Finset.coe_empty]
    rw [hemp, Submodule.span_empty] at hsp
    have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = 0 := by
      rw [← finrank_top, ← hsp, finrank_bot]
    rw [finrank_euclideanSpace, Fintype.card_fin] at hcard
    omega
  have hcardpos : (0 : ℝ) < A.card := Nat.cast_pos.mpr hAne.card_pos
  let c : EuclideanSpace ℝ (Fin d) := (A.card : ℝ)⁻¹ • ∑ s ∈ A, s
  refine ⟨c, ?_, ?_⟩
  · dsimp [c]
    rw [real_inner_smul_right, inner_sum]
    have hsum : ∑ s ∈ A, ⟪w, s⟫ = (A.card : ℝ) := by
      calc ∑ s ∈ A, ⟪w, s⟫ = ∑ _s ∈ A, (1 : ℝ) :=
            Finset.sum_congr rfl fun s hs => (Finset.mem_filter.mp hs).2
        _ = (A.card : ℝ) := by simp
    rw [hsum, inv_mul_cancel₀ hcardpos.ne']
  · intro w' hw' hne
    have hw'le : ∀ s ∈ A, ⟪w', s⟫ ≤ 1 := fun s hs =>
      (mem_iff_forall_polar_extreme h0 hW s).mp
        (subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_filter.mp hs).1)) w' hw'
    have hex : ∃ s ∈ A, ⟪w', s⟫ < 1 := by
      by_contra hall
      push Not at hall
      have heq : w' - w = 0 := by
        apply inner_zero_of_spanning' hsp
        intro s hs
        have hsA : s ∈ A := Finset.mem_filter.mpr hs
        rw [inner_sub_left, hs.2, le_antisymm (hw'le s hsA) (hall s hsA), sub_self]
      exact hne (sub_eq_zero.mp heq)
    obtain ⟨s₀, hs₀, hlt₀⟩ := hex
    dsimp [c]
    rw [real_inner_smul_right, inner_sum]
    have hsumlt : ∑ s ∈ A, ⟪w', s⟫ < ∑ _s ∈ A, (1 : ℝ) :=
      Finset.sum_lt_sum hw'le ⟨s₀, hs₀, hlt₀⟩
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hsumlt
    calc (A.card : ℝ)⁻¹ * ∑ s ∈ A, ⟪w', s⟫ < (A.card : ℝ)⁻¹ * (A.card : ℝ) :=
          mul_lt_mul_of_pos_left hsumlt (inv_pos.mpr hcardpos)
      _ = 1 := inv_mul_cancel₀ hcardpos.ne'

private lemma facetRelint_subset_exposedFace {d : ℕ} (hd : 0 < d)
    {S W : Finset (EuclideanSpace ℝ (Fin d))}
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))))
    (hW : (W : Set (EuclideanSpace ℝ (Fin d))) = (polarBody (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))).extremePoints ℝ)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ W) :
    facetRelint W w ⊆ exposedFace (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) w := by
  intro x hx
  refine ⟨(mem_iff_forall_polar_extreme h0 hW x).mpr fun w' hw' => ?_, ?_⟩
  · by_cases heq : w' = w
    · subst heq; exact hx.1.le
    · exact (hx.2 w' hw' heq).le
  · rw [polar_extreme_supportFn_eq_one hd h0 hW hw]
    exact hx.1

private lemma closure_facetRelint_eq_exposedFace {d : ℕ} (hd : 0 < d)
    {S W : Finset (EuclideanSpace ℝ (Fin d))}
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))))
    (hW : (W : Set (EuclideanSpace ℝ (Fin d))) = (polarBody (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))).extremePoints ℝ)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ W) :
    closure (facetRelint W w) = exposedFace (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) w := by
  set P := convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))
  have hcomp : IsCompact P := S.finite_toSet.isCompact_convexHull ℝ
  have hFclosed : IsClosed (exposedFace P w) := (exposedFace_isCompact hcomp w).isClosed
  apply Subset.antisymm
  · exact closure_minimal (facetRelint_subset_exposedFace hd h0 hW hw) hFclosed
  · intro x hx
    obtain ⟨c, hc⟩ := facetRelint_nonempty hd h0 hW hw
    rw [Metric.mem_closure_iff]
    intro ε hε
    let M := ‖c - x‖ + 1
    have hM : 0 < M := by positivity
    let t := min (1 : ℝ) (ε / (2 * M))
    have ht0 : 0 < t := lt_min zero_lt_one (div_pos hε (by linarith))
    have ht1 : t ≤ 1 := min_le_left _ _
    have hsup1 := polar_extreme_supportFn_eq_one hd h0 hW hw
    refine ⟨(1 - t) • x + t • c, ⟨?_, ?_⟩, ?_⟩
    · rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hx.2, hsup1, hc.1]
      ring
    · intro w' hw' hne
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      have h1 := (mem_iff_forall_polar_extreme h0 hW x).mp hx.1 w' hw'
      have h2 := hc.2 w' hw' hne
      nlinarith
    · rw [dist_eq_norm]
      have hsub : x - ((1 - t) • x + t • c) = -(t • (c - x)) := by
        rw [sub_smul, one_smul, smul_sub]; abel
      rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
      calc t * ‖c - x‖ ≤ (ε / (2 * M)) * M :=
            mul_le_mul (min_le_right _ _) (by dsimp [M]; linarith) (norm_nonneg _) (by positivity)
        _ = ε / 2 := by field_simp [hM.ne']
        _ < ε := half_lt_self hε

private lemma facetRelint_nbhd_interior {d : ℕ} (hd : 0 < d)
    {S W : Finset (EuclideanSpace ℝ (Fin d))}
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))))
    (hW : (W : Set (EuclideanSpace ℝ (Fin d))) = (polarBody (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))).extremePoints ℝ)
    {w x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ facetRelint W w) :
    ∃ δ > 0, ∀ y ∈ Metric.ball x δ, ⟪w, y⟫ < 1 → y ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) := by
  classical
  let W' := W.erase w
  have hall : ∀ w' ∈ W', ∀ᶠ y in 𝓝 x, ⟪w', y⟫ < 1 := fun w' hw' => by
    have hne : w' ≠ w := (Finset.mem_erase.mp hw').1
    have hw'W : w' ∈ W := (Finset.mem_erase.mp hw').2
    exact (continuous_const.inner continuous_id).continuousAt.eventually_mem
      (Iio_mem_nhds (hx.2 w' hw'W hne))
  have hfin := (Filter.eventually_all_finset W').mpr hall
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hfin
  refine ⟨δ, hδ, fun y hy hwy => ?_⟩
  rw [mem_interior_iff_forall_polar_extreme hd h0 hW]
  intro w' hw'
  by_cases heq : w' = w
  · subst heq; exact hwy
  · exact hball hy w' (Finset.mem_erase.mpr ⟨heq, hw'⟩)


/-! ### Section 3: Pillar 1 — Brunn-Minkowski Slicing and Central Symmetry of Parallelohedra -/

private lemma compact_convex_real_eq_Icc {A : Set ℝ}
    (hcomp : IsCompact A) (hconv : Convex ℝ A) (hint : (interior A).Nonempty) :
    ∃ a b : ℝ, a < b ∧ A = Icc a b := by
  have hne : A.Nonempty := hint.mono interior_subset
  obtain ⟨a, haA, hmin⟩ := hcomp.exists_isMinOn hne continuousOn_id
  obtain ⟨b, hbA, hmax⟩ := hcomp.exists_isMaxOn hne continuousOn_id
  have hEq : A = Icc a b := by
    apply Subset.antisymm
    · exact fun x hx => ⟨hmin hx, hmax hx⟩
    · exact fun x hx => hconv.ordConnected.out haA hbA hx
  have hlt : a < b := by
    rcases lt_or_eq_of_le (show a ≤ b from hmin hbA) with h | heq
    · exact h
    · exfalso
      obtain ⟨y, hy⟩ := hint
      rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hy
      obtain ⟨r, hr, hball⟩ := hy
      have h1 : y + r / 2 ∈ A := hball (by
        rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hr)]; linarith)
      have h2 : y - r / 2 ∈ A := hball (by
        rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hr)]
        linarith)
      rw [hEq, heq] at h1 h2
      linarith [h1.1, h1.2, h2.1, h2.2]
  exact ⟨a, b, hlt, hEq⟩

private lemma bm_1d {A B : Set ℝ}
    (hA : IsCompact A) (hAc : Convex ℝ A) (hAi : (interior A).Nonempty)
    (hB : IsCompact B) (hBc : Convex ℝ B) (hBi : (interior B).Nonempty) :
    Real.sqrt ((volume A).toReal * (volume B).toReal) ≤
      (volume ((2⁻¹ : ℝ) • (A + B))).toReal := by
  obtain ⟨a₁, a₂, ha, rfl⟩ := compact_convex_real_eq_Icc hA hAc hAi
  obtain ⟨b₁, b₂, hb, rfl⟩ := compact_convex_real_eq_Icc hB hBc hBi
  have hsub : Icc ((a₁ + b₁) / 2) ((a₂ + b₂) / 2) ⊆ (2⁻¹ : ℝ) • (Icc a₁ a₂ + Icc b₁ b₂) := by
    intro z hz
    have hden : 0 < (a₂ - a₁) + (b₂ - b₁) := by linarith
    let t := (2 * z - (a₁ + b₁)) / ((a₂ - a₁) + (b₂ - b₁))
    have ht0 : 0 ≤ t := div_nonneg (by linarith [hz.1]) hden.le
    have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith [hz.2])
    let x := (1 - t) * a₁ + t * a₂
    let y := (1 - t) * b₁ + t * b₂
    have hx : x ∈ Icc a₁ a₂ := ⟨by nlinarith, by nlinarith⟩
    have hy : y ∈ Icc b₁ b₂ := ⟨by nlinarith, by nlinarith⟩
    refine ⟨x + y, Set.add_mem_add hx hy, ?_⟩
    change 2⁻¹ * (x + y) = z
    have hxy : x + y = (a₁ + b₁) + t * ((a₂ - a₁) + (b₂ - b₁)) := by dsimp [x, y]; ring
    rw [hxy]
    dsimp [t]
    rw [div_mul_cancel₀ _ hden.ne']
    ring
  have hCcomp : IsCompact ((2⁻¹ : ℝ) • (Icc a₁ a₂ + Icc b₁ b₂)) :=
    (isCompact_Icc.add isCompact_Icc).image (continuous_const_smul (2⁻¹ : ℝ))
  have hmono : volume (Icc ((a₁ + b₁) / 2) ((a₂ + b₂) / 2)) ≤
      volume ((2⁻¹ : ℝ) • (Icc a₁ a₂ + Icc b₁ b₂)) := measure_mono hsub
  have hreal : (volume (Icc ((a₁ + b₁) / 2) ((a₂ + b₂) / 2))).toReal ≤
      (volume ((2⁻¹ : ℝ) • (Icc a₁ a₂ + Icc b₁ b₂))).toReal :=
    ENNReal.toReal_mono hCcomp.measure_lt_top.ne hmono
  rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)] at hreal
  rw [Real.volume_Icc, Real.volume_Icc,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]
  refine le_trans ?_ hreal
  rw [Real.sqrt_le_left (by linarith)]
  nlinarith [sq_nonneg ((a₂ - a₁) - (b₂ - b₁))]

private lemma addHaar_image_affine {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]
    (μ : Measure X) [Measure.IsAddHaarMeasure μ]
    {r : ℝ} (hr : 0 ≤ r) (c : X) (s : Set X) :
    μ ((fun y => r • y + c) '' s) = ENNReal.ofReal (r ^ Module.finrank ℝ X) * μ s := by
  have himg : (fun y => r • y + c) '' s = (fun y => y + (-c)) ⁻¹' (r • s) := by
    ext z
    simp only [mem_image, mem_preimage, Set.mem_smul_set]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, by abel⟩
    · rintro ⟨y, hy, hEq⟩
      refine ⟨y, hy, ?_⟩
      have : r • y + c = z := by
        have h := congrArg (· + c) hEq
        simpa [add_assoc] using h
      exact this
  rw [himg, measure_preimage_add_right, Measure.addHaar_smul_of_nonneg μ hr]

private lemma slice_interval {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A : Set (ℝ × X)} (hcomp : IsCompact A) (hconv : Convex ℝ A) (hint : (interior A).Nonempty) :
    ∃ a₁ a₂ : ℝ, a₁ < a₂ ∧ Prod.fst '' A = Icc a₁ a₂ := by
  have h1 : IsCompact (Prod.fst '' A) := hcomp.image continuous_fst
  have h2 : Convex ℝ (Prod.fst '' A) := hconv.linear_image (LinearMap.fst ℝ ℝ X)
  have h3 : (interior (Prod.fst '' A)).Nonempty := by
    obtain ⟨⟨t₀, x₀⟩, htx⟩ := hint
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at htx
    obtain ⟨r, hr, hball⟩ := htx
    refine ⟨t₀, mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨r, hr, fun t ht => ?_⟩)⟩
    refine ⟨(t, x₀), hball ?_, rfl⟩
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨ht, by simp [hr]⟩
  exact compact_convex_real_eq_Icc h1 h2 h3

private lemma slice_interior_point {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A : Set (ℝ × X)} (hconv : Convex ℝ A) (hint : (interior A).Nonempty)
    {a₁ a₂ : ℝ} (hproj : Prod.fst '' A = Icc a₁ a₂) {t : ℝ} (ht : t ∈ Ioo a₁ a₂) :
    ∃ x : X, (t, x) ∈ interior A := by
  obtain ⟨⟨t₀, x₀⟩, htx₀⟩ := hint
  have ha₁ : a₁ ∈ Prod.fst '' A := by rw [hproj]; exact left_mem_Icc.mpr (lt_trans ht.1 ht.2).le
  have ha₂ : a₂ ∈ Prod.fst '' A := by rw [hproj]; exact right_mem_Icc.mpr (lt_trans ht.1 ht.2).le
  obtain ⟨⟨t₁, x₁⟩, hx₁A, rfl⟩ := ha₁
  obtain ⟨⟨t₂, x₂⟩, hx₂A, rfl⟩ := ha₂
  rcases lt_trichotomy t t₀ with hlt | rfl | hgt
  · have hden : 0 < t₀ - t₁ := by linarith [ht.1]
    let s := (t - t₁) / (t₀ - t₁)
    have hs0 : 0 < s := div_pos (by linarith [ht.1]) hden
    have hs1 : s ≤ 1 := (div_le_one hden).mpr (by linarith)
    have hmem := convex_combo_mem_interior hconv hx₁A htx₀ hs0 hs1
    refine ⟨(1 - s) • x₁ + s • x₀, ?_⟩
    have hf : (1 - s) * t₁ + s * t₀ = t := by
      dsimp [s]; field_simp [hden.ne']; ring
    simpa [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, hf] using hmem
  · exact ⟨x₀, htx₀⟩
  · have hden : 0 < t₂ - t₀ := by linarith [ht.2]
    let s := (t₂ - t) / (t₂ - t₀)
    have hs0 : 0 < s := div_pos (by linarith [ht.2]) hden
    have hs1 : s ≤ 1 := (div_le_one hden).mpr (by linarith)
    have hmem := convex_combo_mem_interior hconv hx₂A htx₀ hs0 hs1
    refine ⟨(1 - s) • x₂ + s • x₀, ?_⟩
    have hf : (1 - s) * t₂ + s * t₀ = t := by
      dsimp [s]; field_simp [hden.ne']; ring
    simpa [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, hf] using hmem

private lemma slice_section_props {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]
    (μ : Measure X) [Measure.IsAddHaarMeasure μ]
    {A : Set (ℝ × X)} (hcomp : IsCompact A) (hconv : Convex ℝ A) (hint : (interior A).Nonempty)
    {a₁ a₂ : ℝ} (hproj : Prod.fst '' A = Icc a₁ a₂) :
    (∀ t, μ (Prod.mk t ⁻¹' A) ≤ μ (Prod.snd '' A)) ∧
    (∀ t ∈ Ioo a₁ a₂,
      IsCompact (Prod.mk t ⁻¹' A) ∧ Convex ℝ (Prod.mk t ⁻¹' A) ∧
      (interior (Prod.mk t ⁻¹' A)).Nonempty ∧ 0 < (μ (Prod.mk t ⁻¹' A)).toReal) ∧
    ContinuousOn (fun t => (μ (Prod.mk t ⁻¹' A)).toReal) (Ioo a₁ a₂) := by
  have hSndComp : IsCompact (Prod.snd '' A) := hcomp.image continuous_snd
  have hSndLtTop : μ (Prod.snd '' A) < ∞ := hSndComp.measure_lt_top
  have hle : ∀ t, μ (Prod.mk t ⁻¹' A) ≤ μ (Prod.snd '' A) := fun t =>
    measure_mono fun y hy => ⟨(t, y), hy, rfl⟩
  have hsec : ∀ t ∈ Ioo a₁ a₂,
      IsCompact (Prod.mk t ⁻¹' A) ∧ Convex ℝ (Prod.mk t ⁻¹' A) ∧
      (interior (Prod.mk t ⁻¹' A)).Nonempty ∧ 0 < (μ (Prod.mk t ⁻¹' A)).toReal := by
    intro t ht
    obtain ⟨x, htx⟩ := slice_interior_point hconv hint hproj ht
    have hcl : IsClosed (Prod.mk t ⁻¹' A) :=
      hcomp.isClosed.preimage (continuous_const.prodMk continuous_id)
    have hKc : IsCompact (Prod.mk t ⁻¹' A) :=
      hSndComp.of_isClosed_subset hcl fun y hy => ⟨(t, y), hy, rfl⟩
    have hCv : Convex ℝ (Prod.mk t ⁻¹' A) := fun y₁ hy₁ y₂ hy₂ u v hu hv huv => by
      have hm := hconv hy₁ hy₂ hu hv huv
      have htEq : u * t + v * t = t := by linear_combination t * huv
      simpa [mem_preimage, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, htEq] using hm
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at htx
    obtain ⟨r, hr, hball⟩ := htx
    have hball_sub : Metric.ball x r ⊆ Prod.mk t ⁻¹' A := fun y hy => by
      apply hball
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨by simp [hr], hy⟩
    have hxint : x ∈ interior (Prod.mk t ⁻¹' A) :=
      mem_interior.mpr ⟨Metric.ball x r, hball_sub, Metric.isOpen_ball, Metric.mem_ball_self hr⟩
    have hpos_enn : 0 < μ (Prod.mk t ⁻¹' A) :=
      lt_of_lt_of_le (Metric.isOpen_ball.measure_pos μ ⟨x, Metric.mem_ball_self hr⟩)
        (measure_mono hball_sub)
    have hlt_top : μ (Prod.mk t ⁻¹' A) < ∞ := lt_of_le_of_lt (hle t) hSndLtTop
    have hpos : 0 < (μ (Prod.mk t ⁻¹' A)).toReal := ENNReal.toReal_pos hpos_enn.ne' hlt_top.ne
    exact ⟨hKc, hCv, ⟨x, hxint⟩, hpos⟩
  refine ⟨hle, hsec, ?_⟩
  intro t ht
  apply ContinuousAt.continuousWithinAt
  obtain ⟨x, htx⟩ := slice_interior_point hconv hint hproj ht
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at htx
  obtain ⟨r, hr, hball⟩ := htx
  let δ := r / 2
  have hδ : 0 < δ := half_pos hr
  have hplus : (t + δ, x) ∈ A := hball (by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, add_sub_cancel_left,
      abs_of_pos hδ]
    exact ⟨by dsimp [δ]; linarith, by simp [hr]⟩)
  have hminus : (t - δ, x) ∈ A := hball (by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_sub_cancel_left,
      abs_neg, abs_of_pos hδ]
    exact ⟨by dsimp [δ]; linarith, by simp [hr]⟩)
  let dX := Module.finrank ℝ X
  let f : ℝ → ℝ := fun s => (μ (Prod.mk s ⁻¹' A)).toReal
  let L : ℝ → ℝ := fun s => (1 - |s - t| / δ) ^ dX * f t
  let U : ℝ → ℝ := fun s => ((1 - |s - t| / δ) ^ dX)⁻¹ * f t
  have hL : Tendsto L (𝓝 t) (𝓝 (f t)) := by
    have h1 : Tendsto (fun s : ℝ => (1 - |s - t| / δ) ^ dX) (𝓝 t) (𝓝 ((1 - |t - t| / δ) ^ dX)) :=
      ((continuous_const.sub ((continuous_id.sub continuous_const).abs.div_const δ)).pow dX).continuousAt
    simpa [L] using h1.mul_const (f t)
  have hU : Tendsto U (𝓝 t) (𝓝 (f t)) := by
    have h1 : Tendsto (fun s : ℝ => (1 - |s - t| / δ) ^ dX) (𝓝 t) (𝓝 1) := by
      have hc : ContinuousAt (fun s : ℝ => (1 - |s - t| / δ) ^ dX) t :=
        ((continuous_const.sub ((continuous_id.sub continuous_const).abs.div_const δ)).pow dX).continuousAt
      simpa using hc.tendsto
    simpa [U] using (h1.inv₀ one_ne_zero).mul_const (f t)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL hU ?_ ?_
  · filter_upwards [Metric.ball_mem_nhds t hδ] with s hs
    rw [Metric.mem_ball, Real.dist_eq] at hs
    have hε0 : 0 ≤ |s - t| / δ := div_nonneg (abs_nonneg _) hδ.le
    have hε1 : |s - t| / δ < 1 := (div_lt_one hδ).mpr hs
    have h1m : 0 ≤ 1 - |s - t| / δ := by linarith
    have hsub : (fun y => (1 - |s - t| / δ) • y + (|s - t| / δ) • x) '' (Prod.mk t ⁻¹' A) ⊆
        Prod.mk s ⁻¹' A := by
      rintro _ ⟨y, hy, rfl⟩
      by_cases hst : t ≤ s
      · have habs : |s - t| = s - t := abs_of_nonneg (sub_nonneg.mpr hst)
        have hm := hconv hy hplus h1m hε0 (by ring)
        have hfst : (1 - |s - t| / δ) * t + (|s - t| / δ) * (t + δ) = s := by
          rw [habs]; field_simp [hδ.ne']; ring
        simpa [mem_preimage, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, hfst] using hm
      · have habs : |s - t| = t - s := by
          rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge hst))]; ring
        have hm := hconv hy hminus h1m hε0 (by ring)
        have hfst : (1 - |s - t| / δ) * t + (|s - t| / δ) * (t - δ) = s := by
          rw [habs]; field_simp [hδ.ne']; ring
        simpa [mem_preimage, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, hfst] using hm
    have hm := measure_mono (μ := μ) hsub
    rw [addHaar_image_affine μ h1m] at hm
    have hmr := ENNReal.toReal_mono (lt_of_le_of_lt (hle s) hSndLtTop).ne hm
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg h1m dX)] at hmr
    exact hmr
  · filter_upwards [Metric.ball_mem_nhds t hδ] with s hs
    rw [Metric.mem_ball, Real.dist_eq] at hs
    have hden : 0 < |s - t| + δ := by linarith [abs_nonneg (s - t)]
    let η := |s - t| / (|s - t| + δ)
    have hη0 : 0 ≤ η := div_nonneg (abs_nonneg _) hden.le
    have hη1 : η < 1 := (div_lt_one hden).mpr (by linarith)
    have h1η : 0 ≤ 1 - η := by linarith
    have hsub : (fun y => (1 - η) • y + η • x) '' (Prod.mk s ⁻¹' A) ⊆ Prod.mk t ⁻¹' A := by
      rintro _ ⟨y, hy, rfl⟩
      by_cases hst : t ≤ s
      · have habs : |s - t| = s - t := abs_of_nonneg (sub_nonneg.mpr hst)
        have hm := hconv hy hminus h1η hη0 (by ring)
        have hfst : (1 - η) * s + η * (t - δ) = t := by
          dsimp [η]; rw [habs] at hden ⊢; field_simp [hden.ne']; ring
        simpa [mem_preimage, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, hfst] using hm
      · have habs : |s - t| = t - s := by
          rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge hst))]; ring
        have hm := hconv hy hplus h1η hη0 (by ring)
        have hfst : (1 - η) * s + η * (t + δ) = t := by
          dsimp [η]; rw [habs] at hden ⊢; field_simp [hden.ne']; ring
        simpa [mem_preimage, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, hfst] using hm
    have hm := measure_mono (μ := μ) hsub
    rw [addHaar_image_affine μ h1η] at hm
    have hmr := ENNReal.toReal_mono (lt_of_le_of_lt (hle t) hSndLtTop).ne hm
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg h1η dX)] at hmr
    have hε1 : |s - t| / δ < 1 := (div_lt_one hδ).mpr hs
    have h1m_pos : 0 < 1 - |s - t| / δ := by linarith
    have hle_eta : η ≤ |s - t| / δ :=
      div_le_div_of_nonneg_left (abs_nonneg _) hδ (by linarith [abs_nonneg (s - t)])
    have hpow_le : (1 - |s - t| / δ) ^ dX ≤ (1 - η) ^ dX :=
      pow_le_pow_left₀ h1m_pos.le (by linarith) dX
    have hfs_nn : 0 ≤ f s := ENNReal.toReal_nonneg
    have hmul : (1 - |s - t| / δ) ^ dX * f s ≤ f t :=
      le_trans (mul_le_mul_of_nonneg_right hpow_le hfs_nn) hmr
    dsimp [U]
    rw [inv_mul_eq_div, le_div_iff₀' (pow_pos h1m_pos dX)]
    exact hmul

private lemma slice_fubini {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]
    (μ : Measure X) [Measure.IsAddHaarMeasure μ]
    {A : Set (ℝ × X)} (hcomp : IsCompact A) {a₁ a₂ : ℝ} (ha : a₁ ≤ a₂)
    (hproj : Prod.fst '' A = Icc a₁ a₂) :
    let f : ℝ → ℝ := fun t => (μ (Prod.mk t ⁻¹' A)).toReal
    Integrable f volume ∧
    ((volume.prod μ) A).toReal = ∫ t in a₁..a₂, f t ∧
    (∫ p in A, p.1 ∂(volume.prod μ)) = ∫ t in a₁..a₂, t * f t := by
  intro f
  have hAm : MeasurableSet A := hcomp.isClosed.measurableSet
  have hSndComp : IsCompact (Prod.snd '' A) := hcomp.image continuous_snd
  have hSndLtTop : μ (Prod.snd '' A) < ∞ := hSndComp.measure_lt_top
  have hle : ∀ t, μ (Prod.mk t ⁻¹' A) ≤ μ (Prod.snd '' A) := fun t =>
    measure_mono fun y hy => ⟨(t, y), hy, rfl⟩
  have hmeas_enn : Measurable (fun t => μ (Prod.mk t ⁻¹' A)) :=
    measurable_measure_prodMk_left hAm
  have hmeas_f : Measurable f := hmeas_enn.ennreal_toReal
  have hf_supp : ∀ t, t ∉ Icc a₁ a₂ → f t = 0 := by
    intro t ht
    have hemp : Prod.mk t ⁻¹' A = ∅ := by
      ext y; simp only [mem_preimage, mem_empty_iff_false, iff_false]
      intro hy
      exact ht (hproj ▸ ⟨(t, y), hy, rfl⟩)
    simp [f, hemp]
  have hf_bound : ∀ t, ‖f t‖ ≤ (Icc a₁ a₂).indicator (fun _ => (μ (Prod.snd '' A)).toReal) t := by
    intro t
    by_cases ht : t ∈ Icc a₁ a₂
    · rw [indicator_of_mem ht, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.toReal_mono hSndLtTop.ne (hle t)
    · rw [indicator_of_notMem ht, hf_supp t ht, norm_zero]
  have hf_int : Integrable f volume := by
    refine Integrable.mono' ((integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)))
      hmeas_f.aestronglyMeasurable (Eventually.of_forall hf_bound)
  have hvol_eq : ((volume.prod μ) A).toReal = ∫ t in a₁..a₂, f t := by
    rw [Measure.prod_apply hAm, ← integral_toReal hmeas_enn.aemeasurable
      (Eventually.of_forall fun t => lt_of_le_of_lt (hle t) hSndLtTop)]
    rw [intervalIntegral.integral_of_le ha, ← integral_Icc_eq_integral_Ioc]
    symm
    rw [← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    by_cases ht : t ∈ Icc a₁ a₂
    · simp [indicator_of_mem ht, f]
    · simp only [indicator_of_notMem ht]
      exact (hf_supp t ht).symm
  have hcent_eq : (∫ p in A, p.1 ∂(volume.prod μ)) = ∫ t in a₁..a₂, t * f t := by
    have hint_A : Integrable (A.indicator Prod.fst) (volume.prod μ) :=
      (integrable_indicator_iff hAm).mpr (continuous_fst.continuousOn.integrableOn_compact hcomp)
    rw [← integral_indicator hAm, integral_prod _ hint_A]
    have hinner : ∀ t : ℝ, (∫ x : X, A.indicator Prod.fst (t, x) ∂μ) = t * f t := by
      intro t
      have heq : (fun x : X => A.indicator Prod.fst (t, x)) =
          (Prod.mk t ⁻¹' A).indicator (fun _ => t) := by
        ext x
        by_cases hx : (t, x) ∈ A <;> simp [indicator, hx]
      rw [heq]
      have hm : MeasurableSet (Prod.mk t ⁻¹' A) :=
        hAm.preimage (measurable_const.prodMk measurable_id)
      change (∫ x : X, (Prod.mk t ⁻¹' A).indicator (fun _ => t) x ∂μ) = t * f t
      rw [integral_indicator hm, setIntegral_const, smul_eq_mul, mul_comm]
      rfl
    simp_rw [hinner]
    rw [intervalIntegral.integral_of_le ha, ← integral_Icc_eq_integral_Ioc]
    symm
    rw [← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    by_cases ht : t ∈ Icc a₁ a₂
    · simp [indicator_of_mem ht]
    · simp [indicator_of_notMem ht, hf_supp t ht]
  exact ⟨hf_int, hvol_eq, hcent_eq⟩

private lemma bm_build_quantile {u₁ u₂ V : ℝ} {φ : ℝ → ℝ}
    (hu : u₁ < u₂) (hV : 0 < V)
    (hφ_int : Integrable φ volume) (hVeq : V = ∫ t in u₁..u₂, φ t)
    (hφ_pos : ∀ t ∈ Ioo u₁ u₂, 0 < φ t) (hφ_cont : ContinuousOn φ (Ioo u₁ u₂))
    (hφ_nn : ∀ t, 0 ≤ φ t) (hφ_bd : ∃ M : ℝ, ∀ t, φ t ≤ M) :
    ∃ (Φ ψ : ℝ → ℝ),
      (∀ t, Φ t = V⁻¹ * ∫ s in u₁..t, φ s) ∧
      StrictMonoOn Φ (Icc u₁ u₂) ∧
      (∀ t ∈ Ioo u₁ u₂, HasDerivAt Φ (V⁻¹ * φ t) t) ∧
      (∀ u ∈ Ioo (0 : ℝ) 1, ψ u ∈ Ioo u₁ u₂ ∧ Φ (ψ u) = u) ∧
      (∀ t ∈ Ioo u₁ u₂, Φ t ∈ Ioo (0 : ℝ) 1 ∧ ψ (Φ t) = t) ∧
      (∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt ψ (V / φ (ψ u)) u) ∧
      ContinuousOn ψ (Ioo (0 : ℝ) 1) := by
  classical
  obtain ⟨M, hφ_le⟩ := hφ_bd
  let Φ : ℝ → ℝ := fun t => V⁻¹ * ∫ s in u₁..t, φ s
  have hΦ_mono : StrictMonoOn Φ (Icc u₁ u₂) := by
    intro t₁ ht₁ t₂ ht₂ hlt
    dsimp [Φ]
    apply mul_lt_mul_of_pos_left _ (inv_pos.mpr hV)
    have hsub_int : ∫ s in u₁..t₂, φ s = (∫ s in u₁..t₁, φ s) + ∫ s in t₁..t₂, φ s :=
      (intervalIntegral.integral_add_adjacent_intervals (hφ_int.intervalIntegrable)
        (hφ_int.intervalIntegrable)).symm
    rw [hsub_int]
    suffices hpos : 0 < ∫ s in t₁..t₂, φ s by linarith
    let m := (t₁ + t₂) / 2
    have hm : m ∈ Ioo u₁ u₂ := ⟨by dsimp [m]; linarith [ht₁.1, hlt], by dsimp [m]; linarith [ht₂.2, hlt]⟩
    have hfm : 0 < φ m := hφ_pos m hm
    have hcont_at : ContinuousAt φ m := hφ_cont.continuousAt (Ioo_mem_nhds hm.1 hm.2)
    have hev := hcont_at.eventually_mem (Ioi_mem_nhds (half_lt_self hfm))
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hev
    let δ := min (r / 2) ((t₂ - t₁) / 4)
    have hδ : 0 < δ := lt_min (half_pos hr) (by linarith)
    have hδr : δ < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
    have hδt : δ ≤ (t₂ - t₁) / 4 := min_le_right _ _
    have hle1 : t₁ ≤ m - δ := by dsimp [m]; linarith
    have hle2 : m + δ ≤ t₂ := by dsimp [m]; linarith
    have hsplit1 : ∫ s in t₁..t₂, φ s =
        (∫ s in t₁..(m - δ), φ s) + (∫ s in (m - δ)..(m + δ), φ s) +
        (∫ s in (m + δ)..t₂, φ s) := by
      rw [intervalIntegral.integral_add_adjacent_intervals hφ_int.intervalIntegrable
          hφ_int.intervalIntegrable,
        intervalIntegral.integral_add_adjacent_intervals hφ_int.intervalIntegrable
          hφ_int.intervalIntegrable]
    rw [hsplit1]
    have hnn1 : 0 ≤ ∫ s in t₁..(m - δ), φ s :=
      intervalIntegral.integral_nonneg hle1 fun s _ => hφ_nn s
    have hnn3 : 0 ≤ ∫ s in (m + δ)..t₂, φ s :=
      intervalIntegral.integral_nonneg hle2 fun s _ => hφ_nn s
    have hmid : (m + δ - (m - δ)) * (φ m / 2) ≤ ∫ s in (m - δ)..(m + δ), φ s := by
      have hconst : ∫ _s in (m - δ)..(m + δ), (φ m / 2) = (m + δ - (m - δ)) * (φ m / 2) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
      rw [← hconst]
      refine intervalIntegral.integral_mono_on (by linarith)
        intervalIntegrable_const hφ_int.intervalIntegrable fun s hs => ?_
      have hdist : s ∈ Metric.ball m r := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      exact (hball hdist).le
    have hpos_mid : 0 < (m + δ - (m - δ)) * (φ m / 2) := by nlinarith
    linarith
  have hΦ_cont : ContinuousOn Φ (Icc u₁ u₂) := by
    intro t ht
    refine Metric.continuousWithinAt_iff.mpr fun ε hε => ?_
    let M' := max M 1
    have hM' : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    refine ⟨ε * V / (2 * M'), by positivity, fun s _ hs => ?_⟩
    rw [Real.dist_eq] at hs ⊢
    have hdiff : Φ s - Φ t = V⁻¹ * ∫ x in t..s, φ x := by
      dsimp [Φ]
      rw [← mul_sub, intervalIntegral.integral_interval_sub_left
        hφ_int.intervalIntegrable hφ_int.intervalIntegrable]
    rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr hV)]
    have hint_le : |∫ x in t..s, φ x| ≤ M' * |s - t| := by
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := M')
        (f := φ) (a := t) (b := s) fun x _ => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hφ_nn x)]
          exact le_trans (hφ_le x) (le_max_left _ _)
      simpa [Real.norm_eq_abs, mul_comm] using hnorm
    calc V⁻¹ * |∫ x in t..s, φ x| ≤ V⁻¹ * (M' * |s - t|) :=
          mul_le_mul_of_nonneg_left hint_le (inv_pos.mpr hV).le
      _ < V⁻¹ * (M' * (ε * V / (2 * M'))) :=
          mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hs hM') (inv_pos.mpr hV)
      _ = ε / 2 := by field_simp [hV.ne', hM'.ne']
      _ < ε := half_lt_self hε
  have hΦu₁ : Φ u₁ = 0 := by simp [Φ]
  have hΦu₂ : Φ u₂ = 1 := by dsimp [Φ]; rw [← hVeq, inv_mul_cancel₀ hV.ne']
  have hΦ_Ioo : ∀ t ∈ Ioo u₁ u₂, Φ t ∈ Ioo (0 : ℝ) 1 := fun t ht => by
    refine ⟨?_, ?_⟩
    · rw [← hΦu₁]; exact hΦ_mono (left_mem_Icc.mpr hu.le) (Ioo_subset_Icc_self ht) ht.1
    · rw [← hΦu₂]; exact hΦ_mono (Ioo_subset_Icc_self ht) (right_mem_Icc.mpr hu.le) ht.2
  have hsurj : ∀ u ∈ Ioo (0 : ℝ) 1, ∃ t ∈ Ioo u₁ u₂, Φ t = u := by
    intro u hu01
    have hmem : u ∈ Icc (Φ u₁) (Φ u₂) := by rw [hΦu₁, hΦu₂]; exact Ioo_subset_Icc_self hu01
    obtain ⟨t, htIcc, hFt⟩ := intermediate_value_Icc hu.le hΦ_cont hmem
    refine ⟨t, ⟨?_, ?_⟩, hFt⟩
    · refine lt_of_le_of_ne htIcc.1 fun h => ?_
      rw [← h, hΦu₁] at hFt; linarith [hu01.1]
    · refine lt_of_le_of_ne htIcc.2 fun h => ?_
      rw [h, hΦu₂] at hFt; linarith [hu01.2]
  let ψ : ℝ → ℝ := fun u => if h : u ∈ Ioo (0 : ℝ) 1 then (hsurj u h).choose else u₁
  have hψ_prop : ∀ u ∈ Ioo (0 : ℝ) 1, ψ u ∈ Ioo u₁ u₂ ∧ Φ (ψ u) = u := fun u hu01 => by
    dsimp [ψ]; rw [dif_pos hu01]; exact (hsurj u hu01).choose_spec
  have hψ_left : ∀ t ∈ Ioo u₁ u₂, Φ t ∈ Ioo (0 : ℝ) 1 ∧ ψ (Φ t) = t := fun t ht => by
    have hFt := hΦ_Ioo t ht
    refine ⟨hFt, ?_⟩
    have ⟨hψt, hFψ⟩ := hψ_prop (Φ t) hFt
    exact hΦ_mono.injOn (Ioo_subset_Icc_self hψt) (Ioo_subset_Icc_self ht) hFψ
  have hΦ_deriv : ∀ t ∈ Ioo u₁ u₂, HasDerivAt Φ (V⁻¹ * φ t) t := by
    intro t ht
    have hcat : ContinuousAt φ t := hφ_cont.continuousAt (Ioo_mem_nhds ht.1 ht.2)
    have hd := intervalIntegral.integral_hasDerivAt_right (a := u₁) (b := t)
      hφ_int.intervalIntegrable (hφ_cont.stronglyMeasurableAtFilter isOpen_Ioo t ht) hcat
    simpa [Φ] using hd.const_mul V⁻¹
  have hψ_contAt : ∀ u ∈ Ioo (0 : ℝ) 1, ContinuousAt ψ u := by
    intro u hu01
    obtain ⟨ht, hFt⟩ := hψ_prop u hu01
    refine Metric.continuousAt_iff.mpr fun ε hε => ?_
    let ε' := min (ε / 2) (min (ψ u - u₁) (u₂ - ψ u) / 2)
    have hε' : 0 < ε' := lt_min (half_pos hε) (half_pos (lt_min (by linarith [ht.1]) (by linarith [ht.2])))
    have hlo_mem : ψ u - ε' ∈ Ioo u₁ u₂ := ⟨by linarith [min_le_right (ε / 2) (min (ψ u - u₁) (u₂ - ψ u) / 2), min_le_left (ψ u - u₁) (u₂ - ψ u)], by linarith [ht.2]⟩
    have hhi_mem : ψ u + ε' ∈ Ioo u₁ u₂ := ⟨by linarith [ht.1], by linarith [min_le_right (ε / 2) (min (ψ u - u₁) (u₂ - ψ u) / 2), min_le_right (ψ u - u₁) (u₂ - ψ u)]⟩
    have hFlo : Φ (ψ u - ε') < u := by
      conv_rhs => rw [← hFt]
      exact hΦ_mono (Ioo_subset_Icc_self hlo_mem) (Ioo_subset_Icc_self ht) (by linarith)
    have hFhi : u < Φ (ψ u + ε') := by
      conv_lhs => rw [← hFt]
      exact hΦ_mono (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self hhi_mem) (by linarith)
    let δ := min (u - Φ (ψ u - ε')) (Φ (ψ u + ε') - u)
    have hδ : 0 < δ := lt_min (by linarith) (by linarith)
    refine ⟨δ, hδ, fun v hv => ?_⟩
    rw [Real.dist_eq] at hv ⊢
    have hlo0 : 0 < Φ (ψ u - ε') := (hΦ_Ioo _ hlo_mem).1
    have hhi1 : Φ (ψ u + ε') < 1 := (hΦ_Ioo _ hhi_mem).2
    have hv_lo : Φ (ψ u - ε') < v := by linarith [(abs_lt.mp hv).1, min_le_left (u - Φ (ψ u - ε')) (Φ (ψ u + ε') - u)]
    have hv_hi : v < Φ (ψ u + ε') := by linarith [(abs_lt.mp hv).2, min_le_right (u - Φ (ψ u - ε')) (Φ (ψ u + ε') - u)]
    have hv01 : v ∈ Ioo (0 : ℝ) 1 := ⟨lt_trans hlo0 hv_lo, lt_trans hv_hi hhi1⟩
    obtain ⟨hψv, hFv⟩ := hψ_prop v hv01
    have hlt1 : ψ u - ε' < ψ v := by
      by_contra hle; push Not at hle
      have := hΦ_mono.monotoneOn (Ioo_subset_Icc_self hψv) (Ioo_subset_Icc_self hlo_mem) hle
      linarith
    have hlt2 : ψ v < ψ u + ε' := by
      by_contra hle; push Not at hle
      have := hΦ_mono.monotoneOn (Ioo_subset_Icc_self hhi_mem) (Ioo_subset_Icc_self hψv) hle
      linarith
    have hε'le : ε' < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hψ_deriv : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt ψ (V / φ (ψ u)) u := by
    intro u hu01
    obtain ⟨ht, hFt⟩ := hψ_prop u hu01
    have hdF := hΦ_deriv (ψ u) ht
    have hne : V⁻¹ * φ (ψ u) ≠ 0 := mul_ne_zero (inv_ne_zero hV.ne') (hφ_pos (ψ u) ht).ne'
    have hev : ∀ᶠ v in 𝓝 u, Φ (ψ v) = v := by
      filter_upwards [Ioo_mem_nhds hu01.1 hu01.2] with v hv
      exact (hψ_prop v hv).2
    have hd := hdF.of_local_left_inverse (hψ_contAt u hu01) hne hev
    have hinv : (V⁻¹ * φ (ψ u))⁻¹ = V / φ (ψ u) := by
      field_simp [hV.ne', (hφ_pos (ψ u) ht).ne']
    rwa [hinv] at hd
  exact ⟨Φ, ψ, fun _ => rfl, hΦ_mono, hΦ_deriv, hψ_prop, hψ_left, hψ_deriv,
    fun u hu => (hψ_contAt u hu).continuousWithinAt⟩

private lemma bm_step {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]
    (μ : Measure X) [Measure.IsAddHaarMeasure μ]
    (hbmX : ∀ {U V : Set X}, IsCompact U → Convex ℝ U → (interior U).Nonempty →
      IsCompact V → Convex ℝ V → (interior V).Nonempty →
      Real.sqrt ((μ U).toReal * (μ V).toReal) ≤ (μ ((2⁻¹ : ℝ) • (U + V))).toReal)
    {A B : Set (ℝ × X)}
    (hA : IsCompact A) (hAc : Convex ℝ A) (hAi : (interior A).Nonempty)
    (hB : IsCompact B) (hBc : Convex ℝ B) (hBi : (interior B).Nonempty) :
    let V_A := ((volume.prod μ) A).toReal
    let V_B := ((volume.prod μ) B).toReal
    let C := (2⁻¹ : ℝ) • (A + B)
    let V_C := ((volume.prod μ) C).toReal
    Real.sqrt (V_A * V_B) ≤ V_C ∧
    (B = -A → V_C = V_A →
      ∃ a₁ a₂ : ℝ, a₁ < a₂ ∧ Prod.fst '' A = Icc a₁ a₂ ∧
        (∫ p in A, p.1 ∂(volume.prod μ)) = ((a₁ + a₂) / 2) * V_A) := by
  classical
  intro V_A V_B C V_C
  obtain ⟨a₁, a₂, ha, hprojA⟩ := slice_interval hA hAc hAi
  obtain ⟨b₁, b₂, hb, hprojB⟩ := slice_interval hB hBc hBi
  have hCcomp : IsCompact C := (hA.add hB).image (continuous_const_smul (2⁻¹ : ℝ))
  have hCconv : Convex ℝ C := (hAc.add hBc).smul (2⁻¹ : ℝ)
  have hCint : (interior C).Nonempty := by
    obtain ⟨p, hp⟩ := hAi
    obtain ⟨q, hq⟩ := hBi
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hp hq
    obtain ⟨r₁, hr₁, hb₁⟩ := hp
    obtain ⟨r₂, hr₂, hb₂⟩ := hq
    refine ⟨(2⁻¹ : ℝ) • (p + q), mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr
      ⟨min r₁ r₂, lt_min hr₁ hr₂, fun z hz => ?_⟩)⟩
    have hzd : dist z ((2⁻¹ : ℝ) • (p + q)) < min r₁ r₂ := hz
    let d := z - (2⁻¹ : ℝ) • (p + q)
    have hdn : ‖d‖ < min r₁ r₂ := by simpa [d, dist_eq_norm] using hzd
    have hp' : p + d ∈ A := hb₁ (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact lt_of_lt_of_le hdn (min_le_left _ _))
    have hq' : q + d ∈ B := hb₂ (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact lt_of_lt_of_le hdn (min_le_right _ _))
    refine ⟨(p + d) + (q + d), Set.add_mem_add hp' hq', ?_⟩
    dsimp [d]
    rw [smul_add]
    have h2 : (2⁻¹ : ℝ) • (p + q) + (2⁻¹ : ℝ) • (p + q) = p + q := by
      rw [← add_smul]; norm_num
    module
  have hprojC : Prod.fst '' C = Icc ((a₁ + b₁) / 2) ((a₂ + b₂) / 2) := by
    apply Subset.antisymm
    · rintro _ ⟨_, ⟨_, ⟨p, hp, q, hq, rfl⟩, rfl⟩, rfl⟩
      have hp1 : p.1 ∈ Icc a₁ a₂ := hprojA ▸ ⟨p, hp, rfl⟩
      have hq1 : q.1 ∈ Icc b₁ b₂ := hprojB ▸ ⟨q, hq, rfl⟩
      change 2⁻¹ * (p.1 + q.1) ∈ Icc ((a₁ + b₁) / 2) ((a₂ + b₂) / 2)
      exact ⟨by linarith [hp1.1, hq1.1], by linarith [hp1.2, hq1.2]⟩
    · intro z hz
      have hden : 0 < (a₂ - a₁) + (b₂ - b₁) := by linarith
      let t := (2 * z - (a₁ + b₁)) / ((a₂ - a₁) + (b₂ - b₁))
      have ht0 : 0 ≤ t := div_nonneg (by linarith [hz.1]) hden.le
      have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith [hz.2])
      have hxA : (1 - t) * a₁ + t * a₂ ∈ Prod.fst '' A := by
        rw [hprojA]; exact ⟨by nlinarith, by nlinarith⟩
      have hyB : (1 - t) * b₁ + t * b₂ ∈ Prod.fst '' B := by
        rw [hprojB]; exact ⟨by nlinarith, by nlinarith⟩
      obtain ⟨p, hp, hp1⟩ := hxA
      obtain ⟨q, hq, hq1⟩ := hyB
      refine ⟨(2⁻¹ : ℝ) • (p + q), ⟨p + q, Set.add_mem_add hp hq, rfl⟩, ?_⟩
      change 2⁻¹ * (p.1 + q.1) = z
      rw [hp1, hq1]
      have hsum : ((1 - t) * a₁ + t * a₂) + ((1 - t) * b₁ + t * b₂) =
          (a₁ + b₁) + t * ((a₂ - a₁) + (b₂ - b₁)) := by ring
      rw [hsum]; dsimp [t]; rw [div_mul_cancel₀ _ hden.ne']; ring
  let f : ℝ → ℝ := fun t => (μ (Prod.mk t ⁻¹' A)).toReal
  let g : ℝ → ℝ := fun t => (μ (Prod.mk t ⁻¹' B)).toReal
  let h : ℝ → ℝ := fun t => (μ (Prod.mk t ⁻¹' C)).toReal
  obtain ⟨hf_le, hf_sec, hf_cont⟩ := slice_section_props μ hA hAc hAi hprojA
  obtain ⟨hg_le, hg_sec, hg_cont⟩ := slice_section_props μ hB hBc hBi hprojB
  obtain ⟨hh_le, hh_sec, hh_cont⟩ := slice_section_props μ hCcomp hCconv hCint hprojC
  obtain ⟨hf_int, hVA_eq, hcentA⟩ := slice_fubini μ hA ha.le hprojA
  obtain ⟨hg_int, hVB_eq, _⟩ := slice_fubini μ hB hb.le hprojB
  obtain ⟨hh_int, hVC_eq, _⟩ := slice_fubini μ hCcomp (by linarith) hprojC
  have hVA_pos : 0 < V_A := by
    have hlt : (volume.prod μ) A < ∞ := hA.measure_lt_top
    have hpos : 0 < (volume.prod μ) A :=
      lt_of_lt_of_le (isOpen_interior.measure_pos (volume.prod μ) hAi) (measure_mono interior_subset)
    exact ENNReal.toReal_pos hpos.ne' hlt.ne
  have hVB_pos : 0 < V_B := by
    have hlt : (volume.prod μ) B < ∞ := hB.measure_lt_top
    have hpos : 0 < (volume.prod μ) B :=
      lt_of_lt_of_le (isOpen_interior.measure_pos (volume.prod μ) hBi) (measure_mono interior_subset)
    exact ENNReal.toReal_pos hpos.ne' hlt.ne
  obtain ⟨F, α, _, _, _, hα_prop, hα_left, hα_deriv, hα_cont⟩ :=
    bm_build_quantile ha hVA_pos hf_int hVA_eq (fun t ht => (hf_sec t ht).2.2.2) hf_cont
      (fun _ => ENNReal.toReal_nonneg)
      ⟨(μ (Prod.snd '' A)).toReal, fun t => ENNReal.toReal_mono (hA.image continuous_snd).measure_lt_top.ne (hf_le t)⟩
  obtain ⟨G, β, _, _, _, hβ_prop, hβ_left, hβ_deriv, hβ_cont⟩ :=
    bm_build_quantile hb hVB_pos hg_int hVB_eq (fun t ht => (hg_sec t ht).2.2.2) hg_cont
      (fun _ => ENNReal.toReal_nonneg)
      ⟨(μ (Prod.snd '' B)).toReal, fun t => ENNReal.toReal_mono (hB.image continuous_snd).measure_lt_top.ne (hg_le t)⟩
  let γ : ℝ → ℝ := fun u => (α u + β u) / 2
  let γ' : ℝ → ℝ := fun u => (V_A / f (α u) + V_B / g (β u)) / 2
  have hγ_mem : ∀ u ∈ Ioo (0 : ℝ) 1, γ u ∈ Ioo ((a₁ + b₁) / 2) ((a₂ + b₂) / 2) := fun u hu => by
    have h1 := (hα_prop u hu).1
    have h2 := (hβ_prop u hu).1
    exact ⟨by dsimp [γ]; linarith [h1.1, h2.1], by dsimp [γ]; linarith [h1.2, h2.2]⟩
  have hγ_deriv : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt γ (γ' u) u := fun u hu =>
    ((hα_deriv u hu).add (hβ_deriv u hu)).div_const 2
  have hγ'_cont : ContinuousOn γ' (Ioo (0 : ℝ) 1) := by
    have hfα : ContinuousOn (fun u => f (α u)) (Ioo (0 : ℝ) 1) :=
      hf_cont.comp hα_cont fun u hu => (hα_prop u hu).1
    have hgβ : ContinuousOn (fun u => g (β u)) (Ioo (0 : ℝ) 1) :=
      hg_cont.comp hβ_cont fun u hu => (hβ_prop u hu).1
    have h1 : ContinuousOn (fun u => V_A / f (α u)) (Ioo (0 : ℝ) 1) :=
      continuousOn_const.div hfα fun u hu => (hf_sec _ (hα_prop u hu).1).2.2.2.ne'
    have h2 : ContinuousOn (fun u => V_B / g (β u)) (Ioo (0 : ℝ) 1) :=
      continuousOn_const.div hgβ fun u hu => (hg_sec _ (hβ_prop u hu).1).2.2.2.ne'
    exact (h1.add h2).div_const 2
  have hslice_sub : ∀ u ∈ Ioo (0 : ℝ) 1,
      (2⁻¹ : ℝ) • (Prod.mk (α u) ⁻¹' A + Prod.mk (β u) ⁻¹' B) ⊆ Prod.mk (γ u) ⁻¹' C := by
    rintro u _ _ ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    refine ⟨(α u, x) + (β u, y), Set.add_mem_add hx hy, ?_⟩
    ext <;> simp [γ, div_eq_inv_mul]
  have hbm_u : ∀ u ∈ Ioo (0 : ℝ) 1, Real.sqrt (f (α u) * g (β u)) ≤ h (γ u) := by
    intro u hu
    have hAsec := hf_sec (α u) (hα_prop u hu).1
    have hBsec := hg_sec (β u) (hβ_prop u hu).1
    have h1 := hbmX hAsec.1 hAsec.2.1 hAsec.2.2.1 hBsec.1 hBsec.2.1 hBsec.2.2.1
    have h2 : (μ ((2⁻¹ : ℝ) • (Prod.mk (α u) ⁻¹' A + Prod.mk (β u) ⁻¹' B))).toReal ≤ h (γ u) :=
      ENNReal.toReal_mono (lt_of_le_of_lt (hh_le (γ u)) (hCcomp.image continuous_snd).measure_lt_top).ne
        (measure_mono (hslice_sub u hu))
    exact le_trans h1 h2
  have hamgm_u : ∀ u ∈ Ioo (0 : ℝ) 1, Real.sqrt (V_A * V_B) ≤ h (γ u) * γ' u := by
    intro u hu
    have hfpos : 0 < f (α u) := (hf_sec _ (hα_prop u hu).1).2.2.2
    have hgpos : 0 < g (β u) := (hg_sec _ (hβ_prop u hu).1).2.2.2
    have h1 := hbm_u u hu
    have h2 : Real.sqrt ((V_A / f (α u)) * (V_B / g (β u))) ≤ γ' u := by
      dsimp [γ']
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [sq_nonneg (V_A / f (α u) - V_B / g (β u))]
    have hprod : Real.sqrt (f (α u) * g (β u)) * Real.sqrt ((V_A / f (α u)) * (V_B / g (β u))) =
        Real.sqrt (V_A * V_B) := by
      rw [← Real.sqrt_mul (by positivity)]
      congr 1
      field_simp [hfpos.ne', hgpos.ne']
    rw [← hprod]
    exact mul_le_mul h1 h2 (Real.sqrt_nonneg _) (le_trans (Real.sqrt_nonneg _) h1)
  have hcov_eps : ∀ {ε : ℝ}, 0 < ε → ε < 2⁻¹ →
      (∫ u in ε..(1 - ε), h (γ u) * γ' u) ≤ V_C := by
    intro ε hε0 hε1
    have hsubI : uIcc ε (1 - ε) ⊆ Ioo (0 : ℝ) 1 := by
      rw [uIcc_of_le (by linarith)]
      exact fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hch : (∫ u in ε..(1 - ε), h (γ u) * γ' u) = ∫ t in γ ε..γ (1 - ε), h t :=
      intervalIntegral.integral_comp_mul_deriv'
        (fun u hu => hγ_deriv u (hsubI hu))
        (hγ'_cont.mono hsubI)
        (hh_cont.mono (by rintro _ ⟨u, hu, rfl⟩; exact hγ_mem u (hsubI hu)))
    rw [hch]; dsimp [V_C]; rw [hVC_eq]
    have hγlo := hγ_mem ε ⟨hε0, by linarith⟩
    have hγhi := hγ_mem (1 - ε) ⟨by linarith, by linarith⟩
    have hγle : γ ε ≤ γ (1 - ε) := by
      have hmonoγ : MonotoneOn γ (Icc ε (1 - ε)) :=
        monotoneOn_of_deriv_nonneg (convex_Icc ε (1 - ε))
          ((hα_cont.add hβ_cont).div_const 2 |>.mono fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩)
          (fun u hu => (hγ_deriv u (by have huI := interior_subset hu; exact ⟨by linarith [huI.1], by linarith [huI.2]⟩)).differentiableAt.differentiableWithinAt)
          (fun u hu => by
            have huI := interior_subset hu
            have hu' : u ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [huI.1], by linarith [huI.2]⟩
            rw [(hγ_deriv u hu').deriv]
            have hfpos : 0 < f (α u) := (hf_sec _ (hα_prop u hu').1).2.2.2
            have hgpos : 0 < g (β u) := (hg_sec _ (hβ_prop u hu').1).2.2.2
            dsimp [γ']; positivity)
      exact hmonoγ (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith)) (by linarith)
    have hsplit : ∫ t in ((a₁ + b₁) / 2)..((a₂ + b₂) / 2), h t =
        (∫ t in ((a₁ + b₁) / 2)..(γ ε), h t) + (∫ t in (γ ε)..(γ (1 - ε)), h t) +
        (∫ t in (γ (1 - ε))..((a₂ + b₂) / 2), h t) := by
      rw [intervalIntegral.integral_add_adjacent_intervals hh_int.intervalIntegrable
          hh_int.intervalIntegrable,
        intervalIntegral.integral_add_adjacent_intervals hh_int.intervalIntegrable
          hh_int.intervalIntegrable]
    rw [hsplit]
    have hnn1 : 0 ≤ ∫ t in ((a₁ + b₁) / 2)..(γ ε), h t :=
      intervalIntegral.integral_nonneg hγlo.1.le fun _ _ => ENNReal.toReal_nonneg
    have hnn3 : 0 ≤ ∫ t in (γ (1 - ε))..((a₂ + b₂) / 2), h t :=
      intervalIntegral.integral_nonneg hγhi.2.le fun _ _ => ENNReal.toReal_nonneg
    linarith
  have hbm_main : Real.sqrt (V_A * V_B) ≤ V_C := by
    by_contra hlt
    push Not at hlt
    let gap := Real.sqrt (V_A * V_B) - V_C
    have hgap : 0 < gap := sub_pos.mpr hlt
    have hsq : 0 < Real.sqrt (V_A * V_B) := Real.sqrt_pos.mpr (mul_pos hVA_pos hVB_pos)
    let ε := min (4⁻¹ : ℝ) (gap / (4 * Real.sqrt (V_A * V_B)))
    have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
    have hε1 : ε < 2⁻¹ := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hsubI : Icc ε (1 - ε) ⊆ Ioo (0 : ℝ) 1 := fun u hu =>
      ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hcont_prod : ContinuousOn (fun u => h (γ u) * γ' u) (Icc ε (1 - ε)) :=
      ((hh_cont.comp (((hα_cont.add hβ_cont).div_const 2)) fun u hu => hγ_mem u hu).mul hγ'_cont).mono hsubI
    have hlb : (1 - 2 * ε) * Real.sqrt (V_A * V_B) ≤ ∫ u in ε..(1 - ε), h (γ u) * γ' u := by
      have hconst : ∫ _u in ε..(1 - ε), Real.sqrt (V_A * V_B) =
          (1 - 2 * ε) * Real.sqrt (V_A * V_B) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [← hconst]
      refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        (hcont_prod.intervalIntegrable_of_Icc (by linarith)) fun u hu => hamgm_u u (hsubI hu)
    have hub := hcov_eps hε0 hε1
    have h2ε : 2 * ε * Real.sqrt (V_A * V_B) ≤ gap / 2 := by
      have hle : ε ≤ gap / (4 * Real.sqrt (V_A * V_B)) := min_le_right _ _
      have := mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ 2 * Real.sqrt (V_A * V_B))
      have hcalc : gap / (4 * Real.sqrt (V_A * V_B)) * (2 * Real.sqrt (V_A * V_B)) = gap / 2 := by
        field_simp [hsq.ne']; ring
      linarith
    linarith
  refine ⟨hbm_main, ?_⟩
  intro hBneg hVC_eq_VA
  have hVB_eq_VA : V_B = V_A := by
    dsimp [V_B, V_A]
    rw [hBneg]
    have hneg_eq : (-A : Set (ℝ × X)) = (-1 : ℝ) • A := by ext p; simp
    rw [hneg_eq, Measure.addHaar_smul]
    simp
  have hsq_eq : Real.sqrt (V_A * V_B) = V_A := by
    rw [hVB_eq_VA, Real.sqrt_mul_self hVA_pos.le]
  have hpoint_eq : ∀ u ∈ Ioo (0 : ℝ) 1, h (γ u) * γ' u = V_A := by
    intro u₀ hu₀
    refine le_antisymm ?_ (hsq_eq ▸ hamgm_u u₀ hu₀)
    by_contra hgt
    push Not at hgt
    let η := (h (γ u₀) * γ' u₀ - V_A) / 2
    have hη : 0 < η := half_pos (sub_pos.mpr hgt)
    have hcont_at : ContinuousAt (fun u => h (γ u) * γ' u) u₀ :=
      ((hh_cont.comp (((hα_cont.add hβ_cont).div_const 2)) fun u hu => hγ_mem u hu).mul hγ'_cont).continuousAt
        (Ioo_mem_nhds hu₀.1 hu₀.2)
    have hev := hcont_at.eventually_mem (Ioi_mem_nhds (show V_A + η < h (γ u₀) * γ' u₀ by dsimp [η]; linarith))
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hev
    let δ := min (r / 2) (min u₀ (1 - u₀) / 2)
    have hδ : 0 < δ := lt_min (half_pos hr) (half_pos (lt_min hu₀.1 (by linarith [hu₀.2])))
    have hlo0 : 0 < u₀ - δ := by
      linarith [min_le_right (r / 2) (min u₀ (1 - u₀) / 2), min_le_left u₀ (1 - u₀)]
    have hhi1 : u₀ + δ < 1 := by
      linarith [min_le_right (r / 2) (min u₀ (1 - u₀) / 2), min_le_right u₀ (1 - u₀)]
    let ε := min (min (u₀ - δ) (1 - (u₀ + δ)) / 2) (min (4⁻¹ : ℝ) (δ * η / (2 * V_A)))
    have hε0 : 0 < ε := lt_min (half_pos (lt_min hlo0 (by linarith)))
      (lt_min (by norm_num) (by positivity))
    have hε1 : ε < 2⁻¹ := lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _)) (by norm_num)
    have hε_half : ε ≤ min (u₀ - δ) (1 - (u₀ + δ)) / 2 := min_le_left _ _
    have hεlo : ε ≤ u₀ - δ := by
      linarith [hε_half, min_le_left (u₀ - δ) (1 - (u₀ + δ)), hlo0]
    have hεhi : u₀ + δ ≤ 1 - ε := by
      linarith [hε_half, min_le_right (u₀ - δ) (1 - (u₀ + δ)), hhi1]
    have hsubI : Icc ε (1 - ε) ⊆ Ioo (0 : ℝ) 1 := fun u hu =>
      ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hcont_all : ContinuousOn (fun u => h (γ u) * γ' u) (Icc ε (1 - ε)) :=
      ((hh_cont.comp (((hα_cont.add hβ_cont).div_const 2)) fun u hu => hγ_mem u hu).mul hγ'_cont).mono hsubI
    have hint_1 : IntervalIntegrable (fun u => h (γ u) * γ' u) volume ε (u₀ - δ) :=
      (hcont_all.mono (Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable_of_Icc hεlo
    have hint_2 : IntervalIntegrable (fun u => h (γ u) * γ' u) volume (u₀ - δ) (u₀ + δ) :=
      (hcont_all.mono (Icc_subset_Icc hεlo hεhi)).intervalIntegrable_of_Icc (by linarith)
    have hint_3 : IntervalIntegrable (fun u => h (γ u) * γ' u) volume (u₀ + δ) (1 - ε) :=
      (hcont_all.mono (Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable_of_Icc hεhi
    have hsplit : ∫ u in ε..(1 - ε), h (γ u) * γ' u =
        (∫ u in ε..(u₀ - δ), h (γ u) * γ' u) +
        (∫ u in (u₀ - δ)..(u₀ + δ), h (γ u) * γ' u) +
        (∫ u in (u₀ + δ)..(1 - ε), h (γ u) * γ' u) := by
      rw [intervalIntegral.integral_add_adjacent_intervals hint_1 hint_2,
        intervalIntegral.integral_add_adjacent_intervals (hint_1.trans hint_2) hint_3]
    have hb1 : (u₀ - δ - ε) * V_A ≤ ∫ u in ε..(u₀ - δ), h (γ u) * γ' u := by
      have hc : ∫ _u in ε..(u₀ - δ), V_A = (u₀ - δ - ε) * V_A := by
        simp [intervalIntegral.integral_const]
      rw [← hc]
      exact intervalIntegral.integral_mono_on hεlo intervalIntegrable_const hint_1
        fun u hu => hsq_eq ▸ hamgm_u u ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hb2 : (2 * δ) * (V_A + η) ≤ ∫ u in (u₀ - δ)..(u₀ + δ), h (γ u) * γ' u := by
      have hc : ∫ _u in (u₀ - δ)..(u₀ + δ), (V_A + η) = (2 * δ) * (V_A + η) := by
        simp [intervalIntegral.integral_const]; ring
      rw [← hc]
      refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const hint_2
        fun u hu => (hball ?_).le
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have hδr : δ < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
      exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hb3 : (1 - ε - (u₀ + δ)) * V_A ≤ ∫ u in (u₀ + δ)..(1 - ε), h (γ u) * γ' u := by
      have hc : ∫ _u in (u₀ + δ)..(1 - ε), V_A = (1 - ε - (u₀ + δ)) * V_A := by
        simp [intervalIntegral.integral_const]
      rw [← hc]
      exact intervalIntegral.integral_mono_on hεhi intervalIntegrable_const hint_3
        fun u hu => hsq_eq ▸ hamgm_u u ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hub : (∫ u in ε..(1 - ε), h (γ u) * γ' u) ≤ V_A := hVC_eq_VA ▸ hcov_eps hε0 hε1
    have hε_small : 2 * ε * V_A ≤ δ * η := by
      have hle : ε ≤ δ * η / (2 * V_A) := le_trans (min_le_right _ _) (min_le_right _ _)
      have := mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ 2 * V_A)
      have hcalc : δ * η / (2 * V_A) * (2 * V_A) = δ * η := by field_simp [hVA_pos.ne']
      linarith
    have hsum_alg : (u₀ - δ - ε) * V_A + (2 * δ) * (V_A + η) + (1 - ε - (u₀ + δ)) * V_A =
        V_A - 2 * ε * V_A + 2 * (δ * η) := by ring
    have hδη : 0 < δ * η := mul_pos hδ hη
    linarith
  have hfg_eq : ∀ u ∈ Ioo (0 : ℝ) 1, f (α u) = g (β u) := by
    intro u hu
    have hfpos : 0 < f (α u) := (hf_sec _ (hα_prop u hu).1).2.2.2
    have hgpos : 0 < g (β u) := (hg_sec _ (hβ_prop u hu).1).2.2.2
    have hpe := hpoint_eq u hu
    have h1 := hbm_u u hu
    have h2 : V_A / Real.sqrt (f (α u) * g (β u)) ≤ γ' u := by
      have hsq' : Real.sqrt ((V_A / f (α u)) * (V_A / g (β u))) =
          V_A / Real.sqrt (f (α u) * g (β u)) := by
        rw [div_mul_div_comm, Real.sqrt_div (by positivity), Real.sqrt_mul_self hVA_pos.le]
      rw [← hsq']
      dsimp [γ']; rw [hVB_eq_VA, Real.sqrt_le_left (by positivity)]
      nlinarith [sq_nonneg (V_A / f (α u) - V_A / g (β u))]
    have hγ'_eq : γ' u = V_A / Real.sqrt (f (α u) * g (β u)) := by
      apply le_antisymm _ h2
      by_contra hlt
      push Not at hlt
      have hmul : Real.sqrt (f (α u) * g (β u)) * (V_A / Real.sqrt (f (α u) * g (β u))) <
          h (γ u) * γ' u :=
        mul_lt_mul' h1 hlt (by positivity) (lt_of_lt_of_le (Real.sqrt_pos.mpr (mul_pos hfpos hgpos)) h1)
      rw [mul_div_cancel₀ _ (Real.sqrt_pos.mpr (mul_pos hfpos hgpos)).ne'] at hmul
      linarith
    have hsq_zero : (Real.sqrt (f (α u)) - Real.sqrt (g (β u))) ^ 2 = 0 := by
      have hEq : (V_A / f (α u) + V_A / g (β u)) / 2 = V_A / Real.sqrt (f (α u) * g (β u)) := by
        simpa [γ', hVB_eq_VA] using hγ'_eq
      have hEq2 : (1 / f (α u) + 1 / g (β u)) / 2 = 1 / Real.sqrt (f (α u) * g (β u)) := by
        have := congrArg (· / V_A) hEq
        field_simp [hVA_pos.ne', hfpos.ne', hgpos.ne',
          (Real.sqrt_pos.mpr (mul_pos hfpos hgpos)).ne'] at this ⊢
        linarith
      have h1 : (g (β u) + f (α u)) * Real.sqrt (f (α u) * g (β u)) = 2 * (f (α u) * g (β u)) := by
        have := hEq2
        field_simp [hfpos.ne', hgpos.ne', (Real.sqrt_pos.mpr (mul_pos hfpos hgpos)).ne'] at this
        linarith
      have hsq_prod : Real.sqrt (f (α u) * g (β u)) ^ 2 = f (α u) * g (β u) :=
        Real.sq_sqrt (mul_pos hfpos hgpos).le
      have h2 : (f (α u) + g (β u)) * Real.sqrt (f (α u) * g (β u)) =
          (2 * Real.sqrt (f (α u) * g (β u))) * Real.sqrt (f (α u) * g (β u)) := by
        linear_combination h1 - 2 * hsq_prod
      have h3 := mul_right_cancel₀ (Real.sqrt_pos.mpr (mul_pos hfpos hgpos)).ne' h2
      have hsr : Real.sqrt (f (α u) * g (β u)) = Real.sqrt (f (α u)) * Real.sqrt (g (β u)) :=
        Real.sqrt_mul hfpos.le _
      have hsqf : Real.sqrt (f (α u)) ^ 2 = f (α u) := Real.sq_sqrt hfpos.le
      have hsqg : Real.sqrt (g (β u)) ^ 2 = g (β u) := Real.sq_sqrt hgpos.le
      rw [hsr] at h3
      calc (Real.sqrt (f (α u)) - Real.sqrt (g (β u))) ^ 2
          = Real.sqrt (f (α u)) ^ 2 + Real.sqrt (g (β u)) ^ 2 -
            2 * (Real.sqrt (f (α u)) * Real.sqrt (g (β u))) := by ring
        _ = f (α u) + g (β u) - 2 * (Real.sqrt (f (α u)) * Real.sqrt (g (β u))) := by rw [hsqf, hsqg]
        _ = 0 := by linarith
    have hsr_eq : Real.sqrt (f (α u)) = Real.sqrt (g (β u)) :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero)
    calc f (α u) = Real.sqrt (f (α u)) ^ 2 := (Real.sq_sqrt hfpos.le).symm
      _ = Real.sqrt (g (β u)) ^ 2 := by rw [hsr_eq]
      _ = g (β u) := Real.sq_sqrt hgpos.le
  have hconst_diff : ∃ c₀ : ℝ, ∀ u ∈ Ioo (0 : ℝ) 1, β u - α u = c₀ := by
    apply isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    · intro u hu
      exact ((hβ_deriv u hu).sub (hα_deriv u hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      have hd := (hβ_deriv u hu).sub (hα_deriv u hu)
      have hfun : (fun x => β x - α x) = β - α := rfl
      have hfg := hfg_eq u hu
      dsimp [f, g] at hfg
      rw [hfun, hd.deriv, hVB_eq_VA, hfg, sub_self]
      rfl
  obtain ⟨c₀, hc₀⟩ := hconst_diff
  have hb_eq : b₁ = -a₂ ∧ b₂ = -a₁ := by
    have hprojB' : Prod.fst '' B = Icc (-a₂) (-a₁) := by
      rw [hBneg]
      ext t
      simp only [mem_image, Set.mem_neg, mem_Icc]
      constructor
      · rintro ⟨p, hp, rfl⟩
        have hmem : (-p).1 ∈ Icc a₁ a₂ := hprojA ▸ ⟨-p, hp, rfl⟩
        change -p.1 ∈ Icc a₁ a₂ at hmem
        exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
      · intro ht
        have hmem : -t ∈ Prod.fst '' A := by rw [hprojA]; exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
        obtain ⟨q, hq, hq1⟩ := hmem
        exact ⟨-q, by simpa using hq, by simp [hq1]⟩
    have hIcc : Icc b₁ b₂ = Icc (-a₂) (-a₁) := hprojB.symm.trans hprojB'
    have h1 : b₁ = -a₂ := by
      have ha1 : b₁ ∈ Icc (-a₂) (-a₁) := hIcc ▸ left_mem_Icc.mpr hb.le
      have ha2 : -a₂ ∈ Icc b₁ b₂ := hIcc.symm ▸ left_mem_Icc.mpr (by linarith)
      linarith [ha1.1, ha2.1]
    have h2 : b₂ = -a₁ := by
      have ha1 : b₂ ∈ Icc (-a₂) (-a₁) := hIcc ▸ right_mem_Icc.mpr hb.le
      have ha2 : -a₁ ∈ Icc b₁ b₂ := hIcc.symm ▸ right_mem_Icc.mpr (by linarith)
      linarith [ha1.2, ha2.2]
    exact ⟨h1, h2⟩
  have hc₀_val : c₀ = -(a₁ + a₂) := by
    apply le_antisymm
    · by_contra hgt; push Not at hgt
      let ε := min ((a₂ - a₁) / 2) ((c₀ + a₁ + a₂) / 2)
      have hε : 0 < ε := lt_min (by linarith) (by linarith)
      have hs : -a₂ + ε ∈ Ioo b₁ b₂ := by
        rw [hb_eq.1, hb_eq.2]
        exact ⟨by linarith, by linarith [min_le_left ((a₂ - a₁) / 2) ((c₀ + a₁ + a₂) / 2)]⟩
      have hv := (hβ_left (-a₂ + ε) hs).1
      have hβv := (hβ_left (-a₂ + ε) hs).2
      have hαv := (hα_prop (G (-a₂ + ε)) hv).1
      have hdiff := hc₀ (G (-a₂ + ε)) hv
      rw [hβv] at hdiff
      have hεle : ε ≤ (c₀ + a₁ + a₂) / 2 := min_le_right _ _
      linarith [hαv.1]
    · by_contra hlt; push Not at hlt
      let ε := min ((a₂ - a₁) / 2) ((-(a₁ + a₂) - c₀) / 2)
      have hε : 0 < ε := lt_min (by linarith) (by linarith)
      have ht : a₁ + ε ∈ Ioo a₁ a₂ :=
        ⟨by linarith, by linarith [min_le_left ((a₂ - a₁) / 2) ((-(a₁ + a₂) - c₀) / 2)]⟩
      have hu := (hα_left (a₁ + ε) ht).1
      have hαu := (hα_left (a₁ + ε) ht).2
      have hβu := (hβ_prop (F (a₁ + ε)) hu).1
      have hdiff := hc₀ (F (a₁ + ε)) hu
      rw [hαu] at hdiff
      rw [hb_eq.1] at hβu
      have hεle : ε ≤ (-(a₁ + a₂) - c₀) / 2 := min_le_right _ _
      linarith [hβu.1]
  have hf_symm : ∀ t ∈ Ioo a₁ a₂, f t = f (a₁ + a₂ - t) := by
    intro t ht
    have ⟨hu, hαu⟩ := hα_left t ht
    have hdiff := hc₀ (F t) hu
    rw [hαu, hc₀_val] at hdiff
    have hβval : β (F t) = t - (a₁ + a₂) := by linarith
    have heq := hfg_eq (F t) hu
    rw [hαu, hβval] at heq
    have hg_neg : ∀ s, g s = f (-s) := by
      intro s
      dsimp [g, f]
      rw [hBneg]
      have hpre : Prod.mk s ⁻¹' (-A) = (-1 : ℝ) • (Prod.mk (-s) ⁻¹' A) := by
        ext x
        simp only [mem_preimage, Set.mem_neg, Set.mem_smul_set, neg_smul, one_smul]
        constructor
        · intro hx; exact ⟨-x, by change (-s, -x) ∈ A; exact hx, neg_neg x⟩
        · rintro ⟨y, hy, rfl⟩; change (-s, -(-y)) ∈ A; simpa using hy
      rw [hpre, Measure.addHaar_smul]
      simp
    rw [heq, hg_neg]
    congr 1; ring
  refine ⟨a₁, a₂, ha, hprojA, ?_⟩
  rw [hcentA]
  have hrefl : (∫ t in a₁..a₂, t * f t) = ∫ t in a₁..a₂, (a₁ + a₂ - t) * f t := by
    have h1 := intervalIntegral.integral_comp_sub_left (f := fun s => s * f s) (a := a₁) (b := a₂)
      (a₁ + a₂)
    have ha1 : a₁ + a₂ - a₂ = a₁ := by ring
    have ha2 : a₁ + a₂ - a₁ = a₂ := by ring
    rw [ha1, ha2] at h1
    rw [← h1]
    refine intervalIntegral.integral_congr_ae ?_
    have hco : ∀ᵐ t ∂volume, t ∈ Ioo a₁ a₂ → (a₁ + a₂ - t) * f (a₁ + a₂ - t) = (a₁ + a₂ - t) * f t :=
      Eventually.of_forall fun t ht => by rw [← hf_symm t ht]
    have hae : ∀ᵐ t ∂volume, t ∈ uIoc a₁ a₂ → t ∈ Ioo a₁ a₂ := by
      rw [uIoc_of_le ha.le]
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton a₂)] with t ht hmem
      exact ⟨hmem.1, lt_of_le_of_ne hmem.2 ht⟩
    filter_upwards [hae, hco] with t ht1 ht2 hmem
    exact ht2 (ht1 hmem)
  have htf_int : IntervalIntegrable (fun t => t * f t) volume a₁ a₂ :=
    hf_int.intervalIntegrable.continuousOn_mul continuousOn_id
  have hsub_eq : (∫ t in a₁..a₂, (a₁ + a₂ - t) * f t) =
      (a₁ + a₂) * (∫ t in a₁..a₂, f t) - ∫ t in a₁..a₂, t * f t := by
    have hrew : (fun t => (a₁ + a₂ - t) * f t) = (fun t => (a₁ + a₂) * f t - t * f t) := by
      ext t; ring
    rw [hrew, intervalIntegral.integral_sub (hf_int.intervalIntegrable.const_mul _) htf_int,
      intervalIntegral.integral_const_mul]
  rw [hsub_eq, ← hVA_eq] at hrefl
  linarith

private lemma bm_2d {A B : Set (ℝ × ℝ)}
    (hA : IsCompact A) (hAc : Convex ℝ A) (hAi : (interior A).Nonempty)
    (hB : IsCompact B) (hBc : Convex ℝ B) (hBi : (interior B).Nonempty) :
    Real.sqrt (((volume.prod volume) A).toReal * ((volume.prod volume) B).toReal) ≤
      ((volume.prod volume) ((2⁻¹ : ℝ) • (A + B))).toReal :=
  (bm_step volume (fun hU hUc hUi hV hVc hVi => bm_1d hU hUc hUi hV hVc hVi)
    hA hAc hAi hB hBc hBi).1

private noncomputable def e3Lin : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] ℝ × (ℝ × ℝ) :=
  { toFun := fun x => (x 0, (x 1, x 2))
    invFun := fun p => WithLp.toLp 2 ![p.1, p.2.1, p.2.2]
    map_add' := fun x y => by ext <;> rfl
    map_smul' := fun r x => by ext <;> rfl
    left_inv := fun x => by
      ext i; fin_cases i <;> rfl
    right_inv := fun ⟨a, b, c⟩ => rfl }

private lemma e3Lin_measurePreserving :
    MeasurePreserving e3Lin volume (volume.prod (volume.prod volume)) := by
  let m1 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  let m2 := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  let m3 := (MeasurePreserving.id (volume : Measure ℝ)).prod (volume_preserving_finTwoArrow ℝ)
  have hcomp : MeasurePreserving
      ((Prod.map id (MeasurableEquiv.finTwoArrow (α := ℝ))) ∘
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0) ∘
        (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm)
      volume (volume.prod (volume.prod volume)) :=
    (m3.comp m2).comp m1
  have heq : ((Prod.map id (MeasurableEquiv.finTwoArrow (α := ℝ))) ∘
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0) ∘
        (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm) = (e3Lin : EuclideanSpace ℝ (Fin 3) → ℝ × (ℝ × ℝ)) := by
    funext x
    rfl
  rwa [heq] at hcomp

private lemma e3Lin_measurableEmbedding : MeasurableEmbedding (e3Lin : EuclideanSpace ℝ (Fin 3) → ℝ × (ℝ × ℝ)) :=
  e3Lin.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding

private lemma brunn_minkowski_3d_centSymm {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hcomp : IsCompact P) (hconv : Convex ℝ P) (hint : (interior P).Nonempty)
    (hvol_le : volume ((2⁻¹ : ℝ) • (P + (-P))) ≤ volume P) :
    IsCentSymm P := by
  have hne : P.Nonempty := hint.mono interior_subset
  have hP_lt_top : volume P < ∞ := hcomp.measure_lt_top
  have hP_pos : 0 < (volume P).toReal :=
    ENNReal.toReal_pos
      (lt_of_lt_of_le (isOpen_interior.measure_pos volume hint) (measure_mono interior_subset)).ne'
      hP_lt_top.ne
  let V := (volume P).toReal
  let c : EuclideanSpace ℝ (Fin 3) := V⁻¹ • ∫ x in P, x ∂volume
  rw [isCentSymm_iff_supportFn hcomp hconv hne]
  refine ⟨c, fun v => ?_⟩
  by_cases hv0 : v = 0
  · subst hv0; simp
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  suffices hunit : ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 →
      supportFn P u - ⟪u, c⟫ = supportFn P (-u) - ⟪-u, c⟫ by
    obtain ⟨u, hu, hv_eq, _⟩ := exists_unit_of_ne_zero hv0
    have hsup_smul : ∀ (r : ℝ) (w : EuclideanSpace ℝ (Fin 3)), 0 ≤ r →
        supportFn P (r • w) = r * supportFn P w := by
      intro r w hr
      obtain ⟨x, hxP, hx⟩ := supportFn_attained hcomp hne w
      apply le_antisymm
      · rw [supportFn_le_iff hcomp hne]
        intro y hy
        rw [real_inner_smul_left]
        exact mul_le_mul_of_nonneg_left (inner_le_supportFn hcomp hy w) hr
      · rw [← hx, ← real_inner_smul_left]
        exact inner_le_supportFn hcomp hxP (r • w)
    have h1 := hunit u hu
    have h2 : ‖v‖ * (supportFn P u - ⟪u, c⟫) = ‖v‖ * (supportFn P (-u) - ⟪-u, c⟫) := by rw [h1]
    rw [hv_eq, hsup_smul ‖v‖ u hvn.le, ← smul_neg, hsup_smul ‖v‖ (-u) hvn.le,
      real_inner_smul_left, real_inner_smul_left]
    linarith
  intro u hu
  obtain ⟨b, hb0⟩ := exists_orthonormalBasis_with_first u hu
  let U : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) := b.repr
  let L : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℝ × (ℝ × ℝ) :=
    U.toContinuousLinearEquiv.trans e3Lin.toContinuousLinearEquiv
  let A : Set (ℝ × (ℝ × ℝ)) := L '' P
  have hLmp : MeasurePreserving L volume (volume.prod (volume.prod volume)) :=
    e3Lin_measurePreserving.comp U.measurePreserving
  have hLemb : MeasurableEmbedding L := L.toHomeomorph.measurableEmbedding
  have hAcomp : IsCompact A := hcomp.image L.continuous
  have hAconv : Convex ℝ A := hconv.linear_image L.toLinearMap
  have hAint : (interior A).Nonempty := by
    dsimp [A]
    change (interior (L.toHomeomorph '' P)).Nonempty
    rw [← L.toHomeomorph.image_interior]
    exact hint.image _
  have hvolA : (volume.prod (volume.prod volume)) A = volume P := by
    dsimp [A]
    rw [← hLmp.map_eq,
      Measure.map_apply hLmp.measurable (hLemb.measurableSet_image.mpr hcomp.isClosed.measurableSet),
      Set.preimage_image_eq P hLemb.injective]
  have hAC_eq : (2⁻¹ : ℝ) • (A + (-A)) = L '' ((2⁻¹ : ℝ) • (P + (-P))) := by
    ext z
    simp only [Set.mem_smul_set, Set.mem_add, Set.mem_neg, mem_image, A]
    constructor
    · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, w, ⟨y, hy, hyEq⟩, rfl⟩, rfl⟩
      have hw : w = L (-y) := by
        have h1 : -w = L y := hyEq.symm
        have h2 := congrArg Neg.neg h1
        simp only [neg_neg] at h2
        rw [h2, map_neg]
      refine ⟨(2⁻¹ : ℝ) • (x + (-y)), ⟨x + (-y), Set.add_mem_add hx (Set.neg_mem_neg.mpr hy), rfl⟩, ?_⟩
      rw [map_smul, map_add, hw]
    · rintro ⟨_, ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩, rfl⟩
      refine ⟨L x + L y, ⟨L x, ⟨x, hx, rfl⟩, L y, ?_, rfl⟩, ?_⟩
      · exact ⟨-y, hy, by rw [map_neg]⟩
      · rw [map_smul, map_add]
  have hvolAC : (volume.prod (volume.prod volume)) ((2⁻¹ : ℝ) • (A + (-A))) =
      volume ((2⁻¹ : ℝ) • (P + (-P))) := by
    rw [hAC_eq]
    have hPsub_comp : IsCompact ((2⁻¹ : ℝ) • (P + (-P))) :=
      (hcomp.add hcomp.neg).image (continuous_const_smul (2⁻¹ : ℝ))
    rw [← hLmp.map_eq,
      Measure.map_apply hLmp.measurable (hLemb.measurableSet_image.mpr hPsub_comp.isClosed.measurableSet),
      Set.preimage_image_eq _ hLemb.injective]
  have hbm3 := bm_step (volume.prod volume)
    (fun hX hXc hXi hY hYc hYi => bm_2d hX hXc hXi hY hYc hYi)
    hAcomp hAconv hAint hAcomp.neg hAconv.neg (by rw [interior_neg_eq]; exact hAint.neg)
  have hvol_eq_real : ((volume.prod (volume.prod volume)) ((2⁻¹ : ℝ) • (A + (-A)))).toReal =
      ((volume.prod (volume.prod volume)) A).toReal := by
    apply le_antisymm
    · rw [hvolAC, hvolA]
      exact ENNReal.toReal_mono hP_lt_top.ne hvol_le
    · have h1 := hbm3.1
      have hnegA : (volume.prod (volume.prod volume)) (-A) =
          (volume.prod (volume.prod volume)) A := by
        have hneg_eq : -A = L '' (-P) := by
          ext z; simp only [A, Set.mem_neg, mem_image]
          constructor
          · rintro ⟨x, hx, hEq⟩
            exact ⟨-x, Set.neg_mem_neg.mpr hx, by rw [map_neg, hEq, neg_neg]⟩
          · rintro ⟨x, hx, rfl⟩
            exact ⟨-x, Set.mem_neg.mp hx, by rw [map_neg]⟩
        calc (volume.prod (volume.prod volume)) (-A)
            = (volume.prod (volume.prod volume)) (L '' (-P)) := by rw [hneg_eq]
          _ = volume (-P) := by
              rw [← hLmp.map_eq,
                Measure.map_apply hLmp.measurable (hLemb.measurableSet_image.mpr hcomp.neg.isClosed.measurableSet),
                Set.preimage_image_eq _ hLemb.injective]
          _ = volume P := by
              have hnegP : -P = (-1 : ℝ) • P := by ext x; simp
              rw [hnegP, Measure.addHaar_smul]; simp
          _ = (volume.prod (volume.prod volume)) A := hvolA.symm
      rw [hnegA, Real.sqrt_mul_self ENNReal.toReal_nonneg] at h1
      exact h1
  obtain ⟨a₁, a₂, ha, hprojA, hcentA⟩ := hbm3.2 rfl hvol_eq_real
  have hLx_fst : ∀ x : EuclideanSpace ℝ (Fin 3), (L x).1 = ⟪u, x⟫ := fun x => by
    change (b.repr x) 0 = ⟪u, x⟫
    rw [b.repr_apply_apply, hb0]
  have ha₂_eq : a₂ = supportFn P u := by
    have hmax : ∀ x ∈ P, ⟪u, x⟫ ≤ a₂ := fun x hx => by
      have hmem : (L x).1 ∈ Icc a₁ a₂ := hprojA ▸ ⟨L x, ⟨x, hx, rfl⟩, rfl⟩
      rw [hLx_fst] at hmem
      exact hmem.2
    obtain ⟨p, hpA, hp1⟩ : a₂ ∈ Prod.fst '' A := hprojA ▸ right_mem_Icc.mpr ha.le
    obtain ⟨x, hxP, rfl⟩ := hpA
    apply le_antisymm
    · rw [← hp1, hLx_fst]; exact inner_le_supportFn hcomp hxP u
    · exact (supportFn_le_iff hcomp hne u a₂).mpr hmax
  have ha₁_eq : -a₁ = supportFn P (-u) := by
    have hmax : ∀ x ∈ P, ⟪-u, x⟫ ≤ -a₁ := fun x hx => by
      have : (L x).1 ∈ Icc a₁ a₂ := hprojA ▸ ⟨L x, ⟨x, hx, rfl⟩, rfl⟩
      rw [hLx_fst] at this
      rw [inner_neg_left]; linarith [this.1]
    obtain ⟨p, hpA, hp1⟩ : a₁ ∈ Prod.fst '' A := hprojA ▸ left_mem_Icc.mpr ha.le
    obtain ⟨x, hxP, rfl⟩ := hpA
    apply le_antisymm
    · have : ⟪-u, x⟫ = -a₁ := by rw [inner_neg_left, ← hLx_fst, hp1]
      rw [← this]; exact inner_le_supportFn hcomp hxP (-u)
    · exact (supportFn_le_iff hcomp hne (-u) (-a₁)).mpr hmax
  have hint_eq : (∫ p in A, p.1 ∂(volume.prod (volume.prod volume))) = ⟪u, ∫ x in P, x ∂volume⟫ := by
    have h1 : (∫ p in A, p.1 ∂(volume.prod (volume.prod volume))) = ∫ x in P, (L x).1 ∂volume :=
      hLmp.setIntegral_image_emb hLemb Prod.fst P
    rw [h1]
    simp_rw [hLx_fst]
    let φ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := innerSL ℝ u
    have hφ : ∀ x, φ x = ⟪u, x⟫ := fun _ => rfl
    simp_rw [← hφ]
    exact φ.integral_comp_comm (continuous_id.continuousOn.integrableOn_compact hcomp)
  rw [hint_eq, hvolA] at hcentA
  have huc : ⟪u, c⟫ = (a₁ + a₂) / 2 := by
    dsimp [c, V]
    rw [real_inner_smul_right, hcentA]
    field_simp [hP_pos.ne']
  rw [inner_neg_left]
  linarith [huc, ha₁_eq, ha₂_eq]

private lemma parallelohedron_isCentSymm {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : IsParallelohedron P) :
    IsCentSymm P := by
  obtain ⟨⟨S, rfl⟩, hint, b, hcov, hdisj⟩ := hP
  set P := convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 3)))
  have hcomp : IsCompact P := S.finite_toSet.isCompact_convexHull ℝ
  have hconv : Convex ℝ P := convex_convexHull ℝ _
  obtain ⟨x₀, hx₀⟩ := hint
  let P₀ : Set (EuclideanSpace ℝ (Fin 3)) := (fun x => -x₀ + x) '' P
  have hP₀_comp : IsCompact P₀ := hcomp.image (continuous_const_add (-x₀))
  have hP₀_conv : Convex ℝ P₀ := convex_translate hconv (-x₀)
  have hP₀_int_eq : interior P₀ = (fun x => -x₀ + x) '' interior P :=
    interior_add_left_image (-x₀) P
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior P₀ := by
    rw [hP₀_int_eq]
    exact ⟨x₀, hx₀, by abel⟩
  have hP₀_cov : ∀ x, ∃ v ∈ lattice b, x - v ∈ P₀ := fun x => by
    obtain ⟨v, hv, hxv⟩ := hcov (x + x₀)
    refine ⟨v, hv, x + x₀ - v, hxv, by abel⟩
  have hP₀_disj : ∀ v ∈ lattice b, ∀ w ∈ lattice b, v ≠ w →
      Disjoint ((fun x => v + x) '' interior P₀) ((fun x => w + x) '' interior P₀) := by
    intro v hv w hw hvw
    rw [Set.disjoint_left]
    rintro z ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, hEq⟩
    rw [hP₀_int_eq] at hy₁ hy₂
    obtain ⟨a₁, ha₁, rfl⟩ := hy₁
    obtain ⟨a₂, ha₂, rfl⟩ := hy₂
    have hdis := hdisj v hv w hw hvw
    rw [Set.disjoint_left] at hdis
    refine hdis ⟨a₁, ha₁, rfl⟩ ⟨a₂, ha₂, ?_⟩
    have h := congrArg (· + x₀) hEq
    have h1 : w + (-x₀ + a₂) + x₀ = w + a₂ := by abel
    have h2 : v + (-x₀ + a₁) + x₀ = v + a₁ := by abel
    rw [h1, h2] at h
    exact h
  let L : AddSubgroup (EuclideanSpace ℝ (Fin 3)) := (Submodule.span ℤ (Set.range b)).toAddSubgroup
  haveI : Countable L := by
    have hinj : Function.Injective
        (fun v : L => fun i : Fin 3 => ⌊b.repr (v : EuclideanSpace ℝ (Fin 3)) i⌋) := by
      intro v₁ v₂ hEq
      apply Subtype.ext
      apply b.repr.injective
      ext i
      obtain ⟨z₁, hz₁⟩ := (b.mem_span_iff_repr_mem ℤ v₁.1).mp v₁.2 i
      obtain ⟨z₂, hz₂⟩ := (b.mem_span_iff_repr_mem ℤ v₂.1).mp v₂.2 i
      change (z₁ : ℝ) = b.repr v₁.1 i at hz₁
      change (z₂ : ℝ) = b.repr v₂.1 i at hz₂
      have hi : ⌊b.repr v₁.1 i⌋ = ⌊b.repr v₂.1 i⌋ := congrFun hEq i
      rw [← hz₁, ← hz₂, Int.floor_intCast, Int.floor_intCast] at hi
      rw [← hz₁, ← hz₂, hi]
    exact hinj.countable
  have hfund : IsAddFundamentalDomain L (ZSpan.fundamentalDomain b) volume :=
    ZSpan.isAddFundamentalDomain' b volume
  -- Step 1: volume (ZSpan.fundamentalDomain b) ≤ volume P₀
  have hcov_vol : volume (ZSpan.fundamentalDomain b) ≤ volume P₀ := by
    have hsub : ZSpan.fundamentalDomain b ⊆ ⋃ v : L, ((v : EuclideanSpace ℝ (Fin 3)) +ᵥ P₀) ∩
        ZSpan.fundamentalDomain b := by
      intro x hx
      obtain ⟨v, hv, hxv⟩ := hP₀_cov x
      refine Set.mem_iUnion.mpr ⟨⟨v, hv⟩, ⟨?_, hx⟩⟩
      exact ⟨x - v, hxv, by simp [vadd_eq_add]⟩
    calc volume (ZSpan.fundamentalDomain b)
        ≤ volume (⋃ v : L, ((v : EuclideanSpace ℝ (Fin 3)) +ᵥ P₀) ∩ ZSpan.fundamentalDomain b) :=
          measure_mono hsub
      _ ≤ ∑' v : L, volume (((v : EuclideanSpace ℝ (Fin 3)) +ᵥ P₀) ∩ ZSpan.fundamentalDomain b) :=
          measure_iUnion_le _
      _ = volume P₀ := (hfund.measure_eq_tsum P₀).symm
  -- Step 2: Minkowski on S_diff := interior P₀ - interior P₀
  let Sdiff : Set (EuclideanSpace ℝ (Fin 3)) := interior P₀ - interior P₀
  have hSdiff_symm : ∀ x ∈ Sdiff, -x ∈ Sdiff := by
    rintro _ ⟨a, ha, b', hb', rfl⟩
    exact ⟨b', hb', a, ha, by change b' - a = -(a - b'); abel⟩
  have hSdiff_conv : Convex ℝ Sdiff := hP₀_conv.interior.sub hP₀_conv.interior
  have hSdiff_no_lat : ∀ x : L, x ≠ 0 → ((x : L) : EuclideanSpace ℝ (Fin 3)) ∉ Sdiff := by
    intro v hv hmem
    obtain ⟨a, ha, c, hc, hEq⟩ := hmem
    have hne : (v : EuclideanSpace ℝ (Fin 3)) ≠ 0 := by
      intro h0; exact hv (Subtype.ext h0)
    have hd := hP₀_disj (v : EuclideanSpace ℝ (Fin 3)) v.2 0 (Submodule.zero_mem _) hne
    rw [Set.disjoint_left] at hd
    have hEq' : a - c = (v : EuclideanSpace ℝ (Fin 3)) := hEq
    exact hd ⟨c, hc, by show (v : EuclideanSpace ℝ (Fin 3)) + c = a; rw [← hEq']; abel⟩ ⟨a, ha, by simp⟩
  have hSdiff_vol : volume Sdiff ≤ volume (ZSpan.fundamentalDomain b) * 2 ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    by_contra hgt
    push Not at hgt
    obtain ⟨x, hx0, hxmem⟩ := MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
      hfund hSdiff_symm hSdiff_conv hgt
    exact hSdiff_no_lat x hx0 hxmem
  have hhalf_le : volume ((2⁻¹ : ℝ) • (P₀ + (-P₀))) ≤ volume (ZSpan.fundamentalDomain b) := by
    have hfor : ∀ r : ℝ, 0 < r → r < 1 →
        ENNReal.ofReal (r ^ 3) * volume ((2⁻¹ : ℝ) • (P₀ + (-P₀))) ≤
          volume (ZSpan.fundamentalDomain b) := by
      intro r hr0 hr1
      have hsub : r • ((2⁻¹ : ℝ) • (P₀ + (-P₀))) ⊆ (2⁻¹ : ℝ) • Sdiff := by
        rintro _ ⟨_, ⟨_, ⟨a, ha, w, hw, rfl⟩, rfl⟩, rfl⟩
        have hnw : -w ∈ P₀ := Set.mem_neg.mp hw
        refine ⟨r • a - r • (-w),
          ⟨r • a, smul_subset_interior_of_zero_mem hP₀_conv h0_mem hr0 hr1 ⟨a, ha, rfl⟩,
           r • (-w), smul_subset_interior_of_zero_mem hP₀_conv h0_mem hr0 hr1 ⟨-w, hnw, rfl⟩, rfl⟩, ?_⟩
        change (2⁻¹ : ℝ) • (r • a - r • (-w)) = r • (2⁻¹ : ℝ) • (a + w)
        rw [smul_neg, sub_neg_eq_add, ← smul_add, smul_comm]
      have h1 : volume (r • ((2⁻¹ : ℝ) • (P₀ + (-P₀)))) ≤ volume ((2⁻¹ : ℝ) • Sdiff) :=
        measure_mono hsub
      conv_lhs at h1 => rw [Measure.addHaar_smul_of_nonneg volume hr0.le]
      conv_rhs at h1 => rw [Measure.addHaar_smul_of_nonneg volume (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
      have hfr : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by
        rw [finrank_euclideanSpace, Fintype.card_fin]
      rw [hfr] at h1 hSdiff_vol
      have h2 : ENNReal.ofReal ((2⁻¹ : ℝ) ^ 3) * volume Sdiff ≤ volume (ZSpan.fundamentalDomain b) := by
        calc ENNReal.ofReal ((2⁻¹ : ℝ) ^ 3) * volume Sdiff
            ≤ ENNReal.ofReal ((2⁻¹ : ℝ) ^ 3) * (volume (ZSpan.fundamentalDomain b) * 2 ^ 3) := by
              gcongr
          _ = volume (ZSpan.fundamentalDomain b) * (ENNReal.ofReal ((2⁻¹ : ℝ) ^ 3) * 2 ^ 3) := by ring
          _ = volume (ZSpan.fundamentalDomain b) := by
              have hinv : ENNReal.ofReal ((2⁻¹ : ℝ) ^ 3) * (2 : ℝ≥0∞) ^ 3 = 1 := by
                have h2eq : (2 : ℝ≥0∞) ^ 3 = ENNReal.ofReal ((2 : ℝ) ^ 3) := by norm_num
                rw [h2eq, ← ENNReal.ofReal_mul (by positivity)]
                norm_num
              rw [hinv, mul_one]
      exact le_trans h1 h2
    have hlt_top : volume ((2⁻¹ : ℝ) • (P₀ + (-P₀))) < ∞ :=
      ((hP₀_comp.add hP₀_comp.neg).image (continuous_const_smul (2⁻¹ : ℝ))).measure_lt_top
    have hf_lt_top : volume (ZSpan.fundamentalDomain b) < ∞ :=
      (ZSpan.fundamentalDomain_isBounded b).measure_lt_top
    rw [← ENNReal.toReal_le_toReal hlt_top.ne hf_lt_top.ne]
    have htend : Tendsto (fun n : ℕ => (1 - ((n : ℝ) + 2)⁻¹) ^ 3 *
        (volume ((2⁻¹ : ℝ) • (P₀ + (-P₀)))).toReal) atTop
        (𝓝 ((1 - (0 : ℝ)) ^ 3 * (volume ((2⁻¹ : ℝ) • (P₀ + (-P₀)))).toReal)) := by
      have h0 : Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      exact ((tendsto_const_nhds.sub h0).pow 3).mul_const _
    have hle_lim : (1 - (0 : ℝ)) ^ 3 * (volume ((2⁻¹ : ℝ) • (P₀ + (-P₀)))).toReal ≤
        (volume (ZSpan.fundamentalDomain b)).toReal := by
      refine le_of_tendsto htend (Eventually.of_forall fun n => ?_)
      have hn0 : (0 : ℝ) < 1 - ((n : ℝ) + 2)⁻¹ := by
        have : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have : ((n : ℝ) + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ this
        linarith
      have hn1 : 1 - ((n : ℝ) + 2)⁻¹ < 1 := by
        have : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := by positivity
        linarith
      have hstep := ENNReal.toReal_mono hf_lt_top.ne (hfor _ hn0 hn1)
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hn0.le 3)] at hstep
    simpa using hle_lim
  have hsymm0 : IsCentSymm P₀ :=
    brunn_minkowski_3d_centSymm hP₀_comp hP₀_conv ⟨0, h0_mem⟩ (le_trans hhalf_le hcov_vol)
  have hP_eq : P = (fun x => x₀ + x) '' P₀ := by
    ext x
    simp only [P₀, mem_image]
    constructor
    · intro hx; exact ⟨-x₀ + x, ⟨x, hx, rfl⟩, by abel⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; simpa [add_assoc] using hy
  rw [hP_eq]
  exact isCentSymm_vadd hsymm0 x₀

/-! ### Section 4: General Peeling Lemma, 2D Edge Balance, and Facet Central Symmetry -/

private lemma mem_symm_segment_iff {d : ℕ} (u x : EuclideanSpace ℝ (Fin d)) :
    x ∈ segment ℝ (-u) u ↔ ∃ t : ℝ, |t| ≤ 1 ∧ t • u = x := by
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨b - a, abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩
    rw [sub_smul, smul_neg]; abel
  · rintro ⟨t, ht, rfl⟩
    have h := abs_le.mp ht
    refine ⟨(1 - t) / 2, (1 + t) / 2, by linarith, by linarith, by ring, ?_⟩
    rw [smul_neg, ← sub_eq_neg_add, ← sub_smul]
    congr 1; ring

private lemma exposedFace_symm_segment_centSymm {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    IsCentSymm (exposedFace (segment ℝ (-u) u) v) := by
  by_cases hpos : 0 < ⟪v, u⟫
  · have hEq : exposedFace (segment ℝ (-u) u) v = {u} := by
      ext x
      simp only [exposedFace, Set.mem_ofPred_eq, mem_singleton_iff, supportFn_symm_segment,
        abs_of_pos hpos, mem_symm_segment_iff]
      constructor
      · rintro ⟨⟨t, ht, rfl⟩, hinner⟩
        rw [real_inner_smul_right] at hinner
        have ht1 : t = 1 := by nlinarith
        rw [ht1, one_smul]
      · intro hx; rw [hx]
        exact ⟨⟨1, by norm_num, one_smul ℝ u⟩, rfl⟩
    rw [hEq, ← segment_same ℝ u]
    exact isCentSymm_segment u u
  · by_cases hneg : ⟪v, u⟫ < 0
    · have hEq : exposedFace (segment ℝ (-u) u) v = {-u} := by
        ext x
        simp only [exposedFace, Set.mem_ofPred_eq, mem_singleton_iff, supportFn_symm_segment,
          abs_of_neg hneg, mem_symm_segment_iff]
        constructor
        · rintro ⟨⟨t, ht, rfl⟩, hinner⟩
          rw [real_inner_smul_right] at hinner
          have ht1 : t = -1 := by nlinarith
          rw [ht1, neg_one_smul]
        · intro hx; rw [hx]
          exact ⟨⟨-1, by norm_num, neg_one_smul ℝ u⟩, by rw [inner_neg_right]⟩
      rw [hEq, ← segment_same ℝ (-u)]
      exact isCentSymm_segment (-u) (-u)
    · have hz : ⟪v, u⟫ = 0 := le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)
      have hEq : exposedFace (segment ℝ (-u) u) v = segment ℝ (-u) u := by
        ext x
        simp only [exposedFace, Set.mem_ofPred_eq, supportFn_symm_segment, hz, abs_zero]
        constructor
        · exact fun hx => hx.1
        · intro hx
          refine ⟨hx, ?_⟩
          obtain ⟨t, _, rfl⟩ := (mem_symm_segment_iff u x).mp hx
          rw [real_inner_smul_right, hz, mul_zero]
      rw [hEq]
      exact isCentSymm_segment (-u) u

private lemma extremePoints_segment_endpoints {d : ℕ} (a b : EuclideanSpace ℝ (Fin d)) :
    a ∈ (segment ℝ a b).extremePoints ℝ ∧ b ∈ (segment ℝ a b).extremePoints ℝ := by
  have hleft : ∀ x y : EuclideanSpace ℝ (Fin d), x ∈ (segment ℝ x y).extremePoints ℝ := by
    intro x y
    rw [mem_extremePoints_iff_forall_segment]
    refine ⟨left_mem_segment ℝ x y, fun p hp q hq hseg => ?_⟩
    by_cases hxy : x = y
    · subst hxy
      rw [segment_same] at hp hq
      exact Or.inl hp
    obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := (segment_eq_image' ℝ x y).subset hp
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := (segment_eq_image' ℝ x y).subset hq
    obtain ⟨u, v, hu, hv, huv, hEq⟩ := hseg
    have hcomb : u • (x + s • (y - x)) + v • (x + t • (y - x)) =
        x + (u * s + v * t) • (y - x) := by
      have hx1 : (u + v) • x = x := by rw [huv, one_smul]
      rw [smul_add, smul_add, smul_smul, smul_smul]
      calc u • x + (u * s) • (y - x) + (v • x + (v * t) • (y - x))
          = (u + v) • x + (u * s + v * t) • (y - x) := by rw [add_smul, add_smul]; abel
        _ = x + (u * s + v * t) • (y - x) := by rw [hx1]
    rw [hcomb] at hEq
    have hzero : (u * s + v * t) • (y - x) = 0 := by
      have := congrArg (fun z => z - x) hEq
      simpa using this
    have hcoeff : u * s + v * t = 0 :=
      (smul_eq_zero.mp hzero).resolve_right (sub_ne_zero.mpr (Ne.symm hxy))
    by_cases hu0 : u = 0
    · have hv1 : v = 1 := by linarith
      have ht0' : t = 0 := by nlinarith
      exact Or.inr (by simp [ht0'])
    · have hu' : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
      have hs0' : s = 0 := by nlinarith
      exact Or.inl (by simp [hs0'])
  exact ⟨hleft a b, by rw [segment_symm]; exact hleft b a⟩

private lemma extremePoints_convexHull_subset_finset {d : ℕ}
    (S : Finset (EuclideanSpace ℝ (Fin d))) :
    (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))).extremePoints ℝ ⊆ (S : Set (EuclideanSpace ℝ (Fin d))) :=
  extremePoints_convexHull_subset

private lemma image_extremePoints_add_left {d : ℕ} (a : EuclideanSpace ℝ (Fin d))
    (K : Set (EuclideanSpace ℝ (Fin d))) :
    ((fun x => a + x) '' K).extremePoints ℝ = (fun x => a + x) '' K.extremePoints ℝ := by
  ext y
  obtain ⟨x, rfl⟩ : ∃ x, a + x = y := ⟨-a + y, by abel⟩
  simp only [mem_extremePoints_iff_forall_segment, mem_image, add_right_inj, exists_eq_right]
  constructor
  · rintro ⟨hxK, h⟩
    refine ⟨hxK, fun p hp q hq hseg => ?_⟩
    have hseg' : a + x ∈ segment ℝ (a + p) (a + q) := by
      obtain ⟨r₁, r₂, hr₁, hr₂, hr12, hEq⟩ := hseg
      refine ⟨r₁, r₂, hr₁, hr₂, hr12, ?_⟩
      have ha1 : (r₁ + r₂) • a = a := by rw [hr12, one_smul]
      rw [smul_add, smul_add]
      calc r₁ • a + r₁ • p + (r₂ • a + r₂ • q)
          = (r₁ + r₂) • a + (r₁ • p + r₂ • q) := by rw [add_smul]; abel
        _ = a + x := by rw [ha1, hEq]
    rcases h (a + p) ⟨p, hp, rfl⟩ (a + q) ⟨q, hq, rfl⟩ hseg' with h1 | h2
    · exact Or.inl (add_left_cancel h1)
    · exact Or.inr (add_left_cancel h2)
  · rintro ⟨hxK, h⟩
    refine ⟨hxK, ?_⟩
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hseg
    have hseg' : x ∈ segment ℝ p q := by
      obtain ⟨r₁, r₂, hr₁, hr₂, hr12, hEq⟩ := hseg
      refine ⟨r₁, r₂, hr₁, hr₂, hr12, ?_⟩
      have ha1 : (r₁ + r₂) • a = a := by rw [hr12, one_smul]
      have hcomb : r₁ • (a + p) + r₂ • (a + q) = a + (r₁ • p + r₂ • q) := by
        rw [smul_add, smul_add]
        calc r₁ • a + r₁ • p + (r₂ • a + r₂ • q)
            = (r₁ + r₂) • a + (r₁ • p + r₂ • q) := by rw [add_smul]; abel
          _ = a + (r₁ • p + r₂ • q) := by rw [ha1]
      rw [hcomb] at hEq
      exact add_left_cancel hEq
    rcases h p hp q hq hseg' with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- General segment peeling lemma (works in any dimension d). -/
private lemma peel_segment {d : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin d))} {u : EuclideanSpace ℝ (Fin d)}
    (hu : u ≠ 0)
    (hsum : convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))) =
      {x | x + u ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))) ∧ x - u ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))} +
      segment ℝ (-u) u)
    (hface : ∃ v x', ⟪v, u⟫ = 0 ∧
      exposedFace (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) v = segment ℝ (x' - u) (x' + u)) :
    let K := convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))
    let K' := {x | x + u ∈ K ∧ x - u ∈ K}
    IsCompact K' ∧ Convex ℝ K' ∧ K'.Nonempty ∧
    (∃ S' : Finset (EuclideanSpace ℝ (Fin d)), K' = convexHull ℝ (S' : Set (EuclideanSpace ℝ (Fin d)))) ∧
    ((K'.extremePoints ℝ).Finite ∧ (K.extremePoints ℝ).Finite ∧
      ∀ (h1 : (K'.extremePoints ℝ).Finite) (h2 : (K.extremePoints ℝ).Finite),
        h1.toFinset.card < h2.toFinset.card) := by
  classical
  intro K K'
  have hKcomp : IsCompact K := S.finite_toSet.isCompact_convexHull ℝ
  have hKconv : Convex ℝ K := convex_convexHull ℝ _
  have hK'closed : IsClosed K' :=
    (hKcomp.isClosed.preimage (continuous_id.add continuous_const)).inter
      (hKcomp.isClosed.preimage (continuous_id.sub continuous_const))
  have hK'sub : K' ⊆ (fun y => y - u) '' K := fun x hx => ⟨x + u, hx.1, by abel⟩
  have hK'comp : IsCompact K' :=
    (hKcomp.image (continuous_id.sub continuous_const)).of_isClosed_subset hK'closed hK'sub
  have hK'conv : Convex ℝ K' := fun a ha b hb s t hs ht hst => by
    have h1 : (s • a + t • b) + u = s • (a + u) + t • (b + u) := by
      have hu1 : (s + t) • u = u := by rw [hst, one_smul]
      rw [smul_add, smul_add]
      calc s • a + t • b + u = s • a + t • b + (s + t) • u := by rw [hu1]
        _ = s • a + s • u + (t • b + t • u) := by rw [add_smul]; abel
    have h2 : (s • a + t • b) - u = s • (a - u) + t • (b - u) := by
      have hu1 : (s + t) • u = u := by rw [hst, one_smul]
      rw [smul_sub, smul_sub]
      calc s • a + t • b - u = s • a + t • b - (s + t) • u := by rw [hu1]
        _ = s • a - s • u + (t • b - t • u) := by rw [add_smul]; abel
    exact ⟨h1 ▸ hKconv ha.1 hb.1 hs ht hst, h2 ▸ hKconv ha.2 hb.2 hs ht hst⟩
  obtain ⟨v₀, x₀', hv₀u, hFv₀⟩ := hface
  have hx₀'mem : x₀' ∈ K' := by
    have h1 : x₀' + u ∈ K := (hFv₀ ▸ right_mem_segment ℝ (x₀' - u) (x₀' + u)).1
    have h2 : x₀' - u ∈ K := (hFv₀ ▸ left_mem_segment ℝ (x₀' - u) (x₀' + u)).1
    exact ⟨h1, h2⟩
  have hK'ne : K'.Nonempty := ⟨x₀', hx₀'mem⟩
  have hKext_fin : (K.extremePoints ℝ).Finite :=
    S.finite_toSet.subset (extremePoints_convexHull_subset_finset S)
  have hsumK : K = K' + segment ℝ (-u) u := hsum
  -- Every extreme point of K' lifts to an extreme point of K at +u or -u
  have hlift : ∀ y' ∈ K'.extremePoints ℝ,
      y' + u ∈ K.extremePoints ℝ ∨ y' - u ∈ K.extremePoints ℝ := by
    intro y' hy'
    by_contra hneither
    push Not at hneither
    have hpos_shift : ∃ δ₁ : ℝ, 0 < δ₁ ∧ y' + δ₁ • u ∈ K' := by
      have hnot := hneither.1
      rw [mem_extremePoints_iff_forall_segment] at hnot
      push Not at hnot
      obtain ⟨z₁, hz₁, z₂, hz₂, hseg, hne1, hne2⟩ := hnot hy'.1.1
      rw [hsumK] at hz₁ hz₂
      obtain ⟨a₁, ha₁, w₁, hw₁, rfl⟩ := hz₁
      obtain ⟨a₂, ha₂, w₂, hw₂, rfl⟩ := hz₂
      obtain ⟨t₁, ht₁, rfl⟩ := (mem_symm_segment_iff u w₁).mp hw₁
      obtain ⟨t₂, ht₂, rfl⟩ := (mem_symm_segment_iff u w₂).mp hw₂
      obtain ⟨r₁, r₂, hr₁, hr₂, hr12, hEq⟩ := hseg
      have hr₁pos : 0 < r₁ := lt_of_le_of_ne hr₁ fun h => by
        subst h
        have hr₂1 : r₂ = 1 := by linarith
        subst hr₂1
        simp only [zero_smul, one_smul, zero_add] at hEq
        exact hne2 hEq
      have hr₂pos : 0 < r₂ := lt_of_le_of_ne hr₂ fun h => by
        subst h
        have hr₁1 : r₁ = 1 := by linarith
        subst hr₁1
        simp only [zero_smul, one_smul, add_zero] at hEq
        exact hne1 hEq
      have ht₁le : t₁ ≤ 1 := (abs_le.mp ht₁).2
      have ht₂le : t₂ ≤ 1 := (abs_le.mp ht₂).2
      let t := r₁ * t₁ + r₂ * t₂
      have htle : t ≤ 1 := by dsimp [t]; nlinarith
      have hlt : t < 1 := lt_of_le_of_ne htle fun ht1 => by
        have ht₁1 : t₁ = 1 := by dsimp [t] at ht1; nlinarith
        have ht₂1 : t₂ = 1 := by dsimp [t] at ht1; nlinarith
        subst ht₁1 ht₂1
        have haEq : r₁ • a₁ + r₂ • a₂ = y' := by
          have h : r₁ • (a₁ + (1 : ℝ) • u) + r₂ • (a₂ + (1 : ℝ) • u) =
              (r₁ • a₁ + r₂ • a₂) + u := by
            have hu1 : (r₁ + r₂) • u = u := by rw [hr12, one_smul]
            rw [one_smul, smul_add, smul_add]
            calc r₁ • a₁ + r₁ • u + (r₂ • a₂ + r₂ • u)
                = r₁ • a₁ + r₂ • a₂ + (r₁ + r₂) • u := by rw [add_smul]; abel
              _ = r₁ • a₁ + r₂ • a₂ + u := by rw [hu1]
          rw [h] at hEq
          exact add_right_cancel hEq
        rcases (mem_extremePoints_iff_forall_segment.mp hy').2 a₁ ha₁ a₂ ha₂
            ⟨r₁, r₂, hr₁, hr₂, hr12, haEq⟩ with h1 | h2
        · exact hne1 (by rw [h1, one_smul])
        · exact hne2 (by rw [h2, one_smul])
      refine ⟨1 - t, sub_pos.mpr hlt, ?_⟩
      have heq_y : y' + (1 - t) • u = r₁ • a₁ + r₂ • a₂ := by
        have h : r₁ • (a₁ + t₁ • u) + r₂ • (a₂ + t₂ • u) =
            (r₁ • a₁ + r₂ • a₂) + t • u := by
          dsimp [t]; rw [smul_add, smul_add, smul_smul, smul_smul, add_smul]; abel
        rw [h] at hEq
        rw [sub_smul, one_smul]
        calc y' + (u - t • u) = (y' + u) - t • u := by abel
          _ = ((r₁ • a₁ + r₂ • a₂) + t • u) - t • u := by rw [← hEq]
          _ = r₁ • a₁ + r₂ • a₂ := by abel
      rw [heq_y]
      exact hK'conv ha₁ ha₂ hr₁ hr₂ hr12
    have hneg_shift : ∃ δ₂ : ℝ, 0 < δ₂ ∧ y' - δ₂ • u ∈ K' := by
      have hnot := hneither.2
      rw [mem_extremePoints_iff_forall_segment] at hnot
      push Not at hnot
      obtain ⟨z₁, hz₁, z₂, hz₂, hseg, hne1, hne2⟩ := hnot hy'.1.2
      rw [hsumK] at hz₁ hz₂
      obtain ⟨a₁, ha₁, w₁, hw₁, rfl⟩ := hz₁
      obtain ⟨a₂, ha₂, w₂, hw₂, rfl⟩ := hz₂
      obtain ⟨t₁, ht₁, rfl⟩ := (mem_symm_segment_iff u w₁).mp hw₁
      obtain ⟨t₂, ht₂, rfl⟩ := (mem_symm_segment_iff u w₂).mp hw₂
      obtain ⟨r₁, r₂, hr₁, hr₂, hr12, hEq⟩ := hseg
      have hr₁pos : 0 < r₁ := lt_of_le_of_ne hr₁ fun h => by
        subst h
        have hr₂1 : r₂ = 1 := by linarith
        subst hr₂1
        simp only [zero_smul, one_smul, zero_add] at hEq
        exact hne2 hEq
      have hr₂pos : 0 < r₂ := lt_of_le_of_ne hr₂ fun h => by
        subst h
        have hr₁1 : r₁ = 1 := by linarith
        subst hr₁1
        simp only [zero_smul, one_smul, add_zero] at hEq
        exact hne1 hEq
      have ht₁ge : -1 ≤ t₁ := (abs_le.mp ht₁).1
      have ht₂ge : -1 ≤ t₂ := (abs_le.mp ht₂).1
      let t := r₁ * t₁ + r₂ * t₂
      have htge : -1 ≤ t := by dsimp [t]; nlinarith
      have hgt : -1 < t := lt_of_le_of_ne htge fun ht1 => by
        have ht₁1 : t₁ = -1 := by dsimp [t] at ht1; nlinarith
        have ht₂1 : t₂ = -1 := by dsimp [t] at ht1; nlinarith
        subst ht₁1 ht₂1
        have haEq : r₁ • a₁ + r₂ • a₂ = y' := by
          have h : r₁ • (a₁ + (-1 : ℝ) • u) + r₂ • (a₂ + (-1 : ℝ) • u) =
              (r₁ • a₁ + r₂ • a₂) - u := by
            have hu1 : (r₁ + r₂) • u = u := by rw [hr12, one_smul]
            rw [neg_one_smul, smul_add, smul_add, smul_neg, smul_neg]
            calc r₁ • a₁ + -(r₁ • u) + (r₂ • a₂ + -(r₂ • u))
                = r₁ • a₁ + r₂ • a₂ - (r₁ + r₂) • u := by rw [add_smul]; abel
              _ = r₁ • a₁ + r₂ • a₂ - u := by rw [hu1]
          rw [h] at hEq
          exact sub_left_inj.mp hEq
        rcases (mem_extremePoints_iff_forall_segment.mp hy').2 a₁ ha₁ a₂ ha₂
            ⟨r₁, r₂, hr₁, hr₂, hr12, haEq⟩ with h1 | h2
        · exact hne1 (by rw [h1, neg_one_smul, sub_eq_add_neg])
        · exact hne2 (by rw [h2, neg_one_smul, sub_eq_add_neg])
      refine ⟨1 + t, by linarith, ?_⟩
      have heq_y : y' - (1 + t) • u = r₁ • a₁ + r₂ • a₂ := by
        have h : r₁ • (a₁ + t₁ • u) + r₂ • (a₂ + t₂ • u) =
            (r₁ • a₁ + r₂ • a₂) + t • u := by
          dsimp [t]; rw [smul_add, smul_add, smul_smul, smul_smul, add_smul]; abel
        rw [h] at hEq
        rw [add_smul, one_smul]
        calc y' - (u + t • u) = (y' - u) - t • u := by abel
          _ = ((r₁ • a₁ + r₂ • a₂) + t • u) - t • u := by rw [← hEq]
          _ = r₁ • a₁ + r₂ • a₂ := by abel
      rw [heq_y]
      exact hK'conv ha₁ ha₂ hr₁ hr₂ hr12
    obtain ⟨δ₁, hδ₁, hp1⟩ := hpos_shift
    obtain ⟨δ₂, hδ₂, hp2⟩ := hneg_shift
    have hden : 0 < δ₁ + δ₂ := add_pos hδ₁ hδ₂
    have hseg : y' ∈ segment ℝ (y' + δ₁ • u) (y' - δ₂ • u) := by
      refine ⟨δ₂ / (δ₁ + δ₂), δ₁ / (δ₁ + δ₂), by positivity, by positivity,
        by field_simp [hden.ne']; ring, ?_⟩
      rw [smul_add, smul_sub, smul_smul, smul_smul]
      have h1 : (δ₂ / (δ₁ + δ₂) + δ₁ / (δ₁ + δ₂)) • y' = y' := by
        have : δ₂ / (δ₁ + δ₂) + δ₁ / (δ₁ + δ₂) = 1 := by field_simp [hden.ne']; ring
        rw [this, one_smul]
      have h2 : δ₂ / (δ₁ + δ₂) * δ₁ = δ₁ / (δ₁ + δ₂) * δ₂ := by ring
      calc (δ₂ / (δ₁ + δ₂)) • y' + (δ₂ / (δ₁ + δ₂) * δ₁) • u +
            ((δ₁ / (δ₁ + δ₂)) • y' - (δ₁ / (δ₁ + δ₂) * δ₂) • u)
          = (δ₂ / (δ₁ + δ₂) + δ₁ / (δ₁ + δ₂)) • y' := by rw [add_smul, h2]; abel
        _ = y' := h1
    rcases (mem_extremePoints_iff_forall_segment.mp hy').2 _ hp1 _ hp2 hseg with h1 | h2
    · exact hu ((smul_eq_zero.mp (add_eq_left.mp h1)).resolve_left hδ₁.ne')
    · exact hu ((smul_eq_zero.mp (sub_eq_self.mp h2)).resolve_left hδ₂.ne')
  -- Uniqueness: no z ∈ ext K can be both y₁ + u and y₂ - u
  have hunique : ∀ y₁ ∈ K', ∀ y₂ ∈ K', y₁ + u = y₂ - u → y₁ + u ∉ K.extremePoints ℝ := by
    intro y₁ hy₁ y₂ hy₂ hEq hext
    have h1 : y₁ - u ∈ K := hy₁.2
    have h2 : y₂ + u ∈ K := hy₂.1
    have hmid : midpoint ℝ (y₁ - u) (y₂ + u) = y₁ + u := by
      rw [midpoint_eq_smul_add]
      have hsum2 : (y₁ - u) + (y₂ + u) = (2 : ℝ) • (y₁ + u) := by
        have hy₂eq : y₂ = y₁ + (2 : ℝ) • u := by
          have := congrArg (· + u) hEq
          simp only [sub_add_cancel] at this
          rw [← this, two_smul]; abel
        rw [hy₂eq, two_smul, two_smul]; abel
      rw [hsum2, smul_smul]; norm_num
    have hseg_mid : y₁ + u ∈ segment ℝ (y₁ - u) (y₂ + u) := by
      have hm' := midpoint_mem_segment (𝕜 := ℝ) (y₁ - u) (y₂ + u)
      rwa [hmid] at hm'
    rcases (mem_extremePoints_iff_forall_segment.mp hext).2 _ h1 _ h2 hseg_mid with h | h
    · have : (2 : ℝ) • u = 0 := by
        have := congrArg (fun z => z - y₁ + u) h
        have h' : y₁ - u - y₁ + u = 0 := by abel
        have h'' : y₁ + u - y₁ + u = (2 : ℝ) • u := by rw [two_smul]; abel
        rw [h', h''] at this
        exact this.symm
      exact hu ((smul_eq_zero.mp this).resolve_left two_ne_zero)
    · have : (2 : ℝ) • u = 0 := by
        rw [hEq] at h
        have := congrArg (fun z => z - y₂ + u) h
        have h' : y₂ + u - y₂ + u = (2 : ℝ) • u := by rw [two_smul]; abel
        have h'' : y₂ - u - y₂ + u = 0 := by abel
        rw [h', h''] at this
        exact this
      exact hu ((smul_eq_zero.mp this).resolve_left two_ne_zero)
  have hK'ext_fin : (K'.extremePoints ℝ).Finite := by
    have hsub : K'.extremePoints ℝ ⊆
        ((fun z => z - u) '' K.extremePoints ℝ) ∪ ((fun z => z + u) '' K.extremePoints ℝ) := by
      intro y' hy'
      rcases hlift y' hy' with h1 | h2
      · exact Or.inl ⟨y' + u, h1, by abel⟩
      · exact Or.inr ⟨y' - u, h2, by abel⟩
    exact ((hKext_fin.image _).union (hKext_fin.image _)).subset hsub
  have hK'poly : ∃ S' : Finset (EuclideanSpace ℝ (Fin d)), K' = convexHull ℝ (S' : Set (EuclideanSpace ℝ (Fin d))) := by
    refine ⟨hK'ext_fin.toFinset, ?_⟩
    rw [Set.Finite.coe_toFinset]
    have hcl := closure_convexHull_extremePoints hK'comp hK'conv
    rw [hK'ext_fin.isClosed_convexHull ℝ |>.closure_eq] at hcl
    exact hcl.symm
  refine ⟨hK'comp, hK'conv, hK'ne, hK'poly, hK'ext_fin, hKext_fin, fun h1 h2 => ?_⟩
  let f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun y' => if y' + u ∈ K.extremePoints ℝ then y' + u else y' - u
  have hf_maps : ∀ y' ∈ h1.toFinset, f y' ∈ h2.toFinset := by
    intro y' hy'
    rw [Set.Finite.mem_toFinset] at hy' ⊢
    dsimp [f]
    split_ifs with h
    · exact h
    · exact (hlift y' hy').resolve_left h
  have hf_inj : Set.InjOn f (h1.toFinset : Set (EuclideanSpace ℝ (Fin d))) := by
    intro y₁ hy₁ y₂ hy₂ hEq
    rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hy₁ hy₂
    dsimp [f] at hEq
    split_ifs at hEq with h1' h2' h2'
    · exact add_right_cancel hEq
    · exact absurd h1' (hunique y₁ hy₁.1 y₂ hy₂.1 hEq)
    · exact absurd h2' (hunique y₂ hy₂.1 y₁ hy₁.1 hEq.symm)
    · exact sub_left_inj.mp hEq
  have hx₀p_ext : x₀' + u ∈ K.extremePoints ℝ :=
    exposedFace_extremePoints_subset hKcomp v₀ (hFv₀ ▸ (extremePoints_segment_endpoints (x₀' - u) (x₀' + u)).2)
  have hx₀m_ext : x₀' - u ∈ K.extremePoints ℝ :=
    exposedFace_extremePoints_subset hKcomp v₀ (hFv₀ ▸ (extremePoints_segment_endpoints (x₀' - u) (x₀' + u)).1)
  have hx₀m_not_img : x₀' - u ∉ h1.toFinset.image f := by
    intro hmem
    obtain ⟨y', hy', hfEq⟩ := Finset.mem_image.mp hmem
    rw [Set.Finite.mem_toFinset] at hy'
    dsimp [f] at hfEq
    split_ifs at hfEq with h
    · exact hunique y' hy'.1 x₀' hx₀'mem hfEq (hfEq ▸ hx₀m_ext)
    · have hyx : y' = x₀' := sub_left_inj.mp hfEq
      subst hyx
      exact h hx₀p_ext
  have hsub_fin : h1.toFinset.image f ⊂ h2.toFinset := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.image_subset_iff.mpr hf_maps, fun heq => ?_⟩
    exact hx₀m_not_img (heq ▸ (Set.Finite.mem_toFinset h2).mpr hx₀m_ext)
  rw [← Finset.card_image_of_injOn hf_inj]
  exact Finset.card_lt_card hsub_fin

private lemma convex_compact_line_eq_segment {d : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin d))} (hcomp : IsCompact A) (hconv : Convex ℝ A)
    (hne : A.Nonempty) {p e : EuclideanSpace ℝ (Fin d)} (he : ‖e‖ = 1)
    (hsub : ∀ x ∈ A, ∃ t : ℝ, x = p + t • e) :
    ∃ a b : ℝ, a ≤ b ∧ A = segment ℝ (p + a • e) (p + b • e) ∧ Metric.diam A = b - a := by
  let I : Set ℝ := {t | p + t • e ∈ A}
  have hIeq : (fun x => ⟪e, x - p⟫) '' A = I := by
    ext t
    simp only [mem_image, I, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨s, rfl⟩ := hsub x hx
      have hs : ⟪e, p + s • e - p⟫ = s := by
        rw [add_sub_cancel_left, real_inner_smul_right, real_inner_self_eq_norm_sq, he]
        ring
      rwa [hs]
    · intro ht
      refine ⟨p + t • e, ht, ?_⟩
      rw [add_sub_cancel_left, real_inner_smul_right, real_inner_self_eq_norm_sq, he]
      ring
  have hIcomp : IsCompact I := by
    rw [← hIeq]
    exact hcomp.image (continuous_const.inner (continuous_id.sub continuous_const))
  have hIne : I.Nonempty := by
    rw [← hIeq]; exact hne.image _
  have hIconv : Convex ℝ I := fun t₁ ht₁ t₂ ht₂ u v hu hv huv => by
    show p + (u * t₁ + v * t₂) • e ∈ A
    have hm := hconv ht₁ ht₂ hu hv huv
    have hp1 : (u + v) • p = p := by rw [huv, one_smul]
    have heq : u • (p + t₁ • e) + v • (p + t₂ • e) = p + (u * t₁ + v * t₂) • e := by
      rw [smul_add, smul_add, smul_smul, smul_smul, add_smul]
      calc u • p + (u * t₁) • e + (v • p + (v * t₂) • e)
          = (u + v) • p + ((u * t₁) • e + (v * t₂) • e) := by rw [add_smul]; abel
        _ = p + ((u * t₁) • e + (v * t₂) • e) := by rw [hp1]
    rwa [heq] at hm
  obtain ⟨a, haI, hmin⟩ := hIcomp.exists_isMinOn hIne continuousOn_id
  obtain ⟨b, hbI, hmax⟩ := hIcomp.exists_isMaxOn hIne continuousOn_id
  have hab : a ≤ b := hmin hbI
  have hI_Icc : I = Icc a b :=
    Subset.antisymm (fun t ht => ⟨hmin ht, hmax ht⟩)
      (fun t ht => hIconv.ordConnected.out haI hbI ht)
  have hAeq : A = segment ℝ (p + a • e) (p + b • e) := by
    ext x
    constructor
    · intro hx
      obtain ⟨t, rfl⟩ := hsub x hx
      have ht : t ∈ Icc a b := hI_Icc ▸ hx
      by_cases hEq : a = b
      · have hta : t = a := le_antisymm (hEq ▸ ht.2) ht.1
        rw [hta, hEq]; exact left_mem_segment ℝ _ _
      · have hlt : a < b := lt_of_le_of_ne hab hEq
        refine ⟨(b - t) / (b - a), (t - a) / (b - a),
          div_nonneg (by linarith [ht.2]) (by linarith),
          div_nonneg (by linarith [ht.1]) (by linarith),
          by field_simp [(sub_pos.mpr hlt).ne']; ring, ?_⟩
        rw [smul_add, smul_add, smul_smul, smul_smul]
        have hp1 : ((b - t) / (b - a) + (t - a) / (b - a)) • p = p := by
          have : (b - t) / (b - a) + (t - a) / (b - a) = 1 := by
            field_simp [(sub_pos.mpr hlt).ne']; ring
          rw [this, one_smul]
        have ht1 : (b - t) / (b - a) * a + (t - a) / (b - a) * b = t := by
          field_simp [(sub_pos.mpr hlt).ne']; ring
        calc ((b - t) / (b - a)) • p + ((b - t) / (b - a) * a) • e +
              (((t - a) / (b - a)) • p + ((t - a) / (b - a) * b) • e)
            = ((b - t) / (b - a) + (t - a) / (b - a)) • p +
              ((b - t) / (b - a) * a + (t - a) / (b - a) * b) • e := by rw [add_smul, add_smul]; abel
          _ = p + t • e := by rw [hp1, ht1]
    · rintro ⟨u, v, hu, hv, huv, rfl⟩
      exact hconv haI hbI hu hv huv
  have hdiam : Metric.diam A = b - a := by
    have hbd : Bornology.IsBounded A := hcomp.isBounded
    apply le_antisymm
    · refine Metric.diam_le_of_forall_dist_le (sub_nonneg.mpr hab) fun x hx y hy => ?_
      obtain ⟨s, rfl⟩ := hsub x hx
      obtain ⟨t, rfl⟩ := hsub y hy
      have hs : s ∈ Icc a b := hI_Icc ▸ hx
      have ht : t ∈ Icc a b := hI_Icc ▸ hy
      rw [dist_eq_norm, show p + s • e - (p + t • e) = (s - t) • e by rw [sub_smul]; abel,
        norm_smul, he, mul_one, Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩
    · calc b - a = dist (p + b • e) (p + a • e) := by
            rw [dist_eq_norm, show p + b • e - (p + a • e) = (b - a) • e by rw [sub_smul]; abel,
              norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)]
        _ ≤ Metric.diam A := Metric.dist_le_diam_of_mem hbd hbI haI
  exact ⟨a, b, hab, hAeq, hdiam⟩

private lemma perp_unit_2d (n : EuclideanSpace ℝ (Fin 2)) (hn : ‖n‖ = 1) :
    ∃ e : EuclideanSpace ℝ (Fin 2),
      ‖e‖ = 1 ∧ ⟪n, e⟫ = 0 ∧ ∀ x : EuclideanSpace ℝ (Fin 2), x = ⟪n, x⟫ • n + ⟪e, x⟫ • e := by
  let e : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-n 1, n 0]
  have hn2 : n 0 ^ 2 + n 1 ^ 2 = 1 := by
    have h := real_inner_self_eq_norm_sq n
    rw [hn, one_pow, PiLp.inner_apply, Fin.sum_univ_two] at h
    simp only [RCLike.inner_apply, conj_trivial] at h
    linarith [sq (n 0), sq (n 1)]
  have he : ‖e‖ = 1 := by
    have h : ‖e‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [e, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith [sq (n 0), sq (n 1), hn2]
    nlinarith [norm_nonneg e]
  have hne : ⟪n, e⟫ = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [e, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  refine ⟨e, he, hne, fun x => ?_⟩
  ext i
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  fin_cases i
  · simp only [Fin.mk_zero, e, RCLike.inner_apply, conj_trivial, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination -(x.ofLp 0) * hn2
  · simp only [Fin.mk_one, e, RCLike.inner_apply, conj_trivial, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination -(x.ofLp 1) * hn2

private lemma interior_nonempty_of_span_top_convex {d : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin d))} (hconv : Convex ℝ P)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ P)
    (hspan : Submodule.span ℝ {y - x₀ | y ∈ P} = ⊤) :
    (interior P).Nonempty := by
  classical
  obtain ⟨b, hb⟩ := basis_in_spanning_set' _ hspan
  choose y hyP hyEq using hb
  let c : EuclideanSpace ℝ (Fin d) :=
    ((d + 1 : ℝ)⁻¹) • (x₀ + ∑ j : Fin d, y j)
  let L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] (Fin d → ℝ) :=
    b.equivFun.toContinuousLinearEquiv
  have hnhds : ∀ᶠ z in 𝓝 c,
      (∀ j : Fin d, 0 < L (z - x₀) j) ∧ (∑ j : Fin d, L (z - x₀) j) < 1 := by
    have hc_coord : ∀ j : Fin d, L (c - x₀) j = (d + 1 : ℝ)⁻¹ := by
      intro j
      have hdiff : c - x₀ = ∑ i : Fin d, (d + 1 : ℝ)⁻¹ • b i := by
        have hsum : ∑ i : Fin d, (y i - x₀) = (∑ i : Fin d, y i) - (d : ℝ) • x₀ := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          congr 1; exact (Nat.cast_smul_eq_nsmul ℝ d x₀).symm
        have hd1 : (d + 1 : ℝ) ≠ 0 := by positivity
        calc c - x₀ = (d + 1 : ℝ)⁻¹ • (x₀ + ∑ i : Fin d, y i) -
              ((d + 1 : ℝ)⁻¹ * (d + 1 : ℝ)) • x₀ := by rw [inv_mul_cancel₀ hd1, one_smul]
          _ = (d + 1 : ℝ)⁻¹ • ((∑ i : Fin d, y i) - (d : ℝ) • x₀) := by
              rw [mul_smul, add_smul, one_smul, smul_add, smul_add, smul_sub]
              abel
          _ = (d + 1 : ℝ)⁻¹ • ∑ i : Fin d, (y i - x₀) := by rw [hsum]
          _ = ∑ i : Fin d, (d + 1 : ℝ)⁻¹ • b i := by
              rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [hyEq i]
      rw [hdiff]
      change b.repr (∑ i : Fin d, (d + 1 : ℝ)⁻¹ • b i) j = (d + 1 : ℝ)⁻¹
      simp [Finsupp.single_apply]
    have h1 : ∀ j : Fin d, ∀ᶠ z in 𝓝 c, 0 < L (z - x₀) j := fun j => by
      have hcont : Continuous (fun z => L (z - x₀) j) :=
        (continuous_apply j).comp (L.continuous.comp (continuous_id.sub continuous_const))
      exact hcont.continuousAt.eventually_mem (Ioi_mem_nhds (by rw [hc_coord j]; positivity))
    have h2 : ∀ᶠ z in 𝓝 c, (∑ j : Fin d, L (z - x₀) j) < 1 := by
      have hcont : Continuous (fun z => ∑ j : Fin d, L (z - x₀) j) :=
        continuous_finsetSum _ fun j _ =>
          (continuous_apply j).comp (L.continuous.comp (continuous_id.sub continuous_const))
      have hval : ∑ j : Fin d, L (c - x₀) j < 1 := by
        simp_rw [hc_coord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hd1 : (0 : ℝ) < d + 1 := by positivity
        rw [← div_eq_mul_inv, div_lt_one hd1]
        linarith
      exact hcont.continuousAt.eventually_mem (Iio_mem_nhds hval)
    exact ((Filter.eventually_all.mpr h1).and h2)
  refine ⟨c, mem_interior_iff_mem_nhds.mpr (hnhds.mono fun z hz => ?_)⟩
  let w : Fin d → ℝ := fun j => L (z - x₀) j
  let w₀ : ℝ := 1 - ∑ j : Fin d, w j
  have hw₀ : 0 ≤ w₀ := by dsimp [w₀, w]; linarith [hz.2]
  have hw : ∀ j, 0 ≤ w j := fun j => (hz.1 j).le
  have hcomb : w₀ • x₀ + ∑ j : Fin d, w j • y j = z := by
    have hz_repr : z - x₀ = ∑ j : Fin d, w j • (y j - x₀) := by
      have h := (b.sum_repr (z - x₀)).symm
      simpa [w, L, hyEq] using h
    have hsum : ∑ j : Fin d, w j • (y j - x₀) =
        (∑ j : Fin d, w j • y j) - (∑ j : Fin d, w j) • x₀ := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]
    rw [hsum] at hz_repr
    dsimp [w₀]
    rw [sub_smul, one_smul]
    have h1 : x₀ - (∑ j, w j) • x₀ + ∑ j, w j • y j =
        (∑ j, w j • y j - (∑ j, w j) • x₀) + x₀ := by abel
    rw [h1, ← hz_repr, sub_add_cancel]
  rw [← hcomb]
  let f : Option (Fin d) → ℝ := fun o => match o with | none => w₀ | some j => w j
  let g : Option (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun o => match o with | none => x₀ | some j => y j
  have hsum_mem := hconv.sum_mem (t := Finset.univ) (w := f) (z := g)
    (fun o _ => by cases o with | none => exact hw₀ | some j => exact hw j)
    (by rw [Fintype.sum_option]; dsimp [f, w₀]; ring)
    (fun o _ => by cases o with | none => exact hx₀ | some j => exact hyP j)
  rwa [Fintype.sum_option] at hsum_mem

/-- Shared 2D slice-concavity peeling lemma: if K₀ is compact convex in ℝ² with opposite
parallel edges of equal length b - a along e, then K₀ = K₀' + [-u, u] for u = ((b - a)/2) • e. -/
private lemma peel_2d_of_eq_opp_edge
    {K₀ : Set (EuclideanSpace ℝ (Fin 2))}
    (hK₀_comp : IsCompact K₀) (hK₀_conv : Convex ℝ K₀)
    {w n₀ e : EuclideanSpace ℝ (Fin 2)}
    (he : ‖e‖ = 1) (hn₀_eq : n₀ = ‖w‖⁻¹ • w) (hn₀e : ⟪n₀, e⟫ = 0)
    (hdecomp : ∀ x : EuclideanSpace ℝ (Fin 2), x = ⟪n₀, x⟫ • n₀ + ⟪e, x⟫ • e)
    (hFw_sup : supportFn K₀ w = 1) (hβpos : 0 < supportFn K₀ (-w))
    {a b : ℝ} (hab_lt : a < b)
    (hFw_seg : exposedFace K₀ w = segment ℝ (‖w‖⁻¹ • n₀ + a • e) (‖w‖⁻¹ • n₀ + b • e))
    {p_bot_a p_bot_b : EuclideanSpace ℝ (Fin 2)}
    (hbot_a : p_bot_a ∈ exposedFace K₀ (-w)) (hbot_b : p_bot_b ∈ exposedFace K₀ (-w))
    (hbot_diff : p_bot_b - p_bot_a = (b - a) • e) :
    let u := ((b - a) / 2) • e
    K₀ = {x | x + u ∈ K₀ ∧ x - u ∈ K₀} + segment ℝ (-u) u := by
  classical
  dsimp only
  let β := supportFn K₀ (-w)
  let ℓ := (b - a) / 2
  have hℓ : 0 < ℓ := half_pos (sub_pos.mpr hab_lt)
  let u := ℓ • e
  let p_top_a := ‖w‖⁻¹ • n₀ + a • e
  let p_top_b := ‖w‖⁻¹ • n₀ + b • e
  have htop_a : p_top_a ∈ exposedFace K₀ w := hFw_seg ▸ left_mem_segment ℝ _ _
  have htop_b : p_top_b ∈ exposedFace K₀ w := hFw_seg ▸ right_mem_segment ℝ _ _
  ext x
  constructor
  · intro hx
    have hwx_le : ⟪w, x⟫ ≤ 1 := hFw_sup ▸ inner_le_supportFn hK₀_comp hx w
    have hwx_ge : -β ≤ ⟪w, x⟫ := by
      have := inner_le_supportFn hK₀_comp hx (-w)
      rw [inner_neg_left] at this; linarith
    have hden : 0 < 1 + β := by linarith
    let lam := (⟪w, x⟫ + β) / (1 + β)
    have hlam0 : 0 ≤ lam := div_nonneg (by linarith) hden.le
    have hlam1 : lam ≤ 1 := (div_le_one hden).mpr (by linarith)
    let qa := (1 - lam) • p_bot_a + lam • p_top_a
    let qb := (1 - lam) • p_bot_b + lam • p_top_b
    have hqaK : qa ∈ K₀ := hK₀_conv hbot_a.1 htop_a.1 (by linarith) hlam0 (by ring)
    have hqbK : qb ∈ K₀ := hK₀_conv hbot_b.1 htop_b.1 (by linarith) hlam0 (by ring)
    have hdiff_q : qb - qa = (2 * ℓ) • e := by
      have htop_diff : p_top_b - p_top_a = (2 * ℓ) • e := by
        dsimp [p_top_a, p_top_b, ℓ]; rw [show 2 * ((b - a) / 2) = b - a by ring, sub_smul]; abel
      have hbot_diff' : p_bot_b - p_bot_a = (2 * ℓ) • e := by
        dsimp [ℓ]; rw [show 2 * ((b - a) / 2) = b - a by ring]; exact hbot_diff
      dsimp [qa, qb]
      have h1 : (1 - lam) • p_bot_b + lam • p_top_b - ((1 - lam) • p_bot_a + lam • p_top_a) =
          (1 - lam) • (p_bot_b - p_bot_a) + lam • (p_top_b - p_top_a) := by
        rw [smul_sub, smul_sub]; abel
      rw [h1, hbot_diff', htop_diff, ← add_smul]
      simp
    have hw_qa : ⟪w, qa⟫ = ⟪w, x⟫ := by
      have h1 : ⟪w, p_top_a⟫ = 1 := hFw_sup ▸ htop_a.2
      have h2 : ⟪w, p_bot_a⟫ = -β := by have := hbot_a.2; rw [inner_neg_left] at this; linarith
      dsimp [qa]; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, h1, h2]
      dsimp [lam]; field_simp [hden.ne']; ring
    have hw_qb : ⟪w, qb⟫ = ⟪w, x⟫ := by
      have h1 : ⟪w, p_top_b⟫ = 1 := hFw_sup ▸ htop_b.2
      have h2 : ⟪w, p_bot_b⟫ = -β := by have := hbot_b.2; rw [inner_neg_left] at this; linarith
      dsimp [qb]; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, h1, h2]
      dsimp [lam]; field_simp [hden.ne']; ring
    let Fslice : Set (EuclideanSpace ℝ (Fin 2)) := {z ∈ K₀ | ⟪w, z⟫ = ⟪w, x⟫}
    have hFs_comp : IsCompact Fslice :=
      hK₀_comp.of_isClosed_subset
        (hK₀_comp.isClosed.inter (isClosed_eq (continuous_const.inner continuous_id) continuous_const))
        (fun _ hz => hz.1)
    have hFs_conv : Convex ℝ Fslice := fun z₁ hz₁ z₂ hz₂ s t hs ht hst =>
      ⟨hK₀_conv hz₁.1 hz₂.1 hs ht hst, by
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hz₁.2, hz₂.2]
        linear_combination ⟪w, x⟫ * hst⟩
    let base := (⟪w, x⟫ * ‖w‖⁻¹) • n₀
    have hbase : ∀ z ∈ Fslice, ∃ t : ℝ, z = base + t • e := fun z hz => by
      have hn₀z : ⟪n₀, z⟫ = ⟪w, x⟫ * ‖w‖⁻¹ := by
        rw [hn₀_eq, real_inner_smul_left, hz.2]; ring
      exact ⟨⟪e, z⟫, by dsimp [base]; rw [← hn₀z]; exact hdecomp z⟩
    obtain ⟨αs, βs, hαβs, hFs_seg, _⟩ := convex_compact_line_eq_segment hFs_comp hFs_conv
      ⟨x, hx, rfl⟩ he hbase
    have he_coord : ∀ z ∈ Fslice, ⟪e, z⟫ ∈ Icc αs βs := by
      intro z hz; rw [hFs_seg] at hz; obtain ⟨r₁, r₂, hr₁, hr₂, hr12, rfl⟩ := hz
      have h1 : ⟪e, base + αs • e⟫ = αs := by
        dsimp [base]; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_comm n₀ e, hn₀e, real_inner_self_eq_norm_sq, he]; ring
      have h2 : ⟪e, base + βs • e⟫ = βs := by
        dsimp [base]; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_comm n₀ e, hn₀e, real_inner_self_eq_norm_sq, he]; ring
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, h1, h2]
      exact convex_comb_mem_Icc hαβs hr₁ hr₂ hr12
    have hlen_ge : 2 * ℓ ≤ βs - αs := by
      have h1 := (he_coord qa ⟨hqaK, hw_qa⟩).1
      have h2 := (he_coord qb ⟨hqbK, hw_qb⟩).2
      have hdiff_e : ⟪e, qb⟫ - ⟪e, qa⟫ = 2 * ℓ := by
        rw [← inner_sub_right, hdiff_q, real_inner_smul_right, real_inner_self_eq_norm_sq, he]; ring
      linarith
    let sx := ⟪e, x⟫
    have hsx : sx ∈ Icc αs βs := he_coord x ⟨hx, rfl⟩
    let sx' := max (αs + ℓ) (min (βs - ℓ) sx)
    have hsx'_lo : αs + ℓ ≤ sx' := le_max_left _ _
    have hsx'_hi : sx' ≤ βs - ℓ := max_le (by linarith) (min_le_left _ _)
    have hsx_diff : |sx - sx'| ≤ ℓ := by
      rw [abs_le]; dsimp [sx']
      constructor
      · have : max (αs + ℓ) (min (βs - ℓ) sx) ≤ sx + ℓ :=
          max_le (by linarith [hsx.1]) (le_trans (min_le_right _ _) (by linarith))
        linarith
      · have : sx - ℓ ≤ max (αs + ℓ) (min (βs - ℓ) sx) :=
          le_trans (le_min (by linarith [hsx.2]) (by linarith)) (le_max_right _ _)
        linarith
    have hmem_Icc : ∀ s ∈ Icc αs βs, base + s • e ∈ K₀ := fun s hs =>
      (hFs_seg ▸ mem_segment_of_mem_Icc_line base e hαβs hs).1
    let x' := base + sx' • e
    have hx'K' : x' + u ∈ K₀ ∧ x' - u ∈ K₀ := by
      constructor
      · have : x' + u = base + (sx' + ℓ) • e := by dsimp [x', u]; rw [add_smul]; abel
        rw [this]; exact hmem_Icc (sx' + ℓ) ⟨by linarith, by linarith⟩
      · have : x' - u = base + (sx' - ℓ) • e := by dsimp [x', u]; rw [sub_smul]; abel
        rw [this]; exact hmem_Icc (sx' - ℓ) ⟨by linarith, by linarith⟩
    have hseg_w : ((sx - sx') / ℓ) • u ∈ segment ℝ (-u) u :=
      (mem_symm_segment_iff u _).mpr ⟨(sx - sx') / ℓ, by
        rw [abs_div, abs_of_pos hℓ, div_le_one hℓ]; exact hsx_diff, rfl⟩
    refine ⟨x', hx'K', ((sx - sx') / ℓ) • u, hseg_w, ?_⟩
    have hx_dec : x = base + sx • e := by
      obtain ⟨t, ht⟩ := hbase x ⟨hx, rfl⟩
      have hte : t = sx := by
        dsimp [sx]; rw [ht]; dsimp [base]
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_comm n₀ e, hn₀e, real_inner_self_eq_norm_sq, he]; ring
      rwa [hte] at ht
    rw [hx_dec]; dsimp [x', u]
    rw [smul_smul, div_mul_cancel₀ _ hℓ.ne', add_assoc, ← add_smul]; congr 2; ring
  · rintro ⟨x', hx', w', hw', rfl⟩
    obtain ⟨t, ht, rfl⟩ := (mem_symm_segment_iff u w').mp hw'
    have h := abs_le.mp ht
    have hmem := hK₀_conv hx'.2 hx'.1 (a := (1 - t) / 2) (b := (1 + t) / 2)
      (by linarith) (by linarith) (by ring)
    have hEq : ((1 - t) / 2) • (x' - u) + ((1 + t) / 2) • (x' + u) = x' + t • u := by
      rw [smul_sub, smul_add]
      have h1 : ((1 - t) / 2 + (1 + t) / 2) • x' = x' := by
        have : (1 - t) / 2 + (1 + t) / 2 = 1 := by ring
        rw [this, one_smul]
      have h2 : ((1 + t) / 2 - (1 - t) / 2) • u = t • u := by congr 1; ring
      calc ((1 - t) / 2) • x' - ((1 - t) / 2) • u + (((1 + t) / 2) • x' + ((1 + t) / 2) • u)
          = ((1 - t) / 2 + (1 + t) / 2) • x' + ((1 + t) / 2 - (1 - t) / 2) • u := by
            rw [add_smul, sub_smul]; abel
        _ = x' + t • u := by rw [h1, h2]
    rwa [hEq] at hmem

private lemma centSymm_of_eq_opp_diam_2d :
    ∀ (n : ℕ) (S : Finset (EuclideanSpace ℝ (Fin 2))), S.Nonempty →
      let K := convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))
      (∃ hfin : (K.extremePoints ℝ).Finite, hfin.toFinset.card ≤ n) →
      (∀ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 →
        Metric.diam (exposedFace K v) = Metric.diam (exposedFace K (-v))) →
      IsCentSymm K := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S hSne K ⟨hfin, hcard⟩ hdiam
    classical
    have hKcomp : IsCompact K := S.finite_toSet.isCompact_convexHull ℝ
    have hKconv : Convex ℝ K := convex_convexHull ℝ _
    obtain ⟨s₀, hs₀⟩ := hSne
    have hs₀K : s₀ ∈ K := subset_convexHull ℝ _ (Finset.mem_coe.mpr hs₀)
    by_cases hint : (interior K).Nonempty
    · -- Translate K so 0 ∈ interior K₀
      obtain ⟨x₀, hx₀⟩ := hint
      let S₀ := S.image (fun x => -x₀ + x)
      have hK₀_eq : convexHull ℝ (S₀ : Set (EuclideanSpace ℝ (Fin 2))) = (fun x => -x₀ + x) '' K := by
        dsimp [S₀, K]
        rw [Finset.coe_image]
        exact ((AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin 2)) (-x₀)).toAffineMap.image_convexHull _).symm
      set K₀ := convexHull ℝ (S₀ : Set (EuclideanSpace ℝ (Fin 2)))
      have hK₀_comp : IsCompact K₀ := S₀.finite_toSet.isCompact_convexHull ℝ
      have hK₀_conv : Convex ℝ K₀ := convex_convexHull ℝ _
      have h0_K₀ : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior K₀ := by
        rw [hK₀_eq, interior_add_left_image (-x₀) K]
        exact ⟨x₀, hx₀, by abel⟩
      have hexp_shift : ∀ v : EuclideanSpace ℝ (Fin 2),
          exposedFace K₀ v = (fun x => -x₀ + x) '' exposedFace K v := by
        intro v
        ext y
        simp only [exposedFace, Set.mem_ofPred_eq, mem_image, hK₀_eq,
          supportFn_vadd hKcomp ⟨s₀, hs₀K⟩ (-x₀) v]
        constructor
        · rintro ⟨⟨x, hx, rfl⟩, hEq⟩
          rw [inner_add_right] at hEq
          exact ⟨x, ⟨hx, by linarith⟩, rfl⟩
        · rintro ⟨x, ⟨hx, hEq⟩, rfl⟩
          exact ⟨⟨x, hx, rfl⟩, by rw [inner_add_right, hEq]⟩
      have hdiam₀ : ∀ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 →
          Metric.diam (exposedFace K₀ v) = Metric.diam (exposedFace K₀ (-v)) := by
        intro v hv
        rw [hexp_shift v, hexp_shift (-v),
          (isometry_add_left' (-x₀)).diam_image, (isometry_add_left' (-x₀)).diam_image]
        exact hdiam v hv
      have hWfin := polarBody_extremePoints_finite S₀
      let W := hWfin.toFinset
      have hW : (W : Set (EuclideanSpace ℝ (Fin 2))) = (polarBody K₀).extremePoints ℝ := hWfin.coe_toFinset
      -- W is nonempty since K₀ is bounded
      have hWne : W.Nonempty := by
        by_contra hWe
        rw [Finset.not_nonempty_iff_eq_empty] at hWe
        obtain ⟨R, hR⟩ := hK₀_comp.isBounded.subset_closedBall 0
        let big : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![R + 1, 0]
        have hbig_mem : big ∈ K₀ := by
          rw [mem_iff_forall_polar_extreme h0_K₀ hW]
          intro w hw; rw [hWe] at hw; exact absurd hw (Finset.notMem_empty _)
        have hbn := hR hbig_mem
        rw [Metric.mem_closedBall, dist_zero_right] at hbn
        have hge : |big 0| ≤ ‖big‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le big 0
        have h0val : big 0 = R + 1 := rfl
        have hRnn : 0 ≤ R := by
          have := hR (interior_subset h0_K₀)
          simpa [Metric.mem_closedBall] using this
        rw [h0val, abs_of_pos (by linarith)] at hge
        linarith
      obtain ⟨w, hwW⟩ := hWne
      have hw0 : w ≠ 0 := polar_extreme_ne_zero (by omega) hW hwW
      have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      obtain ⟨n₀, hn₀, hw_eq, hn₀_eq⟩ := exists_unit_of_ne_zero hw0
      obtain ⟨e, he, hn₀e, hdecomp⟩ := perp_unit_2d n₀ hn₀
      have hFw_sup : supportFn K₀ w = 1 := polar_extreme_supportFn_eq_one (by omega) h0_K₀ hW hwW
      have hFw_line : ∀ x ∈ exposedFace K₀ w, ∃ t : ℝ, x = ‖w‖⁻¹ • n₀ + t • e := by
        intro x hx
        have hwx : ⟪w, x⟫ = 1 := hFw_sup ▸ hx.2
        have hn₀x : ⟪n₀, x⟫ = ‖w‖⁻¹ := by
          rw [hn₀_eq, real_inner_smul_left, hwx, mul_one]
        exact ⟨⟪e, x⟫, by rw [← hn₀x]; exact hdecomp x⟩
      obtain ⟨a, b, hab, hFw_seg, hFw_diam⟩ := convex_compact_line_eq_segment
        (exposedFace_isCompact hK₀_comp w) (exposedFace_convex hK₀_conv w)
        (exposedFace_nonempty hK₀_comp ⟨0, interior_subset h0_K₀⟩ w) he hFw_line
      -- facetRelint W w is open in the line, so a < b!
      have hab_lt : a < b := by
        obtain ⟨c, hc⟩ := facetRelint_nonempty (by omega) h0_K₀ hW hwW
        have hall : ∀ w' ∈ W.erase w, ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ⟪w', c + t • e⟫ < 1 := fun w' hw' => by
          have hne : w' ≠ w := (Finset.mem_erase.mp hw').1
          have hw'W : w' ∈ W := (Finset.mem_erase.mp hw').2
          have hcont : Continuous (fun t : ℝ => ⟪w', c + t • e⟫) :=
            continuous_const.inner (continuous_const.add (continuous_id.smul continuous_const))
          exact hcont.continuousAt.eventually_mem (Iio_mem_nhds (by simpa using hc.2 w' hw'W hne))
        obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp ((Filter.eventually_all_finset _).mpr hall)
        have hwe : ⟪w, e⟫ = 0 := by
          rw [hw_eq, real_inner_smul_left, hn₀e, mul_zero]
        have hmem_p : c + (δ / 2) • e ∈ exposedFace K₀ w := by
          refine facetRelint_subset_exposedFace (by omega) h0_K₀ hW hwW ⟨?_, ?_⟩
          · rw [inner_add_right, real_inner_smul_right, hc.1, hwe, mul_zero, add_zero]
          · intro w' hw' hne
            exact hball (by
              rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos (half_pos hδ)]; linarith)
              w' (Finset.mem_erase.mpr ⟨hne, hw'⟩)
        have hmem_c : c ∈ exposedFace K₀ w := facetRelint_subset_exposedFace (by omega) h0_K₀ hW hwW hc
        have hdist : dist (c + (δ / 2) • e) c ≤ Metric.diam (exposedFace K₀ w) :=
          Metric.dist_le_diam_of_mem (exposedFace_isCompact hK₀_comp w).isBounded hmem_p hmem_c
        rw [hFw_diam, dist_eq_norm, add_sub_cancel_left, norm_smul, he, mul_one,
          Real.norm_eq_abs, abs_of_pos (half_pos hδ)] at hdist
        linarith
      -- Opposite face exposedFace K₀ (-w) has the same length b - a
      let β := supportFn K₀ (-w)
      have hFw_opp_line : ∀ x ∈ exposedFace K₀ (-w), ∃ t : ℝ, x = (-(β * ‖w‖⁻¹)) • n₀ + t • e := by
        intro x hx
        have hwx : ⟪w, x⟫ = -β := by
          have := hx.2; rw [inner_neg_left] at this; linarith
        have hn₀x : ⟪n₀, x⟫ = -(β * ‖w‖⁻¹) := by
          rw [hn₀_eq, real_inner_smul_left, hwx]; ring
        exact ⟨⟪e, x⟫, by rw [← hn₀x]; exact hdecomp x⟩
      obtain ⟨a', b', ha'b', hFopp_seg, hFopp_diam⟩ := convex_compact_line_eq_segment
        (exposedFace_isCompact hK₀_comp (-w)) (exposedFace_convex hK₀_conv (-w))
        (exposedFace_nonempty hK₀_comp ⟨0, interior_subset h0_K₀⟩ (-w)) he hFw_opp_line
      have hlen_eq : b' - a' = b - a := by
        rw [← hFopp_diam, ← hFw_diam]
        exact (hdiam₀ w hw0).symm
      -- Peel u = ((b - a) / 2) • e!
      let ℓ := (b - a) / 2
      have hℓ : 0 < ℓ := half_pos (sub_pos.mpr hab_lt)
      let u := ℓ • e
      have hu0 : u ≠ 0 := by
        intro h; have := norm_eq_zero.mpr h
        rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_pos hℓ] at this
        linarith
      let K₀' := {x | x + u ∈ K₀ ∧ x - u ∈ K₀}
      have hβpos : 0 < β := by
        rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at h0_K₀
        obtain ⟨r, hr, hball⟩ := h0_K₀
        have hm : (-(r / 2)) • n₀ ∈ K₀ := hball (by
          rw [Metric.mem_ball, dist_zero_right, norm_smul, hn₀, mul_one,
            Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hr)]; linarith)
        have hle := inner_le_supportFn hK₀_comp hm (-w)
        have hval : ⟪-w, (-(r / 2)) • n₀⟫ = (r / 2) * ‖w‖ := by
          conv_lhs => rw [hw_eq]
          rw [inner_neg_left, real_inner_smul_left, real_inner_smul_right,
            real_inner_self_eq_norm_sq, hn₀]; ring
        rw [hval] at hle
        exact lt_of_lt_of_le (by positivity) hle
      have hpeel_sum : K₀ = K₀' + segment ℝ (-u) u :=
        peel_2d_of_eq_opp_edge hK₀_comp hK₀_conv he hn₀_eq hn₀e hdecomp hFw_sup hβpos hab_lt hFw_seg
          (p_bot_a := (-(β * ‖w‖⁻¹)) • n₀ + a' • e) (p_bot_b := (-(β * ‖w‖⁻¹)) • n₀ + b' • e)
          (hFopp_seg.symm ▸ left_mem_segment ℝ _ _) (hFopp_seg.symm ▸ right_mem_segment ℝ _ _)
          (by rw [show (-(β * ‖w‖⁻¹)) • n₀ + b' • e - ((-(β * ‖w‖⁻¹)) • n₀ + a' • e) = (b' - a') • e by
                rw [sub_smul]; abel, hlen_eq])
      have hface_peel : ∃ v x', ⟪v, u⟫ = 0 ∧
          exposedFace K₀ v = segment ℝ (x' - u) (x' + u) := by
        let x' := ‖w‖⁻¹ • n₀ + ((a + b) / 2) • e
        refine ⟨w, x', ?_, ?_⟩
        · dsimp [u]; rw [hw_eq, real_inner_smul_left, real_inner_smul_right, hn₀e]; ring
        · rw [hFw_seg]
          congr 1
          · dsimp [x', u, ℓ]; rw [add_sub_assoc, ← sub_smul]; congr 2; ring
          · dsimp [x', u, ℓ]; rw [add_assoc, ← add_smul]; congr 2; ring
      obtain ⟨hK₀'_comp, hK₀'_conv, hK₀'_ne, ⟨S', hS'⟩, hfin', hfin0, hcard_lt⟩ :=
        peel_segment hu0 hpeel_sum hface_peel
      have hcard0 : hfin0.toFinset.card = hfin.toFinset.card := by
        have himg : K₀.extremePoints ℝ = (fun x => -x₀ + x) '' K.extremePoints ℝ := by
          rw [hK₀_eq]
          exact image_extremePoints_add_left (-x₀) K
        have hfin_img : hfin0.toFinset = hfin.toFinset.image (fun x => -x₀ + x) := by
          dsimp [K₀] at himg
          ext z
          simp only [Set.Finite.mem_toFinset, Finset.mem_image, himg, mem_image]
        rw [hfin_img, Finset.card_image_of_injective _ (add_right_injective (-x₀))]
      have hlt_n : hfin'.toFinset.card < n := by
        have := hcard_lt hfin' hfin0
        omega
      -- Check equal opposite face diameters for K₀'
      have hdiam' : ∀ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 →
          Metric.diam (exposedFace K₀' v) = Metric.diam (exposedFace K₀' (-v)) := by
        intro v hv
        have hseg_comp : IsCompact (segment ℝ (-u) u) := isCompact_segment' (-u) u
        have hseg_ne : (segment ℝ (-u) u).Nonempty := ⟨-u, left_mem_segment ℝ _ _⟩
        have hadd_v := exposedFace_add hK₀'_comp hK₀'_ne hseg_comp hseg_ne v
        have hadd_mv := exposedFace_add hK₀'_comp hK₀'_ne hseg_comp hseg_ne (-v)
        rw [← hpeel_sum] at hadd_v hadd_mv
        by_cases hvu : ⟪v, u⟫ = 0
        · -- v is a nonzero multiple of w, so exposedFace K₀' (±v) are both singletons
          have hve : ⟪v, e⟫ = 0 := by
            dsimp [u] at hvu; rw [real_inner_smul_right] at hvu
            exact (mul_eq_zero.mp hvu).resolve_left hℓ.ne'
          have hv_col : v = ⟪v, n₀⟫ • n₀ := by
            have := hdecomp v
            rwa [real_inner_comm v n₀, real_inner_comm v e, hve, zero_smul, add_zero] at this
          have hvn0 : ⟪v, n₀⟫ ≠ 0 := by
            intro h; apply hv; rw [hv_col, h, zero_smul]
          have hsubsingleton_pos : ∀ {z : EuclideanSpace ℝ (Fin 2)},
              (∀ y ∈ exposedFace K₀ z, ∃ t ∈ Icc a b, y = ‖w‖⁻¹ • n₀ + t • e) →
              ⟪z, u⟫ = 0 →
              (exposedFace K₀' z).Subsingleton := by
            intro z hz_line hzu y₁ hy₁ y₂ hy₂
            have h1p : y₁ + u ∈ exposedFace K₀ z := by
              have hadd_z := exposedFace_add hK₀'_comp hK₀'_ne hseg_comp hseg_ne z
              rw [← hpeel_sum] at hadd_z
              rw [hadd_z]
              refine Set.add_mem_add hy₁ ⟨right_mem_segment ℝ (-u) u, ?_⟩
              rw [supportFn_symm_segment, hzu, abs_zero]
            have h1m : y₁ - u ∈ exposedFace K₀ z := by
              have hadd_z := exposedFace_add hK₀'_comp hK₀'_ne hseg_comp hseg_ne z
              rw [← hpeel_sum] at hadd_z
              rw [hadd_z]
              have : y₁ - u = y₁ + (-u) := by abel
              rw [this]
              refine Set.add_mem_add hy₁ ⟨left_mem_segment ℝ (-u) u, ?_⟩
              rw [supportFn_symm_segment, inner_neg_right, hzu, neg_zero, abs_zero]
            have h2p : y₂ + u ∈ exposedFace K₀ z := by
              have hadd_z := exposedFace_add hK₀'_comp hK₀'_ne hseg_comp hseg_ne z
              rw [← hpeel_sum] at hadd_z
              rw [hadd_z]
              refine Set.add_mem_add hy₂ ⟨right_mem_segment ℝ (-u) u, ?_⟩
              rw [supportFn_symm_segment, hzu, abs_zero]
            have h2m : y₂ - u ∈ exposedFace K₀ z := by
              have hadd_z := exposedFace_add hK₀'_comp hK₀'_ne hseg_comp hseg_ne z
              rw [← hpeel_sum] at hadd_z
              rw [hadd_z]
              have : y₂ - u = y₂ + (-u) := by abel
              rw [this]
              refine Set.add_mem_add hy₂ ⟨left_mem_segment ℝ (-u) u, ?_⟩
              rw [supportFn_symm_segment, inner_neg_right, hzu, neg_zero, abs_zero]
            obtain ⟨t₁p, ht₁p, hEq1p⟩ := hz_line _ h1p
            obtain ⟨t₁m, ht₁m, hEq1m⟩ := hz_line _ h1m
            obtain ⟨t₂p, ht₂p, hEq2p⟩ := hz_line _ h2p
            obtain ⟨t₂m, ht₂m, hEq2m⟩ := hz_line _ h2m
            have hdiff1 : t₁p - t₁m = 2 * ℓ := by
              have hsub : (y₁ + u) - (y₁ - u) = (t₁p - t₁m) • e := by
                rw [hEq1p, hEq1m, sub_smul]; abel
              have hlhs : (y₁ + u) - (y₁ - u) = (2 * ℓ) • e := by
                dsimp [u]; rw [mul_smul, two_smul]; abel
              have hcomb : (t₁p - t₁m - 2 * ℓ) • e = 0 := by
                rw [sub_smul, ← hsub, ← hlhs, sub_self]
              have he0 : e ≠ 0 := fun h => by rw [h, norm_zero] at he; norm_num at he
              linarith [(smul_eq_zero.mp hcomb).resolve_right he0]
            have hdiff2 : t₂p - t₂m = 2 * ℓ := by
              have hsub : (y₂ + u) - (y₂ - u) = (t₂p - t₂m) • e := by
                rw [hEq2p, hEq2m, sub_smul]; abel
              have hlhs : (y₂ + u) - (y₂ - u) = (2 * ℓ) • e := by
                dsimp [u]; rw [mul_smul, two_smul]; abel
              have hcomb : (t₂p - t₂m - 2 * ℓ) • e = 0 := by
                rw [sub_smul, ← hsub, ← hlhs, sub_self]
              have he0 : e ≠ 0 := fun h => by rw [h, norm_zero] at he; norm_num at he
              linarith [(smul_eq_zero.mp hcomb).resolve_right he0]
            have ht₁p_eq : t₁p = b := by dsimp [ℓ] at hdiff1; linarith [ht₁p.2, ht₁m.1]
            have ht₂p_eq : t₂p = b := by dsimp [ℓ] at hdiff2; linarith [ht₂p.2, ht₂m.1]
            have hEqp : y₁ + u = y₂ + u := by rw [hEq1p, hEq2p, ht₁p_eq, ht₂p_eq]
            exact add_right_cancel hEqp
          -- Same for the opposite face (-w)
          have hsubsingleton_neg : ∀ {z : EuclideanSpace ℝ (Fin 2)},
              (∀ y ∈ exposedFace K₀ z, ∃ t ∈ Icc a' b', y = (-(β * ‖w‖⁻¹)) • n₀ + t • e) →
              ⟪z, u⟫ = 0 →
              (exposedFace K₀' z).Subsingleton := by
            intro z hz_line hzu y₁ hy₁ y₂ hy₂
            have h1p : y₁ + u ∈ exposedFace K₀ z := by
              have hadd_z := exposedFace_add hK₀'_comp hK₀'_ne hseg_comp hseg_ne z
              rw [← hpeel_sum] at hadd_z
              rw [hadd_z]
              refine Set.add_mem_add hy₁ ⟨right_mem_segment ℝ (-u) u, ?_⟩
              rw [supportFn_symm_segment, hzu, abs_zero]
            have h1m : y₁ - u ∈ exposedFace K₀ z := by
              have hadd_z := exposedFace_add hK₀'_comp hK₀'_ne hseg_comp hseg_ne z
              rw [← hpeel_sum] at hadd_z
              rw [hadd_z]
              have : y₁ - u = y₁ + (-u) := by abel
              rw [this]
              refine Set.add_mem_add hy₁ ⟨left_mem_segment ℝ (-u) u, ?_⟩
              rw [supportFn_symm_segment, inner_neg_right, hzu, neg_zero, abs_zero]
            have h2p : y₂ + u ∈ exposedFace K₀ z := by
              have hadd_z := exposedFace_add hK₀'_comp hK₀'_ne hseg_comp hseg_ne z
              rw [← hpeel_sum] at hadd_z
              rw [hadd_z]
              refine Set.add_mem_add hy₂ ⟨right_mem_segment ℝ (-u) u, ?_⟩
              rw [supportFn_symm_segment, hzu, abs_zero]
            have h2m : y₂ - u ∈ exposedFace K₀ z := by
              have hadd_z := exposedFace_add hK₀'_comp hK₀'_ne hseg_comp hseg_ne z
              rw [← hpeel_sum] at hadd_z
              rw [hadd_z]
              have : y₂ - u = y₂ + (-u) := by abel
              rw [this]
              refine Set.add_mem_add hy₂ ⟨left_mem_segment ℝ (-u) u, ?_⟩
              rw [supportFn_symm_segment, inner_neg_right, hzu, neg_zero, abs_zero]
            obtain ⟨t₁p, ht₁p, hEq1p⟩ := hz_line _ h1p
            obtain ⟨t₁m, ht₁m, hEq1m⟩ := hz_line _ h1m
            obtain ⟨t₂p, ht₂p, hEq2p⟩ := hz_line _ h2p
            obtain ⟨t₂m, ht₂m, hEq2m⟩ := hz_line _ h2m
            have hdiff1 : t₁p - t₁m = 2 * ℓ := by
              have hsub : (y₁ + u) - (y₁ - u) = (t₁p - t₁m) • e := by
                rw [hEq1p, hEq1m, sub_smul]; abel
              have hlhs : (y₁ + u) - (y₁ - u) = (2 * ℓ) • e := by
                dsimp [u]; rw [mul_smul, two_smul]; abel
              have hcomb : (t₁p - t₁m - 2 * ℓ) • e = 0 := by
                rw [sub_smul, ← hsub, ← hlhs, sub_self]
              have he0 : e ≠ 0 := fun h => by rw [h, norm_zero] at he; norm_num at he
              linarith [(smul_eq_zero.mp hcomb).resolve_right he0]
            have hdiff2 : t₂p - t₂m = 2 * ℓ := by
              have hsub : (y₂ + u) - (y₂ - u) = (t₂p - t₂m) • e := by
                rw [hEq2p, hEq2m, sub_smul]; abel
              have hlhs : (y₂ + u) - (y₂ - u) = (2 * ℓ) • e := by
                dsimp [u]; rw [mul_smul, two_smul]; abel
              have hcomb : (t₂p - t₂m - 2 * ℓ) • e = 0 := by
                rw [sub_smul, ← hsub, ← hlhs, sub_self]
              have he0 : e ≠ 0 := fun h => by rw [h, norm_zero] at he; norm_num at he
              linarith [(smul_eq_zero.mp hcomb).resolve_right he0]
            have ht₁p_eq : t₁p = b' := by dsimp [ℓ] at hdiff1; linarith [ht₁p.2, ht₁m.1, hlen_eq]
            have ht₂p_eq : t₂p = b' := by dsimp [ℓ] at hdiff2; linarith [ht₂p.2, ht₂m.1, hlen_eq]
            have hEqp : y₁ + u = y₂ + u := by rw [hEq1p, hEq2p, ht₁p_eq, ht₂p_eq]
            exact add_right_cancel hEqp
          have hexp_pos_smul : ∀ (r : ℝ) (z : EuclideanSpace ℝ (Fin 2)), 0 < r →
              exposedFace K₀ (r • z) = exposedFace K₀ z := by
            intro r z hr
            have hsup : supportFn K₀ (r • z) = r * supportFn K₀ z := by
              obtain ⟨x, hx, hxeq⟩ := supportFn_attained hK₀_comp ⟨0, interior_subset h0_K₀⟩ z
              apply le_antisymm
              · rw [supportFn_le_iff hK₀_comp ⟨0, interior_subset h0_K₀⟩]
                intro y hy; rw [real_inner_smul_left]
                exact mul_le_mul_of_nonneg_left (inner_le_supportFn hK₀_comp hy z) hr.le
              · rw [← hxeq, ← real_inner_smul_left]
                exact inner_le_supportFn hK₀_comp hx (r • z)
            ext y
            simp only [exposedFace, Set.mem_ofPred_eq, real_inner_smul_left, hsup,
              mul_eq_mul_left_iff, hr.ne', or_false]
          have hFw_Icc : ∀ y ∈ exposedFace K₀ w, ∃ t ∈ Icc a b, y = ‖w‖⁻¹ • n₀ + t • e := by
            intro y hy
            rw [hFw_seg] at hy
            obtain ⟨r₁, r₂, hr₁, hr₂, hr12, rfl⟩ := hy
            exact ⟨r₁ * a + r₂ * b, convex_comb_mem_Icc hab hr₁ hr₂ hr12,
              seg_convex_comb (‖w‖⁻¹ • n₀) e hr12⟩
          have hFopp_Icc : ∀ y ∈ exposedFace K₀ (-w), ∃ t ∈ Icc a' b', y = (-(β * ‖w‖⁻¹)) • n₀ + t • e := by
            intro y hy
            rw [hFopp_seg] at hy
            obtain ⟨r₁, r₂, hr₁, hr₂, hr12, rfl⟩ := hy
            exact ⟨r₁ * a' + r₂ * b', convex_comb_mem_Icc ha'b' hr₁ hr₂ hr12,
              seg_convex_comb ((-(β * ‖w‖⁻¹)) • n₀) e hr12⟩
          rcases lt_or_gt_of_ne hvn0 with hlt | hgt
          · have hpos_c : 0 < -(⟪v, n₀⟫) * ‖w‖⁻¹ := mul_pos (neg_pos.mpr hlt) (inv_pos.mpr hwn)
            have hv_eq : v = (-(⟪v, n₀⟫) * ‖w‖⁻¹) • (-w) := by
              rw [smul_neg, neg_mul, neg_smul, neg_neg]
              calc v = ⟪v, n₀⟫ • n₀ := hv_col
                _ = (⟪v, n₀⟫ * (‖w‖⁻¹ * ‖w‖)) • n₀ := by rw [inv_mul_cancel₀ hwn.ne', mul_one]
                _ = (⟪v, n₀⟫ * ‖w‖⁻¹) • (‖w‖ • n₀) := by rw [← mul_assoc, mul_smul]
                _ = (⟪v, n₀⟫ * ‖w‖⁻¹) • w := by rw [← hw_eq]
            have hmv_eq : -v = (-(⟪v, n₀⟫) * ‖w‖⁻¹) • w := by
              calc -v = -((-(⟪v, n₀⟫) * ‖w‖⁻¹) • (-w)) := congrArg Neg.neg hv_eq
                _ = (-(⟪v, n₀⟫) * ‖w‖⁻¹) • w := by rw [smul_neg, neg_neg]
            have hs1 : (exposedFace K₀' v).Subsingleton :=
              hsubsingleton_neg (by rw [hv_eq, hexp_pos_smul _ _ hpos_c]; exact hFopp_Icc) hvu
            have hs2 : (exposedFace K₀' (-v)).Subsingleton :=
              hsubsingleton_pos (by rw [hmv_eq, hexp_pos_smul _ _ hpos_c]; exact hFw_Icc)
                (by rw [inner_neg_left, hvu, neg_zero])
            rw [Metric.diam_subsingleton hs1, Metric.diam_subsingleton hs2]
          · have hpos_c : 0 < ⟪v, n₀⟫ * ‖w‖⁻¹ := mul_pos hgt (inv_pos.mpr hwn)
            have hv_eq : v = (⟪v, n₀⟫ * ‖w‖⁻¹) • w := by
              calc v = ⟪v, n₀⟫ • n₀ := hv_col
                _ = (⟪v, n₀⟫ * (‖w‖⁻¹ * ‖w‖)) • n₀ := by rw [inv_mul_cancel₀ hwn.ne', mul_one]
                _ = (⟪v, n₀⟫ * ‖w‖⁻¹) • (‖w‖ • n₀) := by rw [← mul_assoc, mul_smul]
                _ = (⟪v, n₀⟫ * ‖w‖⁻¹) • w := by rw [← hw_eq]
            have hmv_eq : -v = (⟪v, n₀⟫ * ‖w‖⁻¹) • (-w) := by
              calc -v = -((⟪v, n₀⟫ * ‖w‖⁻¹) • w) := congrArg Neg.neg hv_eq
                _ = (⟪v, n₀⟫ * ‖w‖⁻¹) • (-w) := by rw [smul_neg]
            have hs1 : (exposedFace K₀' v).Subsingleton :=
              hsubsingleton_pos (by rw [hv_eq, hexp_pos_smul _ _ hpos_c]; exact hFw_Icc) hvu
            have hs2 : (exposedFace K₀' (-v)).Subsingleton :=
              hsubsingleton_neg (by rw [hmv_eq, hexp_pos_smul _ _ hpos_c]; exact hFopp_Icc)
                (by rw [inner_neg_left, hvu, neg_zero])
            rw [Metric.diam_subsingleton hs1, Metric.diam_subsingleton hs2]
        · -- ⟪v, u⟫ ≠ 0: segment face is a singleton ±u, so K₀' face has same diam as K₀ face!
          have hseg_single : ∀ z : EuclideanSpace ℝ (Fin 2), ⟪z, u⟫ ≠ 0 →
              ∃ c : EuclideanSpace ℝ (Fin 2), exposedFace (segment ℝ (-u) u) z = {c} := by
            intro z hz
            rcases lt_or_gt_of_ne hz with hlt | hgt
            · refine ⟨-u, ?_⟩
              ext x
              simp only [exposedFace, Set.mem_ofPred_eq, mem_singleton_iff, supportFn_symm_segment,
                abs_of_neg hlt, mem_symm_segment_iff]
              constructor
              · rintro ⟨⟨t, ht, rfl⟩, hinner⟩
                rw [real_inner_smul_right] at hinner
                have : t = -1 := by nlinarith
                rw [this, neg_one_smul]
              · rintro rfl; exact ⟨⟨-1, by norm_num, neg_one_smul ℝ u⟩, by rw [inner_neg_right]⟩
            · refine ⟨u, ?_⟩
              ext x
              simp only [exposedFace, Set.mem_ofPred_eq, mem_singleton_iff, supportFn_symm_segment,
                abs_of_pos hgt, mem_symm_segment_iff]
              constructor
              · rintro ⟨⟨t, ht, rfl⟩, hinner⟩
                rw [real_inner_smul_right] at hinner
                have : t = 1 := by nlinarith
                rw [this, one_smul]
              · intro hx; rw [hx]; exact ⟨⟨1, by norm_num, one_smul ℝ u⟩, rfl⟩
          obtain ⟨c₁, hc₁⟩ := hseg_single v hvu
          obtain ⟨c₂, hc₂⟩ := hseg_single (-v) (by rw [inner_neg_left]; exact neg_ne_zero.mpr hvu)
          have hd1 : Metric.diam (exposedFace K₀ v) = Metric.diam (exposedFace K₀' v) := by
            rw [hadd_v, hc₁]
            have : exposedFace K₀' v + ({c₁} : Set (EuclideanSpace ℝ (Fin 2))) = (fun x => c₁ + x) '' exposedFace K₀' v := by
              ext y; simp [Set.mem_add, add_comm]
            rw [this, (isometry_add_left' c₁).diam_image]
          have hd2 : Metric.diam (exposedFace K₀ (-v)) = Metric.diam (exposedFace K₀' (-v)) := by
            rw [hadd_mv, hc₂]
            have : exposedFace K₀' (-v) + ({c₂} : Set (EuclideanSpace ℝ (Fin 2))) = (fun x => c₂ + x) '' exposedFace K₀' (-v) := by
              ext y; simp [Set.mem_add, add_comm]
            rw [this, (isometry_add_left' c₂).diam_image]
          rw [← hd1, ← hd2]
          exact hdiam₀ v hv
      have hS'ne : S'.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        rw [h, Finset.coe_empty, convexHull_empty] at hS'
        obtain ⟨y, hy⟩ := hK₀'_ne
        rw [hS'] at hy; exact hy
      have hK₀'_symm : IsCentSymm K₀' := by
        dsimp only [K₀']
        rw [hS']
        exact ih hfin'.toFinset.card hlt_n S' hS'ne
          ⟨hS' ▸ hfin', le_of_eq (congrArg Finset.card (by ext z; simp [hS']))⟩ (hS' ▸ hdiam')
      have hK₀_symm : IsCentSymm K₀ := by
        rw [hpeel_sum]
        obtain ⟨c', hc'⟩ := hK₀'_symm
        refine ⟨c', fun x => ?_⟩
        simp only [Set.mem_add]
        constructor
        · rintro ⟨a', ha', w', hw', rfl⟩
          obtain ⟨t, ht, rfl⟩ := (mem_symm_segment_iff u w').mp hw'
          refine ⟨(2 : ℝ) • c' - a', (hc' a').mp ha', (-t) • u,
            (mem_symm_segment_iff u _).mpr ⟨-t, by simpa using ht, rfl⟩, ?_⟩
          rw [neg_smul]; abel
        · rintro ⟨a', ha', w', hw', hEq⟩
          obtain ⟨t, ht, rfl⟩ := (mem_symm_segment_iff u w').mp hw'
          refine ⟨(2 : ℝ) • c' - a', (hc' a').mp ha', (-t) • u,
            (mem_symm_segment_iff u _).mpr ⟨-t, by simpa using ht, rfl⟩, ?_⟩
          have hx : x = (2 : ℝ) • c' - (a' + t • u) := by rw [hEq]; abel
          rw [hx, neg_smul]; abel
      have hK_back : K = (fun x => x₀ + x) '' K₀ := by
        ext x
        simp only [hK₀_eq, mem_image]
        constructor
        · intro hx; exact ⟨-x₀ + x, ⟨x, hx, rfl⟩, by abel⟩
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; simpa [add_assoc] using hy
      rw [hK_back]
      exact isCentSymm_vadd hK₀_symm x₀
    · -- interior K = ∅, so K lies in a 1D line, hence is a closed segment!
      let V := Submodule.span ℝ {y - s₀ | y ∈ K}
      have hVne : V ≠ ⊤ := fun htop => hint (interior_nonempty_of_span_top_convex hKconv hs₀K htop)
      have hVorth : Vᗮ ≠ ⊥ := mt Submodule.orthogonal_eq_bot_iff.mp hVne
      obtain ⟨w, hw, hw0⟩ := (Vᗮ.ne_bot_iff).mp hVorth
      obtain ⟨n₀, hn₀, _, hn₀_eq⟩ := exists_unit_of_ne_zero hw0
      obtain ⟨e, he, _, hdecomp⟩ := perp_unit_2d n₀ hn₀
      have hK_line : ∀ x ∈ K, ∃ t : ℝ, x = s₀ + t • e := by
        intro x hx
        have horth : ⟪w, x - s₀⟫ = 0 :=
          (Submodule.mem_orthogonal' _ _).mp hw _ (Submodule.subset_span ⟨x, hx, rfl⟩)
        have hn₀d : ⟪n₀, x - s₀⟫ = 0 := by
          rw [hn₀_eq, real_inner_smul_left, horth, mul_zero]
        refine ⟨⟪e, x - s₀⟫, ?_⟩
        have hd := hdecomp (x - s₀)
        rw [hn₀d, zero_smul, zero_add] at hd
        calc x = s₀ + (x - s₀) := by abel
          _ = s₀ + ⟪e, x - s₀⟫ • e := by rw [← hd]
      obtain ⟨a, b, _, hKseg, _⟩ := convex_compact_line_eq_segment hKcomp hKconv ⟨s₀, hs₀K⟩ he hK_line
      rw [hKseg]
      exact isCentSymm_segment _ _

/-- For a nondegenerate 2D edge exposedFace K n₀ = [α • n₀ + a • e, α • n₀ + b • e] (a < b),
every relative interior point p s (s ∈ (a, b)) has a half-space neighborhood contained in interior K. -/
private lemma edge_relint_nbhd_2d
    {S W : Finset (EuclideanSpace ℝ (Fin 2))}
    (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))))
    (hW : (W : Set (EuclideanSpace ℝ (Fin 2))) =
      (polarBody (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))))).extremePoints ℝ)
    {n₀ e : EuclideanSpace ℝ (Fin 2)} (hn₀ : ‖n₀‖ = 1) (hn₀e : ⟪n₀, e⟫ = 0)
    (hdecomp : ∀ x : EuclideanSpace ℝ (Fin 2), x = ⟪n₀, x⟫ • n₀ + ⟪e, x⟫ • e)
    {a b : ℝ} (hab_lt : a < b)
    (hα_pos : 0 < supportFn (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) n₀)
    (hE_seg : exposedFace (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) n₀ =
      segment ℝ (supportFn (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) n₀ • n₀ + a • e)
                (supportFn (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) n₀ • n₀ + b • e)) :
    let K := convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))
    let α := supportFn K n₀
    ∀ s ∈ Ioo a b, ∃ δ > 0, ∀ y ∈ Metric.ball (α • n₀ + s • e) δ, ⟪n₀, y⟫ < α → y ∈ interior K := by
  classical
  dsimp only
  set K := convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))
  have hKcomp : IsCompact K := S.finite_toSet.isCompact_convexHull ℝ
  let α := supportFn K n₀
  have hα_ne : α ≠ 0 := hα_pos.ne'
  let p : ℝ → EuclideanSpace ℝ (Fin 2) := fun s => α • n₀ + s • e
  have hab : a ≤ b := hab_lt.le
  -- Helper: polar extreme point from a nondegenerate edge
  have hwn_mem : α⁻¹ • n₀ ∈ W := by
    rw [← Finset.mem_coe, hW, mem_extremePoints_iff_forall_segment]
    refine ⟨fun x hx => ?_, fun w₁ hw₁ w₂ hw₂ hseg => ?_⟩
    · rw [real_inner_smul_left, ← div_eq_inv_mul, div_le_one hα_pos]
      exact inner_le_supportFn hKcomp hx n₀
    · obtain ⟨r₁, r₂, hr₁, hr₂, hr12, hEq⟩ := hseg
      have hp_a : p a ∈ K := (hE_seg ▸ left_mem_segment ℝ _ _).1
      have hp_b : p b ∈ K := (hE_seg ▸ right_mem_segment ℝ _ _).1
      have hinner_p : ∀ s, ⟪α⁻¹ • n₀, p s⟫ = 1 := fun s => by
        dsimp [p]
        rw [inner_add_right, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
          real_inner_smul_right, real_inner_self_eq_norm_sq, hn₀, hn₀e]
        field_simp [hα_ne]; ring
      have hEq_at : ∀ z ∈ K, ⟪α⁻¹ • n₀, z⟫ = 1 →
          (r₁ = 0 → w₂ = α⁻¹ • n₀) ∧ (r₂ = 0 → w₁ = α⁻¹ • n₀) ∧
          (0 < r₁ → 0 < r₂ → ⟪w₁, z⟫ = 1 ∧ ⟪w₂, z⟫ = 1) := by
        intro z hz h1
        refine ⟨fun h => by
            subst h
            have hr₂1 : r₂ = 1 := by linarith
            subst hr₂1
            simpa using hEq,
          fun h => by
            subst h
            have hr₁1 : r₁ = 1 := by linarith
            subst hr₁1
            simpa using hEq,
          fun hr₁p hr₂p => ?_⟩
        have h1' := hw₁ z hz
        have h2' := hw₂ z hz
        have hsum : r₁ * ⟪w₁, z⟫ + r₂ * ⟪w₂, z⟫ = 1 := by
          rw [← h1, ← hEq, inner_add_left, real_inner_smul_left, real_inner_smul_left]
        exact eq_of_convex_comb_eq_max h1' h2' hr₁p hr₂p hr12 hsum
      by_cases hr₁0 : r₁ = 0
      · exact Or.inr ((hEq_at (p a) hp_a (hinner_p a)).1 hr₁0)
      · by_cases hr₂0 : r₂ = 0
        · exact Or.inl ((hEq_at (p a) hp_a (hinner_p a)).2.1 hr₂0)
        · have hr₁p : 0 < r₁ := lt_of_le_of_ne hr₁ (Ne.symm hr₁0)
          have hr₂p : 0 < r₂ := lt_of_le_of_ne hr₂ (Ne.symm hr₂0)
          have ha1 := ((hEq_at (p a) hp_a (hinner_p a)).2.2 hr₁p hr₂p).1
          have hb1 := ((hEq_at (p b) hp_b (hinner_p b)).2.2 hr₁p hr₂p).1
          left
          have hsub : ⟪w₁, p b - p a⟫ = 0 := by rw [inner_sub_right, hb1, ha1, sub_self]
          have hpbpa : p b - p a = (b - a) • e := by dsimp [p]; rw [sub_smul]; abel
          rw [hpbpa, real_inner_smul_right] at hsub
          have hw₁e : ⟪w₁, e⟫ = 0 := (mul_eq_zero.mp hsub).resolve_left (sub_pos.mpr hab_lt).ne'
          have hw₁n : ⟪w₁, n₀⟫ = α⁻¹ := by
            dsimp [p] at ha1
            rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hw₁e, mul_zero,
              add_zero] at ha1
            field_simp [hα_ne] at ha1 ⊢
            linarith
          have hd := hdecomp w₁
          rw [real_inner_comm w₁ n₀, real_inner_comm w₁ e, hw₁n, hw₁e, zero_smul, add_zero] at hd
          exact hd
  have hp_mem_Icc : ∀ s ∈ Icc a b, p s ∈ exposedFace K n₀ := fun s hs =>
    hE_seg.symm ▸ mem_segment_of_mem_Icc_line (α • n₀) e hab hs
  have hp_relint : ∀ s ∈ Ioo a b, p s ∈ facetRelint W (α⁻¹ • n₀) := by
    intro s hs
    refine ⟨?_, fun w' hw' hne => ?_⟩
    · dsimp [p]
      rw [inner_add_right, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_right, real_inner_self_eq_norm_sq, hn₀, hn₀e]
      field_simp [hα_ne]; ring
    · have hle_ps := (mem_iff_forall_polar_extreme h0 hW (p s)).mp (hp_mem_Icc s (Ioo_subset_Icc_self hs)).1 w' hw'
      refine lt_of_le_of_ne hle_ps fun heq => ?_
      have hle_a := (mem_iff_forall_polar_extreme h0 hW (p a)).mp (hp_mem_Icc a (left_mem_Icc.mpr hab)).1 w' hw'
      have hle_b := (mem_iff_forall_polar_extreme h0 hW (p b)).mp (hp_mem_Icc b (right_mem_Icc.mpr hab)).1 w' hw'
      have hsum1 : (b - s) / (b - a) + (s - a) / (b - a) = 1 := by
        field_simp [(sub_pos.mpr hab_lt).ne']; ring
      have hcomb : p s = ((b - s) / (b - a)) • p a + ((s - a) / (b - a)) • p b := by
        dsimp [p]
        rw [seg_convex_comb (α • n₀) e hsum1]
        congr 2; field_simp [(sub_pos.mpr hab_lt).ne']; ring
      have h1 : (b - s) / (b - a) * ⟪w', p a⟫ + (s - a) / (b - a) * ⟪w', p b⟫ = 1 := by
        conv_rhs => rw [← heq, hcomb, inner_add_right, real_inner_smul_right, real_inner_smul_right]
      have hp1 : 0 < (b - s) / (b - a) := div_pos (by linarith [hs.2]) (by linarith)
      have hp2 : 0 < (s - a) / (b - a) := div_pos (by linarith [hs.1]) (by linarith)
      have hab1 := eq_of_convex_comb_eq_max hle_a hle_b hp1 hp2 hsum1 h1
      have ha1 : ⟪w', p a⟫ = 1 := hab1.1
      have hb1 : ⟪w', p b⟫ = 1 := hab1.2
      have hsub : ⟪w', p b - p a⟫ = 0 := by rw [inner_sub_right, hb1, ha1, sub_self]
      have hpbpa : p b - p a = (b - a) • e := by dsimp [p]; rw [sub_smul]; abel
      rw [hpbpa, real_inner_smul_right] at hsub
      have hw'e : ⟪w', e⟫ = 0 := (mul_eq_zero.mp hsub).resolve_left (sub_pos.mpr hab_lt).ne'
      have hw'n : ⟪w', n₀⟫ = α⁻¹ := by
        dsimp [p] at ha1
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hw'e, mul_zero,
          add_zero] at ha1
        field_simp [hα_ne] at ha1 ⊢; linarith
      apply hne
      have hd := hdecomp w'
      rw [real_inner_comm w' n₀, real_inner_comm w' e, hw'n, hw'e, zero_smul, add_zero] at hd
      exact hd
  have hp_nbhd_int : ∀ s ∈ Ioo a b, ∃ δ > 0, ∀ y ∈ Metric.ball (p s) δ, ⟪n₀, y⟫ < α → y ∈ interior K := by
    intro s hs
    obtain ⟨δ, hδ, hb_int⟩ := facetRelint_nbhd_interior (by omega) h0 hW (hp_relint s hs)
    refine ⟨δ, hδ, fun y hy hlt => hb_int y hy ?_⟩
    rw [real_inner_smul_left, ← div_eq_inv_mul, div_lt_one hα_pos]
    exact hlt
  exact hp_nbhd_int

/-- 2D periodic union edge-length balance: if U = V for a discrete subgroup L₂,
then every edge of K has opposite parallel face of equal length. -/
private lemma periodic_union_eq_opp_diam_2d
    {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))))
    (L₂ : AddSubgroup (EuclideanSpace ℝ (Fin 2)))
    (hL₂_fin : ∀ R : ℝ, (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R ∩ (L₂ : Set (EuclideanSpace ℝ (Fin 2)))).Finite)
    (v₂ : EuclideanSpace ℝ (Fin 2))
    (hdisj : ∀ u₁ ∈ L₂, ∀ u₂ ∈ L₂, u₁ ≠ u₂ →
      Disjoint ((fun x => u₁ + x) '' interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))))
               ((fun x => u₂ + x) '' interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))))))
    (hUV : (⋃ u ∈ (L₂ : Set (EuclideanSpace ℝ (Fin 2))), (fun x => u + x) '' convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) =
           (⋃ u ∈ (L₂ : Set (EuclideanSpace ℝ (Fin 2))), (fun x => (v₂ + u) + x) '' (-convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))))) :
    ∀ n : EuclideanSpace ℝ (Fin 2), n ≠ 0 →
      Metric.diam (exposedFace (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) n) =
      Metric.diam (exposedFace (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) (-n)) := by
  classical
  set K := convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))
  have hKcomp : IsCompact K := S.finite_toSet.isCompact_convexHull ℝ
  have hKconv : Convex ℝ K := convex_convexHull ℝ _
  have hKne : K.Nonempty := ⟨0, interior_subset h0⟩
  have hWfin := polarBody_extremePoints_finite S
  let W := hWfin.toFinset
  have hW : (W : Set (EuclideanSpace ℝ (Fin 2))) = (polarBody K).extremePoints ℝ := hWfin.coe_toFinset
  obtain ⟨RK, hRK⟩ := hKcomp.isBounded.subset_closedBall 0
  have hRK0 : 0 ≤ RK := by
    have := hRK (interior_subset h0); simpa [Metric.mem_closedBall] using this
  let U := ⋃ u ∈ (L₂ : Set (EuclideanSpace ℝ (Fin 2))), (fun x => u + x) '' K
  -- Helper: any reflection y ↦ v₂ + u - y maps U onto U!
  have hrefl_U : ∀ u ∈ L₂, ∀ y, y ∈ U ↔ v₂ + u - y ∈ U := by
    intro u hu y
    have h1 : ∀ z, z ∈ U → v₂ + u - z ∈ U := by
      intro z hz
      dsimp [U]; rw [hUV]
      obtain ⟨w, hw, x, hx, hEq⟩ := Set.mem_iUnion₂.mp hz
      dsimp only at hEq; subst hEq
      refine Set.mem_biUnion (L₂.sub_mem hu hw) ⟨-x, Set.neg_mem_neg.mpr hx, ?_⟩
      abel
    exact ⟨h1 y, fun h => by have := h1 (v₂ + u - y) h; simpa [sub_sub_cancel] using this⟩
  -- Helper: prove diam (exposedFace K n) ≤ diam (exposedFace K (-n))
  suffices hle : ∀ n : EuclideanSpace ℝ (Fin 2), n ≠ 0 →
      Metric.diam (exposedFace K n) ≤ Metric.diam (exposedFace K (-n)) by
    intro n hn
    apply le_antisymm (hle n hn)
    simpa only [neg_neg] using hle (-n) (neg_ne_zero.mpr hn)
  intro n hn
  have hnn : 0 < ‖n‖ := norm_pos_iff.mpr hn
  obtain ⟨n₀, hn₀, hn_eq, _⟩ := exists_unit_of_ne_zero hn
  have hexp_scale : ∀ z : EuclideanSpace ℝ (Fin 2), ∀ r : ℝ, 0 < r →
      exposedFace K (r • z) = exposedFace K z := by
    intro z r hr
    have hsup : supportFn K (r • z) = r * supportFn K z := by
      obtain ⟨x, hx, hxeq⟩ := supportFn_attained hKcomp hKne z
      apply le_antisymm
      · rw [supportFn_le_iff hKcomp hKne]
        intro y hy; rw [real_inner_smul_left]
        exact mul_le_mul_of_nonneg_left (inner_le_supportFn hKcomp hy z) hr.le
      · rw [← hxeq, ← real_inner_smul_left]
        exact inner_le_supportFn hKcomp hx (r • z)
    ext y
    simp only [exposedFace, Set.mem_ofPred_eq, real_inner_smul_left, hsup,
      mul_eq_mul_left_iff, hr.ne', or_false]
  have hEq1 : exposedFace K n = exposedFace K n₀ := by
    conv_lhs => rw [hn_eq]
    exact hexp_scale n₀ ‖n‖ hnn
  have hEq2 : exposedFace K (-n) = exposedFace K (-n₀) := by
    have hneg : -n = ‖n‖ • (-n₀) := by
      conv_lhs => rw [hn_eq]
      rw [smul_neg]
    conv_lhs => rw [hneg]
    exact hexp_scale (-n₀) ‖n‖ hnn
  rw [hEq1, hEq2]
  obtain ⟨e, he, hn₀e, hdecomp⟩ := perp_unit_2d n₀ hn₀
  let α := supportFn K n₀
  let β := supportFn K (-n₀)
  have hα_pos : 0 < α := by
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at h0
    obtain ⟨r, hr, hball⟩ := h0
    have hm : (r / 2) • n₀ ∈ K := hball (by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, hn₀, mul_one,
        Real.norm_eq_abs, abs_of_pos (half_pos hr)]; linarith)
    have h := inner_le_supportFn hKcomp hm n₀
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hn₀, one_pow, mul_one] at h
    exact lt_of_lt_of_le (half_pos hr) h
  have hβ_pos : 0 < β := by
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at h0
    obtain ⟨r, hr, hball⟩ := h0
    have hm : (-(r / 2)) • n₀ ∈ K := hball (by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, hn₀, mul_one,
        Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hr)]; linarith)
    have h := inner_le_supportFn hKcomp hm (-n₀)
    rw [inner_neg_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hn₀] at h
    linarith [half_pos hr]
  let p : ℝ → EuclideanSpace ℝ (Fin 2) := fun s => α • n₀ + s • e
  let q : ℝ → EuclideanSpace ℝ (Fin 2) := fun s => (-β) • n₀ + s • e
  have hE_line : ∀ x ∈ exposedFace K n₀, ∃ s : ℝ, x = α • n₀ + s • e := fun x hx =>
    ⟨⟪e, x⟫, by dsimp [α]; rw [← hx.2]; exact hdecomp x⟩
  have hE'_line : ∀ x ∈ exposedFace K (-n₀), ∃ s : ℝ, x = (-β) • n₀ + s • e := fun x hx => by
    have h : ⟪n₀, x⟫ = -β := by have := hx.2; rw [inner_neg_left] at this; linarith
    exact ⟨⟪e, x⟫, by rw [← h]; exact hdecomp x⟩
  obtain ⟨a, b, hab, hE_seg, hE_diam⟩ := convex_compact_line_eq_segment
    (exposedFace_isCompact hKcomp n₀) (exposedFace_convex hKconv n₀)
    (exposedFace_nonempty hKcomp hKne n₀) he hE_line
  obtain ⟨a', b', ha'b', hE'_seg, hE'_diam⟩ := convex_compact_line_eq_segment
    (exposedFace_isCompact hKcomp (-n₀)) (exposedFace_convex hKconv (-n₀))
    (exposedFace_nonempty hKcomp hKne (-n₀)) he hE'_line
  rw [hE_diam, hE'_diam]
  by_cases hab_eq : a = b
  · linarith
  have hab_lt : a < b := lt_of_le_of_ne hab hab_eq
  have hp_mem_Icc : ∀ s ∈ Icc a b, p s ∈ exposedFace K n₀ := fun s hs =>
    hE_seg.symm ▸ mem_segment_of_mem_Icc_line (α • n₀) e hab hs
  have hp_nbhd_int : ∀ s ∈ Ioo a b, ∃ δ > 0, ∀ y ∈ Metric.ball (p s) δ, ⟪n₀, y⟫ < α → y ∈ interior K :=
    edge_relint_nbhd_2d h0 hW hn₀ hn₀e hdecomp hab_lt hα_pos hE_seg
  -- Neighbor touching lemma for K
  have htouch : ∀ s ∈ Ioo a b, ∀ u ∈ L₂, u ≠ 0 → p s ∈ (fun x => u + x) '' K →
      ⟪n₀, u⟫ = α + β ∧ ∃ s' ∈ Icc a' b', p s = u + q s' := by
    intro s hs u hu hu0 hmem
    obtain ⟨δ, hδ, hnbhd⟩ := hp_nbhd_int s hs
    have hge_int : ∀ z ∈ (fun x => u + x) '' interior K, α ≤ ⟪n₀, z⟫ := by
      intro z hz
      by_contra hlt; push Not at hlt
      have hconv_u : Convex ℝ ((fun x => u + x) '' K) := convex_translate hKconv u
      have hint_u : interior ((fun x => u + x) '' K) = (fun x => u + x) '' interior K :=
        interior_add_left_image u K
      let M := ‖z - p s‖ + 1
      have hM : 0 < M := by positivity
      let t := min (1 : ℝ) (δ / (2 * M))
      have ht0 : 0 < t := lt_min zero_lt_one (div_pos hδ (by linarith))
      have ht1 : t ≤ 1 := min_le_left _ _
      let y := (1 - t) • p s + t • z
      have hy_u : y ∈ (fun x => u + x) '' interior K := by
        rw [← hint_u]
        exact convex_combo_mem_interior hconv_u hmem (hint_u ▸ hz) ht0 ht1
      have hy_ball : y ∈ Metric.ball (p s) δ := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : y - p s = t • (z - p s) := by dsimp [y]; rw [sub_smul, one_smul, smul_sub]; abel
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
        calc t * ‖z - p s‖ ≤ (δ / (2 * M)) * M :=
              mul_le_mul (min_le_right _ _) (by dsimp [M]; linarith) (norm_nonneg _) (by positivity)
          _ = δ / 2 := by field_simp [hM.ne']
          _ < δ := half_lt_self hδ
      have hy_lt : ⟪n₀, y⟫ < α := by
        have hps : ⟪n₀, p s⟫ = α := (hp_mem_Icc s (Ioo_subset_Icc_self hs)).2
        dsimp [y]; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hps]
        have := mul_pos ht0 (sub_pos.mpr hlt); linarith
      have hy_K : y ∈ interior K := hnbhd y hy_ball hy_lt
      have hd := hdisj 0 L₂.zero_mem u hu hu0.symm
      rw [Set.disjoint_left] at hd
      exact hd ⟨y, hy_K, by simp⟩ hy_u
    have hge_all : ∀ y ∈ (fun x => u + x) '' K, α ≤ ⟪n₀, y⟫ := by
      intro y hy
      have hcl : closure ((fun x => u + x) '' interior K) = (fun x => u + x) '' K := by
        rw [← interior_add_left_image u K]
        exact closure_interior_of_convex (convex_translate hKconv u)
          (hKcomp.image (continuous_const_add u)).isClosed
          ((interior_add_left_image u K).symm ▸ ⟨u + 0, ⟨0, h0, rfl⟩⟩)
      have hsub_cl : closure ((fun x => u + x) '' interior K) ⊆ {z | α ≤ ⟪n₀, z⟫} :=
        closure_minimal hge_int (isClosed_le continuous_const (continuous_const.inner continuous_id))
      exact hsub_cl (hcl.symm ▸ hy)
    obtain ⟨x, hxK, hxEq⟩ := hmem
    dsimp only at hxEq
    have hps_n : ⟪n₀, p s⟫ = α := (hp_mem_Icc s (Ioo_subset_Icc_self hs)).2
    have hmin_ge : α ≤ ⟪n₀, u⟫ - β := by
      obtain ⟨y, hyK, hyEq⟩ := supportFn_attained hKcomp hKne (-n₀)
      have hyn : ⟪n₀, y⟫ = -β := by rw [inner_neg_left] at hyEq; linarith
      have := hge_all (u + y) ⟨y, hyK, rfl⟩
      rw [inner_add_right, hyn] at this; linarith
    have hx_le : -β ≤ ⟪n₀, x⟫ := by
      have := inner_le_supportFn hKcomp hxK (-n₀)
      rw [inner_neg_left] at this; linarith
    have hsum_u : ⟪n₀, u⟫ + ⟪n₀, x⟫ = α := by
      rw [← inner_add_right, hxEq, hps_n]
    have hu_val : ⟪n₀, u⟫ = α + β := by linarith
    have hx_E' : x ∈ exposedFace K (-n₀) := ⟨hxK, by rw [inner_neg_left]; linarith⟩
    rw [hE'_seg] at hx_E'
    obtain ⟨r₁, r₂, hr₁, hr₂, hr12, rfl⟩ := hx_E'
    refine ⟨hu_val, r₁ * a' + r₂ * b', convex_comb_mem_Icc ha'b' hr₁ hr₂ hr12, ?_⟩
    rw [← hxEq]; congr 1
    dsimp [q]
    exact seg_convex_comb ((-β) • n₀) e hr12
  -- Define finite neighbor sets U_near and V_near
  have hU_fin : {u : EuclideanSpace ℝ (Fin 2) | u ∈ L₂ ∧ u ≠ 0 ∧ ⟪n₀, u⟫ = α + β ∧ ‖u‖ ≤ 2 * RK}.Finite := by
    refine (hL₂_fin (2 * RK)).subset fun u hu => ?_
    exact ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact hu.2.2.2, hu.1⟩
  let U_near := hU_fin.toFinset
  have hV_fin : {u : EuclideanSpace ℝ (Fin 2) | u ∈ L₂ ∧ ⟪n₀, v₂ + u⟫ = α - β ∧ ‖v₂ + u‖ ≤ 2 * RK}.Finite := by
    refine (hL₂_fin (2 * RK + ‖v₂‖)).subset fun u hu => ?_
    refine ⟨?_, hu.1⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 : ‖u‖ = ‖(v₂ + u) - v₂‖ := by congr 1; abel
    rw [h1]
    exact le_trans (norm_sub_le _ _) (by linarith [hu.2.2])
  let V_near := hV_fin.toFinset
  -- Define 1D open sets on (a, b) and (a', b')
  let A_u : EuclideanSpace ℝ (Fin 2) → Set ℝ := fun u => Ioo a b ∩ Ioo (a' + ⟪e, u⟫) (b' + ⟪e, u⟫)
  let A'_u : EuclideanSpace ℝ (Fin 2) → Set ℝ := fun u => Ioo a' b' ∩ Ioo (a - ⟪e, u⟫) (b - ⟪e, u⟫)
  let B_ext : Set ℝ := {s ∈ Ioo a b | ∃ δ > 0, ∀ y ∈ Metric.ball (p s) δ, y ∈ U → ⟪n₀, y⟫ ≤ α}
  let B'_ext : Set ℝ := {s' ∈ Ioo a' b' | ∃ δ > 0, ∀ y ∈ Metric.ball (q s') δ, y ∈ U → -β ≤ ⟪n₀, y⟫}
  let B_u : EuclideanSpace ℝ (Fin 2) → Set ℝ := fun u => B_ext ∩ Ioo (⟪e, v₂ + u⟫ - b') (⟪e, v₂ + u⟫ - a')
  let B'_u : EuclideanSpace ℝ (Fin 2) → Set ℝ := fun u => B'_ext ∩ Ioo (⟪e, v₂ + u⟫ - b) (⟪e, v₂ + u⟫ - a)
  have hBext_open : IsOpen B_ext := by
    rw [Metric.isOpen_iff]
    intro s ⟨hs, δ, hδ, hball⟩
    let r := min (δ / 2) (min (s - a) (b - s))
    have hr : 0 < r := lt_min (half_pos hδ) (lt_min (sub_pos.mpr hs.1) (sub_pos.mpr hs.2))
    refine ⟨r, hr, fun s' hs' => ?_⟩
    rw [Metric.mem_ball, Real.dist_eq] at hs'
    have hss' : |s' - s| < min (s - a) (b - s) := lt_of_lt_of_le hs' (min_le_right _ _)
    have hs'_Ioo : s' ∈ Ioo a b :=
      ⟨by linarith [(abs_lt.mp hss').1, min_le_left (s - a) (b - s)],
       by linarith [(abs_lt.mp hss').2, min_le_right (s - a) (b - s)]⟩
    refine ⟨hs'_Ioo, δ / 2, half_pos hδ, fun y hy hyU => hball y ?_ hyU⟩
    rw [Metric.mem_ball] at hy ⊢
    have hdist_p : dist (p s') (p s) = |s' - s| := by
      dsimp [p]; rw [dist_eq_norm, show α • n₀ + s' • e - (α • n₀ + s • e) = (s' - s) • e by
        rw [sub_smul]; abel, norm_smul, he, mul_one, Real.norm_eq_abs]
    have h1 : dist (p s') (p s) < δ / 2 := by
      rw [hdist_p]; exact lt_of_lt_of_le hs' (min_le_left _ _)
    linarith [dist_triangle y (p s') (p s)]
  have hB'ext_open : IsOpen B'_ext := by
    rw [Metric.isOpen_iff]
    intro s ⟨hs, δ, hδ, hball⟩
    let r := min (δ / 2) (min (s - a') (b' - s))
    have hr : 0 < r := lt_min (half_pos hδ) (lt_min (sub_pos.mpr hs.1) (sub_pos.mpr hs.2))
    refine ⟨r, hr, fun s' hs' => ?_⟩
    rw [Metric.mem_ball, Real.dist_eq] at hs'
    have hss' : |s' - s| < min (s - a') (b' - s) := lt_of_lt_of_le hs' (min_le_right _ _)
    have hs'_Ioo : s' ∈ Ioo a' b' :=
      ⟨by linarith [(abs_lt.mp hss').1, min_le_left (s - a') (b' - s)],
       by linarith [(abs_lt.mp hss').2, min_le_right (s - a') (b' - s)]⟩
    refine ⟨hs'_Ioo, δ / 2, half_pos hδ, fun y hy hyU => hball y ?_ hyU⟩
    rw [Metric.mem_ball] at hy ⊢
    have hdist_q : dist (q s') (q s) = |s' - s| := by
      dsimp [q]; rw [dist_eq_norm, show (-β) • n₀ + s' • e - ((-β) • n₀ + s • e) = (s' - s) • e by
        rw [sub_smul]; abel, norm_smul, he, mul_one, Real.norm_eq_abs]
    have h1 : dist (q s') (q s) < δ / 2 := by
      rw [hdist_q]; exact lt_of_lt_of_le hs' (min_le_left _ _)
    linarith [dist_triangle y (q s') (q s)]
  -- Volume equalities: volume (A_u u) = volume (A'_u u) and volume (B_u u) = volume (B'_u u)
  have hvol_A : ∀ u, volume (A_u u) = volume (A'_u u) := by
    intro u
    have hpre : A_u u = (fun s => s + (-⟪e, u⟫)) ⁻¹' A'_u u := by
      ext s
      simp only [A_u, A'_u, mem_inter_iff, mem_Ioo, mem_preimage]
      constructor <;> intro h <;> exact ⟨⟨by linarith [h.2.1], by linarith [h.2.2]⟩,
        ⟨by linarith [h.1.1], by linarith [h.1.2]⟩⟩
    rw [hpre, measure_preimage_add_right]
  have hvol_B : ∀ u ∈ V_near, volume (B_u u) = volume (B'_u u) := by
    intro u huV
    have hu_prop := (Set.Finite.mem_toFinset hV_fin).mp huV
    let c := ⟪e, v₂ + u⟫
    have hpre : B_u u = (fun s => c - s) ⁻¹' B'_u u := by
      ext s
      have hreflect : ∀ t, v₂ + u - p t = q (c - t) := by
        intro t
        have hdecomp_vu := hdecomp (v₂ + u)
        rw [hu_prop.2.1] at hdecomp_vu
        dsimp [p, q, c]
        conv_lhs => rw [hdecomp_vu]
        module
      simp only [B_u, B'_u, B_ext, B'_ext, mem_inter_iff, Set.mem_ofPred_eq, mem_Ioo, mem_preimage]
      constructor
      · rintro ⟨⟨hs, δ, hδ, hball⟩, hlo, hhi⟩
        refine ⟨⟨⟨by linarith, by linarith⟩, δ, hδ, fun y hy hyU => ?_⟩,
          ⟨by linarith [hs.2], by linarith [hs.1]⟩⟩
        have hy' : v₂ + u - y ∈ Metric.ball (p s) δ := by
          rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
          have hsub : v₂ + u - y - p s = -(y - q (c - s)) := by
            rw [← hreflect s]; abel
          rw [hsub, norm_neg]; exact hy
        have hle' := hball (v₂ + u - y) hy' ((hrefl_U u hu_prop.1 y).mp hyU)
        rw [inner_sub_right, hu_prop.2.1] at hle'
        linarith
      · rintro ⟨⟨⟨hlo, hhi⟩, δ, hδ, hball⟩, hs1, hs2⟩
        refine ⟨⟨⟨by linarith, by linarith⟩, δ, hδ, fun y hy hyU => ?_⟩,
          ⟨by linarith, by linarith⟩⟩
        have hy' : v₂ + u - y ∈ Metric.ball (q (c - s)) δ := by
          rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
          have hsub : v₂ + u - y - q (c - s) = -(y - p s) := by
            rw [← hreflect s]; abel
          rw [hsub, norm_neg]; exact hy
        have hge' := hball (v₂ + u - y) hy' ((hrefl_U u hu_prop.1 y).mp hyU)
        rw [inner_sub_right, hu_prop.2.1] at hge'
        linarith
    have hpre2 : (fun s => c - s) ⁻¹' B'_u u = (-1 : ℝ) • ((fun s => s + c) ⁻¹' B'_u u) := by
      ext s
      simp only [mem_preimage, Set.mem_smul_set, neg_smul, one_smul]
      constructor
      · intro hs; exact ⟨-s, by simpa [sub_eq_add_neg, add_comm] using hs, neg_neg s⟩
      · rintro ⟨t, ht, rfl⟩; simpa [sub_eq_add_neg, add_comm] using ht
    rw [hpre, hpre2, Measure.addHaar_smul, measure_preimage_add_right]
    simp
  -- Disjointness on the RHS: A'_u pairwise disjoint, B'_u pairwise disjoint, and A' disjoint B'
  have hA'_disj : (U_near : Set (EuclideanSpace ℝ (Fin 2))).PairwiseDisjoint A'_u := by
    intro u₁ hu₁ u₂ hu₂ hne
    have h1 := (Set.Finite.mem_toFinset hU_fin).mp hu₁
    have h2 := (Set.Finite.mem_toFinset hU_fin).mp hu₂
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro s' hs₁ hs₂
    have hs1_Ioo : s' + ⟪e, u₁⟫ ∈ Ioo a b := ⟨by linarith [hs₁.2.1], by linarith [hs₁.2.2]⟩
    have hs2_Ioo : s' + ⟪e, u₂⟫ ∈ Ioo a b := ⟨by linarith [hs₂.2.1], by linarith [hs₂.2.2]⟩
    obtain ⟨δ₁, hδ₁, hnb₁⟩ := hp_nbhd_int (s' + ⟪e, u₁⟫) hs1_Ioo
    obtain ⟨δ₂, hδ₂, hnb₂⟩ := hp_nbhd_int (s' + ⟪e, u₂⟫) hs2_Ioo
    let t := min δ₁ δ₂ / 2
    have ht : 0 < t := half_pos (lt_min hδ₁ hδ₂)
    have hp_eq : ∀ u, ⟪n₀, u⟫ = α + β → q s' + u = p (s' + ⟪e, u⟫) := by
      intro u hnu
      have hdu := hdecomp u
      rw [hnu] at hdu
      dsimp [p, q]
      conv_lhs => rw [hdu]
      module
    have hy1 : q s' - t • n₀ ∈ (fun x => (-u₁) + x) '' interior K := by
      refine ⟨p (s' + ⟪e, u₁⟫) - t • n₀, hnb₁ _ ?_ ?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, hn₀, mul_one,
          Real.norm_eq_abs, abs_of_pos ht]
        exact lt_of_lt_of_le (half_lt_self (lt_min hδ₁ hδ₂)) (min_le_left _ _)
      · rw [inner_sub_right, (hp_mem_Icc _ (Ioo_subset_Icc_self hs1_Ioo)).2, real_inner_smul_right,
          real_inner_self_eq_norm_sq, hn₀, one_pow, mul_one]; linarith
      · rw [← hp_eq u₁ h1.2.2.1]; abel
    have hy2 : q s' - t • n₀ ∈ (fun x => (-u₂) + x) '' interior K := by
      refine ⟨p (s' + ⟪e, u₂⟫) - t • n₀, hnb₂ _ ?_ ?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, hn₀, mul_one,
          Real.norm_eq_abs, abs_of_pos ht]
        exact lt_of_lt_of_le (half_lt_self (lt_min hδ₁ hδ₂)) (min_le_right _ _)
      · rw [inner_sub_right, (hp_mem_Icc _ (Ioo_subset_Icc_self hs2_Ioo)).2, real_inner_smul_right,
          real_inner_self_eq_norm_sq, hn₀, one_pow, mul_one]; linarith
      · rw [← hp_eq u₂ h2.2.2.1]; abel
    have hd := hdisj (-u₁) (L₂.neg_mem h1.1) (-u₂) (L₂.neg_mem h2.1) (neg_injective.ne hne)
    rw [Set.disjoint_left] at hd
    exact hd hy1 hy2
  have hB'_disj : (V_near : Set (EuclideanSpace ℝ (Fin 2))).PairwiseDisjoint B'_u := by
    intro u₁ hu₁ u₂ hu₂ hne
    have h1 := (Set.Finite.mem_toFinset hV_fin).mp hu₁
    have h2 := (Set.Finite.mem_toFinset hV_fin).mp hu₂
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro s' hs₁ hs₂
    have hs1_Ioo : ⟪e, v₂ + u₁⟫ - s' ∈ Ioo a b := ⟨by linarith [hs₁.2.2], by linarith [hs₁.2.1]⟩
    have hs2_Ioo : ⟪e, v₂ + u₂⟫ - s' ∈ Ioo a b := ⟨by linarith [hs₂.2.2], by linarith [hs₂.2.1]⟩
    obtain ⟨δ₁, hδ₁, hnb₁⟩ := hp_nbhd_int (⟪e, v₂ + u₁⟫ - s') hs1_Ioo
    obtain ⟨δ₂, hδ₂, hnb₂⟩ := hp_nbhd_int (⟪e, v₂ + u₂⟫ - s') hs2_Ioo
    let t := min δ₁ δ₂ / 2
    have ht : 0 < t := half_pos (lt_min hδ₁ hδ₂)
    have hq_eq : ∀ u, ⟪n₀, v₂ + u⟫ = α - β → v₂ + u - q s' = p (⟪e, v₂ + u⟫ - s') := by
      intro u hnu
      have hdu := hdecomp (v₂ + u)
      rw [hnu] at hdu
      dsimp [p, q]
      conv_lhs => rw [hdu]
      module
    -- Wait: -(q s' + t • n₀) + v₂ + u_i = p(⟪e, v₂ + u_i⟫ - s') - t • n₀ ∈ interior K!
    -- So q s' + t • n₀ ∈ (v₂ + u_i) + (-interior K), so (-v₂ - (q s' + t • n₀)) ∈ (-u_i) + interior K!
    let z := -(q s' + t • n₀) + v₂
    have hz1 : z ∈ (fun x => (-u₁) + x) '' interior K := by
      refine ⟨p (⟪e, v₂ + u₁⟫ - s') - t • n₀, hnb₁ _ ?_ ?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, hn₀, mul_one,
          Real.norm_eq_abs, abs_of_pos ht]
        exact lt_of_lt_of_le (half_lt_self (lt_min hδ₁ hδ₂)) (min_le_left _ _)
      · rw [inner_sub_right, (hp_mem_Icc _ (Ioo_subset_Icc_self hs1_Ioo)).2, real_inner_smul_right,
          real_inner_self_eq_norm_sq, hn₀, one_pow, mul_one]; linarith
      · rw [← hq_eq u₁ h1.2.1]; dsimp [z]; abel
    have hz2 : z ∈ (fun x => (-u₂) + x) '' interior K := by
      refine ⟨p (⟪e, v₂ + u₂⟫ - s') - t • n₀, hnb₂ _ ?_ ?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, hn₀, mul_one,
          Real.norm_eq_abs, abs_of_pos ht]
        exact lt_of_lt_of_le (half_lt_self (lt_min hδ₁ hδ₂)) (min_le_right _ _)
      · rw [inner_sub_right, (hp_mem_Icc _ (Ioo_subset_Icc_self hs2_Ioo)).2, real_inner_smul_right,
          real_inner_self_eq_norm_sq, hn₀, one_pow, mul_one]; linarith
      · rw [← hq_eq u₂ h2.2.1]; dsimp [z]; abel
    have hd := hdisj (-u₁) (L₂.neg_mem h1.1) (-u₂) (L₂.neg_mem h2.1) (neg_injective.ne hne)
    rw [Set.disjoint_left] at hd
    exact hd hz1 hz2
  have hAB'_disj : Disjoint (⋃ u ∈ U_near, A'_u u) (⋃ u ∈ V_near, B'_u u) := by
    rw [Set.disjoint_left]
    intro s' hA' hB'
    obtain ⟨u₁, hu₁, hs₁⟩ := Set.mem_iUnion₂.mp hA'
    obtain ⟨u₂, _, hs₂⟩ := Set.mem_iUnion₂.mp hB'
    have h1 := (Set.Finite.mem_toFinset hU_fin).mp hu₁
    obtain ⟨_, δ₂, hδ₂, hball₂⟩ := hs₂.1
    have hs1_Ioo : s' + ⟪e, u₁⟫ ∈ Ioo a b := ⟨by linarith [hs₁.2.1], by linarith [hs₁.2.2]⟩
    obtain ⟨δ₁, hδ₁, hnb₁⟩ := hp_nbhd_int (s' + ⟪e, u₁⟫) hs1_Ioo
    let t := min δ₁ δ₂ / 2
    have ht : 0 < t := half_pos (lt_min hδ₁ hδ₂)
    have hp_eq : q s' + u₁ = p (s' + ⟪e, u₁⟫) := by
      have hdu := hdecomp u₁; rw [h1.2.2.1] at hdu
      dsimp [p, q]
      conv_lhs => rw [hdu]
      rw [add_smul, add_smul, neg_smul]; abel
    have hyU : q s' - t • n₀ ∈ U := by
      refine Set.mem_biUnion (L₂.neg_mem h1.1) ⟨p (s' + ⟪e, u₁⟫) - t • n₀, interior_subset (hnb₁ _ ?_ ?_), ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, hn₀, mul_one,
          Real.norm_eq_abs, abs_of_pos ht]
        exact lt_of_lt_of_le (half_lt_self (lt_min hδ₁ hδ₂)) (min_le_left _ _)
      · rw [inner_sub_right, (hp_mem_Icc _ (Ioo_subset_Icc_self hs1_Ioo)).2, real_inner_smul_right,
          real_inner_self_eq_norm_sq, hn₀, one_pow, mul_one]; linarith
      · rw [← hp_eq]; abel
    have hy_ball : q s' - t • n₀ ∈ Metric.ball (q s') δ₂ := by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, hn₀, mul_one,
        Real.norm_eq_abs, abs_of_pos ht]
      exact lt_of_lt_of_le (half_lt_self (lt_min hδ₁ hδ₂)) (min_le_right _ _)
    have hge := hball₂ (q s' - t • n₀) hy_ball hyU
    have hqn : ⟪n₀, q s'⟫ = -β := by
      dsimp [q]; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hn₀, hn₀e]; ring
    rw [inner_sub_right, hqn, real_inner_smul_right, real_inner_self_eq_norm_sq, hn₀] at hge
    linarith
  -- Covering of Ioo a b up to a finite set of endpoints!
  let Bad : Set ℝ :=
    (⋃ u ∈ U_near, ({a' + ⟪e, u⟫, b' + ⟪e, u⟫} : Set ℝ)) ∪
    (⋃ u ∈ V_near, ({⟪e, v₂ + u⟫ - b', ⟪e, v₂ + u⟫ - a'} : Set ℝ))
  have hBad_fin : Bad.Finite :=
    (U_near.finite_toSet.biUnion fun _ _ => (Set.finite_singleton _).union (Set.finite_singleton _)).union
      (V_near.finite_toSet.biUnion fun _ _ => (Set.finite_singleton _).union (Set.finite_singleton _))
  have hcov_Ioo : Ioo a b ⊆ (⋃ u ∈ U_near, A_u u) ∪ (⋃ u ∈ V_near, B_u u) ∪ Bad := by
    intro s hs
    by_cases hbad : s ∈ Bad
    · exact Or.inr hbad
    by_cases htouch_ex : ∃ u ∈ L₂, u ≠ 0 ∧ p s ∈ (fun x => u + x) '' K
    · obtain ⟨u, huL, hu0, hmem⟩ := htouch_ex
      obtain ⟨hu_n, s', hs'Icc, hEq⟩ := htouch s hs u huL hu0 hmem
      have hu_norm : ‖u‖ ≤ 2 * RK := by
        obtain ⟨x, hxK, hxEq⟩ := hmem
        dsimp only at hxEq
        have h1 : ‖p s‖ ≤ RK := by
          simpa [Metric.mem_closedBall] using hRK (hp_mem_Icc s (Ioo_subset_Icc_self hs)).1
        have h2 : ‖x‖ ≤ RK := by simpa [Metric.mem_closedBall] using hRK hxK
        have huEq : u = p s - x := by rw [← hxEq]; abel
        rw [huEq]; exact le_trans (norm_sub_le _ _) (by linarith)
      have hu_near : u ∈ U_near := (Set.Finite.mem_toFinset hU_fin).mpr ⟨huL, hu0, hu_n, hu_norm⟩
      have hs_eq : s = s' + ⟪e, u⟫ := by
        have h := congrArg (fun z => ⟪e, z⟫) hEq
        dsimp [p, q] at h
        rw [inner_add_right, inner_add_right, inner_add_right, real_inner_smul_right,
          real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_comm n₀ e, hn₀e, real_inner_self_eq_norm_sq, he] at h
        linarith
      have hne_a' : s ≠ a' + ⟪e, u⟫ := fun heq =>
        hbad (Or.inl (Set.mem_biUnion hu_near (Or.inl heq)))
      have hne_b' : s ≠ b' + ⟪e, u⟫ := fun heq =>
        hbad (Or.inl (Set.mem_biUnion hu_near (Or.inr heq)))
      left; left
      refine Set.mem_biUnion hu_near ⟨hs, ⟨?_, ?_⟩⟩
      · exact lt_of_le_of_ne (by linarith [hs'Icc.1]) hne_a'.symm
      · exact lt_of_le_of_ne (by linarith [hs'Icc.2]) hne_b'
    · -- p s ∉ u + K for ALL u ∈ L₂ \ {0}, so p s ∈ B_ext!
      push Not at htouch_ex
      have hps_Bext : s ∈ B_ext := by
        -- Only finitely many u ∈ L₂ have (u + K) ∩ closedBall (p s) 1 ≠ ∅
        have hnear_fin : {u : EuclideanSpace ℝ (Fin 2) | u ∈ L₂ ∧ u ≠ 0 ∧ ‖u‖ ≤ ‖p s‖ + 1 + RK}.Finite :=
          (hL₂_fin (‖p s‖ + 1 + RK)).subset fun u hu =>
            ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact hu.2.2, hu.1⟩
        let F_closed : Set (EuclideanSpace ℝ (Fin 2)) :=
          ⋃ u ∈ hnear_fin.toFinset, (fun x => u + x) '' K
        have hFc : IsClosed F_closed :=
          isClosed_biUnion_finset fun u _ =>
            (hKcomp.image (continuous_const_add u)).isClosed
        have hps_not : p s ∉ F_closed := by
          intro hm
          obtain ⟨u, hu, hmem⟩ := Set.mem_iUnion₂.mp hm
          have hu' := (Set.Finite.mem_toFinset hnear_fin).mp hu
          exact htouch_ex u hu'.1 hu'.2.1 hmem
        obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.isOpen_iff.mp hFc.isOpen_compl (p s) hps_not
        refine ⟨hs, min 1 δ₁, lt_min zero_lt_one hδ₁, fun y hy hyU => ?_⟩
        obtain ⟨u, huL, x, hxK, hEq⟩ := Set.mem_iUnion₂.mp hyU
        dsimp only at hEq; subst hEq
        by_cases hu0 : u = 0
        · subst hu0; simpa using inner_le_supportFn hKcomp hxK n₀
        · exfalso
          have hu_le : ‖u‖ ≤ ‖p s‖ + 1 + RK := by
            have h1 : ‖u + x - p s‖ < 1 :=
              lt_of_lt_of_le (by simpa [Metric.mem_ball, dist_eq_norm] using hy) (min_le_left _ _)
            have h2 : ‖x‖ ≤ RK := by simpa [Metric.mem_closedBall] using hRK hxK
            have hu_eq : u = (u + x - p s) + p s - x := by abel
            rw [hu_eq]
            have := norm_sub_le ((u + x - p s) + p s) x
            have := norm_add_le (u + x - p s) (p s)
            linarith
          have hu_in : u ∈ hnear_fin.toFinset :=
            (Set.Finite.mem_toFinset hnear_fin).mpr ⟨huL, hu0, hu_le⟩
          have hy_in : u + x ∈ F_closed := Set.mem_biUnion hu_in ⟨x, hxK, rfl⟩
          have hy_b1 : u + x ∈ Metric.ball (p s) δ₁ :=
            Metric.ball_subset_ball (min_le_right _ _) hy
          exact hball₁ hy_b1 hy_in
      -- Since p s - t • n₀ ∈ interior K ⊆ U = V for small t > 0, pick u ∈ V_near!
      obtain ⟨δ₀, hδ₀, hnb₀⟩ := hp_nbhd_int s hs
      obtain ⟨_, δB, hδB, hballB⟩ := hps_Bext
      have hseq : ∀ k : ℕ, ∃ u ∈ L₂,
          p s - (min (δ₀ / 2) 1 / ((k : ℝ) + 1)) • n₀ ∈ (fun x => (v₂ + u) + x) '' (-K) := by
        intro k
        let tk := min (δ₀ / 2) 1 / ((k : ℝ) + 1)
        have htk : 0 < tk := by positivity
        have htk_lt : tk < δ₀ := by
          have h1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
          have h2 : tk ≤ min (δ₀ / 2) 1 := div_le_self (by positivity) h1
          exact lt_of_le_of_lt (le_trans h2 (min_le_left _ _)) (half_lt_self hδ₀)
        have hmem_K : p s - tk • n₀ ∈ interior K := hnb₀ _ (by
          rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, hn₀, mul_one,
            Real.norm_eq_abs, abs_of_pos htk]; exact htk_lt) (by
          rw [inner_sub_right, (hp_mem_Icc s (Ioo_subset_Icc_self hs)).2, real_inner_smul_right,
            real_inner_self_eq_norm_sq, hn₀, one_pow, mul_one]; linarith)
        have hmem_U : p s - tk • n₀ ∈ U :=
          Set.mem_biUnion L₂.zero_mem ⟨_, interior_subset hmem_K, by simp⟩
        dsimp [U] at hmem_U; rw [hUV] at hmem_U
        obtain ⟨u, hu, hmem⟩ := Set.mem_iUnion₂.mp hmem_U
        exact ⟨u, hu, hmem⟩
      choose u_seq hu_seq hmem_seq using hseq
      have hfin_seq : Set.Finite {u : EuclideanSpace ℝ (Fin 2) | u ∈ L₂ ∧ ‖u‖ ≤ ‖p s‖ + 1 + RK + ‖v₂‖} :=
        (hL₂_fin _).subset fun u hu => ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact hu.2, hu.1⟩
      have hmem_fin : ∀ k : ℕ, u_seq k ∈ hfin_seq.toFinset := by
        intro k
        rw [Set.Finite.mem_toFinset]
        refine ⟨hu_seq k, ?_⟩
        obtain ⟨y, hyneg, hyEq⟩ := hmem_seq k
        dsimp only at hyEq
        have hyn : ‖y‖ ≤ RK := by
          have : -y ∈ K := Set.mem_neg.mp hyneg
          simpa [Metric.mem_closedBall, norm_neg] using hRK this
        let tk := min (δ₀ / 2) 1 / ((k : ℝ) + 1)
        have htk1 : tk ≤ 1 := le_trans (div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) k]))
          (min_le_right _ _)
        have hu_eq : u_seq k = p s - tk • n₀ - y - v₂ := by rw [← hyEq]; abel
        rw [hu_eq]
        have h1 := norm_sub_le (p s - tk • n₀ - y) v₂
        have h2 := norm_sub_le (p s - tk • n₀) y
        have h3 := norm_sub_le (p s) (tk • n₀)
        have h4 : ‖tk • n₀‖ ≤ 1 := by
          rw [norm_smul, hn₀, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]; exact htk1
        linarith
      let f_idx : ℕ → hfin_seq.toFinset := fun k => ⟨u_seq k, hmem_fin k⟩
      obtain ⟨⟨u, hu_in⟩, hinf_coe⟩ := Finite.exists_infinite_fiber f_idx
      have hinf : (f_idx ⁻¹' {⟨u, hu_in⟩}).Infinite := Set.infinite_coe_iff.mp hinf_coe
      have huL : u ∈ L₂ := ((Set.Finite.mem_toFinset hfin_seq).mp hu_in).1
      -- Since u_seq k = u for infinitely many k and (v₂ + u) + (-K) is closed, p s ∈ (v₂ + u) + (-K)
      have hps_in_V : p s ∈ (fun x => (v₂ + u) + x) '' (-K) := by
        have hcl : IsClosed ((fun x => (v₂ + u) + x) '' (-K)) :=
          (hKcomp.neg.image (continuous_const_add (v₂ + u))).isClosed
        rw [← hcl.closure_eq, Metric.mem_closure_iff]
        intro ε hε
        -- Find k large enough in the infinite fiber!
        have hnat : ∃ k : ℕ, f_idx k = ⟨u, hu_in⟩ ∧ min (δ₀ / 2) 1 / ((k : ℝ) + 1) < ε := by
          by_contra hnone
          push Not at hnone
          obtain ⟨N, hN⟩ := exists_nat_gt (min (δ₀ / 2) 1 / ε)
          have hsub_fin : f_idx ⁻¹' {⟨u, hu_in⟩} ⊆ (Finset.range (N + 1) : Set ℕ) := by
            intro k hk
            rw [Finset.mem_coe, Finset.mem_range]
            by_contra hge; push Not at hge
            have hle' := hnone k hk
            have hk1 : min (δ₀ / 2) 1 / ε < (k : ℝ) + 1 := by
              have : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : N ≤ k)
              linarith
            have hlt' : min (δ₀ / 2) 1 / ((k : ℝ) + 1) < ε := by
              rw [div_lt_iff₀ (by positivity)]
              have := (div_lt_iff₀ hε).mp hk1
              linarith
            linarith
          exact hinf ((Finset.range (N + 1)).finite_toSet.subset hsub_fin)
        obtain ⟨k, hkEq, hklt⟩ := hnat
        have huk : u_seq k = u := congrArg Subtype.val hkEq
        refine ⟨p s - (min (δ₀ / 2) 1 / ((k : ℝ) + 1)) • n₀, huk ▸ hmem_seq k, ?_⟩
        rw [dist_eq_norm, sub_sub_cancel, norm_smul, hn₀, mul_one,
          Real.norm_eq_abs, abs_of_pos (by positivity)]
        exact hklt
      -- Every y ∈ (v₂ + u) + (-K) satisfies ⟪n₀, y⟫ ≤ α (otherwise segment enters ball(p s, δB) ∩ U with > α!)
      have hle_V : ∀ y ∈ (fun x => (v₂ + u) + x) '' (-K), ⟪n₀, y⟫ ≤ α := by
        have hle_int : ∀ z ∈ (fun x => (v₂ + u) + x) '' (-(interior K)), ⟪n₀, z⟫ ≤ α := by
          intro z hz
          by_contra hgt; push Not at hgt
          have hconv_v : Convex ℝ ((fun x => (v₂ + u) + x) '' (-K)) := convex_translate hKconv.neg (v₂ + u)
          have hint_v : interior ((fun x => (v₂ + u) + x) '' (-K)) =
              (fun x => (v₂ + u) + x) '' (-(interior K)) := by
            rw [interior_add_left_image (v₂ + u) (-K), interior_neg_eq]
          let M := ‖z - p s‖ + 1
          have hM : 0 < M := by positivity
          let t := min (1 : ℝ) (δB / (2 * M))
          have ht0 : 0 < t := lt_min zero_lt_one (div_pos hδB (by linarith))
          have ht1 : t ≤ 1 := min_le_left _ _
          let y := (1 - t) • p s + t • z
          have hy_v : y ∈ (fun x => (v₂ + u) + x) '' (-K) :=
            interior_subset (convex_combo_mem_interior hconv_v hps_in_V (hint_v ▸ hz) ht0 ht1)
          have hy_U : y ∈ U := by dsimp [U]; rw [hUV]; exact Set.mem_biUnion huL hy_v
          have hy_ball : y ∈ Metric.ball (p s) δB := by
            rw [Metric.mem_ball, dist_eq_norm]
            have hsub : y - p s = t • (z - p s) := by dsimp [y]; rw [sub_smul, one_smul, smul_sub]; abel
            rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
            calc t * ‖z - p s‖ ≤ (δB / (2 * M)) * M :=
                  mul_le_mul (min_le_right _ _) (by dsimp [M]; linarith) (norm_nonneg _) (by positivity)
              _ = δB / 2 := by field_simp [hM.ne']
              _ < δB := half_lt_self hδB
          have hy_le := hballB y hy_ball hy_U
          have hps_n : ⟪n₀, p s⟫ = α := (hp_mem_Icc s (Ioo_subset_Icc_self hs)).2
          dsimp [y] at hy_le
          rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hps_n] at hy_le
          have := mul_pos ht0 (sub_pos.mpr hgt); linarith
        have hcl : closure ((fun x => (v₂ + u) + x) '' (-(interior K))) =
            (fun x => (v₂ + u) + x) '' (-K) := by
          have hint_v : interior ((fun x => (v₂ + u) + x) '' (-K)) =
              (fun x => (v₂ + u) + x) '' (-(interior K)) := by
            rw [interior_add_left_image (v₂ + u) (-K), interior_neg_eq]
          rw [← hint_v]
          exact closure_interior_of_convex (convex_translate hKconv.neg (v₂ + u))
            (hKcomp.neg.image (continuous_const_add (v₂ + u))).isClosed
            (hint_v ▸ ⟨(v₂ + u) + (-0), ⟨-0, by simpa using h0, rfl⟩⟩)
        intro y hy
        have hsub_cl : closure ((fun x => (v₂ + u) + x) '' (-(interior K))) ⊆ {z | ⟪n₀, z⟫ ≤ α} :=
          closure_minimal hle_int (isClosed_le (continuous_const.inner continuous_id) continuous_const)
        exact hsub_cl (hcl.symm ▸ hy)
      obtain ⟨y, hyneg, hyEq⟩ := hps_in_V
      dsimp only at hyEq
      have hnyK : -y ∈ K := Set.mem_neg.mp hyneg
      have hmax_le : ⟪n₀, v₂ + u⟫ + β ≤ α := by
        obtain ⟨z, hzK, hzEq⟩ := supportFn_attained hKcomp hKne (-n₀)
        have h := hle_V ((v₂ + u) + (-z)) ⟨-z, Set.neg_mem_neg.mpr hzK, rfl⟩
        rw [inner_add_right, inner_neg_right] at h
        rw [inner_neg_left] at hzEq; linarith
      have hps_n : ⟪n₀, p s⟫ = α := (hp_mem_Icc s (Ioo_subset_Icc_self hs)).2
      have hny_ge : -β ≤ ⟪n₀, -y⟫ := by
        have := inner_le_supportFn hKcomp hnyK (-n₀)
        rw [inner_neg_left] at this; linarith
      have hsum_v : ⟪n₀, v₂ + u⟫ - ⟪n₀, -y⟫ = α := by
        rw [inner_neg_right, sub_neg_eq_add, ← inner_add_right, hyEq, hps_n]
      have hvu_n : ⟪n₀, v₂ + u⟫ = α - β := by linarith
      have hny_E' : -y ∈ exposedFace K (-n₀) := ⟨hnyK, by rw [inner_neg_left]; linarith⟩
      rw [hE'_seg] at hny_E'
      obtain ⟨r₁, r₂, hr₁, hr₂, hr12, hny_eq⟩ := hny_E'
      have hvu_norm : ‖v₂ + u‖ ≤ 2 * RK := by
        have h1 : ‖p s‖ ≤ RK := by
          simpa [Metric.mem_closedBall] using hRK (hp_mem_Icc s (Ioo_subset_Icc_self hs)).1
        have h2 : ‖-y‖ ≤ RK := by simpa [Metric.mem_closedBall] using hRK hnyK
        have hvEq : v₂ + u = p s + (-y) := by rw [← hyEq]; abel
        rw [hvEq]; exact le_trans (norm_add_le _ _) (by linarith)
      have hu_vnear : u ∈ V_near := (Set.Finite.mem_toFinset hV_fin).mpr ⟨huL, hvu_n, hvu_norm⟩
      let s' := r₁ * a' + r₂ * b'
      have hs'Icc : s' ∈ Icc a' b' := convex_comb_mem_Icc ha'b' hr₁ hr₂ hr12
      have hny_q : -y = q s' := by
        rw [← hny_eq]; dsimp [q, s']
        exact seg_convex_comb ((-β) • n₀) e hr12
      have hs_eq : s = ⟪e, v₂ + u⟫ - s' := by
        have h1 : p s + (-y) = v₂ + u := by rw [← hyEq]; abel
        have h2 := congrArg (fun z => ⟪e, z⟫) h1
        rw [hny_q] at h2
        dsimp [p, q] at h2
        rw [inner_add_right, inner_add_right, inner_add_right, real_inner_smul_right,
          real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_comm n₀ e, hn₀e, real_inner_self_eq_norm_sq, he] at h2
        linarith
      have hne1 : s ≠ ⟪e, v₂ + u⟫ - b' := fun heq =>
        hbad (Or.inr (Set.mem_biUnion hu_vnear (Or.inl heq)))
      have hne2 : s ≠ ⟪e, v₂ + u⟫ - a' := fun heq =>
        hbad (Or.inr (Set.mem_biUnion hu_vnear (Or.inr heq)))
      left; right
      refine Set.mem_biUnion hu_vnear ⟨⟨hs, δB, hδB, hballB⟩, ⟨?_, ?_⟩⟩
      · exact lt_of_le_of_ne (by linarith [hs'Icc.2]) hne1.symm
      · exact lt_of_le_of_ne (by linarith [hs'Icc.1]) hne2
  -- Final 1D Lebesgue measure comparison!
  have hvol_le : volume (Ioo a b) ≤ volume (Ioo a' b') := by
    have hA'sub : (⋃ u ∈ U_near, A'_u u) ⊆ Ioo a' b' :=
      Set.iUnion₂_subset fun _ _ => Set.inter_subset_left
    have hB'sub : (⋃ u ∈ V_near, B'_u u) ⊆ Ioo a' b' :=
      Set.iUnion₂_subset fun _ _ => Set.inter_subset_left.trans (fun _ h => h.1)
    have hA'meas : ∀ u ∈ U_near, MeasurableSet (A'_u u) := fun u _ =>
      (isOpen_Ioo.inter isOpen_Ioo).measurableSet
    have hB'meas : ∀ u ∈ V_near, MeasurableSet (B'_u u) := fun u _ =>
      (hB'ext_open.inter isOpen_Ioo).measurableSet
    have hA'U_meas : MeasurableSet (⋃ u ∈ U_near, A'_u u) :=
      Finset.measurableSet_biUnion U_near hA'meas
    have hB'U_meas : MeasurableSet (⋃ u ∈ V_near, B'_u u) :=
      Finset.measurableSet_biUnion V_near hB'meas
    calc volume (Ioo a b)
        ≤ volume ((⋃ u ∈ U_near, A_u u) ∪ (⋃ u ∈ V_near, B_u u) ∪ Bad) := measure_mono hcov_Ioo
      _ ≤ volume ((⋃ u ∈ U_near, A_u u) ∪ (⋃ u ∈ V_near, B_u u)) + volume Bad :=
          measure_union_le _ _
      _ = volume ((⋃ u ∈ U_near, A_u u) ∪ (⋃ u ∈ V_near, B_u u)) := by
          rw [hBad_fin.measure_zero volume, add_zero]
      _ ≤ volume (⋃ u ∈ U_near, A_u u) + volume (⋃ u ∈ V_near, B_u u) := measure_union_le _ _
      _ ≤ (∑ u ∈ U_near, volume (A_u u)) + (∑ u ∈ V_near, volume (B_u u)) :=
          add_le_add (measure_biUnion_finset_le U_near A_u) (measure_biUnion_finset_le V_near B_u)
      _ = (∑ u ∈ U_near, volume (A'_u u)) + (∑ u ∈ V_near, volume (B'_u u)) := by
          rw [Finset.sum_congr rfl fun u _ => hvol_A u,
              Finset.sum_congr rfl fun u hu => hvol_B u hu]
      _ = volume (⋃ u ∈ U_near, A'_u u) + volume (⋃ u ∈ V_near, B'_u u) := by
          rw [measure_biUnion_finset hA'_disj hA'meas, measure_biUnion_finset hB'_disj hB'meas]
      _ = volume ((⋃ u ∈ U_near, A'_u u) ∪ (⋃ u ∈ V_near, B'_u u)) :=
          (measure_union hAB'_disj hB'U_meas).symm
      _ ≤ volume (Ioo a' b') := measure_mono (Set.union_subset hA'sub hB'sub)
  rw [Real.volume_Ioo, Real.volume_Ioo] at hvol_le
  exact (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr ha'b')).mp hvol_le

/-- Each 2D facet of a centered centrally-symmetric 3D parallelohedron is centrally symmetric. -/
private lemma parallelohedron_facet_isCentSymm
    {S₀ W : Finset (EuclideanSpace ℝ (Fin 3))}
    {b : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))}
    (hP₀_neg : -(convexHull ℝ (S₀ : Set (EuclideanSpace ℝ (Fin 3)))) =
      convexHull ℝ (S₀ : Set (EuclideanSpace ℝ (Fin 3))))
    (h0_mem : (0 : EuclideanSpace ℝ (Fin 3)) ∈
      interior (convexHull ℝ (S₀ : Set (EuclideanSpace ℝ (Fin 3)))))
    (hP₀_cov : ∀ x, ∃ v ∈ lattice b, x - v ∈ convexHull ℝ (S₀ : Set (EuclideanSpace ℝ (Fin 3))))
    (hP₀_disj : ∀ v ∈ lattice b, ∀ w ∈ lattice b, v ≠ w →
      Disjoint ((fun x => v + x) '' interior (convexHull ℝ (S₀ : Set (EuclideanSpace ℝ (Fin 3)))))
               ((fun x => w + x) '' interior (convexHull ℝ (S₀ : Set (EuclideanSpace ℝ (Fin 3))))))
    (hW : (W : Set (EuclideanSpace ℝ (Fin 3))) =
      (polarBody (convexHull ℝ (S₀ : Set (EuclideanSpace ℝ (Fin 3))))).extremePoints ℝ)
    {w : EuclideanSpace ℝ (Fin 3)} (hwW : w ∈ W) :
    IsCentSymm (exposedFace (convexHull ℝ (S₀ : Set (EuclideanSpace ℝ (Fin 3)))) w) := by
  classical
  set P₀ := convexHull ℝ (S₀ : Set (EuclideanSpace ℝ (Fin 3)))
  have hP₀_comp : IsCompact P₀ := S₀.finite_toSet.isCompact_convexHull ℝ
  have hP₀_conv : Convex ℝ P₀ := convex_convexHull ℝ _
  have hw0 : w ≠ 0 := polar_extreme_ne_zero (by omega) hW hwW
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hFw_sup : supportFn P₀ w = 1 := polar_extreme_supportFn_eq_one (by omega) h0_mem hW hwW
  let F := exposedFace P₀ w
  have hFcomp : IsCompact F := exposedFace_isCompact hP₀_comp w
  have hFconv : Convex ℝ F := exposedFace_convex hP₀_conv w
  -- Neighbor touching lemma in 3D: x ∈ facetRelint W w ∩ (v + P₀) (v ∈ L \ {0}) → ⟪w, v⟫ = 2 ∧ x ∈ v + (-F)
  have htouch3 : ∀ x ∈ facetRelint W w, ∀ v ∈ lattice b, v ≠ 0 →
      x ∈ (fun y => v + y) '' P₀ → ⟪w, v⟫ = 2 ∧ x ∈ (fun y => v + y) '' (-F) := by
    intro x hx v hv hv0 hmem
    obtain ⟨δ, hδ, hnbhd⟩ := facetRelint_nbhd_interior (by omega) h0_mem hW hx
    have hge_int : ∀ z ∈ (fun y => v + y) '' interior P₀, 1 ≤ ⟪w, z⟫ := by
      intro z hz
      by_contra hlt; push Not at hlt
      have hint_v : interior ((fun y => v + y) '' P₀) = (fun y => v + y) '' interior P₀ :=
        interior_add_left_image v P₀
      let M := ‖z - x‖ + 1
      have hM : 0 < M := by positivity
      let t := min (1 : ℝ) (δ / (2 * M))
      have ht0 : 0 < t := lt_min zero_lt_one (div_pos hδ (by linarith))
      have ht1 : t ≤ 1 := min_le_left _ _
      let y := (1 - t) • x + t • z
      have hy_v : y ∈ (fun u => v + u) '' interior P₀ := by
        rw [← hint_v]
        exact convex_combo_mem_interior (convex_translate hP₀_conv v) hmem (hint_v ▸ hz) ht0 ht1
      have hy_ball : y ∈ Metric.ball x δ := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : y - x = t • (z - x) := by dsimp [y]; rw [sub_smul, one_smul, smul_sub]; abel
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
        calc t * ‖z - x‖ ≤ (δ / (2 * M)) * M :=
              mul_le_mul (min_le_right _ _) (by dsimp [M]; linarith) (norm_nonneg _) (by positivity)
          _ = δ / 2 := by field_simp [hM.ne']
          _ < δ := half_lt_self hδ
      have hy_lt : ⟪w, y⟫ < 1 := by
        dsimp [y]; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hx.1]
        have := mul_pos ht0 (sub_pos.mpr hlt); linarith
      have hy_P : y ∈ interior P₀ := hnbhd y hy_ball hy_lt
      have hd := hP₀_disj 0 (Submodule.zero_mem _) v hv hv0.symm
      rw [Set.disjoint_left] at hd
      exact hd ⟨y, hy_P, by simp⟩ hy_v
    have hge_all : ∀ y ∈ (fun u => v + u) '' P₀, 1 ≤ ⟪w, y⟫ := by
      intro y hy
      have hcl : closure ((fun u => v + u) '' interior P₀) = (fun u => v + u) '' P₀ := by
        rw [← interior_add_left_image v P₀]
        exact closure_interior_of_convex (convex_translate hP₀_conv v)
          (hP₀_comp.image (continuous_const_add v)).isClosed
          ((interior_add_left_image v P₀).symm ▸ ⟨v + 0, ⟨0, h0_mem, rfl⟩⟩)
      have hsub_cl : closure ((fun u => v + u) '' interior P₀) ⊆ {z | 1 ≤ ⟪w, z⟫} :=
        closure_minimal hge_int (isClosed_le continuous_const (continuous_const.inner continuous_id))
      exact hsub_cl (hcl.symm ▸ hy)
    obtain ⟨y, hyP₀, hyEq⟩ := hmem
    dsimp only at hyEq
    have hny : -y ∈ P₀ := hP₀_neg ▸ Set.neg_mem_neg.mpr hyP₀
    have hle_ny : ⟪w, -y⟫ ≤ 1 := hFw_sup ▸ inner_le_supportFn hP₀_comp hny w
    have hge_v : 2 ≤ ⟪w, v⟫ := by
      have hxF : x ∈ P₀ := (facetRelint_subset_exposedFace (by omega) h0_mem hW hwW hx).1
      have hnx : -x ∈ P₀ := hP₀_neg ▸ Set.neg_mem_neg.mpr hxF
      have h := hge_all (v + (-x)) ⟨-x, hnx, rfl⟩
      rw [inner_add_right, inner_neg_right, hx.1] at h; linarith
    have hsum : ⟪w, v⟫ - ⟪w, -y⟫ = 1 := by
      rw [inner_neg_right, sub_neg_eq_add, ← inner_add_right, hyEq, hx.1]
    have hwv : ⟪w, v⟫ = 2 := by linarith
    have hnyF : -y ∈ F := ⟨hny, by rw [hFw_sup]; linarith⟩
    exact ⟨hwv, ⟨y, by simpa using hnyF, hyEq⟩⟩
  -- Every x ∈ facetRelint W w is covered by some v + (-F) with v ∈ lattice b, ⟪w, v⟫ = 2
  have hcov_relint : ∀ x ∈ facetRelint W w,
      ∃ v ∈ lattice b, ⟪w, v⟫ = 2 ∧ x ∈ (fun y => v + y) '' (-F) := by
    intro x hx
    obtain ⟨RP, hRP⟩ := hP₀_comp.isBounded.subset_closedBall 0
    have hseq : ∀ k : ℕ, ∃ v ∈ lattice b, v ≠ 0 ∧
        x + (((k : ℝ) + 1)⁻¹) • w ∈ (fun y => v + y) '' P₀ := by
      intro k
      let tk := ((k : ℝ) + 1)⁻¹
      have htk : 0 < tk := by positivity
      obtain ⟨v, hv, hxv⟩ := hP₀_cov (x + tk • w)
      have hv0 : v ≠ 0 := by
        intro h0; subst h0
        have hmem : x + tk • w ∈ P₀ := by simpa using hxv
        have hle := hFw_sup ▸ inner_le_supportFn hP₀_comp hmem w
        rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hx.1] at hle
        have : 0 < tk * ‖w‖ ^ 2 := by positivity
        linarith
      exact ⟨v, hv, hv0, x + tk • w - v, hxv, by dsimp [tk]; abel⟩
    choose v_seq hv_seq hv0_seq hmem_seq using hseq
    have hfin_ball : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (‖x‖ + ‖w‖ + RP) ∩
        (Submodule.span ℤ (Set.range b) : Set (EuclideanSpace ℝ (Fin 3)))).Finite :=
      ZSpan.setFinite_inter b Metric.isBounded_closedBall
    have hmem_fin : ∀ k : ℕ, v_seq k ∈ hfin_ball.toFinset := by
      intro k
      rw [Set.Finite.mem_toFinset]
      refine ⟨?_, hv_seq k⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      obtain ⟨y, hyP₀, hyEq⟩ := hmem_seq k
      dsimp only at hyEq
      have hyn : ‖y‖ ≤ RP := by simpa [Metric.mem_closedBall] using hRP hyP₀
      have hvEq : v_seq k = x + (((k : ℝ) + 1)⁻¹) • w - y := by rw [← hyEq]; abel
      rw [hvEq]
      have h1 := norm_sub_le (x + (((k : ℝ) + 1)⁻¹) • w) y
      have h2 := norm_add_le x ((((k : ℝ) + 1)⁻¹) • w)
      have htk1 : ((k : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
      have h3 : ‖(((k : ℝ) + 1)⁻¹) • w‖ ≤ ‖w‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
        exact mul_le_of_le_one_left (norm_nonneg w) htk1
      linarith
    let f_idx : ℕ → hfin_ball.toFinset := fun k => ⟨v_seq k, hmem_fin k⟩
    obtain ⟨⟨v, hv_in⟩, hinf_coe⟩ := Finite.exists_infinite_fiber f_idx
    have hinf : (f_idx ⁻¹' {⟨v, hv_in⟩}).Infinite := Set.infinite_coe_iff.mp hinf_coe
    have hvL : v ∈ lattice b := ((Set.Finite.mem_toFinset hfin_ball).mp hv_in).2
    have hv0 : v ≠ 0 := by
      obtain ⟨k, hk⟩ := hinf.nonempty
      have : v_seq k = v := congrArg Subtype.val hk
      exact this ▸ hv0_seq k
    have hx_in_vP : x ∈ (fun y => v + y) '' P₀ := by
      have hcl : IsClosed ((fun y => v + y) '' P₀) :=
        (hP₀_comp.image (continuous_const_add v)).isClosed
      rw [← hcl.closure_eq, Metric.mem_closure_iff]
      intro ε hε
      have hnat : ∃ k : ℕ, f_idx k = ⟨v, hv_in⟩ ∧ ((k : ℝ) + 1)⁻¹ * ‖w‖ < ε := by
        by_contra hnone; push Not at hnone
        obtain ⟨N, hN⟩ := exists_nat_gt (‖w‖ / ε)
        have hsub : f_idx ⁻¹' {⟨v, hv_in⟩} ⊆ (Finset.range (N + 1) : Set ℕ) := by
          intro k hk
          rw [Finset.mem_coe, Finset.mem_range]
          by_contra hge; push Not at hge
          have hle := hnone k hk
          have hk1 : ‖w‖ / ε < (k : ℝ) + 1 := by
            have : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : N ≤ k)
            linarith
          have hlt : ((k : ℝ) + 1)⁻¹ * ‖w‖ < ε := by
            rw [← div_eq_inv_mul, div_lt_iff₀ (by positivity)]
            have := (div_lt_iff₀ hε).mp hk1
            linarith
          linarith
        exact hinf ((Finset.range (N + 1)).finite_toSet.subset hsub)
      obtain ⟨k, hkEq, hklt⟩ := hnat
      have hvk : v_seq k = v := congrArg Subtype.val hkEq
      refine ⟨x + (((k : ℝ) + 1)⁻¹) • w, hvk ▸ hmem_seq k, ?_⟩
      rw [dist_eq_norm, show x - (x + (((k : ℝ) + 1)⁻¹) • w) = -((((k : ℝ) + 1)⁻¹) • w) by abel,
        norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact hklt
    obtain ⟨hwv, hxF⟩ := htouch3 x hx v hvL hv0 hx_in_vP
    exact ⟨v, hvL, hwv, hxF⟩
  -- Pick a base point p₀ ∈ facetRelint W w and a vector v₀ ∈ lattice b with ⟪w, v₀⟫ = 2!
  obtain ⟨p₀, hp₀⟩ := facetRelint_nonempty (by omega) h0_mem hW hwW
  obtain ⟨v₀, hv₀L, hv₀_w, _⟩ := hcov_relint p₀ hp₀
  -- Define L₀ = {u ∈ lattice b | ⟪w, u⟫ = 0} and prove U = V
  let L₀ : AddSubgroup (EuclideanSpace ℝ (Fin 3)) :=
    { carrier := {u | u ∈ lattice b ∧ ⟪w, u⟫ = 0}
      zero_mem' := ⟨Submodule.zero_mem _, inner_zero_right w⟩
      add_mem' := fun ha hb => ⟨Submodule.add_mem _ ha.1 hb.1, by rw [inner_add_right, ha.2, hb.2, add_zero]⟩
      neg_mem' := fun ha => ⟨Submodule.neg_mem _ ha.1, by rw [inner_neg_right, ha.2, neg_zero]⟩ }
  let U₃ := ⋃ u ∈ (L₀ : Set (EuclideanSpace ℝ (Fin 3))), (fun y => u + y) '' F
  let V₃ := ⋃ u ∈ (L₀ : Set (EuclideanSpace ℝ (Fin 3))), (fun y => (v₀ + u) + y) '' (-F)
  have hV₃_closed : IsClosed V₃ := by
    rw [← isOpen_compl_iff, Metric.isOpen_iff]
    intro z hz
    obtain ⟨RF, hRF⟩ := hFcomp.isBounded.subset_closedBall 0
    have hfin : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (‖z‖ + 1 + RF + ‖v₀‖) ∩
        (Submodule.span ℤ (Set.range b) : Set (EuclideanSpace ℝ (Fin 3)))).Finite :=
      ZSpan.setFinite_inter b Metric.isBounded_closedBall
    let G := ⋃ u ∈ hfin.toFinset.filter (fun u => u ∈ L₀), (fun y => (v₀ + u) + y) '' (-F)
    have hGc : IsClosed G :=
      isClosed_biUnion_finset fun u _ =>
        (hFcomp.neg.image (continuous_const_add (v₀ + u))).isClosed
    have hz_notG : z ∉ G := fun h => by
      obtain ⟨u, hu, hmem⟩ := Set.mem_iUnion₂.mp h
      exact hz (Set.mem_biUnion (Finset.mem_filter.mp hu).2 hmem)
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hGc.isOpen_compl z hz_notG
    refine ⟨min 1 δ, lt_min zero_lt_one hδ, fun y hy hyV => ?_⟩
    obtain ⟨u, huL₀, x, hxneg, rfl⟩ := Set.mem_iUnion₂.mp hyV
    have hxn : ‖x‖ ≤ RF := by
      have : -x ∈ F := Set.mem_neg.mp hxneg
      simpa [Metric.mem_closedBall, norm_neg] using hRF this
    have hdist1 : ‖(v₀ + u) + x - z‖ < 1 :=
      lt_of_lt_of_le (by simpa [Metric.mem_ball, dist_eq_norm] using hy) (min_le_left _ _)
    have hu_norm : ‖u‖ ≤ ‖z‖ + 1 + RF + ‖v₀‖ := by
      have huEq : u = ((v₀ + u) + x - z) + z - x - v₀ := by abel
      rw [huEq]
      have h1 := norm_sub_le (((v₀ + u) + x - z) + z - x) v₀
      have h2 := norm_sub_le (((v₀ + u) + x - z) + z) x
      have h3 := norm_add_le ((v₀ + u) + x - z) z
      linarith
    have hu_in : u ∈ hfin.toFinset.filter (fun u => u ∈ L₀) :=
      Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset hfin).mpr
        ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact hu_norm, huL₀.1⟩, huL₀⟩
    exact hball (Metric.ball_subset_ball (min_le_right _ _) hy)
      (Set.mem_biUnion hu_in ⟨x, hxneg, rfl⟩)
  have hU₃_sub_V₃ : U₃ ⊆ V₃ := by
    refine Set.iUnion₂_subset fun u huL₀ => ?_
    have hrel_sub : (fun y => u + y) '' facetRelint W w ⊆ V₃ := by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨v, hvL, hvw, y, hyneg, hyEq⟩ := hcov_relint x hx
      have hdiff_L₀ : u + v - v₀ ∈ L₀ :=
        ⟨Submodule.sub_mem _ (Submodule.add_mem _ huL₀.1 hvL) hv₀L,
         by rw [inner_sub_right, inner_add_right, huL₀.2, hvw, hv₀_w]; ring⟩
      refine Set.mem_biUnion hdiff_L₀ ⟨y, hyneg, ?_⟩
      rw [← hyEq]; abel
    have hcl_F : closure ((fun y => u + y) '' facetRelint W w) = (fun y => u + y) '' F := by
      rw [closure_add_left_image u (facetRelint W w),
        closure_facetRelint_eq_exposedFace (by omega) h0_mem hW hwW]
    rw [← hcl_F]
    exact closure_minimal hrel_sub hV₃_closed
  have hU₃_eq_V₃ : U₃ = V₃ := by
    have hrefl_img : (fun z => v₀ - z) '' U₃ = V₃ := by
      ext z
      simp only [U₃, V₃, mem_image, mem_iUnion]
      constructor
      · rintro ⟨_, ⟨u, huL₀, x, hxF, rfl⟩, rfl⟩
        refine ⟨-u, L₀.neg_mem huL₀, -x, Set.neg_mem_neg.mpr hxF, by abel⟩
      · rintro ⟨u, huL₀, x, hxneg, rfl⟩
        refine ⟨(-u) + (-x), ⟨-u, L₀.neg_mem huL₀, -x, Set.mem_neg.mp hxneg, rfl⟩, by abel⟩
    apply Subset.antisymm hU₃_sub_V₃
    intro z hz
    have h1 : v₀ - z ∈ U₃ := by
      rw [← hrefl_img] at hz
      obtain ⟨y, hyU, hyEq⟩ := hz
      dsimp only at hyEq
      have : v₀ - z = y := by rw [← hyEq]; abel
      rwa [this]
    have h2 : v₀ - z ∈ V₃ := hU₃_sub_V₃ h1
    rw [← hrefl_img] at h2
    obtain ⟨y, hyU, hyEq⟩ := h2
    have : z = y := by
      have := congrArg (fun t => v₀ - t) hyEq
      simpa [sub_sub_cancel] using this.symm
    rwa [this]
  -- Transport (F, L₀, v₀) into ℝ² using orthonormal basis with b_w 0 = ‖w‖⁻¹ • w!
  let w₀ := ‖w‖⁻¹ • w
  have hw₀_norm : ‖w₀‖ = 1 := by
    dsimp [w₀]; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hwn.ne']
  obtain ⟨bw, hbw0⟩ := exists_orthonormalBasis_with_first w₀ hw₀_norm
  let ι : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun y => y 0 • bw 1 + y 1 • bw 2
      map_add' := fun x y => by
        simp only [PiLp.add_apply, add_smul]; abel
      map_smul' := fun r x => by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul]
      norm_map' := fun y => by
        have h11 : ⟪bw 1, bw 1⟫ = 1 := by
          rw [real_inner_self_eq_norm_sq, bw.orthonormal.1 1, one_pow]
        have h22 : ⟪bw 2, bw 2⟫ = 1 := by
          rw [real_inner_self_eq_norm_sq, bw.orthonormal.1 2, one_pow]
        have h12 : ⟪bw 1, bw 2⟫ = 0 := bw.orthonormal.2 (by decide)
        have hsq : ‖y 0 • bw 1 + y 1 • bw 2‖ ^ 2 = ‖y‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
          conv_rhs => rw [PiLp.inner_apply, Fin.sum_univ_two]
          simp only [RCLike.inner_apply, conj_trivial, inner_add_left, inner_add_right,
            real_inner_smul_left, real_inner_smul_right, h11, h22, h12, real_inner_comm (bw 1) (bw 2)]
          ring
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }
  have hι_orth : ∀ y : EuclideanSpace ℝ (Fin 2), ⟪w, ι y⟫ = 0 := fun y => by
    have hw_eq : w = ‖w‖ • bw 0 := by
      rw [hbw0]; dsimp [w₀]; rw [smul_smul, mul_inv_cancel₀ hwn.ne', one_smul]
    rw [hw_eq]
    change ⟪‖w‖ • bw 0, y 0 • bw 1 + y 1 • bw 2⟫ = 0
    rw [real_inner_smul_left, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      bw.orthonormal.2 (by decide : (0 : Fin 3) ≠ 1),
      bw.orthonormal.2 (by decide : (0 : Fin 3) ≠ 2)]
    ring
  have hι_surj : ∀ z : EuclideanSpace ℝ (Fin 3), ⟪w, z⟫ = 0 → ∃ y : EuclideanSpace ℝ (Fin 2), ι y = z := by
    intro z hzw
    refine ⟨WithLp.toLp 2 ![⟪bw 1, z⟫, ⟪bw 2, z⟫], ?_⟩
    have h0z : ⟪bw 0, z⟫ = 0 := by
      rw [hbw0]; dsimp [w₀]; rw [real_inner_smul_left, hzw, mul_zero]
    have hsum := bw.sum_repr z
    rw [Fin.sum_univ_three, bw.repr_apply_apply, bw.repr_apply_apply, bw.repr_apply_apply,
      h0z, zero_smul, zero_add] at hsum
    exact hsum
  -- K = ι⁻¹ (F - p₀) is a convexHull of a finset in ℝ² with 0 ∈ interior K!
  have hF_hull : F = convexHull ℝ ((S₀.filter (fun s => ⟪w, s⟫ = 1)) : Set (EuclideanSpace ℝ (Fin 3))) := by
    have hneS₀ : S₀.Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
      have : (0 : EuclideanSpace ℝ (Fin 3)) ∈ P₀ := interior_subset h0_mem
      dsimp [P₀] at this; rw [h, Finset.coe_empty, convexHull_empty] at this; exact this
    have h := exposedFace_convexHull_filter S₀ hneS₀ w
    change F = convexHull ℝ ((S₀.filter (fun s => ⟪w, s⟫ = supportFn P₀ w)) : Set (EuclideanSpace ℝ (Fin 3))) at h
    rwa [hFw_sup] at h
  let SF := S₀.filter (fun s => ⟪w, s⟫ = 1)
  let π_w : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun z => WithLp.toLp 2 ![⟪bw 1, z⟫, ⟪bw 2, z⟫]
      map_add' := fun x y => by ext i; fin_cases i <;> simp [inner_add_right]
      map_smul' := fun r x => by ext i; fin_cases i <;> simp [real_inner_smul_right] }
  have hπ_ι : ∀ y, π_w (ι y) = y := fun y => by
    have h11 : ⟪bw 1, bw 1⟫ = 1 := by rw [real_inner_self_eq_norm_sq, bw.orthonormal.1 1, one_pow]
    have h22 : ⟪bw 2, bw 2⟫ = 1 := by rw [real_inner_self_eq_norm_sq, bw.orthonormal.1 2, one_pow]
    have h12 : ⟪bw 1, bw 2⟫ = 0 := bw.orthonormal.2 (by decide)
    ext i; fin_cases i
    · change ⟪bw 1, y 0 • bw 1 + y 1 • bw 2⟫ = y 0
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, h11, h12]; ring
    · change ⟪bw 2, y 0 • bw 1 + y 1 • bw 2⟫ = y 1
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_comm (bw 1) (bw 2), h12, h22]; ring
  have hι_π : ∀ z, ⟪w, z⟫ = 0 → ι (π_w z) = z := fun z hzw => by
    obtain ⟨y, rfl⟩ := hι_surj z hzw
    rw [hπ_ι]
  let SK : Finset (EuclideanSpace ℝ (Fin 2)) := SF.image (fun s => π_w (s - p₀))
  let K := convexHull ℝ (SK : Set (EuclideanSpace ℝ (Fin 2)))
  have hF_img_K : F = (fun y => p₀ + ι y) '' K := by
    have haff : (fun y => p₀ + ι y) '' K = convexHull ℝ ((fun y => p₀ + ι y) '' (SK : Set (EuclideanSpace ℝ (Fin 2)))) := by
      let Amap : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3) :=
        (AffineMap.const ℝ _ p₀) + ι.toLinearMap.toAffineMap
      have hA : ∀ y, Amap y = p₀ + ι y := fun _ => rfl
      simpa [hA] using Amap.image_convexHull (SK : Set (EuclideanSpace ℝ (Fin 2)))
    rw [haff, hF_hull]
    congr 1
    ext z
    simp only [SK, Finset.coe_image, mem_image, Finset.mem_coe, SF, Finset.mem_filter]
    constructor
    · rintro ⟨hzS₀, hwz⟩
      refine ⟨π_w (z - p₀), ⟨z, ⟨hzS₀, hwz⟩, rfl⟩, ?_⟩
      have h0 : ⟪w, z - p₀⟫ = 0 := by rw [inner_sub_right, hwz, hp₀.1, sub_self]
      rw [hι_π _ h0]; abel
    · rintro ⟨_, ⟨s, ⟨hsS₀, hws⟩, rfl⟩, rfl⟩
      have h0 : ⟪w, s - p₀⟫ = 0 := by rw [inner_sub_right, hws, hp₀.1, sub_self]
      rw [hι_π _ h0]
      exact ⟨by simpa using hsS₀, by simpa using hws⟩
  have hK_mem : ∀ y, y ∈ K ↔ p₀ + ι y ∈ F := fun y => by
    rw [hF_img_K]
    constructor
    · exact fun hy => ⟨y, hy, rfl⟩
    · rintro ⟨y', hy', hEq⟩
      have : y' = y := ι.injective (add_left_cancel hEq)
      rwa [← this]
  -- 0 ∈ interior K (since p₀ ∈ facetRelint W w)
  have h0_K : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior K := by
    have hall : ∀ w' ∈ W.erase w, ∀ᶠ y : EuclideanSpace ℝ (Fin 2) in 𝓝 0, ⟪w', p₀ + ι y⟫ < 1 := by
      intro w' hw'
      have hne : w' ≠ w := (Finset.mem_erase.mp hw').1
      have hw'W : w' ∈ W := (Finset.mem_erase.mp hw').2
      have hcont : Continuous (fun y => ⟪w', p₀ + ι y⟫) :=
        continuous_const.inner (continuous_const.add ι.continuous)
      exact hcont.continuousAt.eventually_mem (Iio_mem_nhds (by simpa using hp₀.2 w' hw'W hne))
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp ((Filter.eventually_all_finset _).mpr hall)
    refine mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨δ, hδ, fun y hy => ?_⟩)
    rw [hK_mem]
    refine facetRelint_subset_exposedFace (by omega) h0_mem hW hwW ⟨?_, ?_⟩
    · rw [inner_add_right, hp₀.1, hι_orth, add_zero]
    · intro w' hw' hne
      exact hball hy w' (Finset.mem_erase.mpr ⟨hne, hw'⟩)
  -- Every y ∈ interior K maps to facetRelint W w!
  have hint_K_relint : ∀ y ∈ interior K, p₀ + ι y ∈ facetRelint W w := by
    intro y hy
    have hyF : p₀ + ι y ∈ F := (hK_mem y).mp (interior_subset hy)
    refine ⟨hFw_sup ▸ hyF.2, fun w' hw' hne => ?_⟩
    have hle := (mem_iff_forall_polar_extreme h0_mem hW _).mp hyF.1 w' hw'
    refine lt_of_le_of_ne hle fun heq => ?_
    have hπw'_ne : π_w w' ≠ 0 := by
      intro h0
      have hw'_col : w' = ⟪bw 0, w'⟫ • bw 0 := by
        have hsum := bw.sum_repr w'
        rw [Fin.sum_univ_three, bw.repr_apply_apply, bw.repr_apply_apply, bw.repr_apply_apply] at hsum
        have h1 : ⟪bw 1, w'⟫ = 0 := by simpa [π_w] using congrArg (fun z => z 0) h0
        have h2 : ⟪bw 2, w'⟫ = 0 := by simpa [π_w] using congrArg (fun z => z 1) h0
        rw [h1, h2, zero_smul, zero_smul, add_zero, add_zero] at hsum
        exact hsum.symm
      have hw'_mul : ∃ r : ℝ, w' = r • w := by
        refine ⟨⟪bw 0, w'⟫ * ‖w‖⁻¹, ?_⟩
        calc w' = ⟪bw 0, w'⟫ • bw 0 := hw'_col
          _ = ⟪bw 0, w'⟫ • (‖w‖⁻¹ • w) := by rw [hbw0]
          _ = (⟪bw 0, w'⟫ * ‖w‖⁻¹) • w := by rw [smul_smul]
      obtain ⟨r, rfl⟩ := hw'_mul
      have hr1 : r = 1 := by
        have hwy : ⟪w, p₀ + ι y⟫ = 1 := hFw_sup ▸ hyF.2
        rw [real_inner_smul_left, hwy, mul_one] at heq; exact heq
      exact hne (by rw [hr1, one_smul])
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hy
    obtain ⟨δ, hδ, hball⟩ := hy
    have hpn : 0 < ‖π_w w'‖ := norm_pos_iff.mpr hπw'_ne
    let y' := y + ((δ / 2) / ‖π_w w'‖) • π_w w'
    have hy'K : y' ∈ K := hball (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos (half_pos hδ) hpn), div_mul_cancel₀ _ hpn.ne']; linarith)
    have hle' := (mem_iff_forall_polar_extreme h0_mem hW _).mp ((hK_mem y').mp hy'K).1 w' hw'
    have hinner_ι : ⟪w', ι (π_w w')⟫ = ‖π_w w'‖ ^ 2 := by
      have h1 : ⟪w', ι (π_w w')⟫ = ⟪bw 1, w'⟫ ^ 2 + ⟪bw 2, w'⟫ ^ 2 := by
        change ⟪w', ⟪bw 1, w'⟫ • bw 1 + ⟪bw 2, w'⟫ • bw 2⟫ = _
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_comm w' (bw 1), real_inner_comm w' (bw 2)]; ring
      have h2 : ‖π_w w'‖ ^ 2 = ⟪bw 1, w'⟫ ^ 2 + ⟪bw 2, w'⟫ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
        simp only [π_w, RCLike.inner_apply, conj_trivial, LinearMap.coe_mk, AddHom.coe_mk,
          Matrix.cons_val_zero, Matrix.cons_val_one]; ring
      rw [h1, h2]
    dsimp [y'] at hle'
    rw [map_add, map_smul, ← add_assoc, inner_add_right, real_inner_smul_right, heq, hinner_ι] at hle'
    have : 0 < (δ / 2) / ‖π_w w'‖ * ‖π_w w'‖ ^ 2 := by positivity
    linarith
  -- Define L₂ and v₂ in ℝ²
  let L₂ : AddSubgroup (EuclideanSpace ℝ (Fin 2)) :=
    { carrier := {u | ι u ∈ L₀}
      zero_mem' := by simp [L₀.zero_mem]
      add_mem' := fun ha hb => by simpa [map_add] using L₀.add_mem ha hb
      neg_mem' := fun ha => by simpa [map_neg] using L₀.neg_mem ha }
  have hL₂_fin : ∀ R : ℝ, (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R ∩ (L₂ : Set (EuclideanSpace ℝ (Fin 2)))).Finite := by
    intro R
    have hfin3 : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R ∩
        (Submodule.span ℤ (Set.range b) : Set (EuclideanSpace ℝ (Fin 3)))).Finite :=
      ZSpan.setFinite_inter b Metric.isBounded_closedBall
    refine (hfin3.preimage (ι.injective.injOn)).subset fun u hu => ?_
    refine ⟨?_, hu.2.1⟩
    rw [Metric.mem_closedBall, dist_zero_right, ι.norm_map]
    simpa [Metric.mem_closedBall, dist_zero_right] using hu.1
  obtain ⟨v₂, hv₂⟩ := hι_surj (v₀ - (2 : ℝ) • p₀) (by
    rw [inner_sub_right, real_inner_smul_right, hv₀_w, hp₀.1]; ring)
  have hdisj₂ : ∀ u₁ ∈ L₂, ∀ u₂ ∈ L₂, u₁ ≠ u₂ →
      Disjoint ((fun x => u₁ + x) '' interior K) ((fun x => u₂ + x) '' interior K) := by
    intro u₁ hu₁ u₂ hu₂ hne
    rw [Set.disjoint_left]
    rintro y ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, hEq⟩
    dsimp only at hEq
    have hr1 := hint_K_relint y₁ hy₁
    have hr2 := hint_K_relint y₂ hy₂
    obtain ⟨δ₁, hδ₁, hnb₁⟩ := facetRelint_nbhd_interior (by omega) h0_mem hW hr1
    obtain ⟨δ₂, hδ₂, hnb₂⟩ := facetRelint_nbhd_interior (by omega) h0_mem hW hr2
    let t := min δ₁ δ₂ / (2 * ‖w‖)
    have ht : 0 < t := div_pos (lt_min hδ₁ hδ₂) (by positivity)
    have hz1 : p₀ + ι y₁ - t • w ∈ interior P₀ := hnb₁ _ (by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_eq_abs, abs_of_pos ht]
      dsimp [t]; rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hwn.ne']
      exact lt_of_lt_of_le (half_lt_self (lt_min hδ₁ hδ₂)) (min_le_left _ _)) (by
      rw [inner_sub_right, hr1.1, real_inner_smul_right, real_inner_self_eq_norm_sq]
      have : 0 < t * ‖w‖ ^ 2 := by positivity
      linarith)
    have hz2 : p₀ + ι y₂ - t • w ∈ interior P₀ := hnb₂ _ (by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_eq_abs, abs_of_pos ht]
      dsimp [t]; rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hwn.ne']
      exact lt_of_lt_of_le (half_lt_self (lt_min hδ₁ hδ₂)) (min_le_right _ _)) (by
      rw [inner_sub_right, hr2.1, real_inner_smul_right, real_inner_self_eq_norm_sq]
      have : 0 < t * ‖w‖ ^ 2 := by positivity
      linarith)
    have hd := hP₀_disj (ι u₁) hu₁.1 (ι u₂) hu₂.1 (fun h => hne (ι.injective h))
    rw [Set.disjoint_left] at hd
    refine hd ⟨_, hz1, rfl⟩ ⟨_, hz2, ?_⟩
    have hιEq : ι u₂ + ι y₂ = ι u₁ + ι y₁ := by
      rw [← map_add, ← map_add, hEq]
    calc ι u₂ + (p₀ + ι y₂ - t • w) = p₀ + (ι u₂ + ι y₂) - t • w := by abel
      _ = p₀ + (ι u₁ + ι y₁) - t • w := by rw [hιEq]
      _ = ι u₁ + (p₀ + ι y₁ - t • w) := by abel
  have hUV₂ : (⋃ u ∈ (L₂ : Set (EuclideanSpace ℝ (Fin 2))), (fun x => u + x) '' K) =
      (⋃ u ∈ (L₂ : Set (EuclideanSpace ℝ (Fin 2))), (fun x => (v₂ + u) + x) '' (-K)) := by
    ext y
    have h1 : (y ∈ ⋃ u ∈ (L₂ : Set (EuclideanSpace ℝ (Fin 2))), (fun x => u + x) '' K) ↔ p₀ + ι y ∈ U₃ := by
      simp only [U₃, mem_iUnion, mem_image]
      constructor
      · rintro ⟨u, huL₂, x, hxK, rfl⟩
        exact ⟨ι u, huL₂, p₀ + ι x, (hK_mem x).mp hxK, by rw [map_add]; abel⟩
      · rintro ⟨u, huL₀, x, hxF, hEq⟩
        obtain ⟨u', rfl⟩ := hι_surj u huL₀.2
        rw [hF_img_K] at hxF
        obtain ⟨x', hx'K, rfl⟩ := hxF
        have hyEq : u' + x' = y := ι.injective (by
          have : p₀ + ι (u' + x') = p₀ + ι y := by
            rw [map_add]
            calc p₀ + (ι u' + ι x') = ι u' + (p₀ + ι x') := by abel
              _ = p₀ + ι y := hEq
          exact add_left_cancel this)
        exact ⟨u', huL₀, x', hx'K, hyEq⟩
    have h2 : (y ∈ ⋃ u ∈ (L₂ : Set (EuclideanSpace ℝ (Fin 2))), (fun x => (v₂ + u) + x) '' (-K)) ↔ p₀ + ι y ∈ V₃ := by
      simp only [V₃, mem_iUnion, mem_image, Set.mem_neg]
      constructor
      · rintro ⟨u, huL₂, x, hxK, rfl⟩
        refine ⟨ι u, huL₂, -(p₀ + ι (-x)), by simpa using (hK_mem (-x)).mp hxK, ?_⟩
        rw [map_add, map_add, hv₂, map_neg, two_smul]; abel
      · rintro ⟨u, huL₀, x, hxF, hEq⟩
        obtain ⟨u', rfl⟩ := hι_surj u huL₀.2
        have hnx : -x ∈ F := hxF
        rw [hF_img_K] at hnx
        obtain ⟨x', hx'K, hx'Eq⟩ := hnx
        have hyEq : v₂ + u' + (-x') = y := ι.injective (by
          have hxEq : x = -(p₀ + ι x') := by
            have h := congrArg Neg.neg hx'Eq
            simpa using h.symm
          have : p₀ + ι (v₂ + u' + (-x')) = p₀ + ι y := by
            rw [map_add, map_add, hv₂, map_neg, ← hEq, hxEq, two_smul]; abel
          exact add_left_cancel this)
        exact ⟨u', huL₀, -x', by simpa using hx'K, hyEq⟩
    rw [h1, h2, hU₃_eq_V₃]
  have hK_diam := periodic_union_eq_opp_diam_2d h0_K L₂ hL₂_fin v₂ hdisj₂ hUV₂
  have hSK_ne : SK.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
    have : (0 : EuclideanSpace ℝ (Fin 2)) ∈ K := interior_subset h0_K
    dsimp [K] at this; rw [h, Finset.coe_empty, convexHull_empty] at this; exact this
  have hK_ext_fin : (K.extremePoints ℝ).Finite :=
    SK.finite_toSet.subset (extremePoints_convexHull_subset_finset SK)
  have hK_symm : IsCentSymm K :=
    centSymm_of_eq_opp_diam_2d hK_ext_fin.toFinset.card SK hSK_ne ⟨hK_ext_fin, le_rfl⟩ hK_diam
  change IsCentSymm F
  rw [hF_img_K]
  have hF_img2 : (fun y => p₀ + ι y) '' K = (fun z => p₀ + z) '' (ι '' K) := by
    ext z; simp only [mem_image]
    exact ⟨fun ⟨y, hy, h⟩ => ⟨ι y, ⟨y, hy, rfl⟩, h⟩, fun ⟨_, ⟨y, hy, rfl⟩, h⟩ => ⟨y, hy, h⟩⟩
  rw [hF_img2]
  exact isCentSymm_vadd (isCentSymm_linearIsometry_image ι hK_symm) p₀

/-- Every exposed face of a 3D parallelohedron is centrally symmetric! -/
private lemma parallelohedron_exposedFace_isCentSymm
    {P : Set (EuclideanSpace ℝ (Fin 3))} (hP : IsParallelohedron P) :
    ∀ v : EuclideanSpace ℝ (Fin 3), IsCentSymm (exposedFace P v) := by
  classical
  have hPsymm : IsCentSymm P := parallelohedron_isCentSymm hP
  obtain ⟨cP, hcP⟩ := hPsymm
  obtain ⟨⟨S, rfl⟩, hint, b, hcov, hdisj⟩ := hP
  set P := convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 3)))
  have hcomp : IsCompact P := S.finite_toSet.isCompact_convexHull ℝ
  have hconv : Convex ℝ P := convex_convexHull ℝ _
  -- Translate P by -cP so that -P₀ = P₀ and 0 ∈ interior P₀!
  let S₀ := S.image (fun x => -cP + x)
  have hP₀_eq : convexHull ℝ (S₀ : Set (EuclideanSpace ℝ (Fin 3))) = (fun x => -cP + x) '' P := by
    dsimp [S₀, P]
    rw [Finset.coe_image]
    exact ((AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin 3)) (-cP)).toAffineMap.image_convexHull _).symm
  set P₀ := convexHull ℝ (S₀ : Set (EuclideanSpace ℝ (Fin 3)))
  have hP₀_comp : IsCompact P₀ := S₀.finite_toSet.isCompact_convexHull ℝ
  have hP₀_conv : Convex ℝ P₀ := convex_convexHull ℝ _
  have hP₀_neg : -P₀ = P₀ := by
    ext x
    simp only [Set.mem_neg, hP₀_eq, mem_image]
    constructor
    · rintro ⟨y, hy, hEq⟩
      refine ⟨(2 : ℝ) • cP - y, (hcP y).mp hy, ?_⟩
      have hx : x = -(-cP + y) := by
        have h := congrArg Neg.neg hEq
        simpa using h.symm
      rw [hx, two_smul]; abel
    · rintro ⟨y, hy, rfl⟩
      refine ⟨(2 : ℝ) • cP - y, (hcP y).mp hy, ?_⟩
      rw [two_smul]; abel
  have hP₀_int_eq : interior P₀ = (fun x => -cP + x) '' interior P := by
    rw [hP₀_eq]; exact interior_add_left_image (-cP) P
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior P₀ := by
    obtain ⟨y, hy⟩ := hint
    have hy' : -cP + y ∈ interior P₀ := hP₀_int_eq ▸ ⟨y, hy, rfl⟩
    have hny' : -(-cP + y) ∈ interior P₀ := by
      rw [← hP₀_neg, interior_neg_eq]
      exact Set.neg_mem_neg.mpr hy'
    have hmid := hP₀_conv.interior hy' hny' (a := (2⁻¹ : ℝ)) (b := (2⁻¹ : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
    simpa [smul_neg] using hmid
  have hP₀_cov : ∀ x, ∃ v ∈ lattice b, x - v ∈ P₀ := fun x => by
    obtain ⟨v, hv, hxv⟩ := hcov (x + cP)
    exact ⟨v, hv, hP₀_eq ▸ ⟨x + cP - v, hxv, by abel⟩⟩
  have hP₀_disj : ∀ v ∈ lattice b, ∀ w ∈ lattice b, v ≠ w →
      Disjoint ((fun x => v + x) '' interior P₀) ((fun x => w + x) '' interior P₀) := by
    intro v hv w hw hvw
    rw [Set.disjoint_left]
    rintro z ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, hEq⟩
    rw [hP₀_int_eq] at hy₁ hy₂
    obtain ⟨a₁, ha₁, rfl⟩ := hy₁
    obtain ⟨a₂, ha₂, rfl⟩ := hy₂
    have hdis := hdisj v hv w hw hvw
    rw [Set.disjoint_left] at hdis
    refine hdis ⟨a₁, ha₁, rfl⟩ ⟨a₂, ha₂, ?_⟩
    have h := congrArg (· + cP) hEq
    have h1 : w + (-cP + a₂) + cP = w + a₂ := by abel
    have h2 : v + (-cP + a₁) + cP = v + a₁ := by abel
    rw [h1, h2] at h; exact h
  have hWfin := polarBody_extremePoints_finite S₀
  let W := hWfin.toFinset
  have hW : (W : Set (EuclideanSpace ℝ (Fin 3))) = (polarBody P₀).extremePoints ℝ := hWfin.coe_toFinset
  have hfacet_symm : ∀ w ∈ W, IsCentSymm (exposedFace P₀ w) := fun _ hwW =>
    parallelohedron_facet_isCentSymm hP₀_neg h0_mem hP₀_cov hP₀_disj hW hwW
  -- Now prove EVERY exposed face of P₀ is centrally symmetric!
  have hall₀ : ∀ v : EuclideanSpace ℝ (Fin 3), IsCentSymm (exposedFace P₀ v) := by
    intro v
    by_cases hv0 : v = 0
    · subst hv0
      have hsup0 : supportFn P₀ 0 = 0 := by
        apply le_antisymm
        · exact (supportFn_le_iff hP₀_comp ⟨0, interior_subset h0_mem⟩ 0 0).mpr fun _ _ => by simp
        · simpa using inner_le_supportFn hP₀_comp (interior_subset h0_mem) 0
      have hEq : exposedFace P₀ 0 = P₀ := by
        ext x; simp [exposedFace, hsup0]
      rw [hEq]
      exact ⟨0, fun x => by simp only [smul_zero, zero_sub]; rw [← Set.mem_neg, hP₀_neg]⟩
    · let F := exposedFace P₀ v
      have hFcomp : IsCompact F := exposedFace_isCompact hP₀_comp v
      have hFconv : Convex ℝ F := exposedFace_convex hP₀_conv v
      have hFne : F.Nonempty := exposedFace_nonempty hP₀_comp ⟨0, interior_subset h0_mem⟩ v
      have hα_pos : 0 < supportFn P₀ v := by
        rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at h0_mem
        obtain ⟨r, hr, hball⟩ := h0_mem
        have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
        have hm : ((r / 2) / ‖v‖) • v ∈ P₀ := hball (by
          rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_of_pos (div_pos (half_pos hr) hvn), div_mul_cancel₀ _ hvn.ne']; linarith)
        have h := inner_le_supportFn hP₀_comp hm v
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq] at h
        have : 0 < (r / 2) / ‖v‖ * ‖v‖ ^ 2 := by positivity
        exact lt_of_lt_of_le this h
      by_cases hspan : Submodule.span ℝ F = ⊤
      · -- Then (supportFn P₀ v)⁻¹ • v ∈ W, so F is a 2D facet!
        let w := (supportFn P₀ v)⁻¹ • v
        have hwW : w ∈ W := by
          rw [← Finset.mem_coe, hW, mem_extremePoints_iff_forall_segment]
          refine ⟨fun x hx => ?_, fun w₁ hw₁ w₂ hw₂ hseg => ?_⟩
          · dsimp [w]; rw [real_inner_smul_left, ← div_eq_inv_mul, div_le_one hα_pos]
            exact inner_le_supportFn hP₀_comp hx v
          · obtain ⟨r₁, r₂, hr₁, hr₂, hr12, hEq⟩ := hseg
            by_cases hr₁0 : r₁ = 0
            · subst hr₁0
              have hr₂1 : r₂ = 1 := by linarith
              subst hr₂1
              exact Or.inr (by simpa using hEq)
            · by_cases hr₂0 : r₂ = 0
              · subst hr₂0
                have hr₁1 : r₁ = 1 := by linarith
                subst hr₁1
                exact Or.inl (by simpa using hEq)
              · left
                have hr₁p : 0 < r₁ := lt_of_le_of_ne hr₁ (Ne.symm hr₁0)
                have hr₂p : 0 < r₂ := lt_of_le_of_ne hr₂ (Ne.symm hr₂0)
                apply sub_eq_zero.mp
                apply inner_zero_of_spanning' hspan
                intro x hxF
                have hwx : ⟪w, x⟫ = 1 := by
                  dsimp [w]; rw [real_inner_smul_left, hxF.2, inv_mul_cancel₀ hα_pos.ne']
                have h1 := hw₁ x hxF.1
                have h2 := hw₂ x hxF.1
                have hsum : r₁ * ⟪w₁, x⟫ + r₂ * ⟪w₂, x⟫ = 1 := by
                  rw [← hwx, ← hEq, inner_add_left, real_inner_smul_left, real_inner_smul_left]
                have hw₁x := (eq_of_convex_comb_eq_max h1 h2 hr₁p hr₂p hr12 hsum).1
                rw [inner_sub_left, hwx, hw₁x, sub_self]
        have hFeq : F = exposedFace P₀ w := by
          ext x
          have hsupw : supportFn P₀ w = 1 := polar_extreme_supportFn_eq_one (by omega) h0_mem hW hwW
          simp only [F, exposedFace, Set.mem_ofPred_eq, hsupw, w, real_inner_smul_left]
          constructor
          · rintro ⟨hx, hEq⟩; exact ⟨hx, by rw [hEq, inv_mul_cancel₀ hα_pos.ne']⟩
          · rintro ⟨hx, hEq⟩
            exact ⟨hx, by
              have := congrArg (supportFn P₀ v * ·) hEq
              rwa [← mul_assoc, mul_inv_cancel₀ hα_pos.ne', one_mul, mul_one] at this⟩
        change IsCentSymm F
        rw [hFeq]
        exact hfacet_symm w hwW
      · -- Submodule.span ℝ F ≠ ⊤, and F ⊆ {x | ⟪v, x⟫ = α}, so F lies in a 1D line, hence is a segment!
        have horth : (Submodule.span ℝ F)ᗮ ≠ ⊥ := mt Submodule.orthogonal_eq_bot_iff.mp hspan
        obtain ⟨z, hz, hz0⟩ := ((Submodule.span ℝ F)ᗮ.ne_bot_iff).mp horth
        have hzF : ∀ x ∈ F, ⟪z, x⟫ = 0 := fun x hx =>
          (Submodule.mem_orthogonal' _ _).mp hz x (Submodule.subset_span hx)
        obtain ⟨x₀, hx₀⟩ := hFne
        -- v and z are linearly independent since ⟪v, x₀⟫ = α > 0 and ⟪z, x₀⟫ = 0
        have hv_orth_z_dim : ∃ e : EuclideanSpace ℝ (Fin 3), ‖e‖ = 1 ∧ ⟪v, e⟫ = 0 ∧ ⟪z, e⟫ = 0 ∧
            ∀ y : EuclideanSpace ℝ (Fin 3), ⟪v, y⟫ = 0 → ⟪z, y⟫ = 0 → ∃ t : ℝ, y = t • e := by
          have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
          let v₁ := ‖v‖⁻¹ • v
          have hv₁ : ‖v₁‖ = 1 := by
            dsimp [v₁]; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvn.ne']
          obtain ⟨bv, hbv0⟩ := exists_orthonormalBasis_with_first v₁ hv₁
          -- Project z onto span {bv 1, bv 2}; it is nonzero since z is not parallel to v!
          let z' := ⟪bv 1, z⟫ • bv 1 + ⟪bv 2, z⟫ • bv 2
          have hz'0 : z' ≠ 0 := by
            intro h0
            have h1 : ⟪bv 1, z⟫ = 0 := by
              have := congrArg (fun u => ⟪bv 1, u⟫) h0
              simpa [z', inner_add_right, real_inner_smul_right,
                real_inner_self_eq_norm_sq, bv.orthonormal.1 1,
                bv.orthonormal.2 (by decide : (1 : Fin 3) ≠ 2)] using this
            have h2 : ⟪bv 2, z⟫ = 0 := by
              have := congrArg (fun u => ⟪bv 2, u⟫) h0
              simpa [z', inner_add_right, real_inner_smul_right,
                real_inner_self_eq_norm_sq, bv.orthonormal.1 2,
                bv.orthonormal.2 (by decide : (2 : Fin 3) ≠ 1)] using this
            have hz_col : z = ⟪bv 0, z⟫ • bv 0 := by
              have hsum := bv.sum_repr z
              rw [Fin.sum_univ_three, bv.repr_apply_apply, bv.repr_apply_apply, bv.repr_apply_apply,
                h1, h2, zero_smul, zero_smul, add_zero, add_zero] at hsum
              exact hsum.symm
            have hzx₀ : ⟪bv 0, z⟫ * (‖v‖⁻¹ * supportFn P₀ v) = 0 := by
              calc ⟪bv 0, z⟫ * (‖v‖⁻¹ * supportFn P₀ v)
                  = ⟪bv 0, z⟫ * (‖v‖⁻¹ * ⟪v, x₀⟫) := by rw [hx₀.2]
                _ = ⟪⟪bv 0, z⟫ • (‖v‖⁻¹ • v), x₀⟫ := by
                    rw [real_inner_smul_left, real_inner_smul_left]
                _ = ⟪⟪bv 0, z⟫ • bv 0, x₀⟫ := by rw [hbv0]
                _ = ⟪z, x₀⟫ := by rw [← hz_col]
                _ = 0 := hzF x₀ hx₀
            have h0c : ⟪bv 0, z⟫ = 0 := by
              rcases mul_eq_zero.mp hzx₀ with h | h
              · exact h
              · exact absurd h (mul_ne_zero (inv_ne_zero hvn.ne') hα_pos.ne')
            apply hz0; rw [hz_col, h0c, zero_smul]
          let e0 := (-⟪bv 2, z⟫) • bv 1 + ⟪bv 1, z⟫ • bv 2
          have he0_norm_sq : ‖e0‖ ^ 2 = ‖z'‖ ^ 2 := by
            have h11 : ⟪bv 1, bv 1⟫ = 1 := by rw [real_inner_self_eq_norm_sq, bv.orthonormal.1 1, one_pow]
            have h22 : ⟪bv 2, bv 2⟫ = 1 := by rw [real_inner_self_eq_norm_sq, bv.orthonormal.1 2, one_pow]
            have h12 : ⟪bv 1, bv 2⟫ = 0 := bv.orthonormal.2 (by decide)
            rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
            dsimp [e0, z']
            simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
              h11, h22, h12, real_inner_comm (bv 1) (bv 2)]
            ring
          have he0_ne : e0 ≠ 0 := by
            intro h; rw [h, norm_zero, zero_pow two_ne_zero] at he0_norm_sq
            exact hz'0 (norm_eq_zero.mp (sq_eq_zero_iff.mp he0_norm_sq.symm))
          have he0n : 0 < ‖e0‖ := norm_pos_iff.mpr he0_ne
          let e := ‖e0‖⁻¹ • e0
          have he_norm : ‖e‖ = 1 := by
            dsimp [e]; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ he0n.ne']
          have hve : ⟪v, e⟫ = 0 := by
            have hv_eq : v = ‖v‖ • bv 0 := by
              rw [hbv0]; dsimp [v₁]; rw [smul_smul, mul_inv_cancel₀ hvn.ne', one_smul]
            rw [hv_eq]; dsimp [e, e0]
            rw [real_inner_smul_left, real_inner_smul_right, inner_add_right,
              real_inner_smul_right, real_inner_smul_right,
              bv.orthonormal.2 (by decide : (0 : Fin 3) ≠ 1),
              bv.orthonormal.2 (by decide : (0 : Fin 3) ≠ 2)]; ring
          have hze : ⟪z, e⟫ = 0 := by
            dsimp [e, e0]
            rw [real_inner_smul_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
              real_inner_comm z (bv 1), real_inner_comm z (bv 2)]; ring
          refine ⟨e, he_norm, hve, hze, fun y hvy hzy => ?_⟩
          have hy0 : ⟪bv 0, y⟫ = 0 := by
            rw [hbv0]; dsimp [v₁]; rw [real_inner_smul_left, hvy, mul_zero]
          have hsum_y := bv.sum_repr y
          rw [Fin.sum_univ_three, bv.repr_apply_apply, bv.repr_apply_apply, bv.repr_apply_apply,
            hy0, zero_smul, zero_add] at hsum_y
          have hzy' : ⟪bv 1, z⟫ * ⟪bv 1, y⟫ + ⟪bv 2, z⟫ * ⟪bv 2, y⟫ = 0 := by
            have := hzy
            rw [← hsum_y, inner_add_right, real_inner_smul_right, real_inner_smul_right,
              real_inner_comm (bv 1) z, real_inner_comm (bv 2) z] at this
            linarith
          have hz_sq_pos : 0 < ⟪bv 1, z⟫ ^ 2 + ⟪bv 2, z⟫ ^ 2 := by
            have h11 : ⟪bv 1, bv 1⟫ = 1 := by rw [real_inner_self_eq_norm_sq, bv.orthonormal.1 1, one_pow]
            have h22 : ⟪bv 2, bv 2⟫ = 1 := by rw [real_inner_self_eq_norm_sq, bv.orthonormal.1 2, one_pow]
            have h12 : ⟪bv 1, bv 2⟫ = 0 := bv.orthonormal.2 (by decide)
            have hnsq : ‖z'‖ ^ 2 = ⟪bv 1, z⟫ ^ 2 + ⟪bv 2, z⟫ ^ 2 := by
              rw [← real_inner_self_eq_norm_sq]; dsimp [z']
              simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
                h11, h22, h12, real_inner_comm (bv 1) (bv 2)]; ring
            rw [← hnsq]
            exact sq_pos_of_pos (norm_pos_iff.mpr hz'0)
          let c := (-⟪bv 2, z⟫ * ⟪bv 1, y⟫ + ⟪bv 1, z⟫ * ⟪bv 2, y⟫) / (⟪bv 1, z⟫ ^ 2 + ⟪bv 2, z⟫ ^ 2)
          refine ⟨c * ‖e0‖, ?_⟩
          have hc_eq : y = c • e0 := by
            rw [← hsum_y]; dsimp [e0]
            rw [smul_add, smul_smul, smul_smul]
            congr 1
            · congr 1; dsimp [c]; field_simp [hz_sq_pos.ne']; linear_combination ⟪bv 1, z⟫ * hzy'
            · congr 1; dsimp [c]; field_simp [hz_sq_pos.ne']; linear_combination ⟪bv 2, z⟫ * hzy'
          dsimp [e]; rw [smul_smul, mul_assoc, mul_inv_cancel₀ he0n.ne', mul_one]
          exact hc_eq
        obtain ⟨e, he, _, _, hline⟩ := hv_orth_z_dim
        have hF_line : ∀ x ∈ F, ∃ t : ℝ, x = x₀ + t • e := by
          intro x hx
          have hvdiff : ⟪v, x - x₀⟫ = 0 := by rw [inner_sub_right, hx.2, hx₀.2, sub_self]
          have hzdiff : ⟪z, x - x₀⟫ = 0 := by rw [inner_sub_right, hzF x hx, hzF x₀ hx₀, sub_self]
          obtain ⟨t, ht⟩ := hline (x - x₀) hvdiff hzdiff
          exact ⟨t, by rw [← ht]; abel⟩
        obtain ⟨a, b, _, hFseg, _⟩ := convex_compact_line_eq_segment hFcomp hFconv ⟨x₀, hx₀⟩ he hF_line
        change IsCentSymm F
        rw [hFseg]
        exact isCentSymm_segment _ _
  -- Transport back from P₀ to P = cP + P₀
  intro v
  have hP_back : P = (fun x => cP + x) '' P₀ := by
    ext x; simp only [hP₀_eq, mem_image]
    constructor
    · intro hx; exact ⟨-cP + x, ⟨x, hx, rfl⟩, by abel⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; simpa [add_assoc] using hy
  have hF_back : exposedFace P v = (fun x => cP + x) '' exposedFace P₀ v := by
    ext x
    simp only [exposedFace, Set.mem_ofPred_eq, mem_image]
    conv_lhs => rw [hP_back, supportFn_vadd hP₀_comp ⟨0, interior_subset h0_mem⟩ cP v]
    simp only [mem_image]
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hEq⟩
      rw [inner_add_right] at hEq
      exact ⟨y, ⟨hy, by linarith⟩, rfl⟩
    · rintro ⟨y, ⟨hy, hEq⟩, rfl⟩
      exact ⟨⟨y, hy, rfl⟩, by rw [inner_add_right, hEq]⟩
  rw [hF_back]
  exact isCentSymm_vadd (hall₀ v) cP

/-! ### Section 5: Pillar 3 — 2D Boundary Connectedness, 3D Zonotope Peeling, and Main Theorem -/

private lemma continuous_finset_sup' {α β : Type*} [TopologicalSpace α] [LinearOrder β]
    [TopologicalSpace β] [OrderTopology β]
    (s : Finset (EuclideanSpace ℝ (Fin 2))) (hs : s.Nonempty)
    (f : EuclideanSpace ℝ (Fin 2) → α → β) (hf : ∀ w ∈ s, Continuous (f w)) :
    Continuous (fun a => s.sup' hs (fun w => f w a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert w t hwt ih =>
    by_cases ht : t.Nonempty
    · have heq : (fun a => (insert w t).sup' hs (fun z => f z a)) =
          (fun a => max (f w a) (t.sup' ht (fun z => f z a))) := by
        ext a; exact Finset.sup'_insert ht (fun z => f z a)
      rw [heq]
      exact (hf w (Finset.mem_insert_self w t)).max
        (ih ht (fun z hz => hf z (Finset.mem_insert_of_mem hz)))
    · rw [Finset.not_nonempty_iff_eq_empty] at ht
      subst ht
      simpa using hf w (Finset.mem_singleton_self w)

private lemma boundary_connected_2d
    {S W : Finset (EuclideanSpace ℝ (Fin 2))}
    (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))))
    (hW : (W : Set (EuclideanSpace ℝ (Fin 2))) = (polarBody (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))))).extremePoints ℝ)
    (g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hedge : ∀ w ∈ W, ∀ p ∈ exposedFace (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) w,
      ∀ q ∈ exposedFace (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) w,
      p ∈ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))).extremePoints ℝ →
      q ∈ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))).extremePoints ℝ →
      g p = g q) :
    ∀ p ∈ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))).extremePoints ℝ,
    ∀ q ∈ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))).extremePoints ℝ,
    g p = g q := by
  classical
  set Q := convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))
  have hQcomp : IsCompact Q := S.finite_toSet.isCompact_convexHull ℝ
  have hQconv : Convex ℝ Q := convex_convexHull ℝ _
  have hQne : Q.Nonempty := ⟨0, interior_subset h0⟩
  obtain ⟨RQ, hRQ⟩ := hQcomp.isBounded.subset_closedBall 0
  have hRQ0 : 0 ≤ RQ := by
    have := hRQ (interior_subset h0); simpa [Metric.mem_closedBall] using this
  -- W is nonempty
  have hWne : W.Nonempty := by
    by_contra hWe
    rw [Finset.not_nonempty_iff_eq_empty] at hWe
    let big : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![RQ + 1, 0]
    have hbig : big ∈ Q := by
      rw [mem_iff_forall_polar_extreme h0 hW]
      intro w hw; rw [hWe] at hw; exact absurd hw (Finset.notMem_empty _)
    have hbn := hRQ hbig
    rw [Metric.mem_closedBall, dist_zero_right] at hbn
    have hge : |big 0| ≤ ‖big‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le big 0
    have h0val : big 0 = RQ + 1 := rfl
    rw [h0val, abs_of_pos (by linarith)] at hge
    linarith
  -- Boundary bd = ⋃ w ∈ W, exposedFace Q w
  let bd : Set (EuclideanSpace ℝ (Fin 2)) := ⋃ w ∈ W, exposedFace Q w
  have hbd_closed : IsClosed bd :=
    isClosed_biUnion_finset fun w _ => (exposedFace_isCompact hQcomp w).isClosed
  have hbd_mem : ∀ x, x ∈ bd ↔ x ∈ Q ∧ ∃ w ∈ W, ⟪w, x⟫ = 1 := by
    intro x
    simp only [bd, mem_iUnion, exposedFace, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨w, hw, hxQ, hEq⟩
      exact ⟨hxQ, w, hw, by rwa [polar_extreme_supportFn_eq_one (by omega) h0 hW hw] at hEq⟩
    · rintro ⟨hxQ, w, hw, hEq⟩
      exact ⟨w, hw, hxQ, by rw [polar_extreme_supportFn_eq_one (by omega) h0 hW hw]; exact hEq⟩
  -- Every extreme point of Q lies on bd
  have hext_mem_bd : ∀ p ∈ Q.extremePoints ℝ, p ∈ bd := by
    intro p hp
    rw [hbd_mem]
    refine ⟨hp.1, ?_⟩
    by_contra hnone; push Not at hnone
    have hp_int : p ∈ interior Q := by
      rw [mem_interior_iff_forall_polar_extreme (by omega) h0 hW]
      intro w hw
      exact lt_of_le_of_ne ((mem_iff_forall_polar_extreme h0 hW p).mp hp.1 w hw) (hnone w hw)
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hp_int
    obtain ⟨r, hr, hball⟩ := hp_int
    let e1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    have he1 : ‖e1‖ = 1 := by
      have : ‖e1‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
        simp [e1]
      nlinarith [norm_nonneg e1]
    have h1 : p + (r / 2) • e1 ∈ Q := hball (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, he1, mul_one,
        Real.norm_eq_abs, abs_of_pos (half_pos hr)]; linarith)
    have h2 : p - (r / 2) • e1 ∈ Q := hball (by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, he1, mul_one,
        Real.norm_eq_abs, abs_of_pos (half_pos hr)]; linarith)
    have hmid : midpoint ℝ (p + (r / 2) • e1) (p - (r / 2) • e1) = p := by
      rw [midpoint_eq_smul_add,
        show (p + (r / 2) • e1) + (p - (r / 2) • e1) = (2 : ℝ) • p by rw [two_smul]; abel,
        smul_smul]; norm_num
    have hseg_mid : p ∈ segment ℝ (p + (r / 2) • e1) (p - (r / 2) • e1) := by
      have hm' := midpoint_mem_segment (𝕜 := ℝ) (p + (r / 2) • e1) (p - (r / 2) • e1)
      rwa [hmid] at hm'
    rcases (mem_extremePoints_iff_forall_segment.mp hp).2 _ h1 _ h2 hseg_mid with h | h
    · have : e1 = 0 := (smul_eq_zero.mp (add_eq_left.mp h)).resolve_left (half_pos hr).ne'
      rw [this, norm_zero] at he1; norm_num at he1
    · have : e1 = 0 := (smul_eq_zero.mp (sub_eq_self.mp h)).resolve_left (half_pos hr).ne'
      rw [this, norm_zero] at he1; norm_num at he1
  -- bd is preconnected via continuous surjection ψ : ℝ → bd
  let φ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => WithLp.toLp 2 ![Real.cos t, Real.sin t]
  have hφ_cont : Continuous φ :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
      (continuous_pi fun i => by fin_cases i <;> [exact Real.continuous_cos; exact Real.continuous_sin])
  have hφ_norm : ∀ t, ‖φ t‖ = 1 := fun t => by
    have hsq : ‖φ t‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [φ, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith [Real.cos_sq_add_sin_sq t, sq (Real.cos t), sq (Real.sin t)]
    nlinarith [norm_nonneg (φ t)]
  let M : ℝ → ℝ := fun t => W.sup' hWne (fun w => ⟪w, φ t⟫)
  have hM_cont : Continuous M :=
    continuous_finset_sup' W hWne (fun w t => ⟪w, φ t⟫) fun w _ =>
      continuous_const.inner hφ_cont
  have hM_pos : ∀ t, 0 < M t := by
    intro t
    have hnot : (RQ + 1) • φ t ∉ Q := by
      intro hm
      have hbn := hRQ hm
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, hφ_norm, mul_one,
        Real.norm_eq_abs, abs_of_pos (by linarith)] at hbn
      linarith
    rw [mem_iff_forall_polar_extreme h0 hW] at hnot
    push Not at hnot
    obtain ⟨w, hwW, hgt⟩ := hnot
    rw [real_inner_smul_right] at hgt
    have hw_pos : 0 < ⟪w, φ t⟫ := by
      by_contra h; push Not at h
      have := mul_nonpos_of_nonneg_of_nonpos (show (0 : ℝ) ≤ RQ + 1 by linarith) h
      linarith
    exact lt_of_lt_of_le hw_pos (Finset.le_sup' (fun z => ⟪z, φ t⟫) hwW)
  let ψ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => (M t)⁻¹ • φ t
  have hψ_cont : Continuous ψ := (hM_cont.inv₀ fun t => (hM_pos t).ne').smul hφ_cont
  have hψ_range : ψ '' univ = bd := by
    ext x
    simp only [mem_image, mem_univ, true_and, hbd_mem]
    constructor
    · rintro ⟨t, rfl⟩
      refine ⟨(mem_iff_forall_polar_extreme h0 hW _).mpr fun w hw => ?_, ?_⟩
      · dsimp [ψ]
        rw [real_inner_smul_right, ← div_eq_inv_mul, div_le_one (hM_pos t)]
        exact Finset.le_sup' (fun z => ⟪z, φ t⟫) hw
      · obtain ⟨w, hwW, hwEq⟩ := Finset.exists_mem_eq_sup' hWne (fun z => ⟪z, φ t⟫)
        refine ⟨w, hwW, ?_⟩
        dsimp [ψ, M]; rw [real_inner_smul_right, ← hwEq, inv_mul_cancel₀ (hM_pos t).ne']
    · rintro ⟨hxQ, w₀, hw₀W, hw₀x⟩
      have hx0 : x ≠ 0 := by intro h; subst h; simp at hw₀x
      have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      let u := ‖x‖⁻¹ • x
      have hu_norm : ‖u‖ = 1 := by
        dsimp [u]; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hxn.ne']
      have hu_sq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
        have h := real_inner_self_eq_norm_sq u
        rw [hu_norm, one_pow, PiLp.inner_apply, Fin.sum_univ_two] at h
        simp only [RCLike.inner_apply, conj_trivial] at h
        linarith [sq (u 0), sq (u 1)]
      have hu0_le : -1 ≤ u 0 ∧ u 0 ≤ 1 := by
        constructor <;> nlinarith [sq_nonneg (u 1)]
      let t := if 0 ≤ u 1 then Real.arccos (u 0) else -Real.arccos (u 0)
      have hφt : φ t = u := by
        ext i; fin_cases i
        · simp only [Fin.mk_zero, φ, t, Matrix.cons_val_zero]
          split_ifs
          · exact Real.cos_arccos hu0_le.1 hu0_le.2
          · rw [Real.cos_neg]; exact Real.cos_arccos hu0_le.1 hu0_le.2
        · simp only [Fin.mk_one, φ, t, Matrix.cons_val_one, Matrix.cons_val_zero]
          split_ifs with h
          · rw [Real.sin_arccos, show 1 - u 0 ^ 2 = u 1 ^ 2 by linarith, Real.sqrt_sq h]
          · rw [Real.sin_neg, Real.sin_arccos, show 1 - u 0 ^ 2 = u 1 ^ 2 by linarith,
              Real.sqrt_sq_eq_abs, abs_of_neg (lt_of_not_ge h), neg_neg]
      have hMt : M t = ‖x‖⁻¹ := by
        apply le_antisymm
        · rw [Finset.sup'_le_iff]
          intro w hw
          rw [hφt]; dsimp [u]; rw [real_inner_smul_right]
          have hle := (mem_iff_forall_polar_extreme h0 hW x).mp hxQ w hw
          have := mul_le_mul_of_nonneg_left hle (inv_pos.mpr hxn).le
          simpa using this
        · calc ‖x‖⁻¹ = ⟪w₀, φ t⟫ := by
                rw [hφt]; dsimp [u]; rw [real_inner_smul_right, hw₀x, mul_one]
            _ ≤ M t := Finset.le_sup' (fun z => ⟪z, φ t⟫) hw₀W
      refine ⟨t, ?_⟩
      dsimp [ψ]
      rw [hMt, hφt, inv_inv]
      dsimp [u]
      rw [smul_smul, mul_inv_cancel₀ hxn.ne', one_smul]
  have hbd_preconn : IsPreconnected bd := by
    rw [← hψ_range]
    exact isPreconnected_univ.image ψ hψ_cont.continuousOn
  -- Now prove g is constant on Q.extremePoints ℝ
  intro p₀ hp₀ q hq
  let W₁ := W.filter (fun w => ∃ p ∈ Q.extremePoints ℝ, p ∈ exposedFace Q w ∧ g p = g p₀)
  let W₂ := W.filter (fun w => ∃ p ∈ Q.extremePoints ℝ, p ∈ exposedFace Q w ∧ g p ≠ g p₀)
  let C₁ : Set (EuclideanSpace ℝ (Fin 2)) := ⋃ w ∈ W₁, exposedFace Q w
  let C₂ : Set (EuclideanSpace ℝ (Fin 2)) := ⋃ w ∈ W₂, exposedFace Q w
  have hC₁_closed : IsClosed C₁ :=
    isClosed_biUnion_finset fun w _ => (exposedFace_isCompact hQcomp w).isClosed
  have hC₂_closed : IsClosed C₂ :=
    isClosed_biUnion_finset fun w _ => (exposedFace_isCompact hQcomp w).isClosed
  have hbd_sub : bd ⊆ C₁ ∪ C₂ := by
    intro x hx
    obtain ⟨w, hwW, hxw⟩ := Set.mem_iUnion₂.mp hx
    -- exposedFace Q w is compact convex nonempty, so it has an extreme point!
    have hFw_comp : IsCompact (exposedFace Q w) := exposedFace_isCompact hQcomp w
    have hFw_conv : Convex ℝ (exposedFace Q w) := exposedFace_convex hQconv w
    have hFw_ext_ne : ((exposedFace Q w).extremePoints ℝ).Nonempty := by
      by_contra he
      rw [Set.not_nonempty_iff_eq_empty] at he
      have hcl := closure_convexHull_extremePoints hFw_comp hFw_conv
      rw [he, convexHull_empty, closure_empty] at hcl
      have : x ∈ (∅ : Set (EuclideanSpace ℝ (Fin 2))) := hcl ▸ hxw
      exact this
    obtain ⟨r, hr_ext⟩ := hFw_ext_ne
    have hrQ : r ∈ Q.extremePoints ℝ := exposedFace_extremePoints_subset hQcomp w hr_ext
    by_cases hgr : g r = g p₀
    · exact Or.inl (Set.mem_biUnion (Finset.mem_filter.mpr ⟨hwW, r, hrQ, hr_ext.1, hgr⟩) hxw)
    · exact Or.inr (Set.mem_biUnion (Finset.mem_filter.mpr ⟨hwW, r, hrQ, hr_ext.1, hgr⟩) hxw)
  have hC₁C₂_disj : Disjoint C₁ C₂ := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    obtain ⟨w₁, hw₁, hxw₁⟩ := Set.mem_iUnion₂.mp hx1
    obtain ⟨w₂, hw₂, hxw₂⟩ := Set.mem_iUnion₂.mp hx2
    obtain ⟨hw₁W, r₁, hr₁Q, hr₁F, hgr₁⟩ := Finset.mem_filter.mp hw₁
    obtain ⟨hw₂W, r₂, hr₂Q, hr₂F, hgr₂⟩ := Finset.mem_filter.mp hw₂
    have hw_ne : w₁ ≠ w₂ := by
      intro heq; subst heq
      exact hgr₂ ((hedge w₁ hw₁W r₂ hr₂F r₁ hr₁F hr₂Q hr₁Q).trans hgr₁)
    have hwx1 : ⟪w₁, x⟫ = 1 := (polar_extreme_supportFn_eq_one (by omega) h0 hW hw₁W) ▸ hxw₁.2
    have hwx2 : ⟪w₂, x⟫ = 1 := (polar_extreme_supportFn_eq_one (by omega) h0 hW hw₂W) ▸ hxw₂.2
    -- w₁ and w₂ span ℝ² (linearly independent in ℝ²)
    have hspan12 : Submodule.span ℝ ({w₁, w₂} : Set (EuclideanSpace ℝ (Fin 2))) = ⊤ := by
      have hli : LinearIndependent ℝ (![w₁, w₂] : Fin 2 → EuclideanSpace ℝ (Fin 2)) := by
        rw [Fintype.linearIndependent_iff]
        intro f hf
        rw [Fin.sum_univ_two] at hf
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hf
        have hsum0 : f 0 + f 1 = 0 := by
          have := congrArg (fun z => ⟪z, x⟫) hf
          rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hwx1, hwx2,
            inner_zero_left] at this
          linarith
        have hdiff : f 0 • (w₁ - w₂) = 0 := by
          have hf1 : f 1 = -f 0 := by linarith
          rw [hf1, neg_smul, ← sub_eq_add_neg, ← smul_sub] at hf
          exact hf
        have hf0 : f 0 = 0 := (smul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr hw_ne)
        have hf1 : f 1 = 0 := by linarith
        intro i; fin_cases i <;> assumption
      have hcard : Module.finrank ℝ (Submodule.span ℝ (range (![w₁, w₂] : Fin 2 → EuclideanSpace ℝ (Fin 2)))) =
          Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
        rw [finrank_span_eq_card hli, finrank_euclideanSpace, Fintype.card_fin]
      have htop := Submodule.eq_top_of_finrank_eq hcard
      have hrng : range (![w₁, w₂] : Fin 2 → EuclideanSpace ℝ (Fin 2)) = {w₁, w₂} := by
        ext z
        simp only [mem_range, Fin.exists_fin_two, mem_insert_iff, mem_singleton_iff,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        exact ⟨fun h => h.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm),
               fun h => h.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)⟩
      rwa [hrng] at htop
    -- exposedFace Q (w₁ + w₂) = {x}, so x ∈ Q.extremePoints ℝ!
    have hsup12 : supportFn Q (w₁ + w₂) = 2 := by
      apply le_antisymm
      · rw [supportFn_le_iff hQcomp hQne]
        intro y hy
        rw [inner_add_left]
        linarith [(mem_iff_forall_polar_extreme h0 hW y).mp hy w₁ hw₁W,
          (mem_iff_forall_polar_extreme h0 hW y).mp hy w₂ hw₂W]
      · have : ⟪w₁ + w₂, x⟫ = 2 := by rw [inner_add_left, hwx1, hwx2]; norm_num
        rw [← this]; exact inner_le_supportFn hQcomp hxw₁.1 (w₁ + w₂)
    have hF12 : exposedFace Q (w₁ + w₂) = {x} := by
      ext y
      simp only [exposedFace, Set.mem_ofPred_eq, mem_singleton_iff, hsup12]
      constructor
      · rintro ⟨hyQ, hsum2⟩
        have h1 := (mem_iff_forall_polar_extreme h0 hW y).mp hyQ w₁ hw₁W
        have h2 := (mem_iff_forall_polar_extreme h0 hW y).mp hyQ w₂ hw₂W
        rw [inner_add_left] at hsum2
        have hy1 : ⟪w₁, y⟫ = 1 := by linarith
        have hy2 : ⟪w₂, y⟫ = 1 := by linarith
        apply sub_eq_zero.mp
        apply inner_zero_of_spanning' hspan12
        intro z hz
        rcases hz with rfl | rfl
        · rw [real_inner_comm, inner_sub_right, hy1, hwx1, sub_self]
        · rw [real_inner_comm, inner_sub_right, hy2, hwx2, sub_self]
      · rintro rfl
        exact ⟨hxw₁.1, by rw [inner_add_left, hwx1, hwx2]; norm_num⟩
    have hx_ext : x ∈ Q.extremePoints ℝ := exposedFace_singleton_mem_extremePoints hQcomp hF12
    have hgx1 : g x = g p₀ := (hedge w₁ hw₁W x hxw₁ r₁ hr₁F hx_ext hr₁Q).trans hgr₁
    have hgx2 : g x = g r₂ := hedge w₂ hw₂W x hxw₂ r₂ hr₂F hx_ext hr₂Q
    exact hgr₂ (hgx2.symm.trans hgx1)
  rcases (isPreconnected_iff_subset_of_fully_disjoint_closed hbd_closed).mp hbd_preconn
      C₁ C₂ hC₁_closed hC₂_closed hbd_sub hC₁C₂_disj with hsub1 | hsub2
  · have hqC₁ : q ∈ C₁ := hsub1 (hext_mem_bd q hq)
    obtain ⟨w, hw₁, hqw⟩ := Set.mem_iUnion₂.mp hqC₁
    obtain ⟨hwW, r, hrQ, hrF, hgr⟩ := Finset.mem_filter.mp hw₁
    exact (hgr.symm.trans (hedge w hwW r hrF q hqw hrQ hq))
  · exfalso
    have hp₀C₂ : p₀ ∈ C₂ := hsub2 (hext_mem_bd p₀ hp₀)
    obtain ⟨w, hw₂, hp₀w⟩ := Set.mem_iUnion₂.mp hp₀C₂
    obtain ⟨hwW, r, hrQ, hrF, hgr⟩ := Finset.mem_filter.mp hw₂
    exact hgr (hedge w hwW r hrF p₀ hp₀w hrQ hp₀)

/-- Zonotope presentation in ℝ³. -/
private def IsZonotope3 (K : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∃ (m : ℕ) (c : EuclideanSpace ℝ (Fin 3)) (u : Fin m → EuclideanSpace ℝ (Fin 3)),
    K = {x | ∃ t : Fin m → ℝ, (∀ i, |t i| ≤ 1) ∧ c + ∑ i, t i • u i = x}

private lemma isZonotope3_singleton (c : EuclideanSpace ℝ (Fin 3)) :
    IsZonotope3 ({c} : Set (EuclideanSpace ℝ (Fin 3))) := by
  refine ⟨0, c, Fin.elim0, ?_⟩
  ext x
  simp only [mem_singleton_iff, Set.mem_ofPred_eq, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  constructor
  · rintro rfl; exact ⟨Fin.elim0, fun i => Fin.elim0 i, rfl⟩
  · rintro ⟨_, _, rfl⟩; rfl

private lemma isZonotope3_vadd {K : Set (EuclideanSpace ℝ (Fin 3))}
    (hK : IsZonotope3 K) (a : EuclideanSpace ℝ (Fin 3)) :
    IsZonotope3 ((fun x => a + x) '' K) := by
  obtain ⟨m, c, u, rfl⟩ := hK
  refine ⟨m, a + c, u, ?_⟩
  ext x
  simp only [mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨t, ht, by abel⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨c + ∑ i, t i • u i, ⟨t, ht, rfl⟩, by abel⟩

private lemma isZonotope3_add_symm_segment {K' : Set (EuclideanSpace ℝ (Fin 3))}
    (hK' : IsZonotope3 K') (u₀ : EuclideanSpace ℝ (Fin 3)) :
    IsZonotope3 (K' + segment ℝ (-u₀) u₀) := by
  obtain ⟨m, c, u, rfl⟩ := hK'
  refine ⟨m + 1, c, Fin.snoc u u₀, ?_⟩
  ext x
  simp only [Set.mem_add, Set.mem_ofPred_eq, mem_symm_segment_iff]
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, _, ⟨s, hs, rfl⟩, rfl⟩
    refine ⟨Fin.snoc t s, fun i => ?_, ?_⟩
    · refine Fin.lastCases ?_ ?_ i
      · simpa using hs
      · intro j; simpa using ht j
    · rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      abel
  · rintro ⟨t, ht, rfl⟩
    refine ⟨c + ∑ i : Fin m, t (Fin.castSucc i) • u i,
      ⟨fun i => t (Fin.castSucc i), fun i => ht (Fin.castSucc i), rfl⟩,
      t (Fin.last m) • u₀, ⟨t (Fin.last m), ht (Fin.last m), rfl⟩, ?_⟩
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    abel

/-- Dimension-2 peeling step for 3D centrally-symmetric-face polytopes. -/
private lemma zonotope_dim2_peel
    {S : Finset (EuclideanSpace ℝ (Fin 3))}
    {s₀ : EuclideanSpace ℝ (Fin 3)}
    (hs₀K : s₀ ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 3))))
    (hsymm : ∀ v : EuclideanSpace ℝ (Fin 3),
      IsCentSymm (exposedFace (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 3)))) v))
    (hdim2 : Module.finrank ℝ (Submodule.span ℝ {y - s₀ | y ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 3)))}) = 2) :
    ∃ (x₀ u : EuclideanSpace ℝ (Fin 3)),
      let S₀ := S.image (fun x => -x₀ + x)
      let K₀ := convexHull ℝ (S₀ : Set (EuclideanSpace ℝ (Fin 3)))
      u ≠ 0 ∧
      K₀ = {x | x + u ∈ K₀ ∧ x - u ∈ K₀} + segment ℝ (-u) u ∧
      (∃ v x', ⟪v, u⟫ = 0 ∧ exposedFace K₀ v = segment ℝ (x' - u) (x' + u)) := by
  classical
  set K := convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 3)))
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := Submodule.span ℝ {y - s₀ | y ∈ K}
  have hVne_top : V ≠ ⊤ := fun h => by
    change Module.finrank ℝ V = 2 at hdim2
    rw [h, finrank_top, finrank_euclideanSpace, Fintype.card_fin] at hdim2; omega
  obtain ⟨nv, hnv, hnv0⟩ := (Vᗮ.ne_bot_iff).mp (mt Submodule.orthogonal_eq_bot_iff.mp hVne_top)
  have hnvn : 0 < ‖nv‖ := norm_pos_iff.mpr hnv0
  let nv0 := ‖nv‖⁻¹ • nv
  have hnv0_norm : ‖nv0‖ = 1 := by
    dsimp [nv0]; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnvn.ne']
  obtain ⟨bv, hbv0⟩ := exists_orthonormalBasis_with_first nv0 hnv0_norm
  let ιV : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun y => y 0 • bv 1 + y 1 • bv 2
      map_add' := fun x y => by simp only [PiLp.add_apply, add_smul]; abel
      map_smul' := fun r x => by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul]
      norm_map' := fun y => by
        have h11 : ⟪bv 1, bv 1⟫ = 1 := by rw [real_inner_self_eq_norm_sq, bv.orthonormal.1 1, one_pow]
        have h22 : ⟪bv 2, bv 2⟫ = 1 := by rw [real_inner_self_eq_norm_sq, bv.orthonormal.1 2, one_pow]
        have h12 : ⟪bv 1, bv 2⟫ = 0 := bv.orthonormal.2 (by decide)
        have hsq : ‖y 0 • bv 1 + y 1 • bv 2‖ ^ 2 = ‖y‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
          conv_rhs => rw [PiLp.inner_apply, Fin.sum_univ_two]
          simp only [RCLike.inner_apply, conj_trivial, inner_add_left, inner_add_right,
            real_inner_smul_left, real_inner_smul_right, h11, h22, h12, real_inner_comm (bv 1) (bv 2)]; ring
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }
  let πV : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun z => WithLp.toLp 2 ![⟪bv 1, z⟫, ⟪bv 2, z⟫]
      map_add' := fun x y => by ext i; fin_cases i <;> simp [inner_add_right]
      map_smul' := fun r x => by ext i; fin_cases i <;> simp [real_inner_smul_right] }
  have hπV_ιV : ∀ y, πV (ιV y) = y := fun y => by
    have h11 : ⟪bv 1, bv 1⟫ = 1 := by rw [real_inner_self_eq_norm_sq, bv.orthonormal.1 1, one_pow]
    have h22 : ⟪bv 2, bv 2⟫ = 1 := by rw [real_inner_self_eq_norm_sq, bv.orthonormal.1 2, one_pow]
    have h12 : ⟪bv 1, bv 2⟫ = 0 := bv.orthonormal.2 (by decide)
    ext i; fin_cases i
    · change ⟪bv 1, y 0 • bv 1 + y 1 • bv 2⟫ = y 0
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, h11, h12]; ring
    · change ⟪bv 2, y 0 • bv 1 + y 1 • bv 2⟫ = y 1
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_comm (bv 1) (bv 2), h12, h22]; ring
  have hιV_πV : ∀ z, ⟪nv0, z⟫ = 0 → ιV (πV z) = z := fun z h0 => by
    have hsum := bv.sum_repr z
    rw [Fin.sum_univ_three, bv.repr_apply_apply, bv.repr_apply_apply, bv.repr_apply_apply,
      hbv0, h0, zero_smul, zero_add] at hsum
    exact hsum
  have hK_in_V : ∀ x ∈ K, ⟪nv0, x - s₀⟫ = 0 := fun x hx => by
    have h1 : ⟪nv, x - s₀⟫ = 0 :=
      (Submodule.mem_orthogonal' _ _).mp hnv _ (Submodule.subset_span ⟨x, hx, rfl⟩)
    dsimp [nv0]; rw [real_inner_smul_left, h1, mul_zero]
  let S2 : Finset (EuclideanSpace ℝ (Fin 2)) := S.image (fun s => πV (s - s₀))
  let K2 := convexHull ℝ (S2 : Set (EuclideanSpace ℝ (Fin 2)))
  have hK_eq_ιV : K = (fun y => s₀ + ιV y) '' K2 := by
    have haff : (fun y => s₀ + ιV y) '' K2 =
        convexHull ℝ ((fun y => s₀ + ιV y) '' (S2 : Set (EuclideanSpace ℝ (Fin 2)))) := by
      let Amap : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3) :=
        (AffineMap.const ℝ _ s₀) + ιV.toLinearMap.toAffineMap
      have hA : ∀ y, Amap y = s₀ + ιV y := fun _ => rfl
      simpa [hA] using Amap.image_convexHull (S2 : Set (EuclideanSpace ℝ (Fin 2)))
    rw [haff]; dsimp [K]; congr 1
    ext z
    simp only [S2, Finset.coe_image, mem_image, Finset.mem_coe]
    constructor
    · intro hz
      refine ⟨πV (z - s₀), ⟨z, hz, rfl⟩, ?_⟩
      rw [hιV_πV _ (hK_in_V z (subset_convexHull ℝ _ (Finset.mem_coe.mpr hz)))]; abel
    · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      rw [hιV_πV _ (hK_in_V s (subset_convexHull ℝ _ (Finset.mem_coe.mpr hs)))]
      simpa using hs
  have h0_K2 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ K2 := by
    have : s₀ + ιV 0 = s₀ := by simp
    have h := hs₀K; rw [hK_eq_ιV] at h
    obtain ⟨y, hy, hEq⟩ := h
    have : y = 0 := ιV.injective (by
      have := congrArg (· - s₀) hEq; simpa using this)
    rwa [← this]
  have hK2_span : Submodule.span ℝ {y - 0 | y ∈ K2} = ⊤ := by
    by_contra hne
    obtain ⟨z, hz, hz0⟩ := ((Submodule.span ℝ {y - 0 | y ∈ K2})ᗮ.ne_bot_iff).mp
      (mt Submodule.orthogonal_eq_bot_iff.mp hne)
    have hιz_orth : ιV z ∈ Vᗮ := by
      rw [Submodule.mem_orthogonal]
      intro v hv
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨x, hxK, rfl⟩
        rw [hK_eq_ιV] at hxK; obtain ⟨y, hyK2, rfl⟩ := hxK
        have hzy : ⟪z, y⟫ = 0 := by
          have := (Submodule.mem_orthogonal' _ _).mp hz (y - 0) (Submodule.subset_span ⟨y, hyK2, rfl⟩)
          simpa using this
        rw [add_sub_cancel_left, ιV.inner_map_map, real_inner_comm]; exact hzy
      · exact inner_zero_left _
      · intro a b _ _ ha hb; rw [inner_add_left, ha, hb, add_zero]
      · intro r a _ ha; rw [real_inner_smul_left, ha, mul_zero]
    have hVorth_dim : Module.finrank ℝ (Vᗮ : Submodule ℝ (EuclideanSpace ℝ (Fin 3))) = 1 := by
      have := Submodule.finrank_add_finrank_orthogonal V
      rw [hdim2, finrank_euclideanSpace, Fintype.card_fin] at this; omega
    have hnv0_Vorth : nv0 ∈ Vᗮ := Vᗮ.smul_mem _ hnv
    have hspan_nv : Submodule.span ℝ ({nv0} : Set (EuclideanSpace ℝ (Fin 3))) = Vᗮ :=
      Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (singleton_subset_iff.mpr hnv0_Vorth))
        (by rw [hVorth_dim, finrank_span_singleton (fun h => by rw [h, norm_zero] at hnv0_norm; norm_num at hnv0_norm)])
    have hmem : ιV z ∈ Submodule.span ℝ ({nv0} : Set (EuclideanSpace ℝ (Fin 3))) := hspan_nv.symm ▸ hιz_orth
    rw [Submodule.mem_span_singleton] at hmem
    obtain ⟨t, ht⟩ := hmem
    have ht0 : t = 0 := by
      have h0i : ⟪nv0, ιV z⟫ = 0 := by
        rw [← hbv0]; change ⟪bv 0, z 0 • bv 1 + z 1 • bv 2⟫ = 0
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
          bv.orthonormal.2 (by decide : (0 : Fin 3) ≠ 1),
          bv.orthonormal.2 (by decide : (0 : Fin 3) ≠ 2)]; ring
      rw [← ht, real_inner_smul_right, real_inner_self_eq_norm_sq, hnv0_norm] at h0i
      linarith
    apply hz0
    apply ιV.injective
    rw [← ht, ht0, zero_smul, map_zero]
  have hK2_int : (interior K2).Nonempty :=
    interior_nonempty_of_span_top_convex (convex_convexHull ℝ _) h0_K2 hK2_span
  obtain ⟨y₀, hy₀⟩ := hK2_int
  let x₀ := s₀ + ιV y₀
  -- Translate K2 by -y₀ so 0 ∈ interior K2₀!
  let S2₀ := S2.image (fun y => -y₀ + y)
  let K2₀ := convexHull ℝ (S2₀ : Set (EuclideanSpace ℝ (Fin 2)))
  have hK2₀_eq : K2₀ = (fun y => -y₀ + y) '' K2 := by
    dsimp [K2₀, S2₀, K2]; rw [Finset.coe_image]
    exact ((AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin 2)) (-y₀)).toAffineMap.image_convexHull _).symm
  have h0_K2₀ : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior K2₀ := by
    rw [hK2₀_eq, interior_add_left_image (-y₀) K2]
    exact ⟨y₀, hy₀, by abel⟩
  have hK₀_eq_ιV : (fun x => -x₀ + x) '' K = ιV '' K2₀ := by
    ext z; simp only [hK_eq_ιV, hK2₀_eq, mem_image]
    constructor
    · rintro ⟨_, ⟨y, hyK2, rfl⟩, rfl⟩
      refine ⟨-y₀ + y, ⟨y, hyK2, rfl⟩, ?_⟩
      dsimp [x₀]; rw [map_add, map_neg]; abel
    · rintro ⟨_, ⟨y, hyK2, rfl⟩, rfl⟩
      refine ⟨s₀ + ιV y, ⟨y, hyK2, rfl⟩, ?_⟩
      dsimp [x₀]; rw [map_add, map_neg]; abel
  -- Since K is centrally symmetric (hsymm 0), K2₀ is centrally symmetric!
  have hK2₀_symm : IsCentSymm K2₀ := by
    have hK_symm0 : IsCentSymm K := by
      have := hsymm 0
      have hsup0 : supportFn K 0 = 0 := by
        have hKc : IsCompact K := S.finite_toSet.isCompact_convexHull ℝ
        apply le_antisymm
        · exact (supportFn_le_iff hKc ⟨s₀, hs₀K⟩ 0 0).mpr fun _ _ => by simp
        · simpa using inner_le_supportFn hKc hs₀K 0
      have hEq : exposedFace K 0 = K := by ext x; simp [exposedFace, hsup0]
      rwa [hEq] at this
    obtain ⟨c, hc⟩ := isCentSymm_vadd hK_symm0 (-x₀)
    rw [hK₀_eq_ιV] at hc
    have h2c : (2 : ℝ) • c ∈ ιV '' K2₀ := by
      have h0i : (0 : EuclideanSpace ℝ (Fin 3)) ∈ ιV '' K2₀ :=
        ⟨0, interior_subset h0_K2₀, map_zero ιV⟩
      simpa using (hc 0).mp h0i
    obtain ⟨c2, _, hc2Eq⟩ := h2c
    refine ⟨(2⁻¹ : ℝ) • c2, fun y => ?_⟩
    have h1 := hc (ιV y)
    have h2 : (2 : ℝ) • c - ιV y = ιV ((2 : ℝ) • ((2⁻¹ : ℝ) • c2) - y) := by
      rw [smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul, map_sub, hc2Eq]
    rw [h2] at h1
    simp only [mem_image, ιV.injective.eq_iff, exists_eq_right] at h1
    exact h1
  have hK2₀_comp : IsCompact K2₀ := S2₀.finite_toSet.isCompact_convexHull ℝ
  have hK2₀_conv : Convex ℝ K2₀ := convex_convexHull ℝ _
  have hW2fin := polarBody_extremePoints_finite S2₀
  let W2 := hW2fin.toFinset
  have hW2 : (W2 : Set (EuclideanSpace ℝ (Fin 2))) = (polarBody K2₀).extremePoints ℝ := hW2fin.coe_toFinset
  obtain ⟨R2, hR2⟩ := hK2₀_comp.isBounded.subset_closedBall 0
  have hR20 : 0 ≤ R2 := by
    have := hR2 (interior_subset h0_K2₀); simpa [Metric.mem_closedBall] using this
  have hW2ne : W2.Nonempty := by
    by_contra hWe; rw [Finset.not_nonempty_iff_eq_empty] at hWe
    let big : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![R2 + 1, 0]
    have hbig : big ∈ K2₀ := by
      rw [mem_iff_forall_polar_extreme h0_K2₀ hW2]
      intro w hw; rw [hWe] at hw; exact absurd hw (Finset.notMem_empty _)
    have hbn := hR2 hbig; rw [Metric.mem_closedBall, dist_zero_right] at hbn
    have hge : |big 0| ≤ ‖big‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le big 0
    have h0v : big 0 = R2 + 1 := rfl
    rw [h0v, abs_of_pos (by linarith)] at hge; linarith
  obtain ⟨w₂, hw₂W⟩ := hW2ne
  have hw₂0 : w₂ ≠ 0 := polar_extreme_ne_zero (by omega) hW2 hw₂W
  have hw₂n : 0 < ‖w₂‖ := norm_pos_iff.mpr hw₂0
  obtain ⟨n₂, hn₂, hw₂_eq, hn₂_eq⟩ := exists_unit_of_ne_zero hw₂0
  obtain ⟨e₂, he₂, hn₂e₂, hdecomp₂⟩ := perp_unit_2d n₂ hn₂
  have hFw₂_sup : supportFn K2₀ w₂ = 1 := polar_extreme_supportFn_eq_one (by omega) h0_K2₀ hW2 hw₂W
  have hFw₂_line : ∀ y ∈ exposedFace K2₀ w₂, ∃ t : ℝ, y = ‖w₂‖⁻¹ • n₂ + t • e₂ := fun y hy => by
    have hwy : ⟪w₂, y⟫ = 1 := hFw₂_sup ▸ hy.2
    have hn₂y : ⟪n₂, y⟫ = ‖w₂‖⁻¹ := by rw [hn₂_eq, real_inner_smul_left, hwy, mul_one]
    exact ⟨⟪e₂, y⟫, by rw [← hn₂y]; exact hdecomp₂ y⟩
  obtain ⟨a, b, hab, hFw₂_seg, hFw₂_diam⟩ := convex_compact_line_eq_segment
    (exposedFace_isCompact hK2₀_comp w₂) (exposedFace_convex hK2₀_conv w₂)
    (exposedFace_nonempty hK2₀_comp ⟨0, interior_subset h0_K2₀⟩ w₂) he₂ hFw₂_line
  have hab_lt : a < b := by
    obtain ⟨c, hc⟩ := facetRelint_nonempty (by omega) h0_K2₀ hW2 hw₂W
    have hall : ∀ w' ∈ W2.erase w₂, ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ⟪w', c + t • e₂⟫ < 1 := fun w' hw' => by
      have hne := (Finset.mem_erase.mp hw').1
      have hw'W := (Finset.mem_erase.mp hw').2
      have hcont : Continuous (fun t : ℝ => ⟪w', c + t • e₂⟫) :=
        continuous_const.inner (continuous_const.add (continuous_id.smul continuous_const))
      exact hcont.continuousAt.eventually_mem (Iio_mem_nhds (by simpa using hc.2 w' hw'W hne))
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp ((Filter.eventually_all_finset _).mpr hall)
    have hwe : ⟪w₂, e₂⟫ = 0 := by
      rw [hw₂_eq, real_inner_smul_left, hn₂e₂, mul_zero]
    have hp : c + (δ / 2) • e₂ ∈ exposedFace K2₀ w₂ :=
      facetRelint_subset_exposedFace (by omega) h0_K2₀ hW2 hw₂W
        ⟨by rw [inner_add_right, real_inner_smul_right, hc.1, hwe, mul_zero, add_zero],
         fun w' hw' hne => hball (by
          rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos (half_pos hδ)]; linarith)
          w' (Finset.mem_erase.mpr ⟨hne, hw'⟩)⟩
    have hcF : c ∈ exposedFace K2₀ w₂ := facetRelint_subset_exposedFace (by omega) h0_K2₀ hW2 hw₂W hc
    have hdist := Metric.dist_le_diam_of_mem (exposedFace_isCompact hK2₀_comp w₂).isBounded hp hcF
    rw [hFw₂_diam, dist_eq_norm, add_sub_cancel_left, norm_smul, he₂, mul_one,
      Real.norm_eq_abs, abs_of_pos (half_pos hδ)] at hdist
    linarith
  let ℓ := (b - a) / 2
  have hℓ : 0 < ℓ := half_pos (sub_pos.mpr hab_lt)
  let u₂ := ℓ • e₂
  let u := ιV u₂
  have hu0 : u ≠ 0 := by
    intro h
    have h1 : u₂ = 0 := ιV.injective (by simpa [u] using h)
    have h2 := norm_eq_zero.mpr h1
    dsimp [u₂] at h2; rw [norm_smul, he₂, mul_one, Real.norm_eq_abs, abs_of_pos hℓ] at h2
    linarith
  -- Opposite face exposedFace K2₀ (-w₂) is reflection of exposedFace K2₀ w₂!
  obtain ⟨c₂, hc₂⟩ := hK2₀_symm
  have hFopp_eq : exposedFace K2₀ (-w₂) = (fun y => (2 : ℝ) • c₂ - y) '' exposedFace K2₀ w₂ := by
    have hsup_opp : supportFn K2₀ (-w₂) = 1 - ⟪w₂, (2 : ℝ) • c₂⟫ := by
      have hset : K2₀ = (fun y => (2 : ℝ) • c₂ + y) '' (-K2₀) := by
        ext y; simp only [mem_image, Set.mem_neg]
        constructor
        · intro hy; refine ⟨y - (2 : ℝ) • c₂, ?_, by abel⟩
          simpa [sub_eq_add_neg, neg_add, add_comm] using (hc₂ y).mp hy
        · rintro ⟨z, hz, rfl⟩; apply (hc₂ _).mpr
          have : (2 : ℝ) • c₂ - ((2 : ℝ) • c₂ + z) = -z := by abel
          rwa [this]
      have h1 := supportFn_vadd hK2₀_comp.neg ⟨0, by simpa using interior_subset h0_K2₀⟩ ((2 : ℝ) • c₂) w₂
      rw [← hset, supportFn_neg hK2₀_comp ⟨0, interior_subset h0_K2₀⟩, hFw₂_sup] at h1
      linarith
    ext y; simp only [exposedFace, Set.mem_ofPred_eq, mem_image, hsup_opp, hFw₂_sup]
    constructor
    · rintro ⟨hyK, hEq⟩
      refine ⟨(2 : ℝ) • c₂ - y, ⟨(hc₂ y).mp hyK, ?_⟩, by abel⟩
      rw [inner_sub_right]; rw [inner_neg_left] at hEq; linarith
    · rintro ⟨z, ⟨hzK, hzEq⟩, rfl⟩
      refine ⟨(hc₂ z).mp hzK, ?_⟩
      rw [inner_neg_left, inner_sub_right, hzEq]; ring
  have hβpos : 0 < supportFn K2₀ (-w₂) := by
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at h0_K2₀
    obtain ⟨r, hr, hball⟩ := h0_K2₀
    have hm : (-(r / 2)) • n₂ ∈ K2₀ := hball (by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, hn₂, mul_one,
        Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hr)]; linarith)
    have h := inner_le_supportFn hK2₀_comp hm (-w₂)
    have hval : ⟪-w₂, (-(r / 2)) • n₂⟫ = (r / 2) * ‖w₂‖ := by
      conv_lhs => rw [hw₂_eq]
      rw [inner_neg_left, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hn₂]; ring
    rw [hval] at h; exact lt_of_lt_of_le (by positivity) h
  have hK2₀_peel : K2₀ = {y | y + u₂ ∈ K2₀ ∧ y - u₂ ∈ K2₀} + segment ℝ (-u₂) u₂ :=
    peel_2d_of_eq_opp_edge hK2₀_comp hK2₀_conv he₂ hn₂_eq hn₂e₂ hdecomp₂ hFw₂_sup hβpos hab_lt hFw₂_seg
      (p_bot_a := (2 : ℝ) • c₂ - (‖w₂‖⁻¹ • n₂ + b • e₂))
      (p_bot_b := (2 : ℝ) • c₂ - (‖w₂‖⁻¹ • n₂ + a • e₂))
      (hFopp_eq.symm ▸ ⟨‖w₂‖⁻¹ • n₂ + b • e₂, hFw₂_seg.symm ▸ right_mem_segment ℝ _ _, rfl⟩)
      (hFopp_eq.symm ▸ ⟨‖w₂‖⁻¹ • n₂ + a • e₂, hFw₂_seg.symm ▸ left_mem_segment ℝ _ _, rfl⟩)
      (by rw [sub_smul]; abel)
  -- Transport peeling back to K₀ = convexHull ℝ (S.image (-x₀ + ·)) = ιV '' K2₀!
  let S₀ := S.image (fun x => -x₀ + x)
  have hK₀_eq : convexHull ℝ (S₀ : Set (EuclideanSpace ℝ (Fin 3))) = ιV '' K2₀ := by
    have h1 : convexHull ℝ (S₀ : Set (EuclideanSpace ℝ (Fin 3))) = (fun x => -x₀ + x) '' K := by
      dsimp [S₀, K]; rw [Finset.coe_image]
      exact ((AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin 3)) (-x₀)).toAffineMap.image_convexHull _).symm
    exact h1.trans hK₀_eq_ιV
  have hpeel3 : convexHull ℝ (S₀ : Set (EuclideanSpace ℝ (Fin 3))) =
      {x | x + u ∈ convexHull ℝ (S₀ : Set (EuclideanSpace ℝ (Fin 3))) ∧ x - u ∈ convexHull ℝ (S₀ : Set (EuclideanSpace ℝ (Fin 3)))} +
      segment ℝ (-u) u := by
    rw [hK₀_eq]
    ext z
    simp only [Set.mem_add, mem_image, Set.mem_ofPred_eq, mem_symm_segment_iff]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [hK2₀_peel] at hy
      obtain ⟨y', hy', w', hw', rfl⟩ := hy
      obtain ⟨t, ht, rfl⟩ := (mem_symm_segment_iff u₂ w').mp hw'
      refine ⟨ιV y', ⟨⟨y' + u₂, hy'.1, by simp [u, map_add]⟩,
        ⟨y' - u₂, hy'.2, by simp [u, map_sub]⟩⟩, t • u, ⟨t, ht, rfl⟩, ?_⟩
      simp [u, map_add, map_smul]
    · rintro ⟨x', ⟨⟨y₁, hy₁, hy₁Eq⟩, ⟨y₂, hy₂, hy₂Eq⟩⟩, _, ⟨t, ht, rfl⟩, rfl⟩
      have hx'_eq : x' = ιV (y₁ - u₂) := by
        rw [map_sub, hy₁Eq]; dsimp [u]; abel
      have hy₁₂ : y₁ - u₂ - u₂ = y₂ := ιV.injective (by
        rw [map_sub, ← hx'_eq, hy₂Eq])
      have hy'_mem : y₁ - u₂ ∈ {y | y + u₂ ∈ K2₀ ∧ y - u₂ ∈ K2₀} :=
        ⟨by simpa using hy₁, hy₁₂ ▸ hy₂⟩
      refine ⟨(y₁ - u₂) + t • u₂, ?_, by rw [map_add, map_smul, ← hx'_eq]⟩
      rw [hK2₀_peel]
      exact Set.add_mem_add hy'_mem ((mem_symm_segment_iff u₂ _).mpr ⟨t, ht, rfl⟩)
  have hface3 : ∃ v x', ⟪v, u⟫ = 0 ∧
      exposedFace (convexHull ℝ (S₀ : Set (EuclideanSpace ℝ (Fin 3)))) v = segment ℝ (x' - u) (x' + u) := by
    let x₂' := ‖w₂‖⁻¹ • n₂ + ((a + b) / 2) • e₂
    refine ⟨ιV w₂, ιV x₂', ?_, ?_⟩
    · dsimp [u, u₂]
      rw [ιV.inner_map_map, real_inner_smul_right]
      rw [hw₂_eq, real_inner_smul_left, hn₂e₂]; ring
    · rw [hK₀_eq]
      have hsup3 : supportFn (ιV '' K2₀) (ιV w₂) = supportFn K2₀ w₂ := by
        unfold supportFn; congr 1; ext r
        simp only [mem_image]
        constructor
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, (ιV.inner_map_map w₂ y).symm⟩
        · rintro ⟨y, hy, rfl⟩; exact ⟨ιV y, ⟨y, hy, rfl⟩, ιV.inner_map_map w₂ y⟩
      have hF3_eq : exposedFace (ιV '' K2₀) (ιV w₂) = ιV '' exposedFace K2₀ w₂ := by
        ext z; simp only [exposedFace, Set.mem_ofPred_eq, mem_image, hsup3]
        constructor
        · rintro ⟨⟨y, hy, rfl⟩, hEq⟩
          rw [ιV.inner_map_map] at hEq; exact ⟨y, ⟨hy, hEq⟩, rfl⟩
        · rintro ⟨y, ⟨hy, hEq⟩, rfl⟩
          exact ⟨⟨y, hy, rfl⟩, by rw [ιV.inner_map_map, hEq]⟩
      have hseg_img : ιV '' segment ℝ (‖w₂‖⁻¹ • n₂ + a • e₂) (‖w₂‖⁻¹ • n₂ + b • e₂) =
          segment ℝ (ιV (‖w₂‖⁻¹ • n₂ + a • e₂)) (ιV (‖w₂‖⁻¹ • n₂ + b • e₂)) :=
        image_segment ℝ ιV.toLinearMap.toAffineMap _ _
      rw [hF3_eq, hFw₂_seg, hseg_img]
      congr 1
      · dsimp [x₂', u, u₂, ℓ]; rw [← map_sub]; congr 1
        rw [add_sub_assoc, ← sub_smul]; congr 2; ring
      · dsimp [x₂', u, u₂, ℓ]; rw [← map_add]; congr 1
        rw [add_assoc, ← add_smul]; congr 2; ring
  exact ⟨x₀, u, hu0, hpeel3, hface3⟩

/-- Dimension-3 edge-lifting step: pick an exposed 1D edge [a₃, b₃] of K₀ with direction d and length 2ℓ. -/
private lemma zonotope_dim3_pick_edge
    {S₀ : Finset (EuclideanSpace ℝ (Fin 3))} (hS₀_ne : S₀.Nonempty)
    (h0_K₀ : (0 : EuclideanSpace ℝ (Fin 3)) ∈
      interior (convexHull ℝ (S₀ : Set (EuclideanSpace ℝ (Fin 3))))) :
    ∃ (d v₀ a₃ b₃ : EuclideanSpace ℝ (Fin 3)) (ℓ : ℝ),
      ‖d‖ = 1 ∧ 0 < ℓ ∧ ⟪v₀, d⟫ = 0 ∧ b₃ - a₃ = (2 * ℓ) • d ∧
      exposedFace (convexHull ℝ (S₀ : Set (EuclideanSpace ℝ (Fin 3)))) v₀ = segment ℝ a₃ b₃ := by
  classical
  set K₀ := convexHull ℝ (S₀ : Set (EuclideanSpace ℝ (Fin 3)))
  have hK₀_comp : IsCompact K₀ := S₀.finite_toSet.isCompact_convexHull ℝ
  have hK₀_conv : Convex ℝ K₀ := convex_convexHull ℝ _
  -- Step 1: Pick a 2D facet normal w ∈ W of K₀!
  have hWfin := polarBody_extremePoints_finite S₀
  let W := hWfin.toFinset
  have hW : (W : Set (EuclideanSpace ℝ (Fin 3))) = (polarBody K₀).extremePoints ℝ := hWfin.coe_toFinset
  obtain ⟨RK, hRK⟩ := hK₀_comp.isBounded.subset_closedBall 0
  have hRK0 : 0 ≤ RK := by
    have := hRK (interior_subset h0_K₀); simpa [Metric.mem_closedBall] using this
  have hWne : W.Nonempty := by
    by_contra hWe; rw [Finset.not_nonempty_iff_eq_empty] at hWe
    let big : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![RK + 1, 0, 0]
    have hbig : big ∈ K₀ := by
      rw [mem_iff_forall_polar_extreme h0_K₀ hW]
      intro w hw; rw [hWe] at hw; exact absurd hw (Finset.notMem_empty _)
    have hbn := hRK hbig; rw [Metric.mem_closedBall, dist_zero_right] at hbn
    have hge : |big 0| ≤ ‖big‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le big 0
    have h0v : big 0 = RK + 1 := rfl
    rw [h0v, abs_of_pos (by linarith)] at hge; linarith
  obtain ⟨w, hwW⟩ := hWne
  have hw0 : w ≠ 0 := polar_extreme_ne_zero (by omega) hW hwW
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hFw_sup : supportFn K₀ w = 1 := polar_extreme_supportFn_eq_one (by omega) h0_K₀ hW hwW
  obtain ⟨p_fac, hp_fac⟩ := facetRelint_nonempty (by omega) h0_K₀ hW hwW
  -- Step 2: Identify exposedFace K₀ w with a 2D polytope F2 ⊂ ℝ² (0 ∈ interior F2) and pick an edge!
  let w₀ := ‖w‖⁻¹ • w
  have hw₀_norm : ‖w₀‖ = 1 := by
    dsimp [w₀]; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hwn.ne']
  obtain ⟨bw, hbw0⟩ := exists_orthonormalBasis_with_first w₀ hw₀_norm
  let ιw : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun y => y 0 • bw 1 + y 1 • bw 2
      map_add' := fun x y => by simp only [PiLp.add_apply, add_smul]; abel
      map_smul' := fun r x => by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul]
      norm_map' := fun y => by
        have h11 : ⟪bw 1, bw 1⟫ = 1 := by rw [real_inner_self_eq_norm_sq, bw.orthonormal.1 1, one_pow]
        have h22 : ⟪bw 2, bw 2⟫ = 1 := by rw [real_inner_self_eq_norm_sq, bw.orthonormal.1 2, one_pow]
        have h12 : ⟪bw 1, bw 2⟫ = 0 := bw.orthonormal.2 (by decide)
        have hsq : ‖y 0 • bw 1 + y 1 • bw 2‖ ^ 2 = ‖y‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
          conv_rhs => rw [PiLp.inner_apply, Fin.sum_univ_two]
          simp only [RCLike.inner_apply, conj_trivial, inner_add_left, inner_add_right,
            real_inner_smul_left, real_inner_smul_right, h11, h22, h12, real_inner_comm (bw 1) (bw 2)]; ring
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }
  let πw : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun z => WithLp.toLp 2 ![⟪bw 1, z⟫, ⟪bw 2, z⟫]
      map_add' := fun x y => by ext i; fin_cases i <;> simp [inner_add_right]
      map_smul' := fun r x => by ext i; fin_cases i <;> simp [real_inner_smul_right] }
  have hιw_orth : ∀ y, ⟪w, ιw y⟫ = 0 := fun y => by
    have hw_eq : w = ‖w‖ • bw 0 := by
      rw [hbw0]; dsimp [w₀]; rw [smul_smul, mul_inv_cancel₀ hwn.ne', one_smul]
    rw [hw_eq]; change ⟪‖w‖ • bw 0, y 0 • bw 1 + y 1 • bw 2⟫ = 0
    rw [real_inner_smul_left, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      bw.orthonormal.2 (by decide : (0 : Fin 3) ≠ 1),
      bw.orthonormal.2 (by decide : (0 : Fin 3) ≠ 2)]; ring
  have hιw_πw : ∀ z, ⟪w, z⟫ = 0 → ιw (πw z) = z := fun z hzw => by
    have h0z : ⟪bw 0, z⟫ = 0 := by
      rw [hbw0]; dsimp [w₀]; rw [real_inner_smul_left, hzw, mul_zero]
    have hsum := bw.sum_repr z
    rw [Fin.sum_univ_three, bw.repr_apply_apply, bw.repr_apply_apply, bw.repr_apply_apply,
      h0z, zero_smul, zero_add] at hsum
    exact hsum
  let SF := S₀.filter (fun s => ⟪w, s⟫ = 1)
  have hF_hull : exposedFace K₀ w = convexHull ℝ (SF : Set (EuclideanSpace ℝ (Fin 3))) := by
    have h := exposedFace_convexHull_filter S₀ hS₀_ne w
    change exposedFace K₀ w = convexHull ℝ ((S₀.filter (fun s => ⟪w, s⟫ = supportFn K₀ w)) : Set (EuclideanSpace ℝ (Fin 3))) at h
    rwa [hFw_sup] at h
  let SF2 : Finset (EuclideanSpace ℝ (Fin 2)) := SF.image (fun s => πw (s - p_fac))
  let F2 := convexHull ℝ (SF2 : Set (EuclideanSpace ℝ (Fin 2)))
  have hF_img : exposedFace K₀ w = (fun y => p_fac + ιw y) '' F2 := by
    have haff : (fun y => p_fac + ιw y) '' F2 =
        convexHull ℝ ((fun y => p_fac + ιw y) '' (SF2 : Set (EuclideanSpace ℝ (Fin 2)))) := by
      let Amap : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3) :=
        (AffineMap.const ℝ _ p_fac) + ιw.toLinearMap.toAffineMap
      have hA : ∀ y, Amap y = p_fac + ιw y := fun _ => rfl
      simpa [hA] using Amap.image_convexHull (SF2 : Set (EuclideanSpace ℝ (Fin 2)))
    rw [haff, hF_hull]; congr 1
    ext z; simp only [SF2, Finset.coe_image, mem_image, Finset.mem_coe, SF, Finset.mem_filter]
    constructor
    · rintro ⟨hzS₀, hwz⟩
      refine ⟨πw (z - p_fac), ⟨z, ⟨hzS₀, hwz⟩, rfl⟩, ?_⟩
      rw [hιw_πw _ (by rw [inner_sub_right, hwz, hp_fac.1, sub_self])]; abel
    · rintro ⟨_, ⟨s, ⟨hsS₀, hws⟩, rfl⟩, rfl⟩
      rw [hιw_πw _ (by rw [inner_sub_right, hws, hp_fac.1, sub_self])]
      exact ⟨by simpa using hsS₀, by simpa using hws⟩
  have hF2_mem : ∀ y, y ∈ F2 ↔ p_fac + ιw y ∈ exposedFace K₀ w := fun y => by
    rw [hF_img]; constructor
    · exact fun hy => ⟨y, hy, rfl⟩
    · rintro ⟨y', hy', hEq⟩; rwa [← ιw.injective (add_left_cancel hEq)]
  have h0_F2 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior F2 := by
    have hall : ∀ w' ∈ W.erase w, ∀ᶠ y : EuclideanSpace ℝ (Fin 2) in 𝓝 0, ⟪w', p_fac + ιw y⟫ < 1 := by
      intro w' hw'
      have hne := (Finset.mem_erase.mp hw').1
      have hw'W := (Finset.mem_erase.mp hw').2
      have hcont : Continuous (fun y => ⟪w', p_fac + ιw y⟫) :=
        continuous_const.inner (continuous_const.add ιw.continuous)
      exact hcont.continuousAt.eventually_mem (Iio_mem_nhds (by simpa using hp_fac.2 w' hw'W hne))
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp ((Filter.eventually_all_finset _).mpr hall)
    refine mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨δ, hδ, fun y hy => ?_⟩)
    rw [hF2_mem]
    exact facetRelint_subset_exposedFace (by omega) h0_K₀ hW hwW
      ⟨by rw [inner_add_right, hp_fac.1, hιw_orth, add_zero],
       fun w' hw' hne => hball hy w' (Finset.mem_erase.mpr ⟨hne, hw'⟩)⟩
  have hF2_comp : IsCompact F2 := SF2.finite_toSet.isCompact_convexHull ℝ
  have hF2_conv : Convex ℝ F2 := convex_convexHull ℝ _
  have hWF2fin := polarBody_extremePoints_finite SF2
  let WF2 := hWF2fin.toFinset
  have hWF2 : (WF2 : Set (EuclideanSpace ℝ (Fin 2))) = (polarBody F2).extremePoints ℝ := hWF2fin.coe_toFinset
  obtain ⟨RF2, hRF2⟩ := hF2_comp.isBounded.subset_closedBall 0
  have hRF20 : 0 ≤ RF2 := by
    have := hRF2 (interior_subset h0_F2); simpa [Metric.mem_closedBall] using this
  have hWF2ne : WF2.Nonempty := by
    by_contra hWe; rw [Finset.not_nonempty_iff_eq_empty] at hWe
    let big : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![RF2 + 1, 0]
    have hbig : big ∈ F2 := by
      rw [mem_iff_forall_polar_extreme h0_F2 hWF2]
      intro z hz; rw [hWe] at hz; exact absurd hz (Finset.notMem_empty _)
    have hbn := hRF2 hbig; rw [Metric.mem_closedBall, dist_zero_right] at hbn
    have hge : |big 0| ≤ ‖big‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le big 0
    have h0v : big 0 = RF2 + 1 := rfl
    rw [h0v, abs_of_pos (by linarith)] at hge; linarith
  obtain ⟨w₂, hw₂W⟩ := hWF2ne
  have hw₂0 : w₂ ≠ 0 := polar_extreme_ne_zero (by omega) hWF2 hw₂W
  have hw₂n : 0 < ‖w₂‖ := norm_pos_iff.mpr hw₂0
  obtain ⟨n₂, hn₂, hw₂_eq, hn₂_eq⟩ := exists_unit_of_ne_zero hw₂0
  obtain ⟨e₂, he₂, hn₂e₂, hdecomp₂⟩ := perp_unit_2d n₂ hn₂
  have hFw₂_sup : supportFn F2 w₂ = 1 := polar_extreme_supportFn_eq_one (by omega) h0_F2 hWF2 hw₂W
  have hFw₂_line : ∀ y ∈ exposedFace F2 w₂, ∃ t : ℝ, y = ‖w₂‖⁻¹ • n₂ + t • e₂ := fun y hy => by
    have hwy : ⟪w₂, y⟫ = 1 := hFw₂_sup ▸ hy.2
    have hn₂y : ⟪n₂, y⟫ = ‖w₂‖⁻¹ := by rw [hn₂_eq, real_inner_smul_left, hwy, mul_one]
    exact ⟨⟪e₂, y⟫, by rw [← hn₂y]; exact hdecomp₂ y⟩
  obtain ⟨a, b, hab, hFw₂_seg, hFw₂_diam⟩ := convex_compact_line_eq_segment
    (exposedFace_isCompact hF2_comp w₂) (exposedFace_convex hF2_conv w₂)
    (exposedFace_nonempty hF2_comp ⟨0, interior_subset h0_F2⟩ w₂) he₂ hFw₂_line
  have hab_lt : a < b := by
    obtain ⟨c, hc⟩ := facetRelint_nonempty (by omega) h0_F2 hWF2 hw₂W
    have hall : ∀ w' ∈ WF2.erase w₂, ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ⟪w', c + t • e₂⟫ < 1 := fun w' hw' => by
      have hne := (Finset.mem_erase.mp hw').1
      have hw'W := (Finset.mem_erase.mp hw').2
      have hcont : Continuous (fun t : ℝ => ⟪w', c + t • e₂⟫) :=
        continuous_const.inner (continuous_const.add (continuous_id.smul continuous_const))
      exact hcont.continuousAt.eventually_mem (Iio_mem_nhds (by simpa using hc.2 w' hw'W hne))
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp ((Filter.eventually_all_finset _).mpr hall)
    have hwe : ⟪w₂, e₂⟫ = 0 := by
      rw [hw₂_eq, real_inner_smul_left, hn₂e₂, mul_zero]
    have hp : c + (δ / 2) • e₂ ∈ exposedFace F2 w₂ :=
      facetRelint_subset_exposedFace (by omega) h0_F2 hWF2 hw₂W
        ⟨by rw [inner_add_right, real_inner_smul_right, hc.1, hwe, mul_zero, add_zero],
         fun w' hw' hne => hball (by
          rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos (half_pos hδ)]; linarith)
          w' (Finset.mem_erase.mpr ⟨hne, hw'⟩)⟩
    have hcF : c ∈ exposedFace F2 w₂ := facetRelint_subset_exposedFace (by omega) h0_F2 hWF2 hw₂W hc
    have hdist := Metric.dist_le_diam_of_mem (exposedFace_isCompact hF2_comp w₂).isBounded hp hcF
    rw [hFw₂_diam, dist_eq_norm, add_sub_cancel_left, norm_smul, he₂, mul_one,
      Real.norm_eq_abs, abs_of_pos (half_pos hδ)] at hdist
    linarith
  -- Step 3: Lift edge [a_3, b_3] to an exposed face of K₀ via v₀ = w + t • ιw w₂!
  let a₃ := p_fac + ιw (‖w₂‖⁻¹ • n₂ + a • e₂)
  let b₃ := p_fac + ιw (‖w₂‖⁻¹ • n₂ + b • e₂)
  let ℓ := (b - a) / 2
  have hℓ : 0 < ℓ := half_pos (sub_pos.mpr hab_lt)
  let d := ιw e₂
  have hd_norm : ‖d‖ = 1 := by dsimp [d]; rw [ιw.norm_map, he₂]
  let n₃ := ιw w₂
  have hdn₃ : ⟪n₃, d⟫ = 0 := by
    dsimp [n₃, d]; rw [ιw.inner_map_map, hw₂_eq, real_inner_smul_left, hn₂e₂, mul_zero]
  have hdw : ⟪w, d⟫ = 0 := hιw_orth e₂
  -- Choose small t > 0 so that v₀ = w + t • n₃ exposes segment ℝ a₃ b₃ in K₀!
  let S_off := S₀.filter (fun s => ⟪w, s⟫ ≠ 1)
  have hS_off_lt : ∀ s ∈ S_off, ⟪w, s⟫ < 1 := fun s hs => by
    have hs' := Finset.mem_filter.mp hs
    exact lt_of_le_of_ne ((mem_iff_forall_polar_extreme h0_K₀ hW s).mp
      (subset_convexHull ℝ _ (Finset.mem_coe.mpr hs'.1)) w hwW) hs'.2
  let M_n := 1 + ‖n₃‖ * (RK + ‖p_fac‖ + 1) + |⟪n₃, p_fac⟫|
  have hMn : 0 < M_n := by positivity
  have hex_t : ∃ t : ℝ, 0 < t ∧ ∀ s ∈ S_off, ⟪w + t • n₃, s⟫ < 1 + t * (⟪n₃, p_fac⟫ + 1) := by
    by_cases hne_off : S_off.Nonempty
    · let gap := S_off.inf' hne_off (fun s => 1 - ⟪w, s⟫)
      have hgap : 0 < gap := by
        rw [Finset.lt_inf'_iff]
        exact fun s hs => sub_pos.mpr (hS_off_lt s hs)
      refine ⟨gap / (2 * M_n), by positivity, fun s hs => ?_⟩
      have h1 : gap ≤ 1 - ⟪w, s⟫ := Finset.inf'_le (fun z => 1 - ⟪w, z⟫) hs
      have hsn : ‖s‖ ≤ RK := by
        simpa [Metric.mem_closedBall] using hRK (subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_filter.mp hs).1))
      have hns : ⟪n₃, s⟫ ≤ ‖n₃‖ * RK :=
        le_trans (real_inner_le_norm n₃ s) (mul_le_mul_of_nonneg_left hsn (norm_nonneg _))
      have hdiff_le : ⟪n₃, s⟫ - (⟪n₃, p_fac⟫ + 1) ≤ M_n := by
        have h2 : -⟪n₃, p_fac⟫ ≤ |⟪n₃, p_fac⟫| := neg_le_abs _
        have h3 : 0 ≤ ‖n₃‖ * (‖p_fac‖ + 1) := by positivity
        dsimp [M_n]; linarith
      rw [inner_add_left, real_inner_smul_left]
      have hmul : (gap / (2 * M_n)) * (⟪n₃, s⟫ - (⟪n₃, p_fac⟫ + 1)) ≤ gap / 2 := by
        calc (gap / (2 * M_n)) * (⟪n₃, s⟫ - (⟪n₃, p_fac⟫ + 1))
            ≤ (gap / (2 * M_n)) * M_n := mul_le_mul_of_nonneg_left hdiff_le (by positivity)
          _ = gap / 2 := by field_simp [hMn.ne']
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne_off
      exact ⟨1, zero_lt_one, fun s hs => by rw [hne_off] at hs; exact absurd hs (Finset.notMem_empty _)⟩
  obtain ⟨t₀, ht₀, ht₀_off⟩ := hex_t
  let v₀ := w + t₀ • n₃
  have hv₀d : ⟪v₀, d⟫ = 0 := by
    dsimp [v₀]; rw [inner_add_left, real_inner_smul_left, hdw, hdn₃]; ring
  have hv₀_sup : supportFn K₀ v₀ = 1 + t₀ * (⟪n₃, p_fac⟫ + 1) := by
    have hle_S₀ : ∀ s ∈ S₀, ⟪v₀, s⟫ ≤ 1 + t₀ * (⟪n₃, p_fac⟫ + 1) := by
      intro s hs
      by_cases hws : ⟪w, s⟫ = 1
      · have hsF : s ∈ exposedFace K₀ w :=
          ⟨subset_convexHull ℝ _ (Finset.mem_coe.mpr hs), hFw_sup ▸ hws⟩
        rw [hF_img] at hsF
        obtain ⟨y, hyF2, rfl⟩ := hsF
        have hy_le : ⟪w₂, y⟫ ≤ 1 := hFw₂_sup ▸ inner_le_supportFn hF2_comp hyF2 w₂
        dsimp [v₀, n₃]
        rw [inner_add_left, real_inner_smul_left, inner_add_right, hp_fac.1, hιw_orth, add_zero,
          inner_add_right, ιw.inner_map_map]
        have := mul_le_mul_of_nonneg_left hy_le ht₀.le
        linarith
      · exact (ht₀_off s (Finset.mem_filter.mpr ⟨hs, hws⟩)).le
    have ha₃_mem : a₃ ∈ K₀ := by
      have : ‖w₂‖⁻¹ • n₂ + a • e₂ ∈ F2 := (hFw₂_seg ▸ left_mem_segment ℝ _ _).1
      exact ((hF2_mem _).mp this).1
    have ha₃_val : ⟪v₀, a₃⟫ = 1 + t₀ * (⟪n₃, p_fac⟫ + 1) := by
      have h1 : ⟪w₂, ‖w₂‖⁻¹ • n₂ + a • e₂⟫ = 1 :=
        hFw₂_sup ▸ (hFw₂_seg ▸ left_mem_segment ℝ _ _).2
      dsimp [v₀, a₃, n₃]
      rw [inner_add_left, real_inner_smul_left, inner_add_right, hp_fac.1, hιw_orth, add_zero,
        inner_add_right, ιw.inner_map_map, h1]
    apply le_antisymm
    · rw [supportFn_le_iff hK₀_comp ⟨0, interior_subset h0_K₀⟩]
      have hsub : K₀ ⊆ {x | ⟪v₀, x⟫ ≤ 1 + t₀ * (⟪n₃, p_fac⟫ + 1)} :=
        convexHull_min (fun s hs => hle_S₀ s (Finset.mem_coe.mp hs))
          (fun x hx y hy r₁ r₂ hr₁ hr₂ hr12 => by
            simp only [Set.mem_ofPred_eq, inner_add_right, real_inner_smul_right] at hx hy ⊢
            have h1 := mul_le_mul_of_nonneg_left hx hr₁
            have h2 := mul_le_mul_of_nonneg_left hy hr₂
            have h3 : r₁ * (1 + t₀ * (⟪n₃, p_fac⟫ + 1)) + r₂ * (1 + t₀ * (⟪n₃, p_fac⟫ + 1)) =
                1 + t₀ * (⟪n₃, p_fac⟫ + 1) := by linear_combination (1 + t₀ * (⟪n₃, p_fac⟫ + 1)) * hr12
            linarith)
      exact hsub
    · rw [← ha₃_val]; exact inner_le_supportFn hK₀_comp ha₃_mem v₀
  have hFv₀_eq : exposedFace K₀ v₀ = segment ℝ a₃ b₃ := by
    have hF_v₀_sub_F : exposedFace K₀ v₀ ⊆ exposedFace K₀ w := by
      rw [exposedFace_convexHull_filter S₀ hS₀_ne v₀]
      refine convexHull_min ?_ (exposedFace_convex hK₀_conv w)
      intro s hs
      rw [Finset.mem_coe, Finset.mem_filter] at hs
      have hws : ⟪w, s⟫ = 1 := by
        by_contra hne
        have hlt := ht₀_off s (Finset.mem_filter.mpr ⟨hs.1, hne⟩)
        linarith [hs.2, hv₀_sup]
      exact ⟨subset_convexHull ℝ _ (Finset.mem_coe.mpr hs.1), hFw_sup ▸ hws⟩
    have himg_eq : exposedFace K₀ v₀ = (fun y => p_fac + ιw y) '' exposedFace F2 w₂ := by
      ext z
      constructor
      · intro hz
        have hzF := hF_v₀_sub_F hz
        rw [hF_img] at hzF
        obtain ⟨y, hyF2, rfl⟩ := hzF
        refine ⟨y, ⟨hyF2, ?_⟩, rfl⟩
        have hvz := hz.2
        rw [hv₀_sup] at hvz
        dsimp [v₀, n₃] at hvz
        rw [inner_add_left, real_inner_smul_left, inner_add_right, hp_fac.1, hιw_orth, add_zero,
          inner_add_right, ιw.inner_map_map] at hvz
        have hdiff0 : t₀ * (⟪w₂, y⟫ - 1) = 0 := by linarith
        have hy1 := (mul_eq_zero.mp hdiff0).resolve_left ht₀.ne'
        rw [hFw₂_sup]; linarith
      · rintro ⟨y, hyE, rfl⟩
        refine ⟨((hF2_mem y).mp hyE.1).1, ?_⟩
        rw [hv₀_sup]
        have hyw : ⟪w₂, y⟫ = 1 := hFw₂_sup ▸ hyE.2
        dsimp [v₀, n₃]
        rw [inner_add_left, real_inner_smul_left, inner_add_right, hp_fac.1, hιw_orth, add_zero,
          inner_add_right, ιw.inner_map_map, hyw]
    rw [himg_eq, hFw₂_seg]
    let Amap : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3) :=
      (AffineMap.const ℝ _ p_fac) + ιw.toLinearMap.toAffineMap
    have hA : ∀ y, Amap y = p_fac + ιw y := fun _ => rfl
    have hseg := image_segment ℝ Amap (‖w₂‖⁻¹ • n₂ + a • e₂) (‖w₂‖⁻¹ • n₂ + b • e₂)
    simpa only [hA] using hseg
  have hdiff : b₃ - a₃ = (2 * ℓ) • d := by
    dsimp [a₃, b₃, d, ℓ]
    have hsub : (‖w₂‖⁻¹ • n₂ + b • e₂) - (‖w₂‖⁻¹ • n₂ + a • e₂) = (b - a) • e₂ := by
      rw [sub_smul]; abel
    calc p_fac + ιw (‖w₂‖⁻¹ • n₂ + b • e₂) - (p_fac + ιw (‖w₂‖⁻¹ • n₂ + a • e₂))
        = ιw ((‖w₂‖⁻¹ • n₂ + b • e₂) - (‖w₂‖⁻¹ • n₂ + a • e₂)) := by rw [map_sub]; abel
      _ = ιw ((b - a) • e₂) := by rw [hsub]
      _ = (2 * ((b - a) / 2)) • ιw e₂ := by rw [map_smul]; congr 1; ring
  exact ⟨d, v₀, a₃, b₃, ℓ, hd_norm, hℓ, hv₀d, hdiff, hFv₀_eq⟩

/-- Dimension-3 shadow-peeling step: given an exposed edge [a₃, b₃] along d of length 2ℓ,
every d-fiber has length ≥ 2ℓ, so K₀ = K₀' + [-u, u] for u = ℓ • d. -/
private lemma zonotope_dim3_shadow_peel
    {S₀ : Finset (EuclideanSpace ℝ (Fin 3))}
    (h0_K₀ : (0 : EuclideanSpace ℝ (Fin 3)) ∈
      interior (convexHull ℝ (S₀ : Set (EuclideanSpace ℝ (Fin 3)))))
    (hsymm₀ : ∀ v : EuclideanSpace ℝ (Fin 3),
      IsCentSymm (exposedFace (convexHull ℝ (S₀ : Set (EuclideanSpace ℝ (Fin 3)))) v))
    {d v₀ a₃ b₃ : EuclideanSpace ℝ (Fin 3)} {ℓ : ℝ}
    (hd_norm : ‖d‖ = 1) (hℓ : 0 < ℓ) (hv₀d : ⟪v₀, d⟫ = 0)
    (hdiff : b₃ - a₃ = (2 * ℓ) • d)
    (hFv₀_eq : exposedFace (convexHull ℝ (S₀ : Set (EuclideanSpace ℝ (Fin 3)))) v₀ = segment ℝ a₃ b₃) :
    let K₀ := convexHull ℝ (S₀ : Set (EuclideanSpace ℝ (Fin 3)))
    let u := ℓ • d
    u ≠ 0 ∧
    K₀ = {x | x + u ∈ K₀ ∧ x - u ∈ K₀} + segment ℝ (-u) u ∧
    (∃ v x', ⟪v, u⟫ = 0 ∧ exposedFace K₀ v = segment ℝ (x' - u) (x' + u)) := by
  classical
  dsimp only
  set K₀ := convexHull ℝ (S₀ : Set (EuclideanSpace ℝ (Fin 3)))
  have hK₀_comp : IsCompact K₀ := S₀.finite_toSet.isCompact_convexHull ℝ
  have hK₀_conv : Convex ℝ K₀ := convex_convexHull ℝ _
  let u := ℓ • d
  have hu0 : u ≠ 0 := by
    intro h; have := norm_eq_zero.mpr h
    dsimp [u] at this; rw [norm_smul, hd_norm, mul_one, Real.norm_eq_abs, abs_of_pos hℓ] at this
    linarith
  have hv₀u : ⟪v₀, u⟫ = 0 := by dsimp [u]; rw [real_inner_smul_right, hv₀d, mul_zero]
  -- Step 4: Project K₀ orthogonally along d onto Q = πd '' K₀ ⊂ ℝ²!
  obtain ⟨bd, hbd0⟩ := exists_orthonormalBasis_with_first d hd_norm
  let ιd : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun y => y 0 • bd 1 + y 1 • bd 2
      map_add' := fun x y => by simp only [PiLp.add_apply, add_smul]; abel
      map_smul' := fun r x => by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul]
      norm_map' := fun y => by
        have h11 : ⟪bd 1, bd 1⟫ = 1 := by rw [real_inner_self_eq_norm_sq, bd.orthonormal.1 1, one_pow]
        have h22 : ⟪bd 2, bd 2⟫ = 1 := by rw [real_inner_self_eq_norm_sq, bd.orthonormal.1 2, one_pow]
        have h12 : ⟪bd 1, bd 2⟫ = 0 := bd.orthonormal.2 (by decide)
        have hsq : ‖y 0 • bd 1 + y 1 • bd 2‖ ^ 2 = ‖y‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
          conv_rhs => rw [PiLp.inner_apply, Fin.sum_univ_two]
          simp only [RCLike.inner_apply, conj_trivial, inner_add_left, inner_add_right,
            real_inner_smul_left, real_inner_smul_right, h11, h22, h12, real_inner_comm (bd 1) (bd 2)]; ring
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }
  let πd : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun z => WithLp.toLp 2 ![⟪bd 1, z⟫, ⟪bd 2, z⟫]
      map_add' := fun x y => by ext i; fin_cases i <;> simp [inner_add_right]
      map_smul' := fun r x => by ext i; fin_cases i <;> simp [real_inner_smul_right] }
  have hπd_ιd : ∀ y, πd (ιd y) = y := fun y => by
    have h11 : ⟪bd 1, bd 1⟫ = 1 := by rw [real_inner_self_eq_norm_sq, bd.orthonormal.1 1, one_pow]
    have h22 : ⟪bd 2, bd 2⟫ = 1 := by rw [real_inner_self_eq_norm_sq, bd.orthonormal.1 2, one_pow]
    have h12 : ⟪bd 1, bd 2⟫ = 0 := bd.orthonormal.2 (by decide)
    ext i; fin_cases i
    · change ⟪bd 1, y 0 • bd 1 + y 1 • bd 2⟫ = y 0
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, h11, h12]; ring
    · change ⟪bd 2, y 0 • bd 1 + y 1 • bd 2⟫ = y 1
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_comm (bd 1) (bd 2), h12, h22]; ring
  have hπd_d : πd d = 0 := by
    rw [← hbd0]; ext i; fin_cases i <;>
      simp [πd, bd.orthonormal.2 (by decide : (1 : Fin 3) ≠ 0),
        bd.orthonormal.2 (by decide : (2 : Fin 3) ≠ 0)]
  have hdecomp_d : ∀ z : EuclideanSpace ℝ (Fin 3), z = ⟪d, z⟫ • d + ιd (πd z) := fun z => by
    have hsum := bd.sum_repr z
    rw [Fin.sum_univ_three, bd.repr_apply_apply, bd.repr_apply_apply, bd.repr_apply_apply,
      hbd0] at hsum
    calc z = ⟪d, z⟫ • d + ⟪bd 1, z⟫ • bd 1 + ⟪bd 2, z⟫ • bd 2 := hsum.symm
      _ = ⟪d, z⟫ • d + (⟪bd 1, z⟫ • bd 1 + ⟪bd 2, z⟫ • bd 2) := by abel
      _ = ⟪d, z⟫ • d + ιd (πd z) := rfl
  have hinner_ιd : ∀ (y : EuclideanSpace ℝ (Fin 2)) (z : EuclideanSpace ℝ (Fin 3)),
      ⟪ιd y, z⟫ = ⟪y, πd z⟫ := fun y z => by
    conv_lhs => rw [hdecomp_d z]
    have hdι : ⟪ιd y, d⟫ = 0 := by
      rw [← hbd0]; change ⟪y 0 • bd 1 + y 1 • bd 2, bd 0⟫ = 0
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
        bd.orthonormal.2 (by decide : (1 : Fin 3) ≠ 0),
        bd.orthonormal.2 (by decide : (2 : Fin 3) ≠ 0)]; ring
    rw [inner_add_right, real_inner_smul_right, hdι, mul_zero, zero_add, ιd.inner_map_map]
  let SQ := S₀.image πd
  let Q := convexHull ℝ (SQ : Set (EuclideanSpace ℝ (Fin 2)))
  have hQ_eq : Q = πd '' K₀ := by
    dsimp [Q, SQ, K₀]; rw [Finset.coe_image]
    exact (πd.toAffineMap.image_convexHull (S₀ : Set (EuclideanSpace ℝ (Fin 3)))).symm
  have hQ_comp : IsCompact Q := SQ.finite_toSet.isCompact_convexHull ℝ
  have hQ_conv : Convex ℝ Q := convex_convexHull ℝ _
  have h0_Q : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior Q := by
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at h0_K₀ ⊢
    obtain ⟨r, hr, hball⟩ := h0_K₀
    refine ⟨r, hr, fun y hy => ?_⟩
    rw [hQ_eq]
    refine ⟨ιd y, hball ?_, hπd_ιd y⟩
    rw [Metric.mem_ball, dist_zero_right, ιd.norm_map]
    simpa [Metric.mem_ball, dist_zero_right] using hy
  -- Define fiber length g(y) = diam {x ∈ K₀ | πd x = y}
  let fiber : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 3)) :=
    fun y => {x ∈ K₀ | πd x = y}
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun y => Metric.diam (fiber y)
  have hfiber_seg : ∀ y ∈ Q, ∃ αy βy : ℝ, αy ≤ βy ∧
      fiber y = segment ℝ (ιd y + αy • d) (ιd y + βy • d) ∧ g y = βy - αy := by
    intro y hyQ
    rw [hQ_eq] at hyQ
    obtain ⟨x, hxK, hxπ⟩ := hyQ
    have hfc : IsCompact (fiber y) :=
      hK₀_comp.of_isClosed_subset
        (hK₀_comp.isClosed.inter (isClosed_eq πd.continuous_of_finiteDimensional continuous_const))
        (fun _ hz => hz.1)
    have hfconv : Convex ℝ (fiber y) := fun z₁ hz₁ z₂ hz₂ r₁ r₂ hr₁ hr₂ hr12 =>
      ⟨hK₀_conv hz₁.1 hz₂.1 hr₁ hr₂ hr12, by
        rw [map_add, map_smul, map_smul, hz₁.2, hz₂.2, ← add_smul, hr12, one_smul]⟩
    exact convex_compact_line_eq_segment hfc hfconv ⟨x, hxK, hxπ⟩ hd_norm
      fun z hz => ⟨⟪d, z⟫, by
        rw [← hz.2]
        calc z = ⟪d, z⟫ • d + ιd (πd z) := hdecomp_d z
          _ = ιd (πd z) + ⟪d, z⟫ • d := by abel⟩
  -- Prove g is constant on endpoints of every edge of Q!
  have hWQfin := polarBody_extremePoints_finite SQ
  let WQ := hWQfin.toFinset
  have hWQ : (WQ : Set (EuclideanSpace ℝ (Fin 2))) = (polarBody Q).extremePoints ℝ := hWQfin.coe_toFinset
  have hedge_g : ∀ wQ ∈ WQ, ∀ p ∈ exposedFace Q wQ, ∀ q ∈ exposedFace Q wQ,
      p ∈ Q.extremePoints ℝ → q ∈ Q.extremePoints ℝ → g p = g q := by
    intro wQ hwQ p hpF q hqF hp_ext hq_ext
    by_cases hpq : p = q
    · rw [hpq]
    -- exposedFace Q wQ is a 1D segment; since p, q are distinct extreme points of it, it IS segment ℝ p q!
    have hwQ0 : wQ ≠ 0 := polar_extreme_ne_zero (by omega) hWQ hwQ
    obtain ⟨nQ, hnQ, _, hnQ_eq⟩ := exists_unit_of_ne_zero hwQ0
    obtain ⟨eQ, heQ, _, hdecQ⟩ := perp_unit_2d nQ hnQ
    have hsupQ : supportFn Q wQ = 1 := polar_extreme_supportFn_eq_one (by omega) h0_Q hWQ hwQ
    have hFQ_line : ∀ y ∈ exposedFace Q wQ, ∃ t : ℝ, y = ‖wQ‖⁻¹ • nQ + t • eQ := fun y hy => by
      have hwy : ⟪wQ, y⟫ = 1 := hsupQ ▸ hy.2
      have hnQy : ⟪nQ, y⟫ = ‖wQ‖⁻¹ := by rw [hnQ_eq, real_inner_smul_left, hwy, mul_one]
      exact ⟨⟪eQ, y⟫, by rw [← hnQy]; exact hdecQ y⟩
    obtain ⟨aQ, bQ, habQ, hFQ_seg, _⟩ := convex_compact_line_eq_segment
      (exposedFace_isCompact hQ_comp wQ) (exposedFace_convex hQ_conv wQ)
      ⟨p, hpF⟩ heQ hFQ_line
    -- Every extreme point of Q lying in segment ℝ x₁ x₂ must be x₁ or x₂!
    have hmem_end : ∀ z ∈ exposedFace Q wQ, z ∈ Q.extremePoints ℝ →
        z = ‖wQ‖⁻¹ • nQ + aQ • eQ ∨ z = ‖wQ‖⁻¹ • nQ + bQ • eQ := by
      intro z hzF hz_ext
      rw [hFQ_seg] at hzF
      exact ((mem_extremePoints_iff_forall_segment.mp hz_ext).2 _
        (hFQ_seg ▸ left_mem_segment ℝ _ _).1 _ (hFQ_seg ▸ right_mem_segment ℝ _ _).1 hzF).imp
        Eq.symm Eq.symm
    have hFQ_pq : exposedFace Q wQ = segment ℝ p q := by
      rcases hmem_end p hpF hp_ext with hp1 | hp2 <;>
      rcases hmem_end q hqF hq_ext with hq1 | hq2
      · exact absurd (hp1.trans hq1.symm) hpq
      · rw [hFQ_seg, ← hp1, ← hq2]
      · rw [hFQ_seg, segment_symm, ← hp2, ← hq1]
      · exact absurd (hp2.trans hq2.symm) hpq
    -- Lift to F_vert = exposedFace K₀ (ιd wQ), which is centrally symmetric by hsymm₀!
    have hsup_lift : supportFn K₀ (ιd wQ) = supportFn Q wQ := by
      unfold supportFn; rw [hQ_eq]; congr 1; ext r; simp only [mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨πd x, ⟨x, hx, rfl⟩, (hinner_ιd wQ x).symm⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, hinner_ιd wQ x⟩
    have hFvert_mem : ∀ x, x ∈ exposedFace K₀ (ιd wQ) ↔ x ∈ K₀ ∧ πd x ∈ exposedFace Q wQ := fun x => by
      simp only [exposedFace, Set.mem_ofPred_eq, hsup_lift, hinner_ιd]
      constructor
      · rintro ⟨hx, hEq⟩; exact ⟨hx, ⟨hQ_eq ▸ ⟨x, hx, rfl⟩, hEq⟩⟩
      · rintro ⟨hx, _, hEq⟩; exact ⟨hx, hEq⟩
    obtain ⟨c, hc⟩ := hsymm₀ (ιd wQ)
    -- Central reflection x ↦ 2 • c - x maps fiber p bijectively onto fiber q!
    have hdir_range : ∀ x ∈ exposedFace K₀ (ιd wQ),
        ⟪q - p, p⟫ ≤ ⟪ιd (q - p), x⟫ ∧ ⟪ιd (q - p), x⟫ ≤ ⟪q - p, q⟫ := by
      intro x hx
      have hπx : πd x ∈ segment ℝ p q := hFQ_pq ▸ ((hFvert_mem x).mp hx).2
      obtain ⟨r₁, r₂, hr₁, hr₂, hr12, hEq⟩ := hπx
      rw [hinner_ιd, ← hEq, inner_add_right, real_inner_smul_right, real_inner_smul_right]
      have hlt : ⟪q - p, p⟫ < ⟪q - p, q⟫ := by
        have hpos : 0 < ⟪q - p, q - p⟫ := by
          rw [real_inner_self_eq_norm_sq]
          exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hpq)))
        rw [inner_sub_right] at hpos; linarith
      exact convex_comb_mem_Icc hlt.le hr₁ hr₂ hr12
    have hdir_eq_p : ∀ x ∈ exposedFace K₀ (ιd wQ), ⟪ιd (q - p), x⟫ = ⟪q - p, p⟫ ↔ πd x = p := by
      intro x hx
      constructor
      · intro hEq
        have hπx : πd x ∈ segment ℝ p q := hFQ_pq ▸ ((hFvert_mem x).mp hx).2
        obtain ⟨r₁, r₂, hr₁, hr₂, hr12, hsegEq⟩ := hπx
        rw [hinner_ιd, ← hsegEq, inner_add_right, real_inner_smul_right, real_inner_smul_right] at hEq
        have hlt : ⟪q - p, p⟫ < ⟪q - p, q⟫ := by
          have hpos : 0 < ⟪q - p, q - p⟫ := by
            rw [real_inner_self_eq_norm_sq]
            exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hpq)))
          rw [inner_sub_right] at hpos; linarith
        have hr₂0 : r₂ = 0 := by
          have h0 : r₂ * (⟪q - p, q⟫ - ⟪q - p, p⟫) = 0 := by
            linear_combination hEq - ⟪q - p, p⟫ * hr12
          exact (mul_eq_zero.mp h0).resolve_right (sub_pos.mpr hlt).ne'
        have hr₁1 : r₁ = 1 := by linarith
        rw [← hsegEq, hr₁1, hr₂0]; simp
      · intro hπ; rw [hinner_ιd, hπ]
    have hdir_eq_q : ∀ x ∈ exposedFace K₀ (ιd wQ), ⟪ιd (q - p), x⟫ = ⟪q - p, q⟫ ↔ πd x = q := by
      intro x hx
      constructor
      · intro hEq
        have hπx : πd x ∈ segment ℝ p q := hFQ_pq ▸ ((hFvert_mem x).mp hx).2
        obtain ⟨r₁, r₂, hr₁, hr₂, hr12, hsegEq⟩ := hπx
        rw [hinner_ιd, ← hsegEq, inner_add_right, real_inner_smul_right, real_inner_smul_right] at hEq
        have hlt : ⟪q - p, p⟫ < ⟪q - p, q⟫ := by
          have hpos : 0 < ⟪q - p, q - p⟫ := by
            rw [real_inner_self_eq_norm_sq]
            exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hpq)))
          rw [inner_sub_right] at hpos; linarith
        have hr₁0 : r₁ = 0 := by
          have h0 : r₁ * (⟪q - p, q⟫ - ⟪q - p, p⟫) = 0 := by
            linear_combination -hEq + ⟪q - p, q⟫ * hr12
          exact (mul_eq_zero.mp h0).resolve_right (sub_pos.mpr hlt).ne'
        have hr₂1 : r₂ = 1 := by linarith
        rw [← hsegEq, hr₁0, hr₂1]; simp
      · intro hπ; rw [hinner_ιd, hπ]
    -- Compute ⟪ιd (q - p), 2 • c⟫ = ⟪q - p, p⟫ + ⟪q - p, q⟫!
    have h2c_val : ⟪ιd (q - p), (2 : ℝ) • c⟫ = ⟪q - p, p⟫ + ⟪q - p, q⟫ := by
      obtain ⟨xp, hxpK, hxpπ⟩ := hQ_eq ▸ hpF.1
      obtain ⟨xq, hxqK, hxqπ⟩ := hQ_eq ▸ hqF.1
      have hxpF : xp ∈ exposedFace K₀ (ιd wQ) := (hFvert_mem xp).mpr ⟨hxpK, hxpπ ▸ hpF⟩
      have hxqF : xq ∈ exposedFace K₀ (ιd wQ) := (hFvert_mem xq).mpr ⟨hxqK, hxqπ ▸ hqF⟩
      have h1 := (hdir_range _ ((hc xp).mp hxpF)).2
      have h2 := (hdir_range _ ((hc xq).mp hxqF)).1
      rw [inner_sub_right, hinner_ιd (q - p) xp, hxpπ] at h1
      rw [inner_sub_right, hinner_ιd (q - p) xq, hxqπ] at h2
      linarith
    have hfiber_img : (fun x => (2 : ℝ) • c - x) '' fiber p = fiber q := by
      ext y; simp only [mem_image, fiber, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨x, ⟨hxK, hxπ⟩, rfl⟩
        have hxF : x ∈ exposedFace K₀ (ιd wQ) := (hFvert_mem x).mpr ⟨hxK, hxπ ▸ hpF⟩
        have hyF : (2 : ℝ) • c - x ∈ exposedFace K₀ (ιd wQ) := (hc x).mp hxF
        refine ⟨hyF.1, (hdir_eq_q _ hyF).mp ?_⟩
        rw [inner_sub_right, h2c_val, hinner_ιd, hxπ]; ring
      · rintro ⟨hyK, hyπ⟩
        have hyF : y ∈ exposedFace K₀ (ιd wQ) := (hFvert_mem y).mpr ⟨hyK, hyπ ▸ hqF⟩
        have hxF : (2 : ℝ) • c - y ∈ exposedFace K₀ (ιd wQ) := (hc y).mp hyF
        refine ⟨(2 : ℝ) • c - y, ⟨hxF.1, (hdir_eq_p _ hxF).mp ?_⟩, by abel⟩
        rw [inner_sub_right, h2c_val, hinner_ιd, hyπ]; ring
    have hisom : Isometry (fun x : EuclideanSpace ℝ (Fin 3) => (2 : ℝ) • c - x) := by
      rw [isometry_iff_dist_eq]
      intro x y
      rw [dist_eq_norm, dist_eq_norm,
        show (2 : ℝ) • c - x - ((2 : ℝ) • c - y) = -(x - y) by abel, norm_neg]
    dsimp [g]
    rw [← hfiber_img, hisom.diam_image]
  -- Compute g(p₀) = 2 * ℓ at p₀ = πd a₃ ∈ Q.extremePoints ℝ!
  let p₀ := πd a₃
  have hp₀_eq_b : πd b₃ = p₀ := by
    have := congrArg πd hdiff
    rw [map_sub, map_smul, hπd_d, smul_zero] at this
    exact sub_eq_zero.mp this
  have hv₀_is_ιd : ιd (πd v₀) = v₀ := by
    have := hdecomp_d v₀
    rw [real_inner_comm v₀ d, hv₀d, zero_smul, zero_add] at this
    exact this.symm
  have hFQ_v₀ : exposedFace Q (πd v₀) = {p₀} := by
    have hsupQ_v₀ : supportFn Q (πd v₀) = supportFn K₀ v₀ := by
      unfold supportFn; rw [hQ_eq]; congr 1; ext r; simp only [mem_image]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨x, hx, by rw [← hinner_ιd, hv₀_is_ιd]⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨πd x, ⟨x, hx, rfl⟩, by rw [← hinner_ιd, hv₀_is_ιd]⟩
    ext y
    simp only [exposedFace, Set.mem_ofPred_eq, mem_singleton_iff, hsupQ_v₀]
    constructor
    · rintro ⟨hyQ, hEq⟩
      rw [hQ_eq] at hyQ
      obtain ⟨x, hxK, rfl⟩ := hyQ
      have hxF : x ∈ exposedFace K₀ v₀ := ⟨hxK, by rwa [← hinner_ιd, hv₀_is_ιd] at hEq⟩
      rw [hFv₀_eq] at hxF
      obtain ⟨r₁, r₂, _, _, hr12, rfl⟩ := hxF
      rw [map_add, map_smul, map_smul, hp₀_eq_b]
      show r₁ • p₀ + r₂ • p₀ = p₀
      rw [← add_smul, hr12, one_smul]
    · rintro rfl
      have ha₃F : a₃ ∈ exposedFace K₀ v₀ := hFv₀_eq ▸ left_mem_segment ℝ _ _
      exact ⟨hQ_eq ▸ ⟨a₃, ha₃F.1, rfl⟩, by rw [← hinner_ιd, hv₀_is_ιd, ha₃F.2]⟩
  have hp₀_ext : p₀ ∈ Q.extremePoints ℝ := exposedFace_singleton_mem_extremePoints hQ_comp hFQ_v₀
  have hfiber_p₀ : fiber p₀ = segment ℝ a₃ b₃ := by
    ext x
    simp only [fiber, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hxK, hxπ⟩
      rw [← hFv₀_eq]
      refine ⟨hxK, ?_⟩
      have ha₃F : a₃ ∈ exposedFace K₀ v₀ := hFv₀_eq ▸ left_mem_segment ℝ _ _
      rw [← hv₀_is_ιd, hinner_ιd, hxπ, show p₀ = πd a₃ from rfl, ← hinner_ιd, hv₀_is_ιd, ha₃F.2]
    · intro hxseg
      have hxF : x ∈ exposedFace K₀ v₀ := hFv₀_eq.symm ▸ hxseg
      obtain ⟨r₁, r₂, _, _, hr12, rfl⟩ := hxseg
      refine ⟨hxF.1, ?_⟩
      rw [map_add, map_smul, map_smul, hp₀_eq_b]
      show r₁ • p₀ + r₂ • p₀ = p₀
      rw [← add_smul, hr12, one_smul]
  have hgp₀ : g p₀ = 2 * ℓ := by
    dsimp [g]; rw [hfiber_p₀]
    have hbd_seg : Bornology.IsBounded (segment ℝ a₃ b₃) := (isCompact_segment' a₃ b₃).isBounded
    apply le_antisymm
    · refine Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy => ?_
      obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := (segment_eq_image' ℝ a₃ b₃).subset hx
      obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := (segment_eq_image' ℝ a₃ b₃).subset hy
      rw [dist_eq_norm, show a₃ + s • (b₃ - a₃) - (a₃ + t • (b₃ - a₃)) = (s - t) • (b₃ - a₃) by
        rw [sub_smul]; abel, hdiff, smul_smul, norm_smul, hd_norm, mul_one,
        Real.norm_eq_abs, abs_mul, abs_of_pos (show 0 < 2 * ℓ by positivity)]
      have habs : |s - t| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      calc |s - t| * (2 * ℓ) ≤ 1 * (2 * ℓ) := mul_le_mul_of_nonneg_right habs (by positivity)
        _ = 2 * ℓ := one_mul _
    · calc 2 * ℓ = dist b₃ a₃ := by
            rw [dist_eq_norm, hdiff, norm_smul, hd_norm, mul_one, Real.norm_eq_abs,
              abs_of_pos (show 0 < 2 * ℓ by positivity)]
        _ ≤ Metric.diam (segment ℝ a₃ b₃) :=
            Metric.dist_le_diam_of_mem hbd_seg (right_mem_segment ℝ _ _) (left_mem_segment ℝ _ _)
  -- By 2D boundary connectedness, EVERY extreme point p of Q has g p = 2 * ℓ!
  have hall_g : ∀ p ∈ Q.extremePoints ℝ, g p = 2 * ℓ := fun p hp =>
    (boundary_connected_2d h0_Q hWQ g hedge_g p hp p₀ hp₀_ext).trans hgp₀
  -- Step 5: Every point x ∈ K₀ has fiber length ≥ 2 * ℓ, so K₀ = K₀' + segment ℝ (-u) u!
  have hpeel3 : K₀ = {x | x + u ∈ K₀ ∧ x - u ∈ K₀} + segment ℝ (-u) u := by
    ext x
    constructor
    · intro hx
      have hπxQ : πd x ∈ Q := hQ_eq ▸ ⟨x, hx, rfl⟩
      have hQext_fin : (Q.extremePoints ℝ).Finite :=
        SQ.finite_toSet.subset (extremePoints_convexHull_subset_finset SQ)
      have hQ_eq_hull : Q = convexHull ℝ (Q.extremePoints ℝ) := by
        have hcl := closure_convexHull_extremePoints hQ_comp hQ_conv
        rw [(hQext_fin.isClosed_convexHull ℝ).closure_eq] at hcl
        exact hcl.symm
      rw [hQ_eq_hull, convexHull_eq] at hπxQ
      obtain ⟨ι, t, w_c, z_c, hw0_c, hw1_c, hz_ext, hcm⟩ := hπxQ
      -- For each i ∈ t, pick bottom/top endpoints of fiber (z_c i) differing by (2 * ℓ) • d!
      have hchoose_fb : ∀ i ∈ t, ∃ a_i ∈ K₀, πd a_i = z_c i ∧ a_i + (2 * ℓ) • d ∈ K₀ := by
        intro i hi
        have hzQ : z_c i ∈ Q := (hz_ext i hi).1
        obtain ⟨αi, βi, hαβi, hfi_seg, hgi⟩ := hfiber_seg (z_c i) hzQ
        have hlen : βi - αi = 2 * ℓ := hgi.symm.trans (hall_g (z_c i) (hz_ext i hi))
        refine ⟨ιd (z_c i) + αi • d, (hfi_seg ▸ left_mem_segment ℝ _ _).1, ?_, ?_⟩
        · rw [map_add, map_smul, hπd_ιd, hπd_d, smul_zero, add_zero]
        · have htop : ιd (z_c i) + βi • d ∈ K₀ := (hfi_seg ▸ right_mem_segment ℝ _ _).1
          have heq : ιd (z_c i) + αi • d + (2 * ℓ) • d = ιd (z_c i) + βi • d := by
            rw [add_assoc, ← add_smul]; congr 2; linarith
          rwa [heq]
      let a_fn : ι → EuclideanSpace ℝ (Fin 3) :=
        fun i => if hi : i ∈ t then (hchoose_fb i hi).choose else 0
      let qa : EuclideanSpace ℝ (Fin 3) := ∑ i ∈ t, w_c i • a_fn i
      have hqa_K : qa ∈ K₀ := hK₀_conv.sum_mem hw0_c hw1_c fun i hi => by
        dsimp [a_fn]; rw [dif_pos hi]; exact (hchoose_fb i hi).choose_spec.1
      have hqb_K : qa + (2 * ℓ) • d ∈ K₀ := by
        have hsum_eq : qa + (2 * ℓ) • d = ∑ i ∈ t, w_c i • (a_fn i + (2 * ℓ) • d) := by
          simp_rw [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hw1_c, one_smul]; rfl
        rw [hsum_eq]
        exact hK₀_conv.sum_mem hw0_c hw1_c fun i hi => by
          dsimp [a_fn]; rw [dif_pos hi]; exact (hchoose_fb i hi).choose_spec.2.2
      have hqa_π : πd qa = πd x := by
        dsimp [qa]; rw [map_sum]
        calc ∑ i ∈ t, πd (w_c i • a_fn i)
            = ∑ i ∈ t, w_c i • z_c i := Finset.sum_congr rfl fun i hi => by
                rw [map_smul]; congr 1; dsimp [a_fn]; rw [dif_pos hi]
                exact (hchoose_fb i hi).choose_spec.2.1
          _ = t.centerMass w_c z_c := (t.centerMass_eq_of_sum_1 z_c hw1_c).symm
          _ = πd x := hcm
      have hqb_π : πd (qa + (2 * ℓ) • d) = πd x := by
        rw [map_add, map_smul, hqa_π, hπd_d, smul_zero, add_zero]
      obtain ⟨αx, βx, hαβx, hfx_seg, _⟩ := hfiber_seg (πd x) (hQ_eq ▸ ⟨x, hx, rfl⟩)
      have hd_coord : ∀ z ∈ fiber (πd x), ⟪d, z⟫ ∈ Icc αx βx := by
        intro z hz; rw [hfx_seg] at hz; obtain ⟨r₁, r₂, hr₁, hr₂, hr12, rfl⟩ := hz
        have hdι : ⟪d, ιd (πd x)⟫ = 0 := by
          rw [real_inner_comm, hinner_ιd, hπd_d, inner_zero_right]
        have h1 : ⟪d, ιd (πd x) + αx • d⟫ = αx := by
          rw [inner_add_right, hdι, zero_add, real_inner_smul_right, real_inner_self_eq_norm_sq, hd_norm]; ring
        have h2 : ⟪d, ιd (πd x) + βx • d⟫ = βx := by
          rw [inner_add_right, hdι, zero_add, real_inner_smul_right, real_inner_self_eq_norm_sq, hd_norm]; ring
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, h1, h2]
        exact convex_comb_mem_Icc hαβx hr₁ hr₂ hr12
      have hlen_ge : 2 * ℓ ≤ βx - αx := by
        have h1 := (hd_coord qa ⟨hqa_K, hqa_π⟩).1
        have h2 := (hd_coord (qa + (2 * ℓ) • d) ⟨hqb_K, hqb_π⟩).2
        rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hd_norm] at h2
        linarith
      let sx := ⟪d, x⟫
      have hsx : sx ∈ Icc αx βx := hd_coord x ⟨hx, rfl⟩
      let sx' := max (αx + ℓ) (min (βx - ℓ) sx)
      have hsx'_lo : αx + ℓ ≤ sx' := le_max_left _ _
      have hsx'_hi : sx' ≤ βx - ℓ := max_le (by linarith) (min_le_left _ _)
      have hsx_diff : |sx - sx'| ≤ ℓ := by
        rw [abs_le]; dsimp [sx']
        constructor
        · have : max (αx + ℓ) (min (βx - ℓ) sx) ≤ sx + ℓ :=
            max_le (by linarith [hsx.1]) (le_trans (min_le_right _ _) (by linarith))
          linarith
        · have : sx - ℓ ≤ max (αx + ℓ) (min (βx - ℓ) sx) :=
            le_trans (le_min (by linarith [hsx.2]) (by linarith)) (le_max_right _ _)
          linarith
      let base := ιd (πd x)
      have hmem_Icc : ∀ s ∈ Icc αx βx, base + s • d ∈ K₀ := fun s hs =>
        (hfx_seg ▸ mem_segment_of_mem_Icc_line base d hαβx hs).1
      let x' := base + sx' • d
      have hx'K' : x' + u ∈ K₀ ∧ x' - u ∈ K₀ := by
        constructor
        · have : x' + u = base + (sx' + ℓ) • d := by dsimp [x', u]; rw [add_smul]; abel
          rw [this]; exact hmem_Icc (sx' + ℓ) ⟨by linarith, by linarith⟩
        · have : x' - u = base + (sx' - ℓ) • d := by dsimp [x', u]; rw [sub_smul]; abel
          rw [this]; exact hmem_Icc (sx' - ℓ) ⟨by linarith, by linarith⟩
      have hseg_w : ((sx - sx') / ℓ) • u ∈ segment ℝ (-u) u :=
        (mem_symm_segment_iff u _).mpr ⟨(sx - sx') / ℓ, by
          rw [abs_div, abs_of_pos hℓ, div_le_one hℓ]; exact hsx_diff, rfl⟩
      refine ⟨x', hx'K', ((sx - sx') / ℓ) • u, hseg_w, ?_⟩
      have hx_dec : x = base + sx • d := by
        dsimp [base, sx]; rw [add_comm]; exact hdecomp_d x
      rw [hx_dec]; dsimp [x', u]
      rw [smul_smul, div_mul_cancel₀ _ hℓ.ne', add_assoc, ← add_smul]; congr 2; ring
    · rintro ⟨x', hx', w', hw', rfl⟩
      obtain ⟨t, ht, rfl⟩ := (mem_symm_segment_iff u w').mp hw'
      have h := abs_le.mp ht
      have hmem := hK₀_conv hx'.2 hx'.1 (a := (1 - t) / 2) (b := (1 + t) / 2)
        (by linarith) (by linarith) (by ring)
      have hEq : ((1 - t) / 2) • (x' - u) + ((1 + t) / 2) • (x' + u) = x' + t • u := by
        rw [smul_sub, smul_add]
        have h1 : ((1 - t) / 2 + (1 + t) / 2) • x' = x' := by
          have : (1 - t) / 2 + (1 + t) / 2 = 1 := by ring
          rw [this, one_smul]
        have h2 : ((1 + t) / 2 - (1 - t) / 2) • u = t • u := by congr 1; ring
        calc ((1 - t) / 2) • x' - ((1 - t) / 2) • u + (((1 + t) / 2) • x' + ((1 + t) / 2) • u)
            = ((1 - t) / 2 + (1 + t) / 2) • x' + ((1 + t) / 2 - (1 - t) / 2) • u := by
              rw [add_smul, sub_smul]; abel
          _ = x' + t • u := by rw [h1, h2]
      rwa [hEq] at hmem
  have hface3 : ∃ v x', ⟪v, u⟫ = 0 ∧
      exposedFace K₀ v = segment ℝ (x' - u) (x' + u) := by
    let x' := (2⁻¹ : ℝ) • (a₃ + b₃)
    refine ⟨v₀, x', hv₀u, ?_⟩
    rw [hFv₀_eq]
    congr 1
    · dsimp [x', u]
      have h1 : (2⁻¹ : ℝ) • (b₃ - a₃) = ℓ • d := by
        rw [hdiff, smul_smul]; congr 1; ring
      rw [← h1]; module
    · dsimp [x', u]
      have h1 : (2⁻¹ : ℝ) • (b₃ - a₃) = ℓ • d := by
        rw [hdiff, smul_smul]; congr 1; ring
      rw [← h1]; module
  exact ⟨hu0, hpeel3, hface3⟩

/-- Every 3D compact convex polytope whose exposed faces are all centrally symmetric is a zonotope! -/
private lemma zonotope_of_exposedFaces_centSymm_3d :
    ∀ (n : ℕ) (S : Finset (EuclideanSpace ℝ (Fin 3))), S.Nonempty →
      let K := convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 3)))
      (∃ hfin : (K.extremePoints ℝ).Finite, hfin.toFinset.card ≤ n) →
      (∀ v : EuclideanSpace ℝ (Fin 3), IsCentSymm (exposedFace K v)) →
      IsZonotope3 K := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S hSne K ⟨hfin, hcard⟩ hsymm
    classical
    have hKcomp : IsCompact K := S.finite_toSet.isCompact_convexHull ℝ
    have hKconv : Convex ℝ K := convex_convexHull ℝ _
    obtain ⟨s₀, hs₀⟩ := hSne
    have hs₀K : s₀ ∈ K := subset_convexHull ℝ _ (Finset.mem_coe.mpr hs₀)
    -- Helper: once we peel u ≠ 0 from K₀ = (-x₀) + K, finish by IH!
    have peel_and_finish : ∀ (x₀ u : EuclideanSpace ℝ (Fin 3)),
        let S₀ := S.image (fun x => -x₀ + x)
        let K₀ := convexHull ℝ (S₀ : Set (EuclideanSpace ℝ (Fin 3)))
        u ≠ 0 →
        K₀ = {x | x + u ∈ K₀ ∧ x - u ∈ K₀} + segment ℝ (-u) u →
        (∃ v x', ⟪v, u⟫ = 0 ∧ exposedFace K₀ v = segment ℝ (x' - u) (x' + u)) →
        IsZonotope3 K := by
      intro x₀ u S₀ K₀ hu0 hpeel_sum hface_peel
      have hK₀_eq : K₀ = (fun x => -x₀ + x) '' K := by
        dsimp [K₀, S₀, K]
        rw [Finset.coe_image]
        exact ((AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin 3)) (-x₀)).toAffineMap.image_convexHull _).symm
      have hexp_shift : ∀ v : EuclideanSpace ℝ (Fin 3),
          exposedFace K₀ v = (fun x => -x₀ + x) '' exposedFace K v := by
        intro v; ext y
        simp only [exposedFace, Set.mem_ofPred_eq, mem_image, hK₀_eq,
          supportFn_vadd hKcomp ⟨s₀, hs₀K⟩ (-x₀) v]
        constructor
        · rintro ⟨⟨x, hx, rfl⟩, hEq⟩; rw [inner_add_right] at hEq; exact ⟨x, ⟨hx, by linarith⟩, rfl⟩
        · rintro ⟨x, ⟨hx, hEq⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, by rw [inner_add_right, hEq]⟩
      have hsymm₀ : ∀ v : EuclideanSpace ℝ (Fin 3), IsCentSymm (exposedFace K₀ v) := fun v => by
        rw [hexp_shift v]; exact isCentSymm_vadd (hsymm v) (-x₀)
      obtain ⟨hK₀'_comp, hK₀'_conv, hK₀'_ne, ⟨S', hS'⟩, hfin', hfin0, hcard_lt⟩ :=
        peel_segment hu0 hpeel_sum hface_peel
      let K₀' := {x | x + u ∈ K₀ ∧ x - u ∈ K₀}
      have hcard0 : hfin0.toFinset.card = hfin.toFinset.card := by
        have himg : K₀.extremePoints ℝ = (fun x => -x₀ + x) '' K.extremePoints ℝ := by
          rw [hK₀_eq]
          exact image_extremePoints_add_left (-x₀) K
        have hfin_img : hfin0.toFinset = hfin.toFinset.image (fun x => -x₀ + x) := by
          dsimp [K₀] at himg
          ext z; simp only [Set.Finite.mem_toFinset, Finset.mem_image, himg, mem_image]
        rw [hfin_img, Finset.card_image_of_injective _ (add_right_injective (-x₀))]
      have hlt_n : hfin'.toFinset.card < n := by
        have := hcard_lt hfin' hfin0; omega
      have hsymm' : ∀ v : EuclideanSpace ℝ (Fin 3), IsCentSymm (exposedFace K₀' v) := by
        intro v
        have hseg_comp : IsCompact (segment ℝ (-u) u) := isCompact_segment' (-u) u
        have hseg_conv : Convex ℝ (segment ℝ (-u) u) := convex_segment (-u) u
        have hseg_ne : (segment ℝ (-u) u).Nonempty := ⟨-u, left_mem_segment ℝ _ _⟩
        have hadd := exposedFace_add hK₀'_comp hK₀'_ne hseg_comp hseg_ne v
        rw [← hpeel_sum] at hadd
        exact isCentSymm_of_add_centSymm
          (exposedFace_isCompact hK₀'_comp v) (exposedFace_convex hK₀'_conv v)
          (exposedFace_nonempty hK₀'_comp hK₀'_ne v)
          (exposedFace_isCompact hseg_comp v) (exposedFace_convex hseg_conv v)
          (exposedFace_nonempty hseg_comp hseg_ne v)
          (hadd ▸ hsymm₀ v) (exposedFace_symm_segment_centSymm u v)
      have hS'ne : S'.Nonempty := by
        by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
        rw [h, Finset.coe_empty, convexHull_empty] at hS'
        obtain ⟨y, hy⟩ := hK₀'_ne; rw [hS'] at hy; exact hy
      have hK₀'_zono : IsZonotope3 K₀' := by
        dsimp only [K₀']
        rw [hS']
        exact ih hfin'.toFinset.card hlt_n S' hS'ne
          ⟨hS' ▸ hfin', le_of_eq (congrArg Finset.card (by ext z; simp [hS']))⟩ (hS' ▸ hsymm')
      have hK₀_zono : IsZonotope3 K₀ := hpeel_sum ▸ isZonotope3_add_symm_segment hK₀'_zono u
      have hK_back : K = (fun x => x₀ + x) '' K₀ := by
        ext x; simp only [hK₀_eq, mem_image]
        constructor
        · intro hx; exact ⟨-x₀ + x, ⟨x, hx, rfl⟩, by abel⟩
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; simpa [add_assoc] using hy
      rw [hK_back]
      exact isZonotope3_vadd hK₀_zono x₀
    -- Case split on the dimension of V = span {y - s₀ | y ∈ K}
    let V : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := Submodule.span ℝ {y - s₀ | y ∈ K}
    have hdim_le : Module.finrank ℝ V ≤ 3 := by
      have := Submodule.finrank_le V
      rwa [finrank_euclideanSpace, Fintype.card_fin] at this
    by_cases hdim0 : Module.finrank ℝ V = 0
    · -- Dimension 0: K = {s₀}
      have hVbot : V = ⊥ := Submodule.finrank_eq_zero.mp hdim0
      have hKeq : K = {s₀} := by
        ext x; simp only [mem_singleton_iff]
        constructor
        · intro hx
          have hmem : x - s₀ ∈ V := Submodule.subset_span ⟨x, hx, rfl⟩
          rw [hVbot, Submodule.mem_bot] at hmem
          exact sub_eq_zero.mp hmem
        · rintro rfl; exact hs₀K
      rw [hKeq]; exact isZonotope3_singleton s₀
    · by_cases hdim1 : Module.finrank ℝ V = 1
      · -- Dimension 1: K is a closed segment
        have hVne : V ≠ ⊥ := fun h => hdim0 (by rw [h, finrank_bot])
        obtain ⟨d, hdV, hd0⟩ := (V.ne_bot_iff).mp hVne
        have hdn : 0 < ‖d‖ := norm_pos_iff.mpr hd0
        let e := ‖d‖⁻¹ • d
        have he : ‖e‖ = 1 := by
          dsimp [e]; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hdn.ne']
        have heV : e ∈ V := V.smul_mem _ hdV
        have hspan_e : Submodule.span ℝ ({e} : Set (EuclideanSpace ℝ (Fin 3))) = V := by
          apply Submodule.eq_of_le_of_finrank_eq
          · exact Submodule.span_le.mpr (singleton_subset_iff.mpr heV)
          · rw [hdim1, finrank_span_singleton (fun h => by rw [h, norm_zero] at he; norm_num at he)]
        have hK_line : ∀ x ∈ K, ∃ t : ℝ, x = s₀ + t • e := by
          intro x hx
          have hmem : x - s₀ ∈ Submodule.span ℝ ({e} : Set (EuclideanSpace ℝ (Fin 3))) :=
            hspan_e.symm ▸ Submodule.subset_span ⟨x, hx, rfl⟩
          rw [Submodule.mem_span_singleton] at hmem
          obtain ⟨t, ht⟩ := hmem
          exact ⟨t, by rw [ht]; abel⟩
        obtain ⟨a, b, _, hKseg, _⟩ := convex_compact_line_eq_segment hKcomp hKconv ⟨s₀, hs₀K⟩ he hK_line
        let c := s₀ + ((a + b) / 2) • e
        let u := ((b - a) / 2) • e
        have hseg_eq : K = ({c} : Set (EuclideanSpace ℝ (Fin 3))) + segment ℝ (-u) u := by
          rw [hKseg]; ext x
          simp only [Set.mem_add, mem_singleton_iff, mem_symm_segment_iff]
          constructor
          · rintro ⟨r₁, r₂, hr₁, hr₂, hr12, rfl⟩
            refine ⟨c, rfl, (r₂ - r₁) • u, ⟨r₂ - r₁, abs_le.mpr ⟨by linarith, by linarith⟩, rfl⟩, ?_⟩
            dsimp [c, u]
            have hr1 : r₁ = 1 - r₂ := by linarith
            rw [hr1]; module
          · rintro ⟨_, rfl, _, ⟨t, ht, rfl⟩, rfl⟩
            have h := abs_le.mp ht
            refine ⟨(1 - t) / 2, (1 + t) / 2, by linarith, by linarith, by ring, ?_⟩
            dsimp [c, u]; module
        rw [hseg_eq]
        exact isZonotope3_add_symm_segment (isZonotope3_singleton c) u
      · by_cases hdim2 : Module.finrank ℝ V = 2
        · obtain ⟨x₀, u, hu0, hpeel3, hface3⟩ := zonotope_dim2_peel hs₀K hsymm hdim2
          exact peel_and_finish x₀ u hu0 hpeel3 hface3
        · -- Dimension 3: (interior K).Nonempty! Full 3D shadow peeling!
          have hdim3 : Module.finrank ℝ V = 3 := by omega
          have hVtop : V = ⊤ := Submodule.eq_top_of_finrank_eq (by
            rw [hdim3, finrank_euclideanSpace, Fintype.card_fin])
          obtain ⟨x₀, hx₀⟩ := interior_nonempty_of_span_top_convex hKconv hs₀K hVtop
          let S₀ := S.image (fun x => -x₀ + x)
          let K₀ := convexHull ℝ (S₀ : Set (EuclideanSpace ℝ (Fin 3)))
          have hK₀_eq : K₀ = (fun x => -x₀ + x) '' K := by
            dsimp [K₀, S₀, K]; rw [Finset.coe_image]
            exact ((AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin 3)) (-x₀)).toAffineMap.image_convexHull _).symm
          have hK₀_comp : IsCompact K₀ := S₀.finite_toSet.isCompact_convexHull ℝ
          have hK₀_conv : Convex ℝ K₀ := convex_convexHull ℝ _
          have h0_K₀ : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior K₀ := by
            rw [hK₀_eq, interior_add_left_image (-x₀) K]
            exact ⟨x₀, hx₀, by abel⟩
          have hexp_shift : ∀ v : EuclideanSpace ℝ (Fin 3),
              exposedFace K₀ v = (fun x => -x₀ + x) '' exposedFace K v := by
            intro v; ext y
            simp only [exposedFace, Set.mem_ofPred_eq, mem_image, hK₀_eq,
              supportFn_vadd hKcomp ⟨s₀, hs₀K⟩ (-x₀) v]
            constructor
            · rintro ⟨⟨x, hx, rfl⟩, hEq⟩; rw [inner_add_right] at hEq; exact ⟨x, ⟨hx, by linarith⟩, rfl⟩
            · rintro ⟨x, ⟨hx, hEq⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, by rw [inner_add_right, hEq]⟩
          have hsymm₀ : ∀ v : EuclideanSpace ℝ (Fin 3), IsCentSymm (exposedFace K₀ v) := fun v => by
            rw [hexp_shift v]; exact isCentSymm_vadd (hsymm v) (-x₀)
          have hS₀_ne : S₀.Nonempty := ⟨-x₀ + s₀, Finset.mem_image_of_mem _ hs₀⟩
          obtain ⟨d, v₀, a₃, b₃, ℓ, hd_norm, hℓ, hv₀d, hdiff, hFv₀_eq⟩ :=
            zonotope_dim3_pick_edge hS₀_ne h0_K₀
          obtain ⟨hu0, hpeel3, hface3⟩ :=
            zonotope_dim3_shadow_peel h0_K₀ hsymm₀ hd_norm hℓ hv₀d hdiff hFv₀_eq
          exact peel_and_finish x₀ (ℓ • d) hu0 hpeel3 hface3

private lemma prove_H2 : OMA.R_wp_in_parallelohedron_R1_H1_R1_H2_R1.H2 := by
  intro P hP
  have hsymm := parallelohedron_exposedFace_isCentSymm hP
  obtain ⟨⟨S, rfl⟩, hint, _, _, _⟩ := hP
  set P := convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 3)))
  have hSne : S.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
    obtain ⟨x, hx⟩ := hint
    have hxP : x ∈ P := interior_subset hx
    dsimp [P] at hxP; rw [h, Finset.coe_empty, convexHull_empty] at hxP; exact hxP
  have hfin : (P.extremePoints ℝ).Finite :=
    S.finite_toSet.subset (extremePoints_convexHull_subset_finset S)
  obtain ⟨m, c, u, hPz⟩ :=
    zonotope_of_exposedFaces_centSymm_3d hfin.toFinset.card S hSne ⟨hfin, le_rfl⟩ hsymm
  refine ⟨m, c, u, ?_, hPz⟩
  -- Nonempty interior of P implies span ℝ (range u) = ⊤!
  by_contra hne
  obtain ⟨w, hw, hw0⟩ := ((Submodule.span ℝ (range u))ᗮ.ne_bot_iff).mp
    (mt Submodule.orthogonal_eq_bot_iff.mp hne)
  have horth : ∀ i : Fin m, ⟪w, u i⟫ = 0 := fun i =>
    (Submodule.mem_orthogonal' _ _).mp hw _ (Submodule.subset_span (mem_range_self i))
  obtain ⟨x₀, hx₀⟩ := hint
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx₀
  obtain ⟨r, hr, hball⟩ := hx₀
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hx₀P : x₀ ∈ P := hball (Metric.mem_ball_self hr)
  have hx₁P : x₀ + ((r / 2) / ‖w‖) • w ∈ P := hball (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos (half_pos hr) hwn), div_mul_cancel₀ _ hwn.ne']; linarith)
  have hconst : ∀ x ∈ P, ⟪w, x⟫ = ⟪w, c⟫ := by
    intro x hx
    dsimp only [P] at hx
    rw [hPz] at hx
    obtain ⟨t, _, rfl⟩ := hx
    rw [inner_add_right, inner_sum]
    have h0 : ∑ i, ⟪w, t i • u i⟫ = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [real_inner_smul_right, horth i, mul_zero]
    rw [h0, add_zero]
  have h1 := hconst x₀ hx₀P
  have h2 := hconst _ hx₁P
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, h1] at h2
  have hpos : 0 < (r / 2) / ‖w‖ * ‖w‖ ^ 2 := by positivity
  linarith

end OMA_Parallelohedron_H2

theorem OMA.solution : OMA.R_wp_in_parallelohedron_R1_H1_R1_H2_R1.H2 :=
  OMA_Parallelohedron_H2.prove_H2
