/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @Cameron-Lyons (upstream commit 1ddbd78ef20a944f8916bb8d53819ed92865190a).
Proof from @aliuyar1234 (PR #184474, commit 05dbb976ef88c2a5dc38af4c43f471bf4319e97b).
Source: https://github.com/aliuyar1234/open-math-agents/blob/05dbb976ef88c2a5dc38af4c43f471bf4319e97b/proofs/mo-385729.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_mo_385729

-- Problem: The existence of $n$-sided cells in regular $m$-gons
-- Upstream: formal-conjectures statements/mo-385729.lean:0 (declaration OMA.S_mo_385729.main)
-- Credit: @aliuyar1234

/-! ## The center cell of the regular triangle -/

namespace Mo385729

open Set OMA.S_mo_385729

lemma vertex_eq_pow {m : ℕ} (i : Fin m) :
    vertex m i = Complex.exp (2 * Real.pi * Complex.I / m) ^ i.val := by
  rw [← Complex.exp_nat_mul]
  unfold vertex
  push_cast
  congr 1
  ring

lemma vertex_injective {m : ℕ} : Function.Injective (vertex m) := by
  intro i j h
  rw [vertex_eq_pow, vertex_eq_pow] at h
  exact Fin.ext ((Complex.isPrimitiveRoot_exp m (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt))).pow_inj i.isLt j.isLt h)

lemma norm_vertex {m : ℕ} (i : Fin m) : ‖vertex m i‖ = 1 := by
  exact Complex.norm_exp_I_mul_ofReal _

lemma extreme_hull (m : ℕ) :
    (convexHull ℝ (range (vertex m))).extremePoints ℝ = range (vertex m) := by
  apply extremePoints_convexHull_subset.antisymm
  have hb : range (vertex m) ⊆ Metric.closedBall 0 1 := by
    rintro z ⟨i, rfl⟩
    simp [Metric.mem_closedBall, norm_vertex]
  have hs := convexHull_min hb (convex_closedBall (0 : ℂ) 1)
  rintro _ ⟨i, rfl⟩
  apply inter_extremePoints_subset_extremePoints_of_subset hs
  refine ⟨subset_convexHull ℝ _ (mem_range_self i), ?_⟩
  rw [StrictConvexSpace.extremePoints_closedBall_eq_sphere]
  simp [norm_vertex]

noncomputable def triangleBasis : AffineBasis (Fin 3) ℝ ℂ := by
  have h : EuclideanGeometry.Cospherical (range (vertex 3)) := by
    refine ⟨0, 1, ?_⟩
    rintro _ ⟨i, rfl⟩
    simp [norm_vertex]
  have hi := h.affineIndependent Subset.rfl vertex_injective
  exact ⟨vertex 3, hi, hi.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp)⟩

lemma triangle_cut : cutInterior 3 = interior (convexHull ℝ (range (vertex 3))) := by
  let b := triangleBasis
  change interior (convexHull ℝ (range b)) \ _ = _
  apply Set.Subset.antisymm sdiff_subset
  intro z hz
  change z ∈ interior (convexHull ℝ (range b)) at hz
  refine ⟨hz, ?_⟩
  rw [b.interior_convexHull] at hz
  intro h
  obtain ⟨i, j, hz'⟩ := by simpa only [mem_iUnion, exists_prop] using h
  change z ∈ segment ℝ (b i) (b j) at hz'
  obtain ⟨k, hki, hkj⟩ : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
    clear * - i j
    revert i j
    decide
  have hseg := mem_image_of_mem (b.coord k) hz'
  rw [image_segment, b.coord_apply_ne hki, b.coord_apply_ne hkj, segment_same,
    mem_singleton_iff] at hseg
  exact (hz k).ne' hseg

lemma zero_mem_triangle : (0 : ℂ) ∈ interior (convexHull ℝ (range (vertex 3))) := by
  let b := triangleBasis
  have hc := b.centroid_mem_interior_convexHull
  change Finset.univ.centroid ℝ (vertex 3) ∈ _ at hc
  suffices Finset.univ.centroid ℝ (vertex 3) = 0 by rwa [this] at hc
  have hsum : ∑ i : Fin 3, vertex 3 i = 0 := by
    simp_rw [vertex_eq_pow]
    rw [Fin.sum_univ_eq_sum_range]
    exact (Complex.isPrimitiveRoot_exp 3 (by decide)).geom_sum_eq_zero (by decide)
  rw [Finset.centroid_def, Finset.affineCombination_eq_linear_combination]
  · simp [Finset.centroidWeights, ← Finset.mul_sum, hsum]
  · exact Finset.univ.sum_centroidWeights_eq_one_of_nonempty ℝ Finset.univ_nonempty

theorem triangle_case : (0 : ℂ) ∈ cutInterior 3 ∧
    ((closure (connectedComponentIn (cutInterior 3) 0)).extremePoints ℝ).ncard = 3 := by
  rw [triangle_cut]
  have hi := zero_mem_triangle
  refine ⟨hi, ?_⟩
  have hc := convex_convexHull ℝ (range (vertex 3))
  rw [hc.interior.isPreconnected.connectedComponentIn hi,
    hc.closure_interior_eq_closure_of_nonempty_interior ⟨0, hi⟩,
    ((finite_range _).isCompact_convexHull ℝ).isClosed.closure_eq, extreme_hull,
    ncard_range_of_injective vertex_injective]
  simp

end Mo385729

/-! ## A projective change of coordinates on the open half-plane -/

namespace Mo385729

open Set
abbrev Plane := ℝ × ℝ

noncomputable def straight (h : ℝ) (p : Plane) : Plane :=
  (p.2 / (h * (1 + p.1)), (1 - p.1) / (h ^ 2 * (1 + p.1)))

noncomputable def unstraight (h : ℝ) (p : Plane) : Plane :=
  ((1 - h ^ 2 * p.2) / (1 + h ^ 2 * p.2), 2 * h * p.1 / (1 + h ^ 2 * p.2))

lemma straight_den (h : ℝ) (hh : h ≠ 0) {p : Plane} (hp : 0 < 1 + p.1) :
    1 + h ^ 2 * (straight h p).2 = 2 / (1 + p.1) := by
  dsimp [straight]
  field_simp [hh, hp.ne']
  ring

lemma unstraight_den (h : ℝ) {p : Plane} (hp : 0 < 1 + h ^ 2 * p.2) :
    1 + (unstraight h p).1 = 2 / (1 + h ^ 2 * p.2) := by
  dsimp [unstraight]
  field_simp [hp.ne']
  ring

noncomputable def chart (h : ℝ) (hh : h ≠ 0) : OpenPartialHomeomorph Plane Plane where
  toFun := straight h
  invFun := unstraight h
  source := {p | 0 < 1 + p.1}
  target := {p | 0 < 1 + h ^ 2 * p.2}
  map_source' p hp := by
    change 0 < 1 + h ^ 2 * (straight h p).2
    rw [straight_den h hh hp]
    exact div_pos two_pos hp
  map_target' p hp := by
    change 0 < 1 + (unstraight h p).1
    rw [unstraight_den h hp]
    exact div_pos two_pos hp
  left_inv' p hp := by
    change 0 < 1 + p.1 at hp
    unfold unstraight
    rw [straight_den h hh hp]
    ext <;> dsimp [straight] <;> field_simp [hh, hp.ne']
    ring
  right_inv' p hp := by
    change 0 < 1 + h ^ 2 * p.2 at hp
    unfold straight
    rw [unstraight_den h hp]
    ext <;> dsimp [unstraight] <;> field_simp [hh, hp.ne']
    ring
  continuousOn_toFun := by
    intro p hp
    change 0 < 1 + p.1 at hp
    apply ContinuousAt.continuousWithinAt
    unfold straight
    fun_prop (disch := first | exact mul_ne_zero hh hp.ne' | exact mul_ne_zero (pow_ne_zero _ hh) hp.ne')
  continuousOn_invFun := by
    intro p hp
    change 0 < 1 + h ^ 2 * p.2 at hp
    apply ContinuousAt.continuousWithinAt
    unfold unstraight
    fun_prop (disch := exact hp.ne')
  open_source := isOpen_lt continuous_const (by fun_prop)
  open_target := isOpen_lt continuous_const (by fun_prop)

private lemma pos_weight_sum {a b d e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hd : 0 < d) (he : 0 < e) : 0 < a * d + b * e := by
  rcases ha.eq_or_lt with h | h
  · subst a
    simp_all
  · exact add_pos_of_pos_of_nonneg (mul_pos h hd) (mul_nonneg hb he.le)

private lemma weighted_segment {f : Plane → Plane} {d : Plane → ℝ}
    (blend : ∀ (p q : Plane) (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
      0 < d p → 0 < d q →
      (a * d p / (a * d p + b * d q)) • f p +
      (b * d q / (a * d p + b * d q)) • f q = f (a • p + b • q))
    {p q : Plane} (hp : 0 < d p) (hq : 0 < d q) :
    f '' segment ℝ p q ⊆ segment ℝ (f p) (f q) := by
  rintro _ ⟨_, ⟨a, b, ha, hb, hab, rfl⟩, rfl⟩
  have hd := pos_weight_sum ha hb hab hp hq
  refine ⟨_, _, div_nonneg (mul_nonneg ha hp.le) hd.le, div_nonneg (mul_nonneg hb hq.le) hd.le,
    ?_, blend p q a b ha hb hab hp hq⟩
  rw [← add_div, div_self hd.ne']

lemma straight_segment_subset (h : ℝ) (hh : h ≠ 0) {p q : Plane}
    (hp : 0 < 1 + p.1) (hq : 0 < 1 + q.1) :
    straight h '' segment ℝ p q ⊆ segment ℝ (straight h p) (straight h q) := by
  apply weighted_segment (d := fun p ↦ 1 + p.1) _ hp hq
  intro p q a b ha hb hab hp hq
  have hd := pos_weight_sum ha hb hab hp hq
  change 0 < 1 + p.1 at hp
  change 0 < 1 + q.1 at hq
  change 0 < a * (1 + p.1) + b * (1 + q.1) at hd
  have he : 1 + (a * p.1 + b * q.1) = a * (1 + p.1) + b * (1 + q.1) := by linarith
  ext <;> dsimp [straight] <;> rw [he] <;> field_simp [hh, hp.ne', hq.ne', hd.ne']
  linarith

lemma unstraight_segment_subset (h : ℝ) {p q : Plane}
    (hp : 0 < 1 + h ^ 2 * p.2) (hq : 0 < 1 + h ^ 2 * q.2) :
    unstraight h '' segment ℝ p q ⊆ segment ℝ (unstraight h p) (unstraight h q) := by
  apply weighted_segment (d := fun p ↦ 1 + h ^ 2 * p.2) _ hp hq
  intro p q a b ha hb hab hp hq
  have hd := pos_weight_sum ha hb hab hp hq
  change 0 < 1 + h ^ 2 * p.2 at hp
  change 0 < 1 + h ^ 2 * q.2 at hq
  change 0 < a * (1 + h ^ 2 * p.2) + b * (1 + h ^ 2 * q.2) at hd
  have he : 1 + h ^ 2 * (a * p.2 + b * q.2) =
      a * (1 + h ^ 2 * p.2) + b * (1 + h ^ 2 * q.2) := by linarith
  ext <;> dsimp [unstraight] <;> rw [he] <;> field_simp [hp.ne', hq.ne', hd.ne']
  linarith

lemma chart_target_convex (h : ℝ) : Convex ℝ {p : Plane | 0 < 1 + h ^ 2 * p.2} := by
  intro p hp q hq a b ha hb hab
  change 0 < 1 + h ^ 2 * (a * p.2 + b * q.2)
  linarith only [pos_weight_sum ha hb hab hp hq, hab]

lemma straight_segment (h : ℝ) (hh : h ≠ 0) {p q : Plane}
    (hp : 0 < 1 + p.1) (hq : 0 < 1 + q.1) :
    straight h '' segment ℝ p q = segment ℝ (straight h p) (straight h q) := by
  let e := chart h hh
  have hp' := e.map_source (x := p) hp
  have hq' := e.map_source (x := q) hq
  refine (straight_segment_subset h hh hp hq).antisymm ?_
  intro z hz
  have hz' : z ∈ e.target := (chart_target_convex h).segment_subset hp' hq' hz
  refine ⟨e.symm z, ?_, e.right_inv hz'⟩
  have H := unstraight_segment_subset h hp' hq' (mem_image_of_mem _ hz)
  change e.symm z ∈ segment ℝ (e.symm (e p)) (e.symm (e q)) at H
  rwa [e.left_inv hp, e.left_inv hq] at H

lemma parabola_vertex {h t : ℝ} (hh : h ≠ 0) (ht : Real.cos t ≠ 0) :
    straight h (Real.cos (2*t), Real.sin (2*t)) =
      (Real.tan t / h, (Real.tan t / h)^2) := by
  have hd : 1 + Real.cos (2*t) = 2 * Real.cos t ^ 2 := by rw [Real.cos_two_mul]; ring
  have hn : 1 - Real.cos (2*t) = 2 * Real.sin t ^ 2 := by
    rw [Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq t]
  ext <;> dsimp [straight] <;> rw [hd] <;> simp only [Real.tan_eq_sin_div_cos,
    Real.sin_two_mul, hn] <;> field_simp [hh, ht]

end Mo385729

/-! ## Transport of convex hulls, components, closures, and extreme points -/

namespace Mo385729

open Set
section Topology
variable {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
variable (e : OpenPartialHomeomorph E F) {s : Set E}

lemma chart_isImage (hs : s ⊆ e.source) : e.IsImage s (e '' s) := by
  intro x hx
  constructor
  · rintro ⟨z, hz, he⟩
    rwa [← e.injOn (hs hz) hx he]
  · exact mem_image_of_mem e

lemma chart_image_interior (hs : s ⊆ e.source) : e '' interior s = interior (e '' s) := by
  have H := (chart_isImage e hs).interior.image_eq
  have ht : e '' s ⊆ e.target := image_subset_iff.mpr fun _ hy ↦ e.map_source (hs hy)
  rwa [inter_eq_right.mpr (interior_subset.trans hs),
    inter_eq_right.mpr (interior_subset.trans ht)] at H

lemma chart_image_closure (hs : closure s ⊆ e.source) (ht : closure (e '' s) ⊆ e.target) :
    e '' closure s = closure (e '' s) := by
  have H := (chart_isImage e (subset_closure.trans hs)).closure.image_eq
  rwa [inter_eq_right.mpr hs, inter_eq_right.mpr ht] at H

lemma chart_image_component (hs : s ⊆ e.source) {x : E} (hx : x ∈ s) :
    e '' connectedComponentIn s x = connectedComponentIn (e '' s) (e x) := by
  have ht : e '' s ⊆ e.target := image_subset_iff.mpr fun _ hy ↦ e.map_source (hs hy)
  refine ((e.continuousOn.mono hs).image_connectedComponentIn_subset hx).antisymm ?_
  intro y hy
  have hyt := ht (connectedComponentIn_subset _ _ hy)
  refine ⟨e.symm y, ?_, e.right_inv hyt⟩
  have h := (e.symm.continuousOn.mono ht).image_connectedComponentIn_subset
    (mem_image_of_mem e hx) (mem_image_of_mem e.symm hy)
  have he : e.symm '' (e '' s) = s := e.symm_image_image_of_subset_source hs
  rwa [e.left_inv (hs hx), he] at h

lemma chamber_component {D U : Set E} {x : E} (hx : x ∈ U) (hu : IsOpen U)
    (hc : IsPreconnected U) (hUD : U ⊆ D) (hboundary : D ∩ closure U ⊆ U) :
    connectedComponentIn D x = U := by
  apply Subset.antisymm _ (hc.subset_connectedComponentIn hx hUD)
  have he : connectedComponentIn D x ⊆ U ∪ (closure U)ᶜ := by
    intro z hz
    by_cases h : z ∈ closure U
    · exact Or.inl (hboundary ⟨connectedComponentIn_subset _ _ hz, h⟩)
    · exact Or.inr h
  have hor := isPreconnected_connectedComponentIn.subset_or_subset hu isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_left subset_closure) he
  exact hor.resolve_right fun h ↦ (h (mem_connectedComponentIn (hUD hx))) (subset_closure hx)

end Topology

section Geometry
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma endpoint_test {s : Set E} {x : E} :
    x ∈ s.extremePoints ℝ ↔ x ∈ s ∧
      ∀ p ∈ s, ∀ q ∈ s, x ∈ segment ℝ p q → p = x ∨ q = x := by
  constructor
  · intro hx
    refine ⟨hx.1, fun p hp q hq h ↦ ?_⟩
    by_contra! hne
    exact hne.1 (hx.2 hp hq (mem_openSegment_of_ne_left_right hne.1 hne.2 h))
  · rintro ⟨hx, h⟩
    refine ⟨hx, fun p hp q hq ho ↦ ?_⟩
    rcases h p hp q hq (openSegment_subset_segment _ _ _ ho) with h | rfl
    · exact h
    · exact right_mem_openSegment_iff.mp ho

variable (e : OpenPartialHomeomorph E F)
variable (segments : ∀ p ∈ e.source, ∀ q ∈ e.source,
  e '' segment ℝ p q = segment ℝ (e p) (e q))

include segments

lemma chart_image_convex {s : Set E} (hs : s ⊆ e.source) (hc : Convex ℝ s) :
    Convex ℝ (e '' s) := by
  apply convex_iff_segment_subset.mpr
  rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩
  rw [← segments p (hs hp) q (hs hq)]
  exact image_mono (hc.segment_subset hp hq)

lemma chart_image_hull {s : Set E} (hsrc : Convex ℝ e.source) (hs : s ⊆ e.source) :
    e '' convexHull ℝ s = convexHull ℝ (e '' s) := by
  refine Subset.antisymm ?_ (convexHull_min (image_mono (subset_convexHull ℝ s))
    (chart_image_convex e segments (convexHull_min hs hsrc) (convex_convexHull ..)))
  apply image_subset_iff.mpr
  suffices H : convexHull ℝ s ⊆ e.source ∩ e ⁻¹' convexHull ℝ (e '' s) from H.trans inter_subset_right
  apply convexHull_min
  · intro p hp
    exact ⟨hs hp, subset_convexHull ℝ _ (mem_image_of_mem _ hp)⟩
  apply convex_iff_segment_subset.mpr
  intro p hp q hq z hz
  refine ⟨hsrc.segment_subset hp.1 hq.1 hz, ?_⟩
  apply (convex_convexHull ℝ (e '' s)).segment_subset hp.2 hq.2
  rw [← segments p hp.1 q hq.1]
  exact mem_image_of_mem _ hz

lemma chart_image_extreme {s : Set E} (hs : s ⊆ e.source) (hc : Convex ℝ e.source) :
    e '' s.extremePoints ℝ = (e '' s).extremePoints ℝ := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨hxs, H⟩ := endpoint_test.mp hx
    refine endpoint_test.mpr ⟨mem_image_of_mem _ hxs, ?_⟩
    rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ hz
    rw [← segments p (hs hp) q (hs hq)] at hz
    obtain ⟨z,hz,he⟩ := hz
    obtain rfl := e.injOn (hc.segment_subset (hs hp) (hs hq) hz) (hs hxs) he
    exact (H p hp q hq hz).imp (congrArg e) (congrArg e)
  · intro hy
    obtain ⟨⟨x,hx,rfl⟩, H⟩ := endpoint_test.mp hy
    refine ⟨x, endpoint_test.mpr ⟨hx, ?_⟩, rfl⟩
    intro p hp q hq hz
    have hz' := mem_image_of_mem e hz
    rw [segments p (hs hp) q (hs hq)] at hz'
    exact (H _ (mem_image_of_mem e hp) _ (mem_image_of_mem e hq) hz').imp
      (e.injOn (hs hp) (hs hx)) (e.injOn (hs hq) (hs hx))

end Geometry
end Mo385729

/-! ## A fifth-order bound for the tangent remainder -/

namespace Mo385729

open Set Real

private lemma compare_zero {f d : ℝ → ℝ} {u : ℝ} (hu : 0 ≤ u) (hf : f 0 = 0)
    (hd : ∀ t ∈ Icc 0 u, HasDerivAt f (d t) t)
    (hn : ∀ t ∈ Icc 0 u, 0 ≤ d t) : 0 ≤ f u := by
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 u)
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht ↦ hn t (interior_subset ht))
  simpa only [hf] using hm (left_mem_Icc.mpr hu) (right_mem_Icc.mpr hu) hu

lemma tan_estimate {u : ℝ} (hu : 0 ≤ u) (hU : u ≤ 1 / 4) :
    |tan u - u - u ^ 3 / 3| ≤ u ^ 5 := by
  have hc (t : ℝ) (ht : t ∈ Icc 0 u) : 0 < cos t := by
    apply cos_pos_of_mem_Ioo
    constructor <;> linarith [ht.1, ht.2, pi_gt_three]
  have dt (t : ℝ) (ht : t ∈ Icc 0 u) : HasDerivAt tan (1 + tan t ^ 2) t := by
    rw [show 1 + tan t ^ 2 = 1 / cos t ^ 2 from
      (eq_div_iff (pow_ne_zero 2 (hc t ht).ne')).2
        (one_add_tan_sq_mul_cos_sq_eq_one (hc t ht).ne')]
    exact hasDerivAt_tan (hc t ht).ne'
  have he (t : ℝ) (ht : t ∈ Icc 0 u) :
      HasDerivAt (fun x ↦ tan x - x - x ^ 3 / 3) (tan t ^ 2 - t ^ 2) t := by
    have H := ((dt t ht).sub (hasDerivAt_id t)).sub (((hasDerivAt_id t).pow 3).div_const 3)
    convert H using 1 <;> first | rfl | (dsimp; ring)
  have htbound (t : ℝ) (ht : t ∈ Icc 0 u) : t ≤ tan t ∧ tan t ≤ t + t ^ 3 := by
    refine ⟨le_tan ht.1 (by linarith [ht.2, pi_gt_three]), ?_⟩
    rw [tan_eq_sin_div_cos, div_le_iff₀ (hc t ht)]
    apply (sin_le ht.1).trans
    have small : t ≤ 1 := by linarith [ht.2]
    have hsq : t ^ 2 ≤ 1 := by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr small)]
    have hc' := mul_le_mul_of_nonneg_left (one_sub_sq_div_two_le_cos (x := t))
      (show 0 ≤ t + t ^ 3 from add_nonneg ht.1 (pow_nonneg ht.1 3))
    nlinarith only [hc', mul_nonneg (pow_nonneg ht.1 3) (sub_nonneg.mpr hsq)]
  have nonneg : 0 ≤ tan u - u - u ^ 3 / 3 :=
    compare_zero (f := fun t ↦ tan t - t - t ^ 3 / 3) hu (by simp) he fun t ht ↦ sub_nonneg.mpr
      (pow_le_pow_left₀ ht.1 (htbound t ht).1 2)
  rw [abs_of_nonneg nonneg]
  apply sub_nonneg.mp
  apply compare_zero (f := fun x ↦ x ^ 5 - (tan x - x - x ^ 3 / 3))
    (d := fun x ↦ 5 * x ^ 4 - (tan x ^ 2 - x ^ 2)) hu (by simp)
  · intro t ht
    convert ((hasDerivAt_id t).pow 5).sub (he t ht) using 1 <;> first | rfl | (dsimp; ring)
  · intro t ht
    have h := pow_le_pow_left₀ (ht.1.trans (htbound t ht).1) (htbound t ht).2 2
    have small : t ≤ 1 := by linarith [ht.2]
    have hsq : t ^ 2 ≤ 1 := by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr small)]
    nlinarith only [h, mul_nonneg (pow_nonneg ht.1 4) (sub_nonneg.mpr hsq), sq_nonneg (t^2)]

end Mo385729

/-! ## Chord intercepts and slopes, and the factor pairs of a power of five -/

namespace Mo385729

noncomputable def abscissa (h j : ℝ) : ℝ := Real.tan (j * h) / h

lemma abscissa_ge {h j : ℝ} (hh : 0 < h) (hj : 0 ≤ j) (hjh : j * h < Real.pi / 2) :
    j ≤ abscissa h j :=
  (le_div_iff₀ hh).mpr (Real.le_tan (mul_nonneg hj hh.le) hjh)

lemma abscissa_error {h j : ℝ} (hh : 0 < h) (hj : 0 ≤ j) (hsmall : j * h ≤ 1 / 4) :
    |abscissa h j - j - j^3*h^2/3| ≤ j^5 * (h^2)^2 := by
  have H := tan_estimate (mul_nonneg hj hh.le) hsmall
  rw [show abscissa h j - j - j^3*h^2/3 =
      (Real.tan (j*h) - j*h - (j*h)^3/3)/h by unfold abscissa; field_simp,
    abs_div, abs_of_pos hh, div_le_iff₀ hh]
  calc
    _ ≤ (j*h)^5 := H
    _ = _ := by ring

lemma abscissa_error_coarse {h j : ℝ} (hh : 0 < h) (hj : 0 ≤ j) (hsmall : j*h ≤ 1/4) :
    |abscissa h j - j| ≤ j^3 * h^2 := by
  have hge := abscissa_ge hh hj (by linarith [Real.pi_gt_three] : j*h < Real.pi/2)
  rw [abs_of_nonneg (sub_nonneg.mpr hge)]
  have he := (abs_le.mp (abscissa_error hh hj hsmall)).2
  have hsq := pow_le_pow_left₀ (mul_nonneg hj hh.le) hsmall 2
  nlinarith only [he, mul_le_mul_of_nonneg_left hsq (show 0 ≤ j^3*h^2 by positivity),
    show 0 ≤ j^3*h^2 by positivity]

noncomputable def chord (h a b X : ℝ) : ℝ :=
  abscissa h a * abscissa h b + (abscissa h b - abscissa h a) * X

lemma chord_intercept_error {h a b B : ℝ} (hh : 0 < h) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (haB : a ≤ B) (hbB : b ≤ B) (hB : B*h ≤ 1/4) :
    |abscissa h a * abscissa h b - a*b - a*b/3*((b-a)^2+2*a*b)*h^2| ≤ 3*B^6*(h^2)^2 := by
  have has := (mul_le_mul_of_nonneg_right haB hh.le).trans hB
  have hbs := (mul_le_mul_of_nonneg_right hbB hh.le).trans hB
  let da := abscissa h a - a
  let db := abscissa h b - b
  let ea := da - a^3*h^2/3
  let eb := db - b^3*h^2/3
  have hda : |da| ≤ B^3*h^2 := (abscissa_error_coarse hh ha has).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha haB 3) (sq_nonneg _))
  have hdb : |db| ≤ B^3*h^2 := (abscissa_error_coarse hh hb hbs).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb hbB 3) (sq_nonneg _))
  have hea : |ea| ≤ B^5*(h^2)^2 := (abscissa_error hh ha has).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha haB 5) (sq_nonneg _))
  have heb : |eb| ≤ B^5*(h^2)^2 := (abscissa_error hh hb hbs).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb hbB 5) (sq_nonneg _))
  have E : abscissa h a * abscissa h b - a*b - a*b/3*((b-a)^2+2*a*b)*h^2 =
      a*eb + b*ea + da*db := by dsimp [da, db, ea, eb]; ring
  rw [E]
  apply (abs_add_le ..).trans
  apply (add_le_add_left (abs_add_le ..) _).trans
  simp only [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have hB0 := ha.trans haB
  nlinarith only [mul_le_mul haB heb (abs_nonneg _) hB0, mul_le_mul hbB hea (abs_nonneg _) hB0,
    mul_le_mul hda hdb (abs_nonneg _) (by positivity)]

lemma chord_slope_error {h a b B : ℝ} (hh : 0 < h) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (haB : a ≤ B) (hbB : b ≤ B) (hB : B*h ≤ 1/4) :
    |(abscissa h b - abscissa h a) - (b-a)| ≤ 2*B^3*h^2 := by
  have H (j : ℝ) (hj : 0 ≤ j) (hjB : j ≤ B) : |abscissa h j - j| ≤ B^3*h^2 :=
    (abscissa_error_coarse hh hj ((mul_le_mul_of_nonneg_right hjB hh.le).trans hB)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hj hjB 3) (sq_nonneg _))
  rw [show abscissa h b - abscissa h a - (b-a) =
    (abscissa h b - b) - (abscissa h a - a) by ring]
  linarith [abs_sub (abscissa h b - b) (abscissa h a - a), H a ha haB, H b hb hbB]

def factorPair (r : ℕ) (i : Fin (r+1)) : ℕ × ℕ := (5^i.val, 5^(r-i.val))

lemma factorPair_product {r : ℕ} (i : Fin (r+1)) :
    (factorPair r i).1 * (factorPair r i).2 = 5^r := by
  dsimp [factorPair]
  rw [← pow_add]
  congr 1
  omega

lemma factorPair_injective (r : ℕ) : Function.Injective (factorPair r) := by
  intro i j h
  apply Fin.ext
  exact (pow_right_strictMono₀ (by decide : 1 < (5 : ℕ))).injective (congrArg Prod.fst h)

lemma factorPair_range (r : ℕ) : Set.range (factorPair r) = {p | p.1 * p.2 = 5^r} := by
  ext ⟨a,b⟩
  constructor
  · rintro ⟨i, hi⟩
    rw [← hi]
    exact factorPair_product i
  · intro h
    change a*b = 5^r at h
    obtain ⟨k, hk, rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 5)).mp
      (show a ∣ 5^r from ⟨b, h.symm⟩)
    let i : Fin (r+1) := ⟨k, by omega⟩
    refine ⟨i, Prod.ext rfl ?_⟩
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 5^k by positivity)
    exact (factorPair_product i).trans h.symm

end Mo385729

/-! ## Separation of the lines at the upper-edge test points -/

namespace Mo385729

lemma chord_error {h a b B X : ℝ} (hh : 0 < h) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (haB : a ≤ B) (hbB : b ≤ B) (hB1 : 1 ≤ B) (hB : B*h ≤ 1/4) (hx : |X| ≤ 1/2) :
    |chord h a b X - (a*b + (b-a)*X)| ≤ 4*B^4*h^2 := by
  let da := abscissa h a - a
  let db := abscissa h b - b
  have H (j : ℝ) (hj : 0 ≤ j) (hjB : j ≤ B) : |abscissa h j - j| ≤ B^3*h^2 :=
    (abscissa_error_coarse hh hj ((mul_le_mul_of_nonneg_right hjB hh.le).trans hB)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hj hjB 3) (sq_nonneg _))
  have hda : |da| ≤ B^3*h^2 := H a ha haB
  have hdb : |db| ≤ B^3*h^2 := H b hb hbB
  have bp : 0 ≤ B := ha.trans haB
  have be : (B*h)^2 ≤ 1 := by
    exact (pow_le_pow_left₀ (mul_nonneg bp hh.le) hB 2).trans (by norm_num)
  have heq : chord h a b X - (a*b + (b-a)*X) =
      (b*da + a*db + da*db) + ((abscissa h b-abscissa h a)-(b-a))*X := by
    unfold chord
    dsimp [da, db]
    ring
  rw [heq]
  apply (abs_add_le ..).trans
  apply (add_le_add_left (abs_add_le ..) _).trans
  apply (add_le_add_left (add_le_add_left (abs_add_le ..) _) _).trans
  simp only [abs_mul, abs_of_nonneg hb, abs_of_nonneg ha]
  have A := mul_le_mul hbB hda (abs_nonneg _) bp
  have C := mul_le_mul haB hdb (abs_nonneg _) bp
  have D := mul_le_mul hda hdb (abs_nonneg _) (by positivity)
  have E := mul_le_mul (chord_slope_error hh ha hb haB hbB hB) hx (abs_nonneg _) (by positivity)
  nlinarith only [A, C, D, E, mul_le_mul_of_nonneg_right be (show 0 ≤ B^4*h^2 by positivity),
    mul_le_mul_of_nonneg_right hB1 (show 0 ≤ B^3*h^2 by positivity)]

lemma chord_large {h a b X : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hx : |X| ≤ 1/2)
    (hta : a ≤ abscissa h a) (htb : b ≤ abscissa h b) : a*b/2 ≤ chord h a b X := by
  let A := abscissa h a
  let B := abscissa h b
  have A1 : 1 ≤ A := ha.trans hta
  have B1 : 1 ≤ B := hb.trans htb
  have S : |B-A| ≤ A*B := abs_le.mpr ⟨by nlinarith [mul_nonneg (by linarith : 0 ≤ A) (sub_nonneg.mpr B1)],
    by nlinarith [mul_nonneg (sub_nonneg.mpr A1) (by linarith : 0 ≤ B)]⟩
  have prod := mul_le_mul hta htb (by linarith : 0 ≤ b) (by linarith : 0 ≤ A)
  have err := mul_le_mul S hx (abs_nonneg _) (by positivity : 0 ≤ A*B)
  rw [← abs_mul] at err
  change _ ≤ A*B + (B-A)*X
  linarith [(abs_le.mp err).1]

lemma test_error {h a b B P s X : ℝ} (hh : 0 < h) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (haB : a ≤ B) (hbB : b ≤ B) (hB1 : 1 ≤ B) (hB : B*h ≤ 1/4)
    (hp : a*b = P) (hs : b-a = s) (hx : |X| ≤ B^2*h^2) :
    |chord h a b X - (P+P/3*(s^2+2*P)*h^2+s*X)| ≤ 5*B^6*(h^2)^2 := by
  have I := chord_intercept_error hh ha hb haB hbB hB
  have S := chord_slope_error hh ha hb haB hbB hB
  rw [show 2*a*b = 2*P by rw [← hp]; ring, hp, hs] at I
  rw [hs] at S
  unfold chord
  rw [show abscissa h a * abscissa h b + (abscissa h b - abscissa h a)*X -
      (P+P/3*(s^2+2*P)*h^2+s*X) = (abscissa h a*abscissa h b-P-P/3*(s^2+2*P)*h^2) +
      (abscissa h b-abscissa h a-s)*X by ring]
  apply (abs_add_le ..).trans
  rw [abs_mul]
  have b0 := ha.trans haB
  have E := mul_le_mul S hx (abs_nonneg _) (by positivity)
  nlinarith only [I, E, mul_le_mul_of_nonneg_right hB1 (show 0 ≤ B^5*(h^2)^2 by positivity)]

lemma test_separates {h B P a b c d : ℝ} (hh : 0 < h) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (haB : a ≤ B) (hbB : b ≤ B) (hcB : c ≤ B) (hdB : d ≤ B)
    (hB1 : 1 ≤ B) (hB : B*h ≤ 1/4) (hp : a*b = P) (hq : c*d = P)
    (hgap : 1 ≤ ((d-c)-(b-a))^2) (hsmall : 10*B^6*h^2 < P/3)
    (hx : |-(2*P*(b-a)*h^2/3)| ≤ B^2*h^2) :
    chord h a b (-(2*P*(b-a)*h^2/3)) < chord h c d (-(2*P*(b-a)*h^2/3)) := by
  have E₁ := (abs_le.mp (test_error hh ha hb haB hbB hB1 hB hp rfl hx)).2
  have E₂ := (abs_le.mp (test_error hh hc hd hcB hdB hB1 hB hq rfl hx)).1
  have hP : 0 ≤ P := hp ▸ mul_nonneg ha hb
  nlinarith only [E₁, E₂, mul_lt_mul_of_pos_right hsmall (sq_pos_of_pos hh),
    mul_le_mul_of_nonneg_right hgap (show 0 ≤ P/3*h^2 by positivity)]

end Mo385729

/-! ## The regular polygon becomes a finite subset of a parabola -/

namespace Mo385729

open Set Real OMA.S_mo_385729
noncomputable def angleUnit (m : ℕ) : ℝ := π / (2 * m)
noncomputable def rotateCoords (m : ℕ) (z : ℂ) : Plane :=
  Complex.equivRealProdCLM (Complex.exp (-Complex.I * (↑(π / m) : ℂ)) * z)

private lemma rotation_vertex_raw {m : ℕ} (i : Fin m) :
    rotateCoords m (vertex m i) =
      (cos (2 * (((2 * i.val : ℝ) - 1) * angleUnit m)),
       sin (2 * (((2 * i.val : ℝ) - 1) * angleUnit m))) := by
  let t := 2 * (((2 * i.val : ℝ) - 1) * angleUnit m)
  have he : -Complex.I * (↑(π / m) : ℂ) + Complex.I * (↑(2 * π * i.val / m) : ℂ) =
      (t : ℂ)*Complex.I := by dsimp [t, angleUnit]; push_cast; ring
  unfold rotateCoords vertex
  rw [← Complex.exp_add, he]
  exact Prod.ext (Complex.exp_ofReal_mul_I_re t) (Complex.exp_ofReal_mul_I_im t)

def signedIndex {m : ℕ} (i : Fin m) : ℤ :=
  if 2 * i.val ≤ m then 2 * (i.val : ℤ) - 1 else 2 * (i.val : ℤ) - 1 - 2 * m

lemma signedIndex_bounds {m : ℕ} (hm : Even m) (i : Fin m) :
    -(m : ℤ) < signedIndex i ∧ signedIndex i < m ∧ Odd (signedIndex i) := by
  obtain ⟨k,hk⟩ := hm
  have hi := i.isLt
  unfold signedIndex
  split
  · exact ⟨by omega, by omega, (show Odd (2 * (i.val : ℤ) - 1) from ⟨i.val-1, by ring⟩)⟩
  · exact ⟨by omega, by omega, ⟨(i.val : ℤ)-1-m, by ring⟩⟩

lemma signedIndex_surj {m : ℕ} (hm : Even m) {a : ℤ} (ha : -(m : ℤ) < a)
    (hb : a < m) (ho : Odd a) : ∃ i : Fin m, signedIndex i = a := by
  obtain ⟨k,hk⟩ := hm
  obtain ⟨j,hj⟩ := ho
  by_cases hn : -1 ≤ a
  · let i : Fin m := ⟨(j+1).toNat, by omega⟩
    refine ⟨i, ?_⟩
    unfold signedIndex
    dsimp [i]
    split <;> omega
  · let i : Fin m := ⟨(j+1+m).toNat, by omega⟩
    refine ⟨i, ?_⟩
    unfold signedIndex
    dsimp [i]
    split <;> omega

lemma rotation_vertex {m : ℕ} (i : Fin m) :
    rotateCoords m (vertex m i) =
      (cos (2 * (signedIndex i * angleUnit m)), sin (2 * (signedIndex i * angleUnit m))) := by
  rw [rotation_vertex_raw]
  unfold signedIndex
  split
  · push_cast
    rfl
  · push_cast
    have hm : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt))
    have ht : 2 * ((2 * (i.val : ℝ) - 1 - 2 * m) * angleUnit m) =
        2*((2*i.val-1)*angleUnit m)-2*π := by unfold angleUnit; field_simp
    rw [ht, cos_sub_two_pi, sin_sub_two_pi]

lemma index_angle {m : ℕ} (hm : 0 < m) {a : ℤ} (ha : -(m : ℤ) < a) (hb : a < m) :
    -(π / 2) < a * angleUnit m ∧ a * angleUnit m < π / 2 := by
  have hM : (0 : ℝ) < m := by exact_mod_cast hm
  have hL : -(m : ℝ) < a := by exact_mod_cast ha
  have hU : (a : ℝ) < m := by exact_mod_cast hb
  unfold angleUnit
  rw [← mul_div_assoc]
  constructor
  · apply (lt_div_iff₀ (by positivity)).mpr
    nlinarith only [mul_lt_mul_of_pos_right hL pi_pos]
  · apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith only [mul_lt_mul_of_pos_right hU pi_pos]

lemma vertex_straight {m : ℕ} (hm : Even m) (i : Fin m) :
    straight (angleUnit m) (rotateCoords m (vertex m i)) =
      (abscissa (angleUnit m) (signedIndex i), (abscissa (angleUnit m) (signedIndex i))^2) := by
  have hmpos := Nat.zero_lt_of_lt i.isLt
  have H := signedIndex_bounds hm i
  have hc := cos_pos_of_mem_Ioo (index_angle hmpos H.1 H.2.1)
  have hpos : 0 < angleUnit m := by unfold angleUnit; positivity
  rw [rotation_vertex, parabola_vertex hpos.ne' hc.ne']
  rfl

lemma source_vertex {m : ℕ} (hm : Even m) (i : Fin m) :
    0 < 1 + (rotateCoords m (vertex m i)).1 := by
  obtain ⟨ha,hb,_⟩ := signedIndex_bounds hm i
  have hc := cos_pos_of_mem_Ioo (index_angle (Nat.zero_lt_of_lt i.isLt) ha hb)
  rw [rotation_vertex]
  dsimp
  rw [cos_two_mul]
  nlinarith only [sq_pos_of_pos hc]

end Mo385729

namespace Mo385729

open Real

lemma angleUnit_pos {m : ℕ} (hm : 0 < m) : 0 < angleUnit m := by unfold angleUnit; positivity

lemma angleUnit_small {N : ℕ} (hN : 5 ≤ N) :
    angleUnit (2000*N^3) < 1 / (1000*(N:ℝ)^3) := by
  have hp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  unfold angleUnit
  push_cast
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith only [mul_lt_mul_of_pos_right pi_lt_four (show 0 < 1000*(N:ℝ)^3 by positivity)]

lemma numerical_bounds {N h : ℝ} (hN : 5 ≤ N) (hh : 0 < h) (hhU : h < 1/(1000*N^3)) :
    4*N*h ≤ 1/4 ∧ 4*(4*N)^4*h^2 < 1/100 ∧ 10*(4*N)^6*h^2 < 1/20 ∧
    (4*N)^2*h^2*(4*N) < 1/10 := by
  have hn : 0 < N := by linarith
  have hn1 : 1 ≤ N := by linarith
  have ht := (lt_div_iff₀ (by positivity)).mp hhU
  have ht' : 0 ≤ h*(1000*N^3) := by positivity
  have hs := pow_lt_pow_left₀ (by simpa using ht) ht' (by decide : 2 ≠ 0)
  have hc : N ≤ N^3 := by
    calc N = N^1 := by ring
         _ ≤ N^3 := pow_le_pow_right₀ hn1 (by decide)
  have h4 : N^4 ≤ N^6 := pow_le_pow_right₀ hn1 (by decide)
  have h3 : N^3 ≤ N^6 := pow_le_pow_right₀ hn1 (by decide)
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith only [ht, mul_le_mul_of_nonneg_right hc hh.le]
  · nlinarith only [hs, mul_le_mul_of_nonneg_right h4 (sq_nonneg h)]
  · nlinarith only [hs]
  · nlinarith only [hs, mul_le_mul_of_nonneg_right h3 (sq_nonneg h)]

lemma slope_abs {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) : |b-a| ≤ a*b-1 := by
  apply abs_le.mpr
  constructor
  · nlinarith only [mul_nonneg (show 0 ≤ a+1 by linarith) (sub_nonneg.mpr hb)]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ b+1 by linarith)]

lemma gap_of_distinct_pairs {a b c d : ℕ} (h₁ : 0 < a) (h₂ : 0 < d)
    (hp : a*b = c*d) (hne : a ≠ c) :
    1 ≤ (((d:ℝ)-c) - (b-a))^2 := by
  have hi : ((d:ℤ)-c) - (b-a) ≠ 0 := by
    intro h
    have H : (a:ℤ)*b = c*d := by exact_mod_cast hp
    have H' : ((a:ℤ)-c)*(a+d) = 0 := by
      linear_combination H + a*h
    rcases mul_eq_zero.mp H' with h | h <;> omega
  have H : (1:ℤ) ≤ (((d:ℤ)-c)-(b-a))^2 := by
    rcases lt_or_gt_of_ne hi with h | h
    · have h' : (1:ℤ) ≤ -(((d:ℤ)-c)-(b-a)) := by omega
      nlinarith only [pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 1) h' 2]
    · have h' : (1:ℤ) ≤ (((d:ℤ)-c)-(b-a)) := by omega
      nlinarith only [pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 1) h' 2]
  exact_mod_cast H

lemma interior_slope_gap {a b M : ℕ} (ha : 1 < a) (hb : 1 < b) (hp : a*b = M) :
    (b:ℝ)^2 - 2*a*b + a^2 + 1 ≤ ((M:ℝ)-1)^2 := by
  have H : (1:ℤ) ≤ a := by omega
  have h : |(b:ℤ)-a| < (M:ℤ)-1 := by
    have hab : (a:ℤ)*b = M := by exact_mod_cast hp
    apply abs_lt.mpr
    constructor
    · nlinarith only [hab, mul_pos (show (0:ℤ)<a+1 by omega) (show (0:ℤ)<b-1 by omega)]
    · nlinarith only [hab, mul_pos (show (0:ℤ)<a-1 by omega) (show (0:ℤ)<b+1 by omega)]
  have hs := pow_lt_pow_left₀ h (abs_nonneg _) (by decide : 2 ≠ 0)
  rw [sq_abs] at hs
  have hs' : ((b:ℤ)-a)^2 + 1 ≤ ((M:ℤ)-1)^2 := by omega
  have hR : ((b:ℝ)-a)^2 + 1 ≤ ((M:ℝ)-1)^2 := by exact_mod_cast hs'
  linarith only [hR]

end Mo385729

/-! ## Segments of the parabola and a rectangle inside the polygon -/

namespace Mo385729

open Set

def parabola (x : ℝ) : Plane := (x, x^2)

lemma segment_between_x {P Q z : Plane} (hlt : P.1 < Q.1) :
    z ∈ segment ℝ P Q ↔ P.1 ≤ z.1 ∧ z.1 ≤ Q.1 ∧
      (Q.1-P.1)*z.2 = (Q.1-z.1)*P.2 + (z.1-P.1)*Q.2 := by
  constructor
  · rintro ⟨a,b,ha,hb,hab,rfl⟩
    change P.1 ≤ a*P.1+b*Q.1 ∧ a*P.1+b*Q.1 ≤ Q.1 ∧
      (Q.1-P.1)*(a*P.2+b*Q.2) =
        (Q.1-(a*P.1+b*Q.1))*P.2+((a*P.1+b*Q.1)-P.1)*Q.2
    rcases eq_sub_of_add_eq hab with h
    rw [h]
    refine ⟨by nlinarith [mul_nonneg hb (sub_nonneg.mpr hlt.le)],
      by nlinarith [mul_nonneg (show 0 ≤ 1-b by linarith) (sub_nonneg.mpr hlt.le)], by ring⟩
  · rintro ⟨hl,hr,he⟩
    have H := sub_pos.mpr hlt
    refine ⟨(Q.1-z.1)/(Q.1-P.1), (z.1-P.1)/(Q.1-P.1),
      div_nonneg (sub_nonneg.mpr hr) H.le, div_nonneg (sub_nonneg.mpr hl) H.le, ?_, ?_⟩
    · rw [← add_div]
      field_simp
      ring
    · ext
      · change (Q.1-z.1)/(Q.1-P.1)*P.1+(z.1-P.1)/(Q.1-P.1)*Q.1 = z.1
        field_simp
        ring
      · change (Q.1-z.1)/(Q.1-P.1)*P.2+(z.1-P.1)/(Q.1-P.1)*Q.2 = z.2
        field_simp
        linarith

lemma parabola_segment {p q : ℝ} (hpq : p < q) {z : Plane} :
    z ∈ segment ℝ (parabola p) (parabola q) ↔
      p ≤ z.1 ∧ z.1 ≤ q ∧ z.2 = (q+p)*z.1-p*q := by
  rw [segment_between_x (P := parabola p) (Q := parabola q) hpq]
  dsimp [parabola]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have h : q-p ≠ 0 := (sub_pos.mpr hpq).ne'
  rw [show (q-z.1)*p^2+(z.1-p)*q^2 = (q-p)*((q+p)*z.1-p*q) by ring, mul_right_inj' h]

lemma vertical_between {x y a b : ℝ} (hab : a < b) (ha : a ≤ y) (hb : y ≤ b) :
    (x,y) ∈ segment ℝ (x,a) (x,b) := by
  have H := sub_pos.mpr hab
  refine ⟨(b-y)/(b-a), (y-a)/(b-a), div_nonneg (sub_nonneg.mpr hb) H.le,
    div_nonneg (sub_nonneg.mpr ha) H.le, ?_, ?_⟩
  · rw [← add_div]
    field_simp
    ring
  · ext <;> dsimp <;> field_simp <;> ring

lemma strip_in_hull {s : Set Plane} {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (h₁ : parabola (-a) ∈ s) (h₂ : parabola a ∈ s)
    (h₃ : parabola (-b) ∈ s) (h₄ : parabola b ∈ s) {z : Plane}
    (hx : |z.1| < a) (hl : a^2 < z.2) (hu : z.2 < b^2) :
    z ∈ interior (convexHull ℝ s) := by
  let R : Set Plane := {z | |z.1| < a ∧ a^2 < z.2 ∧ z.2 < b^2}
  have ho : IsOpen R := (isOpen_lt continuous_fst.abs continuous_const).inter
    ((isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const))
  apply mem_interior_iff_mem_nhds.mpr
  apply Filter.mem_of_superset (ho.mem_nhds (show z ∈ R from ⟨hx,hl,hu⟩))
  rintro ⟨x,y⟩ ⟨hx,hl,hu⟩
  change |x| < a at hx
  change a^2 < y at hl
  change y < b^2 at hu
  have line (t : ℝ) (ht : a ≤ t) (hn : parabola (-t) ∈ s) (hp : parabola t ∈ s) :
      (x,t^2) ∈ convexHull ℝ s := by
    apply (convex_convexHull ℝ s).segment_subset (subset_convexHull ℝ _ hn) (subset_convexHull ℝ _ hp)
    apply (parabola_segment (by linarith : -t < t)).mpr
    exact ⟨by dsimp; linarith [(abs_lt.mp hx).1], by dsimp; linarith [(abs_lt.mp hx).2], by dsimp; ring⟩
  exact (convex_convexHull ℝ s).segment_subset (line a le_rfl h₁ h₂) (line b hab.le h₃ h₄)
    (vertical_between (hl.trans hu) hl.le hu.le)

end Mo385729

/-! ## Open and closed regions defined by finitely many inequalities -/

namespace Mo385729

open Set
structure HalfPlane where
  a : ℝ
  b : ℝ
  c : ℝ

noncomputable def HalfPlane.eval (l : HalfPlane) (p : Plane) : ℝ := l.a*p.1+l.b*p.2+l.c

lemma HalfPlane.blend (l : HalfPlane) (p q : Plane) {s t : ℝ} (hst : s+t=1) :
    l.eval (s • p + t • q) = s*l.eval p+t*l.eval q := by
  dsimp [HalfPlane.eval]
  linear_combination -l.c*hst

lemma HalfPlane.continuous_eval (l : HalfPlane) : Continuous l.eval := by unfold eval; fun_prop

def strictRegion {ι : Type*} (L : ι → HalfPlane) : Set Plane := {z | ∀ i, 0 < (L i).eval z}
def weakRegion {ι : Type*} (L : ι → HalfPlane) : Set Plane := {z | ∀ i, 0 ≤ (L i).eval z}

lemma strictRegion_open {ι : Type*} [Finite ι] (L : ι → HalfPlane) : IsOpen (strictRegion L) := by
  change IsOpen {z | ∀ i, 0 < (L i).eval z}
  rw [ofPred_forall]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (L i).continuous_eval

lemma weakRegion_closed {ι : Type*} (L : ι → HalfPlane) : IsClosed (weakRegion L) := by
  change IsClosed {z | ∀ i, 0 ≤ (L i).eval z}
  rw [ofPred_forall]
  exact isClosed_iInter fun i ↦ isClosed_le continuous_const (L i).continuous_eval

lemma strictRegion_convex {ι : Type*} (L : ι → HalfPlane) : Convex ℝ (strictRegion L) := by
  intro x hx y hy a b ha hb hab i
  rw [(L i).blend x y hab]
  rcases ha.eq_or_lt with h | h
  · subst a
    simp only [zero_add] at hab
    simpa [hab] using hy i
  · exact add_pos_of_pos_of_nonneg (mul_pos h (hx i)) (mul_nonneg hb (hy i).le)

lemma closure_region {ι : Type*} {L : ι → HalfPlane} {x : Plane} (hx : x ∈ strictRegion L) :
    closure (strictRegion L) = weakRegion L := by
  apply Subset.antisymm (closure_minimal (fun y hy i ↦ (hy i).le) (weakRegion_closed L))
  intro z hz
  have H : openSegment ℝ x z ⊆ strictRegion L := by
    rintro _ ⟨a,b,ha,hb,hab,rfl⟩ i
    rw [(L i).blend x z hab]
    exact add_pos_of_pos_of_nonneg (mul_pos ha (hx i)) (mul_nonneg hb.le (hz i))
  exact closure_mono H (segment_subset_closure_openSegment (right_mem_segment ..))

lemma region_cell {ι : Type*} [Finite ι] {L : ι → HalfPlane} {x : Plane} {D : Set Plane}
    (hx : x ∈ strictRegion L) (hin : strictRegion L ⊆ D)
    (hbound : ∀ z ∈ weakRegion L, z ∈ D → ∀ i, (L i).eval z ≠ 0) :
    connectedComponentIn D x = strictRegion L := by
  apply chamber_component hx (strictRegion_open L) (strictRegion_convex L).isPreconnected hin
  rintro z ⟨hz,hz'⟩
  rw [closure_region hx] at hz'
  exact fun i ↦ lt_of_le_of_ne (hz' i) (hbound z hz' hz i).symm

lemma extreme_intersection {ι : Type*} {L : ι → HalfPlane} {z : Plane} (hz : z ∈ weakRegion L)
    (i j : ι) (hi : (L i).eval z = 0) (hj : (L j).eval z = 0)
    (hdet : (L i).a*(L j).b - (L j).a*(L i).b ≠ 0) :
    z ∈ (weakRegion L).extremePoints ℝ := by
  refine ⟨hz, ?_⟩
  rintro p hp q hq ⟨a,b,ha,hb,hab,he⟩
  have active (k : ι) (hk : (L k).eval z = 0) : (L k).eval p = 0 := by
    rw [← he, (L k).blend p q hab] at hk
    exact le_antisymm (nonpos_of_mul_nonpos_right
      (by linarith [mul_nonneg hb.le (hq k)] : a*(L k).eval p ≤ 0) ha) (hp k)
  have A := active i hi
  have B := active j hj
  dsimp [HalfPlane.eval] at A B hi hj
  ext
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp ?_).resolve_left hdet
    linear_combination (L j).b*(A-hi)-(L i).b*(B-hj)
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp ?_).resolve_left hdet
    linear_combination (L i).a*(B-hj)-(L j).a*(A-hi)

end Mo385729

/-! ## A corner is the intersection of two independent active constraints -/

namespace Mo385729

open Set
private lemma not_extreme_direction {ι : Type*} [Finite ι] {L : ι → HalfPlane}
    {z v : Plane} (hz : z ∈ weakRegion L) (hv : v ≠ 0)
    (ht : ∀ i, (L i).eval z = 0 → (L i).a*v.1+(L i).b*v.2=0) :
    z ∉ (weakRegion L).extremePoints ℝ := by
  let J := {i : ι // (L i).eval z ≠ 0}
  let walk (t : ℝ) : Plane := z + t • v
  let U := {t : ℝ | ∀ i : J, 0 < (L i.val).eval (walk t)}
  have hU : IsOpen U := by
    change IsOpen {t : ℝ | ∀ i : J, 0 < (L i.val).eval (walk t)}
    rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const
      ((L i.val).continuous_eval.comp (show Continuous walk by unfold walk; fun_prop))
  have h0 : 0 ∈ U := by
    intro i
    simpa [walk] using lt_of_le_of_ne (hz i.val) i.property.symm
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds h0)
  have hw (t : ℝ) (htr : |t| < r) : walk t ∈ weakRegion L := by
    have hu := hball (show t ∈ Metric.ball 0 r by simpa [Real.dist_eq] using htr)
    intro k
    by_cases hk : (L k).eval z = 0
    · have hdir := ht k hk
      change 0 ≤ (L k).a*(z.1+t*v.1)+(L k).b*(z.2+t*v.2)+(L k).c
      unfold HalfPlane.eval at hk
      nlinarith only [hk, mul_eq_zero_of_right t hdir]
    · exact (hu ⟨k,hk⟩).le
  have htpos : 0 < r/2 := by linarith
  have hpos := hw (r/2) (by rw [abs_of_pos htpos]; linarith)
  have hneg := hw (-(r/2)) (by rw [abs_neg,abs_of_pos htpos]; linarith)
  intro he
  have hmem : z ∈ openSegment ℝ (walk (r/2)) (walk (-(r/2))) := by
    refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
    ext <;> dsimp [walk] <;> ring
  have heq : walk (r/2) = z := he.2 hpos hneg hmem
  have H : (r/2) • v = 0 := by
    have := add_left_cancel (a := z) (b := (r/2) • v) (c := 0)
    exact this (by simpa only [add_zero] using heq)
  exact (smul_ne_zero htpos.ne' hv) H

lemma extreme_iff_two_active {ι : Type*} [Finite ι] {L : ι → HalfPlane} {z : Plane} :
    z ∈ (weakRegion L).extremePoints ℝ ↔ z ∈ weakRegion L ∧
    ∃ i j, (L i).eval z = 0 ∧ (L j).eval z = 0 ∧ (L i).a*(L j).b - (L j).a*(L i).b ≠ 0 := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    by_contra! hno
    by_cases hI : ∃ i, (L i).eval z = 0 ∧ ((L i).a ≠ 0 ∨ (L i).b ≠ 0)
    · obtain ⟨i,hi,hab⟩ := hI
      apply not_extreme_direction h.1 (v := ((L i).b,-(L i).a)) _ _ h
      · intro H
        have h1 := congrArg Prod.fst H
        have h2 := congrArg Prod.snd H
        dsimp at h1 h2
        rcases hab with ha | hb
        · exact ha (neg_eq_zero.mp h2)
        · exact hb h1
      · intro k hk
        dsimp
        linarith only [hno i k hi hk]
    · apply not_extreme_direction h.1 (v := (1,0)) (by simp) _ h
      intro k hk
      have ha : (L k).a = 0 := by
        by_contra hne
        exact hI ⟨k,hk,Or.inl hne⟩
      simp [ha]
  · rintro ⟨hz,i,j,hi,hj,hd⟩
    exact extreme_intersection hz i j hi hj hd

end Mo385729

/-! ## Each corner lies on two sides and each side contains two corners -/

namespace Mo385729

open Set
def HasSides {ι : Type*} (L : ι → HalfPlane) : Prop :=
  ∀ i, ∃ p : Plane, (L i).eval p = 0 ∧ ∀ j, j ≠ i → 0 < (L j).eval p

noncomputable def det (l k : HalfPlane) := l.a*k.b-k.a*l.b

private lemma three_lines {p : Plane} {i j k : HalfPlane} (hi : i.eval p = 0)
    (hj : j.eval p = 0) (hk : k.eval p = 0) (x : Plane) :
    det i j*k.eval x = det k j*i.eval x + det i k*j.eval x := by
  dsimp [det, HalfPlane.eval] at *
  linear_combination (i.a*j.b-j.a*i.b)*hk - (k.a*j.b-j.a*k.b)*hi - (i.a*k.b-k.a*i.b)*hj

lemma two_sides_at_extreme {ι : Type*} [Finite ι] {L : ι → HalfPlane} (hs : HasSides L)
    {p : Plane} (hp : p ∈ (weakRegion L).extremePoints ℝ) :
    ∃ i j : ι, i ≠ j ∧ {k : ι | (L k).eval p = 0} = {i,j} := by
  obtain ⟨_,i,j,hi,hj,hd⟩ := extreme_iff_two_active.mp hp
  change det (L i) (L j) ≠ 0 at hd
  have hij : i ≠ j := by rintro rfl; simp [det] at hd
  refine ⟨i,j,hij,?_⟩
  ext k
  change (L k).eval p = 0 ↔ k = i ∨ k = j
  refine ⟨fun hk ↦ ?_, fun h ↦ h.elim (fun h ↦ h ▸ hi) (fun h ↦ h ▸ hj)⟩
  by_contra! h
  obtain ⟨x,hx,Hx⟩ := hs i
  obtain ⟨y,hy,Hy⟩ := hs j
  obtain ⟨z,hz,Hz⟩ := hs k
  let A := det (L k) (L j) / det (L i) (L j)
  let B := det (L i) (L k) / det (L i) (L j)
  have rel (w : Plane) : (L k).eval w = A*(L i).eval w + B*(L j).eval w := by
    dsimp [A,B]
    field_simp [hd]
    linarith only [three_lines hi hj hk w]
  have hx' := rel x
  have hy' := rel y
  have hz' := rel z
  rw [hx, mul_zero, zero_add] at hx'
  rw [hy, mul_zero, add_zero] at hy'
  have ha : 0 < A := pos_of_mul_pos_left (hy' ▸ Hy k h.2) (Hy i hij).le
  have hb : 0 < B := pos_of_mul_pos_left (hx' ▸ Hx k h.1) (Hx j hij.symm).le
  linarith only [hz', hz, mul_pos ha (Hz i h.1.symm), mul_pos hb (Hz j h.2.symm)]

def faceSet {ι : Type*} (L : ι → HalfPlane) (i : ι) : Set Plane :=
  weakRegion L ∩ {z | (L i).eval z = 0}

lemma face_x_injective {ι : Type*} {L : ι → HalfPlane} {i : ι} (hb : (L i).b ≠ 0) :
    InjOn Prod.fst (faceSet L i) := by
  rintro ⟨x,y⟩ hp ⟨x',y'⟩ hq hx
  dsimp at hx
  subst x'
  have H := hp.2
  have G := hq.2
  change (L i).a*x + (L i).b*y + (L i).c = 0 at H
  change (L i).a*x + (L i).b*y' + (L i).c = 0 at G
  have hy : y = y' := (mul_right_inj' hb).mp (by linarith only [H,G])
  rw [hy]

private lemma face_end_extreme {ι : Type*} {L : ι → HalfPlane} {i : ι} {z : Plane}
    (hb : (L i).b ≠ 0) (hz : z ∈ faceSet L i)
    (hend : (∀ x ∈ faceSet L i, z.1 ≤ x.1) ∨ (∀ x ∈ faceSet L i, x.1 ≤ z.1)) :
    z ∈ (weakRegion L).extremePoints ℝ := by
  refine ⟨hz.1, ?_⟩
  rintro p hp q hq ⟨a,b,ha,hb',hab,he⟩
  have H := hz.2
  change (L i).eval z = 0 at H
  rw [← he, (L i).blend p q hab] at H
  have hp0 : (L i).eval p = 0 := by
    apply le_antisymm _ (hp i)
    exact nonpos_of_mul_nonpos_right (by linarith [mul_nonneg hb'.le (hq i)]) ha
  have hq0 : (L i).eval q = 0 := by
    apply le_antisymm _ (hq i)
    exact nonpos_of_mul_nonpos_right (by linarith [mul_nonneg ha.le (hp i)]) hb'
  have hp' : p ∈ faceSet L i := ⟨hp,hp0⟩
  have hq' : q ∈ faceSet L i := ⟨hq,hq0⟩
  apply face_x_injective hb hp' hz
  have hx : a*p.1+b*q.1=z.1 := congrArg Prod.fst he
  have hr : a*(p.1-z.1)+b*(q.1-z.1)=0 := by linear_combination hx - z.1*hab
  rcases hend with h | h
  · have hh := h p hp'
    apply le_antisymm _ hh
    by_contra! hne
    linarith only [hr, mul_pos ha (sub_pos.mpr hne), mul_nonneg hb'.le (sub_nonneg.mpr (h q hq'))]
  · have hh := h p hp'
    apply le_antisymm hh
    by_contra! hne
    linarith only [hr, mul_neg_of_pos_of_neg ha (sub_neg.mpr hne),
      mul_nonpos_of_nonneg_of_nonpos hb'.le (sub_nonpos.mpr (h q hq'))]

lemma two_extremes_on_face {ι : Type*} {L : ι → HalfPlane} (i : ι) (hb : (L i).b ≠ 0)
    (hc : IsCompact (weakRegion L)) (hne : ∃ p ∈ faceSet L i, ∃ q ∈ faceSet L i, p ≠ q) :
    ∃ p q : Plane, p ≠ q ∧ (weakRegion L).extremePoints ℝ ∩ faceSet L i = {p,q} := by
  obtain ⟨p,hp,q,hq,hpq⟩ := hne
  have hcf : IsCompact (faceSet L i) :=
    hc.inter_right (isClosed_eq (L i).continuous_eval continuous_const)
  obtain ⟨A,hA,hlo⟩ := hcf.exists_isMinOn ⟨p,hp⟩ continuous_fst.continuousOn
  obtain ⟨B,hB,hhi⟩ := hcf.exists_isMaxOn ⟨p,hp⟩ continuous_fst.continuousOn
  have lo (x) (hx : x ∈ faceSet L i) : A.1 ≤ x.1 := hlo hx
  have hi (x) (hx : x ∈ faceSet L i) : x.1 ≤ B.1 := hhi hx
  have hab : A.1 < B.1 := by
    by_contra! hh
    have := face_x_injective hb hp hq (by linarith [lo p hp, hi q hq, lo q hq, hi p hp])
    contradiction
  refine ⟨A,B,fun h ↦ hab.ne (congrArg Prod.fst h),?_⟩
  ext z
  constructor
  · rintro ⟨hz,hzf⟩
    change z = A ∨ z = B
    by_contra! hn
    have hseg : z ∈ segment ℝ A B := by
      apply (segment_between_x hab).mpr
      refine ⟨lo _ hzf,hi _ hzf,?_⟩
      have ha := hA.2
      have hb' := hB.2
      have hz' := hzf.2
      change (L i).a*A.1+(L i).b*A.2+(L i).c=0 at ha
      change (L i).a*B.1+(L i).b*B.2+(L i).c=0 at hb'
      change (L i).a*z.1+(L i).b*z.2+(L i).c=0 at hz'
      apply (mul_right_inj' hb).mp
      linear_combination (B.1-A.1)*hz' - (B.1-z.1)*ha - (z.1-A.1)*hb'
    exact hn.1 (hz.2 hA.1 hB.1 (mem_openSegment_of_ne_left_right hn.1.symm hn.2.symm hseg)).symm
  · rintro (rfl | h)
    · exact ⟨face_end_extreme hb hA (Or.inl lo),hA⟩
    · obtain rfl : z = B := h
      exact ⟨face_end_extreme hb hB (Or.inr hi),hB⟩

end Mo385729

/-! ## Counting the incidences between sides and corners -/

namespace Mo385729

open Set
private lemma face_nondegenerate {ι : Type*} [Finite ι] {L : ι → HalfPlane}
    (hs : HasSides L) (i : ι) :
    ∃ p ∈ faceSet L i, ∃ q ∈ faceSet L i, p ≠ q := by
  obtain ⟨p,hp,H⟩ := hs i
  have hpw : p ∈ weakRegion L := by
    intro k
    by_cases h : k=i
    · simpa only [h,hp] using (le_refl (0:ℝ))
    · exact (H k h).le
  refine ⟨p, ⟨hpw,hp⟩, ?_⟩
  by_contra! hno
  have he : p ∈ (weakRegion L).extremePoints ℝ := by
    refine ⟨hpw,?_⟩
    rintro u hu v hv ⟨a,b,ha,hb,hab,he⟩
    have H' := hp
    rw [← he, (L i).blend u v hab] at H'
    exact (hno u ⟨hu,le_antisymm (nonpos_of_mul_nonpos_right
      (by linarith [mul_nonneg hb.le (hv i)]) ha) (hu i)⟩).symm
  obtain ⟨_,j,k,hj,hk,hd⟩ := extreme_iff_two_active.mp he
  have hji : j = i := by by_contra h; exact (H j h).ne' hj
  have hki : k = i := by by_contra h; exact (H k h).ne' hk
  simp [hji,hki] at hd

theorem polygon_extreme_count {ι : Type*} [Fintype ι] {L : ι → HalfPlane} (hs : HasSides L)
    (hb : ∀ i, (L i).b ≠ 0) (hc : IsCompact (weakRegion L)) :
    ((weakRegion L).extremePoints ℝ).ncard = Fintype.card ι := by
  classical
  let V := (weakRegion L).extremePoints ℝ
  let side (i : ι) := V ∩ faceSet L i
  have card_side (i : ι) : (side i).ncard = 2 := by
    obtain ⟨p,q,hpq,H⟩ := two_extremes_on_face i (hb i) hc (face_nondegenerate hs i)
    change (V ∩ faceSet L i).ncard = 2
    rw [show V ∩ faceSet L i = {p,q} from H, ncard_pair hpq]
  have finite_side (i : ι) : (side i).Finite := finite_of_ncard_pos (by rw [card_side]; decide)
  have covers : V ⊆ ⋃ i, side i := by
    intro x hx
    obtain ⟨_,i,j,hi,_,_⟩ := extreme_iff_two_active.mp hx
    exact mem_iUnion.mpr ⟨i,hx,hx.1,hi⟩
  have vf : V.Finite := (finite_iUnion finite_side).subset covers
  let : Fintype V := vf.fintype
  let inc (i : ι) (p : V) : ℕ := if (L i).eval p.val = 0 then 1 else 0
  have rows (i : ι) : ∑ p : V, inc i p = 2 := by
    have H : ((Finset.univ.filter fun p : V ↦ (L i).eval p.val = 0).image Subtype.val : Finset Plane) =
        (finite_side i).toFinset := by
      ext z
      simp only [Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,Finite.mem_toFinset]
      constructor
      · rintro ⟨p,hp,rfl⟩
        exact ⟨p.property,p.property.1,hp⟩
      · rintro ⟨hp,_,hi⟩
        exact ⟨⟨z,hp⟩,hi,rfl⟩
    have hcard := congrArg Finset.card H
    rw [Finset.card_image_of_injective _ Subtype.val_injective, ← ncard_eq_toFinset_card _ (finite_side i),
      card_side] at hcard
    simpa [inc, Finset.sum_boole] using hcard
  have cols (p : V) : ∑ i : ι, inc i p = 2 := by
    obtain ⟨i,j,hij,H⟩ := two_sides_at_extreme hs p.property
    have hfin : (Finset.univ.filter fun k ↦ (L k).eval p.val = 0) = {i,j} := by
      ext k
      exact (by simpa using Set.ext_iff.mp H k)
    simp [inc,Finset.sum_boole,hfin,hij]
  have counts : ∑ i : ι, (∑ p : V, inc i p) = ∑ p : V, (∑ i : ι, inc i p) := Finset.sum_comm
  simp only [rows, cols, Finset.sum_const,Finset.card_univ, nsmul_eq_mul] at counts
  change V.ncard = _
  rw [← fintypeCard_eq_ncard]
  change Fintype.card ι * 2 = Fintype.card V * 2 at counts
  omega

end Mo385729

/-! ## Quantitative bounds for the chosen polygon -/

namespace Mo385729

structure Config where
  N : ℕ
  h : ℝ
  hN : 5 ≤ N
  pos : 0 < h
  small : h < 1 / (1000*(N:ℝ)^3)

namespace Config

variable (g : Config)
def M := g.N - 2
noncomputable def B := 4 * (g.N:ℝ)
lemma M_cast : (g.M : ℝ) = g.N-2 := by rw [M,Nat.cast_sub (by have := g.hN; omega)]; norm_num
lemma M_ge : 3 ≤ g.M := by unfold M; have := g.hN; omega
lemma N_ge : (5:ℝ) ≤ g.N := by exact_mod_cast g.hN
lemma M_pos : 0 < g.M := by have := g.M_ge; omega
lemma M_lt : g.M < g.N := by have := g.hN; unfold M; omega
lemma B_one : 1 ≤ g.B := by unfold B; linarith [g.N_ge]
lemma bounds : g.B*g.h ≤ 1/4 ∧ 4*g.B^4*g.h^2 < 1/100 ∧ 10*g.B^6*g.h^2 < 1/20 ∧
    g.B^2*g.h^2*g.B < 1/10 := numerical_bounds g.N_ge g.pos g.small

noncomputable def line (a b : ℕ) (X : ℝ) := chord g.h a b X
noncomputable def intercept (a b : ℕ) := abscissa g.h a * abscissa g.h b
noncomputable def slope (a b : ℕ) := abscissa g.h b - abscissa g.h a
lemma line_eq (a b : ℕ) (x : ℝ) : g.line a b x = g.intercept a b + g.slope a b*x := rfl
lemma swap_intercept (a b : ℕ) : g.intercept a b = g.intercept b a := mul_comm ..
lemma swap_slope (a b : ℕ) : g.slope a b = -g.slope b a := by unfold slope; ring

lemma lt_B_of_factor {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : (a*b : ℕ) ≤ 4*g.N) :
    (a:ℝ) ≤ g.B ∧ (b:ℝ) ≤ g.B := by
  unfold B
  constructor
  · exact_mod_cast (Nat.le_mul_of_pos_right a hb).trans h
  · exact_mod_cast (Nat.le_mul_of_pos_left b ha).trans h

lemma approx {a b : ℕ} {x : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a*b ≤ 4*g.N) (hx : |x| ≤ 1/2) :
    |g.line a b x - ((a:ℝ)*b + (b-a)*x)| < 1/100 := by
  obtain ⟨hl,hr⟩ := g.lt_B_of_factor ha hb h
  exact (chord_error g.pos (Nat.cast_nonneg _) (Nat.cast_nonneg _) hl hr g.B_one g.bounds.1 hx).trans_lt
    g.bounds.2.1

lemma upper_est {a b : ℕ} {x : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a*b ≤ 4*g.N) (hx : |x| ≤ 1/2) :
    g.line a b x < (a:ℝ)*b + (a*b-1)*|x| + 1/100 := by
  have H := (abs_lt.mp (g.approx ha hb h hx)).2
  have H' := slope_abs (a := (a:ℝ)) (b := (b:ℝ)) (by exact_mod_cast ha) (by exact_mod_cast hb)
  have := mul_le_mul_of_nonneg_right H' (abs_nonneg x)
  rw [← abs_mul] at this
  linarith [le_abs_self (((b:ℝ)-a)*x)]

lemma lower_est {a b : ℕ} {x : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a*b ≤ 4*g.N) (hx : |x| ≤ 1/2) :
    (a:ℝ)*b - (a*b-1)*|x| - 1/100 < g.line a b x := by
  have H := (abs_lt.mp (g.approx ha hb h hx)).1
  have H' := slope_abs (a := (a:ℝ)) (b := (b:ℝ)) (by exact_mod_cast ha) (by exact_mod_cast hb)
  have := mul_le_mul_of_nonneg_right H' (abs_nonneg x)
  rw [← abs_mul] at this
  linarith [neg_abs_le (((b:ℝ)-a)*x)]

lemma outer_bounds {P : ℕ} (hP : 0 < P) (h : P ≤ 4*g.N) {x : ℝ} (hx : |x| ≤ 1/2) :
    (P:ℝ)+(P-1)*|x|-1/100 < max (g.line 1 P x) (g.line P 1 x) ∧
    min (g.line 1 P x) (g.line P 1 x) < (P:ℝ)-(P-1)*|x|+1/100 := by
  have H := g.approx (a := 1) (by decide) hP (by simpa) hx
  have K := g.approx hP (b := 1) (by decide) (by simpa) hx
  norm_num only [Nat.cast_one,one_mul,mul_one] at H K
  rcases le_or_gt 0 x with hn | hn
  · rw [abs_of_nonneg hn]
    exact ⟨lt_max_of_lt_left (by linarith [(abs_lt.mp H).1]),
      min_lt_of_right_lt (by linarith [(abs_lt.mp K).2])⟩
  · rw [abs_of_neg hn]
    exact ⟨lt_max_of_lt_right (by linarith [(abs_lt.mp K).1]),
      min_lt_of_left_lt (by linarith [(abs_lt.mp H).2])⟩

lemma monotone_abscissa {a b : ℕ} (hab : a < b) (hb : (b:ℝ) ≤ g.B) :
    abscissa g.h a < abscissa g.h b := by
  have hU := (mul_le_mul_of_nonneg_right hb g.pos.le).trans g.bounds.1
  have ha : (a:ℝ)*g.h < b*g.h := mul_lt_mul_of_pos_right (by exact_mod_cast hab) g.pos
  have h0 : 0 ≤ (a:ℝ)*g.h := mul_nonneg (Nat.cast_nonneg _) g.pos.le
  apply (div_lt_div_iff_of_pos_right g.pos).mpr
  apply Real.strictMonoOn_tan _ _ ha <;> constructor <;> linarith [Real.pi_gt_three]

lemma lower_dominates {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a*b = g.M) (x : ℝ) :
    g.line a b x ≤ max (g.line 1 g.M x) (g.line g.M 1 x) := by
  by_cases h1 : a = 1
  · subst a
    simp only [one_mul] at h
    subst b
    exact le_max_left ..
  by_cases h2 : b = 1
  · subst b
    simp only [mul_one] at h
    subst a
    exact le_max_right ..
  have hab := Nat.le_mul_of_pos_right a hb
  have hba := Nat.le_mul_of_pos_left b ha
  have hN := g.hN
  have hM := g.M_ge
  have hMN := g.M_lt
  have hsmall : a*b ≤ 4*g.N := by omega
  obtain ⟨haB,hbB⟩ := g.lt_B_of_factor ha hb hsmall
  have hMB : (g.M:ℝ) ≤ g.B := by unfold B; exact_mod_cast (show g.M ≤ 4*g.N by omega)
  have pp : (a:ℝ)*b = g.M := by exact_mod_cast h
  have I := chord_intercept_error g.pos (Nat.cast_nonneg a) (Nat.cast_nonneg b) haB hbB g.bounds.1
  have J := chord_intercept_error g.pos (a := 1) (b := (g.M:ℝ)) (by norm_num) (Nat.cast_nonneg _) g.B_one hMB g.bounds.1
  rw [show 2*(a:ℝ)*b = 2*g.M by linarith only [pp],pp] at I
  norm_num only [one_mul,mul_one] at J
  have gap := interior_slope_gap (by omega : 1<a) (by omega : 1<b) h
  have hg := mul_le_mul_of_nonneg_right gap (show (0:ℝ) ≤ g.M/3*g.h^2 by positivity)
  have he := g.bounds.2.2.1
  have hmR : (3:ℝ) ≤ g.M := by exact_mod_cast hM
  have hc : g.intercept a b ≤ g.intercept 1 g.M := by
    unfold intercept
    push_cast
    nlinarith only [(abs_le.mp I).2,(abs_le.mp J).1,hg,
      mul_lt_mul_of_pos_right he (sq_pos_of_pos g.pos),mul_le_mul_of_nonneg_right hmR (sq_nonneg g.h),
      show 0 ≤ g.B^6*(g.h^2)^2 by positivity,mul_pos g.pos g.pos]
  have mono {u v : ℕ} (hu : u ≤ v) (hv : (v:ℝ) ≤ g.B) :
      abscissa g.h u ≤ abscissa g.h v := by
    rcases hu.eq_or_lt with rfl | hh
    · rfl
    · exact (g.monotone_abscissa hh hv).le
  have hA := mono (u := 1) (v := a) ha haB
  have hB := mono (u := 1) (v := b) hb hbB
  have hC := mono (u := a) (v := g.M) (by omega) hMB
  have hD := mono (u := b) (v := g.M) (by omega) hMB
  push_cast at hA hB
  simp only [line_eq]
  rcases le_or_gt 0 x with hx | hx
  · apply le_max_of_le_left
    exact add_le_add hc (mul_le_mul_of_nonneg_right (by unfold slope; push_cast; linarith only [hA,hD]) hx)
  · apply le_max_of_le_right
    rw [← g.swap_intercept 1 g.M]
    exact add_le_add hc (mul_le_mul_of_nonpos_right (by unfold slope; push_cast; linarith only [hB,hC]) hx.le)

end Config
end Mo385729

/-! ## The two lower lines and the upper lines of product N -/

namespace Mo385729

open Set
structure Band {ι : Type*} (g : Config) (Q : ι → ℕ × ℕ) : Prop where
  inj : Function.Injective Q
  allPairs : range Q = {p | p.1*p.2 = g.N}

namespace Band

variable {ι : Type*} {g : Config} {Q : ι → ℕ × ℕ}
lemma product (D : Band g Q) (i : ι) : (Q i).1*(Q i).2 = g.N := by
  have H := mem_range_self (f := Q) i
  rwa [D.allPairs] at H

lemma indices_pos (D : Band g Q) (i : ι) : 0 < (Q i).1 ∧ 0 < (Q i).2 := by
  have H := D.product i
  have P := g.hN
  constructor <;> by_contra! h <;> simp [Nat.eq_zero_of_le_zero h] at H <;> omega

lemma has_pair (D : Band g Q) (a b : ℕ) (hab : a*b = g.N) : ∃ i, Q i = (a,b) := by
  have H : (a,b) ∈ {p : ℕ × ℕ | p.1*p.2=g.N} := hab
  rwa [← D.allPairs] at H

end Band

noncomputable def lowerHalf (g : Config) (a b : ℕ) : HalfPlane := ⟨-g.slope a b,1,-g.intercept a b⟩
noncomputable def upperHalf (g : Config) (a b : ℕ) : HalfPlane := ⟨g.slope a b,-1,g.intercept a b⟩
noncomputable def constraints {ι : Type*} (g : Config) (Q : ι → ℕ × ℕ) : Bool ⊕ ι → HalfPlane
  | .inl false => lowerHalf g 1 g.M
  | .inl true => lowerHalf g g.M 1
  | .inr i => upperHalf g (Q i).1 (Q i).2

lemma lower_eval (g : Config) (a b : ℕ) (z : Plane) :
    (lowerHalf g a b).eval z = z.2 - g.line a b z.1 := by
  dsimp [lowerHalf,HalfPlane.eval,g.line_eq]
  ring

lemma upper_eval (g : Config) (a b : ℕ) (z : Plane) :
    (upperHalf g a b).eval z = g.line a b z.1 - z.2 := by
  dsimp [upperHalf,HalfPlane.eval,g.line_eq]
  ring

lemma band_weak {ι : Type*} {g : Config} {Q : ι → ℕ × ℕ} {z : Plane} :
    z ∈ weakRegion (constraints g Q) ↔
      max (g.line 1 g.M z.1) (g.line g.M 1 z.1) ≤ z.2 ∧
      ∀ i, z.2 ≤ g.line (Q i).1 (Q i).2 z.1 := by
  constructor
  · intro h
    refine ⟨max_le ?_ ?_,fun i ↦ ?_⟩
    · exact sub_nonneg.mp ((lower_eval g 1 g.M z) ▸ h (.inl false))
    · exact sub_nonneg.mp ((lower_eval g g.M 1 z) ▸ h (.inl true))
    · exact sub_nonneg.mp ((upper_eval g _ _ z) ▸ h (.inr i))
  · rintro ⟨hl,hu⟩ (b|i)
    · cases b
      · exact (lower_eval ..).symm ▸ sub_nonneg.mpr ((le_max_left ..).trans hl)
      · exact (lower_eval ..).symm ▸ sub_nonneg.mpr ((le_max_right ..).trans hl)
    · exact (upper_eval ..).symm ▸ sub_nonneg.mpr (hu i)

lemma band_strict {ι : Type*} {g : Config} {Q : ι → ℕ × ℕ} {z : Plane} :
    z ∈ strictRegion (constraints g Q) ↔
      max (g.line 1 g.M z.1) (g.line g.M 1 z.1) < z.2 ∧
      ∀ i, z.2 < g.line (Q i).1 (Q i).2 z.1 := by
  constructor
  · intro h
    refine ⟨max_lt ?_ ?_,fun i ↦ ?_⟩
    · exact sub_pos.mp ((lower_eval g 1 g.M z) ▸ h (.inl false))
    · exact sub_pos.mp ((lower_eval g g.M 1 z) ▸ h (.inl true))
    · exact sub_pos.mp ((upper_eval g _ _ z) ▸ h (.inr i))
  · rintro ⟨hl,hu⟩ (b|i)
    · cases b
      · exact (lower_eval ..).symm ▸ sub_pos.mpr ((le_max_left ..).trans_lt hl)
      · exact (lower_eval ..).symm ▸ sub_pos.mpr ((le_max_right ..).trans_lt hl)
    · exact (upper_eval ..).symm ▸ sub_pos.mpr (hu i)

lemma near_origin {g : Config} {a b : ℕ} {x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hP : a*b ≤ g.N) (hx : |x| *g.B < 1/10) :
    |g.line a b x - (a:ℝ)*b| < 11/100 := by
  have hB := g.B_one
  have hx' : |x| ≤ 1/2 := by nlinarith only [hx, mul_le_mul_of_nonneg_left hB (abs_nonneg x)]
  have he := g.approx ha hb (by omega) hx'
  have hab : (a:ℝ)*b ≤ g.N := by exact_mod_cast hP
  have hN : (g.N:ℝ) ≤ g.B := by unfold Config.B; linarith [g.N_ge]
  have hs := slope_abs (a := (a:ℝ)) (b := (b:ℝ)) (by exact_mod_cast ha) (by exact_mod_cast hb)
  have he' := mul_le_mul_of_nonneg_right (show |(b:ℝ)-a| ≤ g.B by linarith) (abs_nonneg x)
  rw [← abs_mul] at he'
  apply abs_lt.mpr
  constructor <;> linarith [(abs_le.mp he').1,(abs_le.mp he').2,(abs_lt.mp he).1,(abs_lt.mp he).2,
    mul_comm |x| g.B]

lemma band_middle {ι : Type*} {g : Config} {Q : ι → ℕ × ℕ} (D : Band g Q) {x : ℝ}
    (hx : |x| *g.B < 1/10) :
    (x,(g.N:ℝ)-1) ∈ strictRegion (constraints g Q) := by
  have M1 := near_origin (g := g) (a := 1) (b := g.M) (by decide) g.M_pos
    (by simpa using g.M_lt.le) hx
  have M2 := near_origin (g := g) (a := g.M) (b := 1) g.M_pos (by decide)
    (by simpa using g.M_lt.le) hx
  norm_num only [Nat.cast_one,one_mul,mul_one] at M1 M2
  apply band_strict.mpr
  refine ⟨max_lt ?_ ?_, fun i ↦ ?_⟩
  · change g.line 1 g.M x < (g.N:ℝ)-1
    linarith [(abs_lt.mp M1).2,g.M_cast]
  · change g.line g.M 1 x < (g.N:ℝ)-1
    linarith [(abs_lt.mp M2).2,g.M_cast]
  · have H := near_origin (D.indices_pos i).1 (D.indices_pos i).2 (D.product i).le hx
    have H' : ((Q i).1:ℝ)*(Q i).2 = g.N := by exact_mod_cast D.product i
    change (g.N:ℝ)-1 < g.line (Q i).1 (Q i).2 x
    linarith [(abs_lt.mp H).1]

lemma band_bounded_x {ι : Type*} [Finite ι] {g : Config} {Q : ι → ℕ × ℕ} (D : Band g Q)
    {p : Plane} (hp : p ∈ weakRegion (constraints g Q)) : |p.1| < 1/2 := by
  have hN := g.hN
  have hm := g.M_lt
  obtain ⟨i,hi⟩ := D.has_pair 1 g.N (one_mul _)
  obtain ⟨j,hj⟩ := D.has_pair g.N 1 (mul_one _)
  have barrier (z : Plane) (hz : z ∈ weakRegion (constraints g Q)) (hx : |z.1|=1/2) : False := by
    obtain ⟨hl,hu⟩ := band_weak.mp hz
    have hui := hu i
    have huj := hu j
    rw [hi] at hui
    rw [hj] at huj
    have hb := le_min hui huj
    have hL := (g.outer_bounds g.M_pos (by omega) hx.le).1
    have hU := (g.outer_bounds (show 0<g.N by omega) (by omega) hx.le).2
    rw [hx] at hL hU
    change z.2 ≤ min (g.line 1 g.N z.1) (g.line g.N 1 z.1) at hb
    linarith only [hl,hb,hL,hU,g.M_cast,g.N_ge]
  by_contra! h
  let t := (1/2)/|p.1|
  have hx : 0 < |p.1| := by linarith
  have ht : 0 ≤ t := div_nonneg (by norm_num) hx.le
  have ht1 : t ≤ 1 := (div_le_one hx).mpr h
  let c : Plane := (0,(g.N:ℝ)-1)
  have hc : c ∈ strictRegion (constraints g Q) := band_middle D (by norm_num)
  have hcw : c ∈ weakRegion (constraints g Q) := fun i ↦ (hc i).le
  let z := t • p + (1-t) • c
  have hz : z ∈ weakRegion (constraints g Q) := by
    intro k
    change 0 ≤ (constraints g Q k).eval (t • p + (1-t) • c)
    rw [HalfPlane.blend _ _ _ (by ring)]
    exact add_nonneg (mul_nonneg ht (hp k)) (mul_nonneg (sub_nonneg.mpr ht1) (hcw k))
  apply barrier z hz
  change |t*p.1+(1-t)*0|=1/2
  rw [mul_zero,add_zero,abs_mul,abs_of_nonneg ht]
  exact div_mul_cancel₀ _ hx.ne'

end Mo385729

/-! ## A point where each proposed side is the only active constraint -/

namespace Mo385729

open Set
private lemma lower_sample {ι : Type*} {g : Config} {Q : ι → ℕ × ℕ} (D : Band g Q)
    (b : Bool) : ∃ p : Plane, (constraints g Q (.inl b)).eval p = 0 ∧
      ∀ j, j ≠ .inl b → 0 < (constraints g Q j).eval p := by
  let d := 1/(100*g.B)
  have hB := g.B_one
  have Bpos : 0 < g.B := by linarith
  have dpos : 0 < d := by unfold d; positivity
  have hsmall : |d| *g.B < 1/10 := by
    rw [abs_of_pos dpos]
    unfold d
    field_simp
    linarith
  have hMB : (g.M:ℝ) ≤ g.B := by unfold Config.B; exact_mod_cast (show g.M ≤ 4*g.N by have := g.M_lt; omega)
  have hs : 0 < g.slope 1 g.M := sub_pos.mpr (g.monotone_abscissa (by have := g.M_ge; omega) hMB)
  have H (x : ℝ) : g.line 1 g.M x - g.line g.M 1 x = 2*g.slope 1 g.M*x := by
    simp only [g.line_eq]
    rw [← g.swap_intercept 1 g.M, g.swap_slope g.M 1]
    ring
  cases b
  · let p : Plane := (d,g.line 1 g.M d)
    have hm := band_strict.mp (band_middle D hsmall)
    refine ⟨p,?_,?_⟩
    · change (lowerHalf g 1 g.M).eval p = 0
      rw [lower_eval]
      exact sub_self _
    · rintro (b|i) hne
      · cases b
        · exact (hne rfl).elim
        · change 0 < (lowerHalf g g.M 1).eval p
          rw [lower_eval]
          change 0 < g.line 1 g.M d-g.line g.M 1 d
          rw [H]
          positivity
      · change 0 < (upperHalf g _ _).eval p
        rw [upper_eval]
        exact sub_pos.mpr (((le_max_left ..).trans_lt hm.1).trans (hm.2 i))
  · let p : Plane := (-d,g.line g.M 1 (-d))
    have hm := band_strict.mp (band_middle D (x := -d) (by rwa [abs_neg]))
    refine ⟨p,?_,?_⟩
    · change (lowerHalf g g.M 1).eval p = 0
      rw [lower_eval]
      exact sub_self _
    · rintro (b|i) hne
      · cases b
        · change 0 < (lowerHalf g 1 g.M).eval p
          rw [lower_eval]
          change 0 < g.line g.M 1 (-d)-g.line 1 g.M (-d)
          nlinarith only [H (-d), mul_pos hs dpos]
        · exact (hne rfl).elim
      · change 0 < (upperHalf g _ _).eval p
        rw [upper_eval]
        exact sub_pos.mpr (((le_max_right ..).trans_lt hm.1).trans (hm.2 i))

lemma band_sides {ι : Type*} {g : Config} {Q : ι → ℕ × ℕ} (D : Band g Q) :
    HasSides (constraints g Q) := by
  rintro (b|i)
  · exact lower_sample D b
  let a := (Q i).1
  let b := (Q i).2
  have H := D.indices_pos i
  have ha : 0 < a := H.1
  have hb : 0 < b := H.2
  have prod : a*b=g.N := D.product i
  have pp : (a:ℝ)*b=g.N := by exact_mod_cast prod
  let x := -(2*(g.N:ℝ)*(b-a)*g.h^2/3)
  let p : Plane := (x,g.line a b x)
  obtain ⟨haB,hbB⟩ := g.lt_B_of_factor ha hb (by omega)
  have hs := slope_abs (a := (a:ℝ)) (b := (b:ℝ)) (by exact_mod_cast ha) (by exact_mod_cast hb)
  rw [pp] at hs
  have hN0 : (0:ℝ) ≤ g.N := Nat.cast_nonneg _
  have hx : |x| ≤ g.B^2*g.h^2 := by
    unfold x
    rw [abs_neg,abs_div, abs_of_pos (by norm_num : (0:ℝ)<3), abs_mul, abs_mul,
      abs_of_nonneg (show 0 ≤ 2*(g.N:ℝ) by positivity),abs_of_nonneg (sq_nonneg g.h)]
    unfold Config.B
    nlinarith only [mul_le_mul_of_nonneg_right hs (show 0 ≤ 2*(g.N:ℝ)*g.h^2 by positivity),
      show 0 ≤ (g.N:ℝ)^2*g.h^2 by positivity, show 0 ≤ (g.N:ℝ)*g.h^2 by positivity]
  have hsmall := (mul_le_mul_of_nonneg_right hx (le_trans (by norm_num) g.B_one)).trans_lt g.bounds.2.2.2
  have hm := band_strict.mp (band_middle D hsmall)
  have hi := hm.2 i
  refine ⟨p,?_,?_⟩
  · change (upperHalf g a b).eval p = 0
    rw [upper_eval]
    exact sub_self _
  · rintro (k|j) hne
    · cases k
      · change 0 < (lowerHalf g 1 g.M).eval p
        rw [lower_eval]
        exact sub_pos.mpr (((le_max_left ..).trans_lt hm.1).trans hi)
      · change 0 < (lowerHalf g g.M 1).eval p
        rw [lower_eval]
        exact sub_pos.mpr (((le_max_right ..).trans_lt hm.1).trans hi)
    · change 0 < (upperHalf g (Q j).1 (Q j).2).eval p
      rw [upper_eval]
      apply sub_pos.mpr
      let c := (Q j).1
      let d := (Q j).2
      have prod' : c*d=g.N := D.product j
      have pp' : (c:ℝ)*d=g.N := by exact_mod_cast prod'
      have hc : 0 < c := (D.indices_pos j).1
      have hd : 0 < d := (D.indices_pos j).2
      obtain ⟨hcB,hdB⟩ := g.lt_B_of_factor hc hd (by omega)
      have hne' : a ≠ c := by
        intro he
        have hprod := prod.trans prod'.symm
        rw [← he] at hprod
        have hb' := Nat.eq_of_mul_eq_mul_left ha hprod
        exact hne (congrArg Sum.inr (D.inj (Prod.ext he hb')).symm)
      exact test_separates g.pos (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        (Nat.cast_nonneg _) haB hbB hcB hdB g.B_one g.bounds.1 pp pp'
        (gap_of_distinct_pairs ha hd (prod.trans prod'.symm) hne')
        (by linarith [g.bounds.2.2.1, g.N_ge]) hx

end Mo385729

/-! ## The closed region is bounded and the open region avoids the other chords -/

namespace Mo385729

open Set
lemma band_height {ι : Type*} [Finite ι] {g : Config} {Q : ι → ℕ × ℕ} (D : Band g Q) {z : Plane}
    (hz : z ∈ weakRegion (constraints g Q)) :
    (g.M:ℝ)+(g.M-1)*|z.1|-1/100 < z.2 ∧ z.2 < (g.N:ℝ)-(g.N-1)*|z.1|+1/100 := by
  have hx := (band_bounded_x D hz).le
  have hN := g.hN
  have hm := g.M_lt
  obtain ⟨hl,hu⟩ := band_weak.mp hz
  have hL := (g.outer_bounds g.M_pos (by omega) hx).1
  obtain ⟨i,hi⟩ := D.has_pair 1 g.N (one_mul _)
  obtain ⟨j,hj⟩ := D.has_pair g.N 1 (mul_one _)
  have H := le_min (hu i) (hu j)
  rw [hi,hj] at H
  exact ⟨hL.trans_le hl, H.trans_lt (g.outer_bounds (show 0<g.N by omega) (by omega) hx).2⟩

lemma band_between {ι : Type*} [Finite ι] {g : Config} {Q : ι → ℕ × ℕ} (D : Band g Q) {z : Plane}
    (hz : z ∈ weakRegion (constraints g Q)) : 0 < z.2 ∧ z.2 < 2*g.N := by
  obtain ⟨hl,hu⟩ := band_height D hz
  have hn := g.N_ge
  have hm := g.M_cast
  constructor
  · linarith [mul_nonneg (show (0:ℝ) ≤ g.M-1 by linarith) (abs_nonneg z.1)]
  · linarith [mul_nonneg (show (0:ℝ) ≤ g.N-1 by linarith) (abs_nonneg z.1)]

lemma band_compact {ι : Type*} [Finite ι] {g : Config} {Q : ι → ℕ × ℕ} (D : Band g Q) :
    IsCompact (weakRegion (constraints g Q)) := by
  apply (isCompact_Icc (α := Plane) (a := (-1,0)) (b := (1,2*(g.N:ℝ)))).of_isClosed_subset
    (weakRegion_closed _)
  intro z hz
  obtain ⟨hx, hx'⟩ := abs_lt.mp (band_bounded_x D hz)
  obtain ⟨hy, hy'⟩ := band_between D hz
  exact ⟨⟨by dsimp; linarith, hy.le⟩, ⟨by dsimp; linarith, hy'.le⟩⟩

lemma small_product_below {ι : Type*} [Finite ι] {g : Config} {Q : ι → ℕ × ℕ} (D : Band g Q)
    {z : Plane} (hz : z ∈ weakRegion (constraints g Q)) {a b : ℕ} (ha : 0<a) (hb : 0<b)
    (hP : a*b < g.M) : g.line a b z.1 < z.2 := by
  have hx := band_bounded_x D hz
  have hm := g.M_lt
  have H := g.upper_est ha hb (by omega) hx.le
  have hp : (a:ℝ)*b+1 ≤ g.M := by exact_mod_cast hP
  have H' := mul_le_mul_of_nonneg_right (show (a:ℝ)*b-1 ≤ g.M-1 by linarith) (abs_nonneg z.1)
  linarith only [H,hp,H',(band_height D hz).1]

lemma big_product_above {ι : Type*} [Finite ι] {g : Config} {Q : ι → ℕ × ℕ} (D : Band g Q)
    {z : Plane} (hz : z ∈ weakRegion (constraints g Q)) {a b : ℕ} (ha : 0<a) (hb : 0<b)
    (hP : g.N < a*b) (hta : (a:ℝ) ≤ abscissa g.h a) (htb : (b:ℝ) ≤ abscissa g.h b) :
    z.2 < g.line a b z.1 := by
  have hx := (band_bounded_x D hz).le
  by_cases h : a*b ≤ 4*g.N
  · have H := g.lower_est ha hb h hx
    have H' := (band_height D hz).2
    have hp : (g.N:ℝ)+1 ≤ (a:ℝ)*b := by exact_mod_cast hP
    have hpos : 0 ≤ (a:ℝ)*b-g.N := by linarith
    have G := mul_le_mul_of_nonneg_left hx hpos
    nlinarith only [H,H',hp,G]
  · have H := chord_large (h := g.h) (a := (a:ℝ)) (b := (b:ℝ)) (by exact_mod_cast ha)
      (by exact_mod_cast hb) hx hta htb
    have hh : 4*(g.N:ℝ) ≤ (a:ℝ)*b := by exact_mod_cast (show 4*g.N ≤ a*b by omega)
    exact (band_between D hz).2.trans_le (by unfold Config.line; linarith only [H,hh])

lemma all_chords_avoid {ι : Type*} [Finite ι] {g : Config} {Q : ι → ℕ × ℕ} (D : Band g Q)
    (hodd : Odd g.N) {z : Plane} (hz : z ∈ strictRegion (constraints g Q)) {a b : ℕ}
    (ha : 0<a) (hb : 0<b) (hao : Odd a) (hbo : Odd b) (hta : (a:ℝ) ≤ abscissa g.h a)
    (htb : (b:ℝ) ≤ abscissa g.h b) : z.2 ≠ g.line a b z.1 := by
  have hw : z ∈ weakRegion (constraints g Q) := fun i ↦ (hz i).le
  rcases lt_trichotomy (a*b) g.M with h | h | h
  · exact (small_product_below D hw ha hb h).ne'
  · exact ((g.lower_dominates ha hb h _).trans_lt (band_strict.mp hz).1).ne'
  rcases lt_trichotomy (a*b) g.N with h' | h' | h'
  · have hp := hao.mul hbo
    obtain ⟨k,hk⟩ := hp
    obtain ⟨j,hj⟩ := hodd
    unfold Config.M at h
    omega
  · obtain ⟨i,hi⟩ := D.has_pair a b h'
    have H := (band_strict.mp hz).2 i
    rw [hi] at H
    exact H.ne
  · exact (big_product_above D hw ha hb h' hta htb).ne

end Mo385729

/-! ## Correspondence between the inequalities and the drawn chords -/

namespace Mo385729

open Set
noncomputable def pv (g : Config) (m : ℕ) (i : Fin m) :=
  parabola (abscissa g.h (signedIndex i))

def Valid (m a : ℕ) : Prop := 0 < a ∧ a < m ∧ Odd a

lemma abscissa_neg (h x : ℝ) : abscissa h (-x) = -abscissa h x := by
  simp [abscissa,neg_mul,neg_div]

lemma valid_abscissa {g : Config} {m a : ℕ} (ht : g.h=angleUnit m) (ha : Valid m a) :
    (a:ℝ) ≤ abscissa g.h a := by
  apply abscissa_ge g.pos (Nat.cast_nonneg _)
  rw [ht]
  have ham := ha.2.1
  have h := (index_angle (Nat.zero_lt_of_lt ha.2.1) (a := (a:ℤ)) (by omega) (by exact_mod_cast ha.2.1)).2
  exact_mod_cast h

lemma plus_minus_vertices {g : Config} {m a : ℕ} (hm : Even m) (ha : Valid m a) :
    parabola (-abscissa g.h a) ∈ range (pv g m) ∧ parabola (abscissa g.h a) ∈ range (pv g m) := by
  obtain ⟨hp,hl,ho⟩ := ha
  have ha' : Odd (a:ℤ) := by exact_mod_cast ho
  obtain ⟨i,hi⟩ := signedIndex_surj hm (a := -(a:ℤ)) (by omega) (by omega) ha'.neg
  obtain ⟨j,hj⟩ := signedIndex_surj hm (a := (a:ℤ)) (by omega) (by omega) ha'
  exact ⟨⟨i,by simp [pv,hi,abscissa_neg]⟩,⟨j,by simp [pv,hj]⟩⟩

lemma pv_cases {g : Config} {m : ℕ} (hm : Even m) (i : Fin m) :
    ∃ a : ℕ, Valid m a ∧
      (pv g m i = parabola (abscissa g.h a) ∨ pv g m i = parabola (-abscissa g.h a)) := by
  obtain ⟨hl,hu,ho⟩ := signedIndex_bounds hm i
  let k := signedIndex i
  change Odd k at ho
  have hp := ho.natAbs
  have hn : k ≠ 0 := by intro h; simp [h] at ho
  change -(m:ℤ) < k at hl
  change k < m at hu
  have Habs : (k.natAbs:ℤ) < m := (Int.natCast_natAbs k).trans_lt (abs_lt.mpr ⟨hl,hu⟩)
  refine ⟨k.natAbs,⟨Int.natAbs_pos.mpr hn,by exact_mod_cast Habs,hp⟩,?_⟩
  rcases le_or_gt 0 k with hk | hk
  · left
    have H := Int.natCast_natAbs k
    rw [abs_of_nonneg hk] at H
    have Hr : (k.natAbs:ℝ) = k := by simpa only [Int.cast_natCast] using congrArg (fun z : ℤ ↦ (z:ℝ)) H
    change parabola (abscissa g.h (k:ℝ)) = _
    rw [Hr]
  · right
    have H := Int.natCast_natAbs k
    rw [abs_of_neg hk] at H
    have Hr : (k.natAbs:ℝ) = -(k:ℝ) := by simpa only [Int.cast_natCast, Int.cast_neg] using congrArg (fun z : ℤ ↦ (z:ℝ)) H
    change parabola (abscissa g.h (k:ℝ)) = _
    rw [Hr,abscissa_neg,neg_neg]

lemma crossing_eq {g : Config} {m a b : ℕ} (ht : g.h=angleUnit m) (ha : Valid m a) (hb : Valid m b)
    {z : Plane} (hx : |z.1| ≤ 1/2) :
    z ∈ segment ℝ (parabola (-abscissa g.h a)) (parabola (abscissa g.h b)) ↔
      z.2 = g.line a b z.1 := by
  have hA := valid_abscissa ht ha
  have hB := valid_abscissa ht hb
  have ha1 : (1:ℝ) ≤ a := by exact_mod_cast ha.1
  have hb1 : (1:ℝ) ≤ b := by exact_mod_cast hb.1
  rw [parabola_segment (by linarith : -abscissa g.h a < abscissa g.h b)]
  rw [and_iff_right (by linarith [(abs_le.mp hx).1]),
    and_iff_right (by linarith [(abs_le.mp hx).2])]
  unfold Config.line chord
  ring_nf

lemma outside_same_side {P Q z : Plane} (hz : |z.1| < 1/2)
    (hs : 1 ≤ P.1 ∧ 1 ≤ Q.1 ∨ P.1 ≤ -1 ∧ Q.1 ≤ -1) :
    z ∉ segment ℝ P Q := by
  rintro ⟨a,b,ha,hb,hab,he⟩
  have H : a*P.1+b*Q.1=z.1 := congrArg Prod.fst he
  rcases hs with ⟨hp,hq⟩ | ⟨hp,hq⟩
  · linarith only [mul_le_mul_of_nonneg_left hp ha,mul_le_mul_of_nonneg_left hq hb,(abs_lt.mp hz).2,H,hab]
  · linarith only [mul_le_mul_of_nonneg_left hp ha,mul_le_mul_of_nonneg_left hq hb,(abs_lt.mp hz).1,H,hab]

lemma avoids_segments {ι : Type*} [Finite ι] {g : Config} {Q : ι → ℕ × ℕ} (D : Band g Q) {m : ℕ}
    (hm : Even m) (ht : g.h=angleUnit m) (hodd : Odd g.N) {z : Plane}
    (hz : z ∈ strictRegion (constraints g Q)) (i j : Fin m) :
    z ∉ segment ℝ (pv g m i) (pv g m j) := by
  have hw : z ∈ weakRegion (constraints g Q) := fun k ↦ (hz k).le
  have hx := band_bounded_x D hw
  obtain ⟨a,ha,Hi⟩ := pv_cases (g := g) hm i
  obtain ⟨b,hb,Hj⟩ := pv_cases (g := g) hm j
  have hA := valid_abscissa ht ha
  have hB := valid_abscissa ht hb
  have ha1 : (1:ℝ) ≤ a := by exact_mod_cast ha.1
  have hb1 : (1:ℝ) ≤ b := by exact_mod_cast hb.1
  rcases Hi with H | H <;> rw [H] <;> rcases Hj with J | J <;> rw [J]
  · exact outside_same_side hx (Or.inl ⟨ha1.trans hA,hb1.trans hB⟩)
  · rw [segment_symm, crossing_eq ht hb ha hx.le]
    exact all_chords_avoid D hodd hz hb.1 ha.1 hb.2.2 ha.2.2 hB hA
  · rw [crossing_eq ht ha hb hx.le]
    exact all_chords_avoid D hodd hz ha.1 hb.1 ha.2.2 hb.2.2 hA hB
  · apply outside_same_side hx (Or.inr ⟨?_,?_⟩) <;> dsimp [parabola] <;> linarith

end Mo385729

/-! ## Returning from the parabola to the original regular polygon -/

namespace Mo385729

open Set Real OMA.S_mo_385729

noncomputable def rotation (m : ℕ) : ℂ ≃L[ℝ] Plane :=
  let c := Complex.exp (-Complex.I * (↑(π / m) : ℂ))
  let L : ℂ →ₗ[ℝ] Plane := Complex.equivRealProdLm.toLinearMap.comp (LinearMap.mulLeft ℝ c)
  (LinearEquiv.ofBijective L (Complex.equivRealProdLm.bijective.comp
    (show Function.Bijective (fun z : ℂ ↦ c*z) from
      ⟨mul_right_injective₀ (Complex.exp_ne_zero _),
        fun z ↦ ⟨c⁻¹*z, by dsimp only; rw [← mul_assoc, mul_inv_cancel₀ (Complex.exp_ne_zero _), one_mul]⟩⟩))).toContinuousLinearEquiv

noncomputable def polygonChart (m : ℕ) (hm : 0 < m) : OpenPartialHomeomorph ℂ Plane :=
  (rotation m).toHomeomorph.transOpenPartialHomeomorph
    (chart (angleUnit m) (by unfold angleUnit; positivity))

lemma polygonChart_convex {m : ℕ} (hm : 0 < m) : Convex ℝ (polygonChart m hm).source := by
  intro p hp q hq a b ha hb hab
  change 0 < 1 + ((rotation m) p).1 at hp
  change 0 < 1 + ((rotation m) q).1 at hq
  change 0 < 1 + ((rotation m) (a • p + b • q)).1
  rw [map_add, map_smul, map_smul]
  change 0 < 1 + (a * ((rotation m) p).1 + b * ((rotation m) q).1)
  have := mul_nonneg ha hp.le
  rcases ha.eq_or_lt with h | h
  · subst a
    simp_all
  · linarith only [mul_pos h hp, mul_nonneg hb hq.le, hab]

lemma polygonChart_segments {m : ℕ} (hm : 0 < m) {p q : ℂ}
    (hp : p ∈ (polygonChart m hm).source) (hq : q ∈ (polygonChart m hm).source) :
    polygonChart m hm '' segment ℝ p q = segment ℝ (polygonChart m hm p) (polygonChart m hm q) := by
  change (straight (angleUnit m) ∘ (rotation m)) '' segment ℝ p q = _
  rw [image_comp]
  have hr : rotation m '' segment ℝ p q = segment ℝ (rotation m p) (rotation m q) :=
    image_segment ℝ (rotation m).toLinearEquiv.toAffineEquiv.toAffineMap p q
  rw [hr]
  exact straight_segment _ (by unfold angleUnit; positivity) hp hq

def cutSet {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : ι → E) : Set E :=
  interior (convexHull ℝ (range v)) \ ⋃ i, ⋃ j, segment ℝ (v i) (v j)

lemma cutSet_image {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (v : ι → E) (e : OpenPartialHomeomorph E F)
    (hc : Convex ℝ e.source) (hv : range v ⊆ e.source)
    (hseg : ∀ p ∈ e.source, ∀ q ∈ e.source, e '' segment ℝ p q = segment ℝ (e p) (e q)) :
    e '' cutSet v = cutSet (e ∘ v) := by
  have hh := convexHull_min hv hc
  have he := chart_image_interior e hh
  rw [chart_image_hull e hseg hc hv, ← range_comp] at he
  ext y
  constructor
  · rintro ⟨x, ⟨hi, hx⟩, rfl⟩
    refine ⟨he ▸ mem_image_of_mem e hi, ?_⟩
    intro hy
    simp only [mem_iUnion, Function.comp_apply] at hy
    obtain ⟨i,j,hij⟩ := hy
    rw [← hseg _ (hv (mem_range_self i)) _ (hv (mem_range_self j))] at hij
    obtain ⟨p,hp,H⟩ := hij
    obtain rfl := e.injOn (hc.segment_subset (hv (mem_range_self i)) (hv (mem_range_self j)) hp)
      (hh (interior_subset hi)) H
    exact hx (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,hp⟩⟩)
  · rintro ⟨hi, hy⟩
    obtain ⟨x,hx,rfl⟩ := he.symm ▸ hi
    refine ⟨x, ⟨hx, ?_⟩, rfl⟩
    intro h
    obtain ⟨i,j,hij⟩ := by simpa only [mem_iUnion] using h
    apply hy
    apply mem_iUnion.mpr
    refine ⟨i,mem_iUnion.mpr ⟨j,?_⟩⟩
    exact hseg _ (hv (mem_range_self i)) _ (hv (mem_range_self j)) ▸ mem_image_of_mem e hij

lemma transfer_polygon {m n : ℕ} (hm : 0 < m) (hev : Even m)
    (v : Fin m → Plane) (hv : ∀ i, v i = polygonChart m hm (vertex m i))
    {y : Plane} (hy : y ∈ cutSet v)
    (hn : ((closure (connectedComponentIn (cutSet v) y)).extremePoints ℝ).ncard = n) :
    ∃ x ∈ cutInterior m, x = (polygonChart m hm).symm y ∧
      ((closure (connectedComponentIn (cutInterior m) x)).extremePoints ℝ).ncard = n := by
  let e := polygonChart m hm
  have hseg : ∀ p ∈ e.source, ∀ q ∈ e.source, e '' segment ℝ p q = segment ℝ (e p) (e q) :=
    fun _ hp _ hq ↦ polygonChart_segments hm hp hq
  have hc := polygonChart_convex hm
  have hs : range (vertex m) ⊆ e.source := by
    rintro _ ⟨i,rfl⟩
    exact source_vertex hev i
  have hcut : e '' cutInterior m = cutSet v := by
    change e '' cutSet (vertex m) = _
    rw [cutSet_image _ e hc hs hseg]
    exact congrArg cutSet (funext fun i ↦ (hv i).symm)
  obtain ⟨x,hx,rfl⟩ := hcut.symm ▸ hy
  refine ⟨x,hx,(e.left_inv (convexHull_min hs hc (interior_subset hx.1))).symm,?_⟩
  let C := connectedComponentIn (cutInterior m) x
  have hD : C ⊆ convexHull ℝ (range (vertex m)) :=
    (connectedComponentIn_subset _ _).trans (sdiff_subset.trans interior_subset)
  have hclD := (finite_range (vertex m)).isCompact_convexHull ℝ
  have hcsrc : closure C ⊆ e.source :=
    (closure_minimal hD hclD.isClosed).trans (convexHull_min hs hc)
  have hclosed := (hclD.image_of_continuousOn (e.continuousOn.mono (convexHull_min hs hc))).isClosed
  have htgt : closure (e '' C) ⊆ e.target := (closure_minimal (image_mono hD) hclosed).trans
    (image_subset_iff.mpr fun _ hp ↦ e.map_source (convexHull_min hs hc hp))
  have hext := chart_image_extreme e hseg hcsrc hc
  rw [chart_image_closure e hcsrc htgt] at hext
  have hcomp := chart_image_component e (s := cutInterior m)
    (sdiff_subset.trans (interior_subset.trans (convexHull_min hs hc))) hx
  change e '' C = _ at hcomp
  rw [hcut] at hcomp
  rw [hcomp] at hext
  have hinj := e.injOn.mono ((extremePoints_subset (𝕜 := ℝ)).trans hcsrc)
  rw [← hext, hinj.ncard_image] at hn
  exact hn

end Mo385729

namespace Mo385729

noncomputable def witness (m : ℕ) (u : ℝ) : ℂ :=
  Complex.exp (Complex.I * (↑(Real.pi / m) : ℂ)) *
    (↑((1-u*(angleUnit m)^2)/(1+u*(angleUnit m)^2) : ℝ) : ℂ)

lemma witness_rotate (m : ℕ) (u : ℝ) :
    rotateCoords m (witness m u) = ((1-u*(angleUnit m)^2)/(1+u*(angleUnit m)^2),0) := by
  unfold rotateCoords witness
  rw [← mul_assoc, ← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero,one_mul]
  rfl

lemma witness_image {m : ℕ} (hm : 0 < m) {u : ℝ} (hu : 0 ≤ u) :
    witness m u ∈ (polygonChart m hm).source ∧ polygonChart m hm (witness m u) = (0,u) := by
  let h := angleUnit m
  have hh : h ≠ 0 := (angleUnit_pos hm).ne'
  let p : Plane := (0,u)
  have ht : 0 < 1+h^2*p.2 := by change 0<1+h^2*u; positivity
  have he : rotateCoords m (witness m u) = unstraight h p := by
    rw [witness_rotate]
    simp [unstraight,p,h,mul_comm u]
  have hs := (chart h hh).map_target (x := p) ht
  have hi := (chart h hh).right_inv (x := p) ht
  change unstraight h p ∈ (chart h hh).source at hs
  change straight h (unstraight h p) = p at hi
  change rotateCoords m (witness m u) ∈ (chart h hh).source ∧
    straight h (rotateCoords m (witness m u)) = p
  rw [he]
  exact ⟨hs,hi⟩

end Mo385729

/-! ## Identification of the component and the count of its corners -/

namespace Mo385729

open Set
private lemma band_in_polygon {ι : Type*} [Finite ι] {g : Config} {Q : ι → ℕ × ℕ} (D : Band g Q)
    {m : ℕ} (hm : Even m) (ht : g.h=angleUnit m) (hodd : Odd g.N) (hmN : g.N < m) :
    strictRegion (constraints g Q) ⊆ cutSet (pv g m) := by
  intro z hz
  have hw : z ∈ weakRegion (constraints g Q) := fun i ↦ (hz i).le
  have hx := band_bounded_x D hw
  have hN := g.hN
  have hM := g.M_ge
  have v1 : Valid m 1 := ⟨by decide,by omega,by decide⟩
  have vN : Valid m g.N := ⟨by omega,hmN,hodd⟩
  have h1 := plus_minus_vertices (g := g) hm v1
  have h2 := plus_minus_vertices (g := g) hm vN
  have A := valid_abscissa ht v1
  have B := valid_abscissa ht vN
  have lo := small_product_below D hw (a := 1) (b := 1) (by decide) (by decide) (by omega)
  have f (a : ℕ) : g.line a a z.1 = abscissa g.h a ^ 2 := by unfold Config.line chord; ring
  rw [f] at lo
  have hi := (band_between D hw).2
  have hN' := g.N_ge
  have hh : (g.N:ℝ)^2 ≤ abscissa g.h g.N ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) B 2
  have hab := g.monotone_abscissa (a := 1) (b := g.N) (by omega)
    (by unfold Config.B; linarith only [hN'])
  have A' : (1:ℝ) ≤ abscissa g.h (1:ℕ) := by exact_mod_cast A
  refine ⟨strip_in_hull (by linarith : 0 < abscissa g.h (1:ℕ)) hab h1.1 h1.2 h2.1 h2.2
    (by linarith) lo (by nlinarith only [hi,hN',hh,mul_nonneg (show (0:ℝ) ≤ g.N-2 by linarith) (Nat.cast_nonneg g.N)]),
    ?_⟩
  intro h
  obtain ⟨i,j,hij⟩ := by simpa only [mem_iUnion] using h
  exact avoids_segments D hm ht hodd hz i j hij

private lemma band_boundary {ι : Type*} [Finite ι] {g : Config} {Q : ι → ℕ × ℕ} (D : Band g Q)
    {m : ℕ} (hm : Even m) (ht : g.h=angleUnit m) (hodd : Odd g.N) (hmN : g.N < m)
    (z : Plane) (hz : z ∈ weakRegion (constraints g Q)) (hd : z ∈ cutSet (pv g m)) :
    ∀ k, (constraints g Q k).eval z ≠ 0 := by
  have hN := g.hN
  have hM := g.M_lt
  have hMo : Odd g.M := by
    obtain ⟨a,ha⟩ := hodd
    exact ⟨a-1, by unfold Config.M; omega⟩
  have v1 : Valid m 1 := ⟨by decide,by omega,by decide⟩
  have vM : Valid m g.M := ⟨g.M_pos, by omega,hMo⟩
  have H (a b : ℕ) (ha : Valid m a) (hb : Valid m b) : z.2 ≠ g.line a b z.1 := by
    intro he
    have hseg := (crossing_eq ht ha hb (band_bounded_x D hz).le).mpr he
    obtain ⟨i,hi⟩ := (plus_minus_vertices (g := g) hm ha).1
    obtain ⟨j,hj⟩ := (plus_minus_vertices (g := g) hm hb).2
    rw [← hi,← hj] at hseg
    exact hd.2 (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,hseg⟩⟩)
  rintro (b|i)
  · cases b
    · change (lowerHalf g 1 g.M).eval z ≠ 0
      rw [lower_eval]
      exact sub_ne_zero.mpr (H _ _ v1 vM)
    · change (lowerHalf g g.M 1).eval z ≠ 0
      rw [lower_eval]
      exact sub_ne_zero.mpr (H _ _ vM v1)
  · obtain ⟨ha,hb⟩ := D.indices_pos i
    have pp := D.product i
    have hao := Nat.le_mul_of_pos_right (Q i).1 hb
    have hbo := Nat.le_mul_of_pos_left (Q i).2 ha
    have op : Odd ((Q i).1*(Q i).2) := pp.symm ▸ hodd
    obtain ⟨oa,ob⟩ := Nat.odd_mul.mp op
    change (upperHalf g (Q i).1 (Q i).2).eval z ≠ 0
    rw [upper_eval]
    exact sub_ne_zero.mpr (H _ _ ⟨ha,by omega,oa⟩ ⟨hb,by omega,ob⟩).symm

lemma drawing_result {ι : Type*} [Fintype ι] {g : Config} {Q : ι → ℕ × ℕ} (D : Band g Q)
    {m : ℕ} (hm : Even m) (ht : g.h=angleUnit m) (hodd : Odd g.N) (hmN : g.N < m) :
    ∃ x ∈ OMA.S_mo_385729.cutInterior m,
      ((closure (connectedComponentIn (OMA.S_mo_385729.cutInterior m) x)).extremePoints ℝ).ncard =
      2 + Fintype.card ι := by
  have hmpos : 0 < m := Nat.zero_lt_of_lt hmN
  let c : Plane := (0,(g.N:ℝ)-1)
  have hx : c ∈ strictRegion (constraints g Q) := band_middle D (by norm_num)
  have hsub := band_in_polygon D hm ht hodd hmN
  have HC := region_cell hx hsub (band_boundary D hm ht hodd hmN)
  have H (i : Fin m) : pv g m i = polygonChart m hmpos (OMA.S_mo_385729.vertex m i) := by
    change (abscissa g.h (signedIndex i), (abscissa g.h (signedIndex i))^2) =
      straight (angleUnit m) (rotateCoords m (OMA.S_mo_385729.vertex m i))
    rw [ht, vertex_straight hm i]
  have count : ((closure (connectedComponentIn (cutSet (pv g m)) c)).extremePoints ℝ).ncard =
      2 + Fintype.card ι := by
    rw [HC,closure_region hx,polygon_extreme_count (band_sides D) _ (band_compact D)]
    · simp
    · rintro (b|i)
      · cases b <;> norm_num [constraints,lowerHalf]
      · norm_num [constraints,upperHalf]
  obtain ⟨x,hmem,hcoord,hcount⟩ := transfer_polygon hmpos hm (pv g m) H (hsub hx) count
  have hw := witness_image hmpos (u := (g.N:ℝ)-1) (by linarith [g.N_ge])
  have hid : x = witness m ((g.N:ℝ)-1) := by
    rw [hcoord]
    change (polygonChart m hmpos).symm (0,(g.N:ℝ)-1) = _
    rw [← hw.2, (polygonChart m hmpos).left_inv hw.1]
  exact ⟨witness m ((g.N:ℝ)-1),hid ▸ hmem,hid ▸ hcount⟩

end Mo385729

/-! ## Choosing the power of five for the prescribed number of sides -/

namespace Mo385729

lemma many_sides (r : ℕ) (hr : 0 < r) :
    ∃ m : ℕ, 3 ≤ m ∧ ∃ x ∈ OMA.S_mo_385729.cutInterior m,
      ((closure (connectedComponentIn (OMA.S_mo_385729.cutInterior m) x)).extremePoints ℝ).ncard =
      2 + (r+1) := by
  let N := 5^r
  let m := 2000*N^3
  have hn : 5 ≤ N := by
    change 5^1 ≤ 5^r
    exact Nat.pow_le_pow_right (by decide) hr
  have hnpos : 0 < N := by omega
  have hmN : N < m := by
    have H : N ≤ N^3 := by
      simpa using Nat.pow_le_pow_right hnpos (show 1 ≤ 3 by decide)
    unfold m
    omega
  let g : Config := ⟨N,angleUnit m,hn,angleUnit_pos (by omega),angleUnit_small hn⟩
  have D : Band g (factorPair r) := ⟨factorPair_injective r, factorPair_range r⟩
  have hev : Even m := ⟨1000*N^3,by unfold m; ring⟩
  have ho : Odd N := (by decide : Odd (5:ℕ)).pow
  refine ⟨m,by omega,?_⟩
  simpa only [Fintype.card_fin] using drawing_result D hev rfl ho hmN

end Mo385729

theorem OMA.solution : type_of% @OMA.S_mo_385729.main := by
  intro n hn
  by_cases h : n = 3
  · subst n
    exact ⟨3,le_rfl,0,Mo385729.triangle_case⟩
  · have H := Mo385729.many_sides (n-3) (by omega)
    rwa [show 2 + (n-3+1) = n by omega] at H
