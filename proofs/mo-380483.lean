import OMAStatements.S_mo_380483

noncomputable section

open Set
open scoped RealInnerProductSpace

namespace Mo380483Proof

private abbrev Disk := Metric.closedBall (0 : ℂ) 1
private abbrev Circle := Metric.sphere (0 : ℂ) 1
private instance : Nonempty Circle :=
  ⟨⟨1, by simp⟩⟩

private def rim (v : Circle) : Disk := ⟨v.val, Metric.sphere_subset_closedBall v.property⟩
private theorem rim_iso : Isometry rim := Isometry.of_dist_eq fun _ _ => rfl

/-- The intrinsic double glues the two Euclidean disks along the unit circle. -/
private abbrev Double := Metric.GlueSpace rim_iso rim_iso
private def sheet (b : Bool) (x : Disk) : Double :=
  if b then Metric.toGlueR rim_iso rim_iso x else Metric.toGlueL rim_iso rim_iso x

private theorem sheet_iso (b : Bool) : Isometry (sheet b) := by
  cases b
  · exact Metric.toGlueL_isometry _ _
  · exact Metric.toGlueR_isometry _ _

private theorem sheet_rim (b c : Bool) (v : Circle) : sheet b (rim v) = sheet c (rim v) := by
  have h := congrFun (Metric.toGlue_commute rim_iso rim_iso) v
  cases b <;> cases c <;> first | rfl | exact h | exact h.symm

private theorem exists_sheet (x : Double) : ∃ (b : Bool) (a : Disk), x = sheet b a := by
  obtain ⟨a⟩ := x
  cases a with
  | inl a => exact ⟨false, a, rfl⟩
  | inr a => exact ⟨true, a, rfl⟩

private theorem disk_norm (x : Disk) : ‖x.val‖ ≤ 1 := by
  simpa only [dist_eq_norm, sub_zero] using (show dist x.val 0 ≤ 1 from x.property)

private theorem circle_norm (x : Circle) : ‖x.val‖ = 1 := by
  simpa only [dist_eq_norm, sub_zero] using (show dist x.val 0 = 1 from x.property)

private theorem rim_of_norm {x : Disk} (h : ‖x.val‖ = 1) : ∃ v : Circle, rim v = x :=
  ⟨⟨x.val, by simpa [Metric.mem_sphere, dist_eq_norm] using h⟩, Subtype.ext rfl⟩

private instance : CompactSpace Disk := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)

private instance : CompactSpace Double := by
  rw [← isCompact_univ_iff]
  have h : Set.range (sheet false) ∪ Set.range (sheet true) = (Set.univ : Set Double) := by
    ext x
    simp only [mem_union, mem_range, mem_univ, iff_true]
    obtain ⟨b, a, rfl⟩ := exists_sheet x
    cases b
    · exact Or.inl ⟨a, rfl⟩
    · exact Or.inr ⟨a, rfl⟩
  rw [← h]
  exact (isCompact_range (sheet_iso false).continuous).union
    (isCompact_range (sheet_iso true).continuous)

private def cross (x y : ℂ) : ℝ :=
  ⨅ v : Circle, dist x v.val + dist v.val y

private theorem cross_comm (x y : ℂ) : cross x y = cross y x := by
  unfold cross
  congr 1
  funext v
  rw [dist_comm x, dist_comm v.val y, add_comm]

private theorem sheet_dist (b : Bool) (x y : Disk) :
    dist (sheet b x) (sheet b y) = dist x.val y.val :=
  (sheet_iso b).dist_eq x y

private theorem sheet_dist_cross (b c : Bool) (h : b ≠ c) (x y : Disk) :
    dist (sheet b x) (sheet c y) = cross x.val y.val := by
  cases b <;> cases c <;> simp_all
  · change (⨅ v : Circle, dist x.val v.val + dist y.val v.val) + 0 = cross x.val y.val
    simp [cross, dist_comm y.val]
  · change (⨅ v : Circle, dist y.val v.val + dist x.val v.val) + 0 = cross x.val y.val
    simp [cross, dist_comm y.val, add_comm]

/-- The compact rim contains a shortest route between opposite sheets. -/
private theorem cross_min (x y : ℂ) :
    ∃ v : Circle, cross x y = dist x v.val + dist v.val y := by
  obtain ⟨z, hz, hm⟩ := (isCompact_sphere (0 : ℂ) 1).exists_isMinOn
    (⟨1, by simp⟩)
    (by fun_prop : ContinuousOn (fun z : ℂ => dist x z + dist z y) (Metric.sphere 0 1))
  refine ⟨⟨z, hz⟩, le_antisymm ?_ ?_⟩
  · exact ciInf_le ⟨0, by
        rintro _ ⟨v, rfl⟩
        positivity⟩ (⟨z, hz⟩ : Circle)
  · exact le_ciInf fun v => hm v.property

private theorem cross_le (x y : ℂ) (v : Circle) :
    cross x y ≤ dist x v.val + dist v.val y := by
  exact ciInf_le ⟨0, by
      rintro _ ⟨w, rfl⟩
      positivity⟩ v

private theorem dist_le_cross (x y : ℂ) : dist x y ≤ cross x y :=
  le_ciInf fun _ => dist_triangle _ _ _

private theorem proj_dist_le (b c : Bool) (x y : Disk) :
    dist x.val y.val ≤ dist (sheet b x) (sheet c y) := by
  by_cases h : b = c
  · subst c
    rw [sheet_dist]
  · rw [sheet_dist_cross _ _ h]
    exact dist_le_cross _ _

private theorem line_mem_disk (x y : Disk) {t : ℝ} (h : t ∈ Icc (0 : ℝ) 1) :
    AffineMap.lineMap x.val y.val t ∈ Metric.closedBall (0 : ℂ) 1 := by
  exact (convex_closedBall (0 : ℂ) 1).lineMap_mem x.property y.property h

private def in_disk_line (x y : Disk) {t : ℝ} (h : 0 ≤ t) (h' : t ≤ 1) : Disk :=
  ⟨AffineMap.lineMap x.val y.val t, line_mem_disk x y ⟨h, h'⟩⟩

private theorem complex_between {x y z : ℂ} {t : ℝ}
    (h₁ : dist x z = t * dist x y) (h₂ : dist z y = (1-t) * dist x y) :
    z = AffineMap.lineMap x y t := by
  by_cases e : x = y
  · subst y
    simp only [dist_self, mul_zero, dist_eq_zero] at h₁
    simp [← h₁]
  have hn : ‖z - x‖ = t * ‖y - x‖ := by
    simpa only [dist_comm x z, dist_comm x y, dist_eq_norm] using h₁
  have hm : ‖y - z‖ = (1-t) * ‖y - x‖ := by
    simpa only [dist_comm z y, dist_comm x y, dist_eq_norm] using h₂
  have hsum : ‖(z - x) + (y - z)‖ = ‖z - x‖ + ‖y - z‖ := by
    rw [show (z - x) + (y - z) = y - x by abel, hn, hm]
    ring
  have hh := (norm_add_eq_iff_real (x := z - x) (y := y - z)).mp hsum
  rw [hn, hm, mul_comm (1-t), mul_comm t, mul_smul, mul_smul] at hh
  have hd : ‖y - x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm e))
  have he : (1-t) • (z-x) = t • (y-z) := smul_right_injective (M := ℂ) hd hh
  rw [AffineMap.lineMap_apply_module]
  linear_combination (norm := module) he

private theorem line_sq (x y q : ℂ) (t : ℝ) :
    dist (AffineMap.lineMap x y t) q ^ 2 =
      (1-t) * dist x q ^ 2 + t * dist y q ^ 2 - t*(1-t)*dist x y ^2 := by
  rw [AffineMap.lineMap_apply_module]
  have e : (1-t) • x + t • y - q = (1-t) • (x-q) + t • (y-q) := by module
  rw [dist_comm x y, dist_eq_norm, e, norm_add_sq_real, norm_smul, norm_smul,
    real_inner_smul_left, real_inner_smul_right]
  simp only [dist_eq_norm, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [show y - x = (y-q)-(x-q) by abel, norm_sub_sq_real (y-q) (x-q), real_inner_comm (y-q) (x-q)]
  ring

/-- Reflection in the tangent line through a point of the rim. -/
private def reflect (v : Circle) (x : ℂ) : ℂ :=
  x + (2 * (1 - ⟪x, v.val⟫)) • v.val

private theorem circle_inner_self (v : Circle) : ⟪v.val, v.val⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, circle_norm]
  norm_num

private theorem halfspace (v : Circle) {x : ℂ} (hx : ‖x‖ ≤ 1) : ⟪x, v.val⟫ ≤ 1 := by
  exact (real_inner_le_norm x v.val).trans (by rwa [circle_norm, mul_one])

private theorem inner_reflect (v : Circle) (x : ℂ) :
    ⟪reflect v x, v.val⟫ = 2 - ⟪x, v.val⟫ := by
  simp only [reflect, inner_add_left, real_inner_smul_left, circle_inner_self, mul_one]
  ring

private theorem dist_reflect_sq (v : Circle) (x y : ℂ) :
    dist x (reflect v y) ^ 2 =
      dist x y ^ 2 + 4 * (1 - ⟪x, v.val⟫) * (1 - ⟪y, v.val⟫) := by
  simp only [dist_eq_norm]
  have h : x - reflect v y = (x - y) - (2 * (1 - ⟪y, v.val⟫)) • v.val := by
    unfold reflect
    abel
  rw [h, norm_sub_sq_real, norm_smul, real_inner_smul_right, inner_sub_left, circle_norm,
    mul_one, Real.norm_eq_abs, sq_abs]
  ring

private theorem dist_rim_reflect (v : Circle) (y : ℂ) :
    dist v.val (reflect v y) = dist v.val y := by
  have h := dist_reflect_sq v v.val y
  rw [circle_inner_self] at h
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  simpa using h

private theorem reflect_comm_dist (v : Circle) (x y : ℂ) :
    dist x (reflect v y) = dist y (reflect v x) := by
  have h := dist_reflect_sq v x y
  have hh := dist_reflect_sq v y x
  rw [dist_comm y x] at hh
  have e : dist x (reflect v y) ^ 2 = dist y (reflect v x) ^ 2 := by
    rw [h, hh]
    ring
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp e

private theorem dist_le_reflect (v : Circle) (x y : Disk) :
    dist x.val y.val ≤ dist x.val (reflect v y.val) := by
  apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
  rw [dist_reflect_sq]
  exact le_add_of_nonneg_right (mul_nonneg
    (mul_nonneg (by norm_num) (sub_nonneg.mpr (halfspace v (disk_norm x))))
    (sub_nonneg.mpr (halfspace v (disk_norm y))))

/-- The straight line to a reflected point meets the rim. From the intersection,
the remaining distance to the reflected point bounds the distance to the original point. -/
private theorem cross_le_reflect (v : Circle) (x y : Disk) :
    cross x.val y.val ≤ dist x.val (reflect v y.val) := by
  let a := reflect v y.val
  have ha : 1 ≤ ‖a‖ := by
    have h' := real_inner_le_norm a v.val
    rw [circle_norm, mul_one, inner_reflect] at h'
    linarith [halfspace v (disk_norm y)]
  let f := fun t : ℝ => ‖AffineMap.lineMap x.val a t‖
  have hf : ContinuousOn f (Icc 0 1) := by
    unfold f
    simp only [AffineMap.lineMap_apply_module]
    fun_prop
  have h_one : 1 ∈ Icc (f 0) (f 1) := by
    constructor
    · simpa [f] using disk_norm x
    · simpa [f] using ha
  obtain ⟨t, ht, h_eq⟩ := intermediate_value_Icc zero_le_one hf h_one
  let w : Circle := ⟨AffineMap.lineMap x.val a t, by simpa [f, Metric.mem_sphere, dist_eq_norm]
    using h_eq⟩
  have h₁ : dist x.val w.val = t * dist x.val a := by
    exact (dist_left_lineMap x.val a t).trans (by rw [Real.norm_eq_abs, abs_of_nonneg ht.1])
  have h₂ : dist w.val a = (1-t) * dist x.val a := by
    exact (dist_lineMap_right x.val a t).trans
      (by rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2)])
  calc
    cross x.val y.val ≤ dist x.val w.val + dist w.val y.val := cross_le _ _ w
    _ ≤ dist x.val w.val + dist w.val a := by gcongr; exact dist_le_reflect v (rim w) y
    _ = dist x.val a := by rw [h₁, h₂]; ring

/-- A shortest route through the given point on the rim unfolds to a straight line. -/
private theorem unfold_cross (x y : Disk) (v : Circle)
    (hv : cross x.val y.val = dist x.val v.val + dist v.val y.val) :
    cross x.val y.val = dist x.val (reflect v y.val) :=
  le_antisymm (cross_le_reflect v x y) (by
    rw [hv, ← dist_rim_reflect v y.val]
    exact dist_triangle _ _ _)

private theorem frac_exists {X : Type*} [PseudoMetricSpace X] {x u y : X}
    (hu : dist x u + dist u y = dist x y) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ dist x u = t * dist x y ∧ dist u y = (1-t) * dist x y := by
  by_cases hz : dist x y = 0
  · refine ⟨0, le_rfl, zero_le_one, ?_, ?_⟩ <;>
      linarith only [hu, hz, dist_nonneg (x := x) (y := u), dist_nonneg (x := u) (y := y)]
  have hp : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm hz)
  refine ⟨dist x u / dist x y, div_nonneg dist_nonneg hp.le, ?_, ?_, ?_⟩
  · exact (div_le_one hp).mpr (by linarith [dist_nonneg (x := u) (y := y)])
  · rw [div_mul_cancel₀ _ hz]
  · rw [sub_mul, one_mul, div_mul_cancel₀ _ hz]
    linarith

private theorem strictly_cross {x y : Disk} (hx : ‖x.val‖ < 1) (hy : ‖y.val‖ < 1) :
    dist x.val y.val < cross x.val y.val := by
  refine lt_of_le_of_ne (dist_le_cross _ _) ?_
  intro h
  obtain ⟨v, hv⟩ := cross_min x.val y.val
  obtain ⟨t, ht, ht', h₁, h₂⟩ := frac_exists (hv.symm.trans h.symm)
  have hline := complex_between h₁ h₂
  have hm (z : Disk) (hz : ‖z.val‖ < 1) : z.val ∈ Metric.ball (0 : ℂ) 1 := by
    simpa [Metric.mem_ball, dist_eq_norm] using hz
  have ha := (convex_ball (0 : ℂ) 1).lineMap_mem (hm x hx) (hm y hy) ⟨ht, ht'⟩
  rw [← hline, Metric.mem_ball, dist_eq_norm, sub_zero, circle_norm] at ha
  exact lt_irrefl _ ha

/-- Euclidean lower comparison at a point between the endpoints, with the
interpolation weights multiplied by the total side length. -/
private def compare {X : Type*} [PseudoMetricSpace X] (q x u y : X) : Prop :=
  dist u y * dist x q ^ 2 + dist x u * dist y q ^ 2 ≤
    dist x y * (dist u q ^ 2 + dist x u * dist u y)

private theorem compare_symm {X : Type*} [PseudoMetricSpace X] (q x u y : X) :
    compare q x u y ↔ compare q y u x := by
  unfold compare
  simp only [dist_comm x u, dist_comm u y, dist_comm x y, add_comm, mul_comm]

/-- An unfolded Euclidean model that is exact at the intermediate point and dominates
the two other distances gives lower comparison. -/
private theorem compare_model {X : Type*} [PseudoMetricSpace X] {q x u y : X}
    {Q A W B : ℂ} (hxy : dist x y = dist A B)
    (hxu : dist x u = dist A W) (huy : dist u y = dist W B)
    (hbetween : dist x u + dist u y = dist x y)
    (hX : dist x q ≤ dist A Q) (hY : dist y q ≤ dist B Q)
    (hW : dist u q = dist W Q) : compare q x u y := by
  obtain ⟨t, ht, ht', h₁, h₂⟩ := frac_exists hbetween
  have hw : W = AffineMap.lineMap A B t :=
    complex_between (by simpa [hxu, hxy] using h₁) (by simpa [huy, hxy] using h₂)
  have hx2 : dist x q ^ 2 ≤ dist A Q ^ 2 :=
    pow_le_pow_left₀ dist_nonneg hX 2
  have hy2 : dist y q ^ 2 ≤ dist B Q ^ 2 :=
    pow_le_pow_left₀ dist_nonneg hY 2
  calc
    dist u y * dist x q ^ 2 + dist x u * dist y q ^ 2 ≤
        dist u y * dist A Q ^ 2 + dist x u * dist B Q ^ 2 := by gcongr
    _ = dist x y * (dist u q ^ 2 + dist x u * dist u y) := by
        rw [h₁, h₂, hxy, hW, hw, line_sq]
        ring

private theorem compare_sheet (b : Bool) (q : Double) (x u y : Disk)
    (hu : dist x.val u.val + dist u.val y.val = dist x.val y.val) :
    compare q (sheet b x) (sheet b u) (sheet b y) := by
  obtain ⟨c, z, rfl⟩ := exists_sheet q
  have hb : dist (sheet b x) (sheet b u) + dist (sheet b u) (sheet b y) =
      dist (sheet b x) (sheet b y) := by simpa only [sheet_dist] using hu
  by_cases h : b = c
  · subst c
    exact compare_model (sheet_dist b x y) (sheet_dist b x u) (sheet_dist b u y) hb
      (le_of_eq (sheet_dist b x z)) (le_of_eq (sheet_dist b y z)) (sheet_dist b u z)
  · obtain ⟨v, hv⟩ := cross_min u.val z.val
    exact compare_model (sheet_dist b x y) (sheet_dist b x u) (sheet_dist b u y) hb
      (by rw [sheet_dist_cross _ _ h]; exact cross_le_reflect v x z)
      (by rw [sheet_dist_cross _ _ h]; exact cross_le_reflect v y z)
      ((sheet_dist_cross _ _ h _ _).trans (unfold_cross u z v hv))

private theorem compare_cross_rim (b c : Bool) (hbc : b ≠ c) (q : Double)
    (x y : Disk) (v : Circle)
    (hv : cross x.val y.val = dist x.val v.val + dist v.val y.val) :
    compare q (sheet b x) (sheet b (rim v)) (sheet c y) := by
  suffices aux : ∀ (b c : Bool), b ≠ c → ∀ (x y z : Disk) (v : Circle),
      cross x.val y.val = dist x.val v.val + dist v.val y.val →
      compare (sheet b z) (sheet b x) (sheet b (rim v)) (sheet c y) by
    obtain ⟨d, z, rfl⟩ := exists_sheet q
    by_cases h : b = d
    · subst d
      exact aux b c hbc x y z v hv
    have e : c = d := by cases b <;> cases c <;> cases d <;> simp_all
    subst d
    apply (compare_symm _ _ _ _).mpr
    rw [sheet_rim b c v]
    apply aux c b hbc.symm y x z v
    rw [cross_comm y.val x.val, hv, dist_comm y.val, dist_comm v.val x.val, add_comm]
  intro b c h x y z v he
  have hx := sheet_dist b x (rim v)
  have hy : dist (sheet b (rim v)) (sheet c y) = dist v.val y.val := by
    rw [sheet_rim b c v, sheet_dist]
    rfl
  have hdist := (sheet_dist_cross b c h x y).trans (unfold_cross x y v he)
  refine compare_model hdist hx (hy.trans (dist_rim_reflect v y.val).symm) ?_
    (le_of_eq (sheet_dist b x z)) ?_ (sheet_dist b (rim v) z)
  · rw [hx, hy, sheet_dist_cross _ _ h, he]
    rfl
  · rw [sheet_dist_cross _ _ h.symm, dist_comm (reflect v y.val), reflect_comm_dist]
    exact cross_le_reflect v y z

/-- Combine a comparison on the first portion of a segment with one at the join. -/
private theorem compare_chain {X : Type*} [MetricSpace X] (q x u v y : X)
    (h₁ : dist x u + dist u v = dist x v)
    (h₂ : dist x v + dist v y = dist x y)
    (h₃ : dist u v + dist v y = dist u y)
    (h₄ : compare q x u v) (h₅ : compare q x v y) : compare q x u y := by
  by_cases h : dist x v = 0
  · have e : x = u := by
      apply eq_of_dist_eq_zero
      linarith only [h, h₁, dist_nonneg (x := x) (y := u), dist_nonneg (x := u) (y := v)]
    subst u
    simp [compare]
  have hpos : 0 < dist x v := lt_of_le_of_ne dist_nonneg (Ne.symm h)
  unfold compare at *
  rw [← h₁] at h₂
  rw [← h₁] at h₄ h₅
  rw [← h₂] at h₅ ⊢
  rw [← h₃]
  have h₆ := mul_nonneg (show 0 ≤ dist x u + dist u v + dist v y by positivity)
    (sub_nonneg.mpr h₄)
  have h₇ := mul_nonneg (dist_nonneg (x := x) (y := u)) (sub_nonneg.mpr h₅)
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ hpos
  rw [← h₁]
  nlinarith only [h₆, h₇]

private theorem compare_diff (q : Double) (b c : Bool) (hbc : b ≠ c)
    (x u y : Disk)
    (hu : dist (sheet b x) (sheet b u) + dist (sheet b u) (sheet c y) =
      dist (sheet b x) (sheet c y)) :
    compare q (sheet b x) (sheet b u) (sheet c y) := by
  obtain ⟨v, hv⟩ := cross_min u.val y.val
  have hy : dist (sheet b (rim v)) (sheet c y) = dist v.val y.val := by
    rw [sheet_rim b c, sheet_dist]
    rfl
  have h₃ : dist (sheet b u) (sheet b (rim v)) + dist (sheet b (rim v)) (sheet c y) =
      dist (sheet b u) (sheet c y) := by
    rw [sheet_dist, hy, sheet_dist_cross _ _ hbc, hv]
    rfl
  have h₁ : dist (sheet b x) (sheet b u) + dist (sheet b u) (sheet b (rim v)) =
      dist (sheet b x) (sheet b (rim v)) := by
    apply le_antisymm _ (dist_triangle _ _ _)
    linarith only [hu, h₃, dist_triangle (sheet b x) (sheet b (rim v)) (sheet c y)]
  have h₂ : dist (sheet b x) (sheet b (rim v)) + dist (sheet b (rim v)) (sheet c y) =
      dist (sheet b x) (sheet c y) := by linarith only [hu, h₁, h₃]
  have h₄ := compare_sheet b q x u (rim v) (by simpa only [sheet_dist] using h₁)
  have h₅ := compare_cross_rim b c hbc q x y v (by
    rw [hy, sheet_dist, sheet_dist_cross _ _ hbc] at h₂
    exact h₂.symm)
  exact compare_chain q _ _ _ _ h₁ h₂ h₃ h₄ h₅

private theorem compare_same (q : Double) (b c : Bool) (x u y : Disk)
    (hu : dist (sheet b x) (sheet c u) + dist (sheet c u) (sheet b y) =
      dist (sheet b x) (sheet b y)) :
    compare q (sheet b x) (sheet c u) (sheet b y) := by
  by_cases h : b = c
  · subst c
    exact compare_sheet b q x u y (by simpa only [sheet_dist] using hu)
  by_cases hU : ‖u.val‖ = 1
  · obtain ⟨v, rfl⟩ := rim_of_norm hU
    rw [sheet_rim c b v] at hu ⊢
    exact compare_sheet b q x (rim v) y (by simpa only [sheet_dist] using hu)
  have hUi := lt_of_le_of_ne (disk_norm u) hU
  have hX : ‖x.val‖ = 1 := by
    by_contra hn
    have hl := strictly_cross (lt_of_le_of_ne (disk_norm x) hn) hUi
    rw [← sheet_dist_cross _ _ h] at hl
    rw [sheet_dist] at hu
    linarith only [hl, hu, proj_dist_le c b u y, dist_triangle x.val u.val y.val]
  have hY : ‖y.val‖ = 1 := by
    by_contra hn
    have hl := strictly_cross hUi (lt_of_le_of_ne (disk_norm y) hn)
    rw [← sheet_dist_cross _ _ (Ne.symm h)] at hl
    rw [sheet_dist] at hu
    linarith only [hl, hu, proj_dist_le b c x u, dist_triangle x.val u.val y.val]
  obtain ⟨vx, rfl⟩ := rim_of_norm hX
  obtain ⟨vy, rfl⟩ := rim_of_norm hY
  rw [sheet_rim b c vx, sheet_rim b c vy] at hu ⊢
  exact compare_sheet c q (rim vx) u (rim vy) (by simpa only [sheet_dist] using hu)

private theorem compare_double (q x u y : Double)
    (hu : dist x u + dist u y = dist x y) : compare q x u y := by
  obtain ⟨b, a, rfl⟩ := exists_sheet x
  obtain ⟨c, e, rfl⟩ := exists_sheet y
  obtain ⟨d, w, rfl⟩ := exists_sheet u
  by_cases h : b = c
  · subst c
    exact compare_same q b d a w e hu
  by_cases hd : b = d
  · subst d
    exact compare_diff q b c h a w e hu
  have hc : c = d := by cases b <;> cases c <;> cases d <;> simp_all
  subst d
  apply (compare_symm _ _ _ _).mpr
  apply compare_diff q c b (Ne.symm h) e w a
  simpa only [dist_comm (sheet c e), dist_comm (sheet c w) (sheet b a), add_comm] using hu

private theorem disk_travel (x y : Disk) (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ dist x.val y.val) :
    ∃ u : Disk, dist x.val u.val = s ∧ dist u.val y.val = dist x.val y.val - s := by
  by_cases h : dist x.val y.val = 0
  · have hs0 := le_antisymm (h ▸ hs') hs
    exact ⟨x, by simp [hs0], by simp [hs0]⟩
  have hp : 0 < dist x.val y.val := lt_of_le_of_ne dist_nonneg (Ne.symm h)
  let t := s / dist x.val y.val
  have ht := div_nonneg hs hp.le
  have ht' := (div_le_one hp).mpr hs'
  refine ⟨in_disk_line x y ht ht', ?_, ?_⟩
  · change dist x.val (AffineMap.lineMap x.val y.val t) = s
    rw [dist_left_lineMap, Real.norm_eq_abs, abs_of_nonneg ht, div_mul_cancel₀ _ h]
  · change dist (AffineMap.lineMap x.val y.val t) y.val = dist x.val y.val - s
    rw [dist_lineMap_right, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht'), sub_mul,
      one_mul, div_mul_cancel₀ _ h]

private theorem double_half_before (b c : Bool) (x y : Disk) (v : Circle)
    (hd : dist (sheet b x) (sheet c y) = dist x.val v.val + dist v.val y.val)
    (hv : dist v.val y.val ≤ dist x.val v.val) :
    ∃ m : Double, dist (sheet b x) m = dist (sheet b x) (sheet c y) / 2 ∧
      dist m (sheet c y) = dist (sheet b x) (sheet c y) / 2 := by
  let s := dist (sheet b x) (sheet c y) / 2
  have hs : 0 ≤ s := by unfold s; positivity
  have hs' : s ≤ dist x.val (rim v).val := by change s ≤ dist x.val v.val; unfold s; linarith only [hd, hv]
  obtain ⟨u, hu₁, hu₂⟩ := disk_travel x (rim v) s hs hs'
  have hm : dist (sheet b x) (sheet b u) = s := (sheet_dist b x u).trans hu₁
  have hu : dist (sheet b u) (sheet c y) ≤ s := by
    calc
      _ ≤ dist (sheet b u) (sheet b (rim v)) + dist (sheet b (rim v)) (sheet c y) :=
        dist_triangle _ _ _
      _ = s := by
        rw [sheet_dist, hu₂, sheet_rim b c, sheet_dist]
        change (dist x.val v.val - s) + dist v.val y.val = s
        dsimp [s]
        linarith only [hd]
  exact ⟨sheet b u, hm, le_antisymm hu (by
    have := dist_triangle (sheet b x) (sheet b u) (sheet c y)
    linarith only [this, hm, show 2 * s = dist (sheet b x) (sheet c y) by dsimp [s]; ring])⟩

private theorem double_mid (x y : Double) :
    ∃ m : Double, dist x m = dist x y / 2 ∧ dist m y = dist x y / 2 := by
  obtain ⟨b, a, rfl⟩ := exists_sheet x
  obtain ⟨c, e, rfl⟩ := exists_sheet y
  by_cases h : b = c
  · subst c
    obtain ⟨u, h₁, h₂⟩ := disk_travel a e (dist a.val e.val / 2)
      (by positivity) (by linarith [dist_nonneg (x := a.val) (y := e.val)])
    refine ⟨sheet b u, ?_, ?_⟩
    · simpa only [sheet_dist] using h₁
    · simp only [sheet_dist]
      linarith only [h₂]
  obtain ⟨v, hv⟩ := cross_min a.val e.val
  have hh := (sheet_dist_cross b c h a e).trans hv
  by_cases hd : dist v.val e.val ≤ dist a.val v.val
  · exact double_half_before b c a e v hh hd
  obtain ⟨m, h₁, h₂⟩ := double_half_before c b e a v
      (by rwa [dist_comm (sheet c e), dist_comm e.val, dist_comm v.val a.val, add_comm])
      (by rw [dist_comm v.val a.val, dist_comm e.val]; exact le_of_lt (lt_of_not_ge hd))
  exact ⟨m, by simpa only [dist_comm (sheet b a)] using h₂,
    by simpa only [dist_comm m (sheet c e), dist_comm (sheet b a)] using h₁⟩

private theorem double_mid_compare (q x u y : Double)
    (hu₁ : dist x u = dist x y / 2) (hu₂ : dist u y = dist x y / 2) :
    (dist x q ^ 2 + dist y q ^ 2) / 2 - dist x y ^ 2 / 4 ≤ dist u q ^ 2 := by
  by_cases h : dist x y = 0
  · have e : x = y := eq_of_dist_eq_zero h
    have f : x = u := eq_of_dist_eq_zero (by rw [hu₁, h]; ring)
    subst y
    subst u
    simp
  have hh := compare_double q x u y (by linarith only [hu₁, hu₂])
  unfold compare at hh
  rw [hu₁, hu₂] at hh
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (lt_of_le_of_ne dist_nonneg (Ne.symm h))
  nlinarith only [hh]

private abbrev Cylinder := WithLp 2 (Double × ℝ)

private theorem prod_sq (x y : Cylinder) :
    dist x y ^ 2 = dist x.fst y.fst ^ 2 + dist x.snd y.snd ^ 2 := by
  have h := WithLp.prod_dist_eq_add (p := 2) (by norm_num) x y
  norm_num [Real.rpow_natCast] at h
  rw [← Real.sqrt_eq_rpow] at h
  rw [h, Real.sq_sqrt (by positivity)]

private theorem cylinder_mid (x y : Cylinder) :
    ∃ m : Cylinder, dist x m = dist x y / 2 ∧ dist m y = dist x y / 2 := by
  obtain ⟨m, hm, hm'⟩ := double_mid x.fst y.fst
  let w := WithLp.toLp 2 (m, AffineMap.lineMap x.snd y.snd (1/2 : ℝ))
  refine ⟨w, ?_, ?_⟩
  · apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
    rw [prod_sq]
    change dist x.fst m ^ 2 + dist x.snd (AffineMap.lineMap x.snd y.snd (1/2 : ℝ)) ^ 2 = _
    rw [hm, dist_left_lineMap, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    simp only [div_pow, prod_sq x y]
    ring
  · apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
    rw [prod_sq]
    change dist m y.fst ^ 2 + dist (AffineMap.lineMap x.snd y.snd (1/2 : ℝ)) y.snd ^ 2 = _
    rw [hm', dist_lineMap_right, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1-1/2)]
    simp only [div_pow, prod_sq x y]
    ring

/-- Equality in the product midpoint distances forces midpoint distances
in both factors. -/
private theorem component_mids (x u y : Cylinder)
    (hm : dist x u = dist x y / 2) (hm' : dist u y = dist x y / 2) :
    (dist x.fst u.fst = dist x.fst y.fst / 2 ∧
      dist u.fst y.fst = dist x.fst y.fst / 2) ∧
    (dist x.snd u.snd = dist x.snd y.snd / 2 ∧
      dist u.snd y.snd = dist x.snd y.snd / 2) := by
  let a := dist x.fst u.fst
  let b := dist u.fst y.fst
  let c := dist x.snd u.snd
  let d := dist u.snd y.snd
  let A := dist x.fst y.fst
  let B := dist x.snd y.snd
  change (a = A/2 ∧ b = A/2) ∧ (c = B/2 ∧ d = B/2)
  have e₁ : a^2 + c^2 = (A^2+B^2)/4 := by
    have e := congrArg (fun v : ℝ => v^2) hm
    change dist x u ^ 2 = (dist x y / 2) ^ 2 at e
    simpa only [div_pow, prod_sq, show (2:ℝ)^2 = 4 by norm_num] using e
  have e₂ : b^2 + d^2 = (A^2+B^2)/4 := by
    have e := congrArg (fun v : ℝ => v^2) hm'
    change dist u y ^ 2 = (dist x y / 2) ^ 2 at e
    simpa only [div_pow, prod_sq, show (2:ℝ)^2 = 4 by norm_num] using e
  have hA : A^2 ≤ (a+b)^2 := pow_le_pow_left₀ dist_nonneg (dist_triangle _ _ _) 2
  have hB : B^2 ≤ (c+d)^2 := pow_le_pow_left₀ dist_nonneg (dist_triangle _ _ _) 2
  have hab : a=b := by
    apply sub_eq_zero.mp
    have hb : (a-b)^2 ≤ 0 := by nlinarith only [e₁, e₂, hA, hB, sq_nonneg (c-d)]
    exact sq_eq_zero_iff.mp (by linarith only [hb, sq_nonneg (a-b)] : (a-b)^2 = 0)
  have hcd : c=d := by
    apply sub_eq_zero.mp
    have hd : (c-d)^2 ≤ 0 := by nlinarith only [e₁, e₂, hA, hB, sq_nonneg (a-b)]
    exact sq_eq_zero_iff.mp (by linarith only [hd, sq_nonneg (c-d)] : (c-d)^2 = 0)
  have h₁ : A = a+b := (sq_eq_sq₀ (by dsimp [A]; positivity)
    (by dsimp [a,b]; positivity)).mp (by
       rw [← hab]
       rw [← hab] at hA
       rw [← hcd] at hB
       nlinarith only [e₁, hB, hA])
  have h₂ : B = c+d := (sq_eq_sq₀ (by dsimp [B]; positivity)
    (by dsimp [c,d]; positivity)).mp (by
       rw [← hcd]
       rw [← hab] at hA
       rw [← hcd] at hB
       nlinarith only [e₁, hA, hB])
  exact ⟨⟨by linarith only [h₁,hab], by linarith only [h₁,hab]⟩,
    ⟨by linarith only [h₂,hcd], by linarith only [h₂,hcd]⟩⟩

private theorem real_mid_compare (q x u y : ℝ)
    (hu₁ : dist x u = dist x y / 2) (hu₂ : dist u y = dist x y / 2) :
    (dist x q ^ 2 + dist y q ^ 2) / 2 - dist x y ^ 2 / 4 ≤ dist u q ^ 2 := by
  simp only [Real.dist_eq, sq_abs]
  have e₁ : (x-u)^2 = (x-y)^2/4 := by
    have e := congrArg (fun v : ℝ => v^2) hu₁
    change dist x u ^ 2 = (dist x y / 2) ^ 2 at e
    norm_num [Real.dist_eq, div_pow, sq_abs] at e
    exact e
  have e₂ : (u-y)^2 = (x-y)^2/4 := by
    have e := congrArg (fun v : ℝ => v^2) hu₂
    change dist u y ^ 2 = (dist x y / 2) ^ 2 at e
    norm_num [Real.dist_eq, div_pow, sq_abs] at e
    exact e
  have hm : (x + y - 2*u)^2 = 0 := by nlinarith only [e₁, e₂]
  have he : x+y-2*u = 0 := sq_eq_zero_iff.mp hm
  have hu : u = (x+y)/2 := by linarith only [he]
  rw [hu]
  nlinarith only

private theorem cylinder_mid_compare (q x u y : Cylinder)
    (hu₁ : dist x u = dist x y / 2) (hu₂ : dist u y = dist x y / 2) :
    (dist x q ^ 2 + dist y q ^ 2) / 2 - dist x y ^ 2 / 4 ≤ dist u q ^ 2 := by
  obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := component_mids x u y hu₁ hu₂
  simp only [prod_sq]
  linarith only [double_mid_compare q.fst x.fst u.fst y.fst h₁ h₂,
    real_mid_compare q.snd x.snd u.snd y.snd h₃ h₄]

private theorem disk_radial (v : Circle) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    ∃ u : Disk, u.val = a • v.val ∧ ‖u.val‖ = a ∧ dist u.val v.val = 1-a := by
  let u := in_disk_line ⟨0, by simp⟩ (rim v) ha.le ha'
  have he : u.val = a • v.val := by
    change AffineMap.lineMap (0:ℂ) v.val a = _
    simp [AffineMap.lineMap_apply_module]
  refine ⟨u, he, ?_, ?_⟩
  · rw [he, norm_smul, circle_norm, mul_one, Real.norm_eq_abs, abs_of_nonneg ha.le]
  · change dist (AffineMap.lineMap (0:ℂ) v.val a) v.val = _
    rw [dist_lineMap_right, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ha'), dist_comm 0,
      dist_eq_norm, sub_zero, circle_norm, mul_one]

private theorem radial_lb (u : Disk) (v : Circle) :
    1 - ‖u.val‖ ≤ dist u.val v.val := by
  have h := dist_triangle (0:ℂ) u.val v.val
  rw [dist_comm 0 v.val, dist_comm 0 u.val, dist_eq_norm, dist_eq_norm u.val 0,
    sub_zero, sub_zero, circle_norm] at h
  linarith only [h]

private theorem radial_cross (v : Circle) (u : Disk) {a : ℝ}
    (hu : ‖u.val‖ = a) (hv : dist u.val v.val = 1-a) :
    cross u.val u.val = 2 * (1-a) := by
  apply le_antisymm
  · have h := cross_le u.val u.val v
    rw [dist_comm v.val, hv] at h
    linarith only [h]
  obtain ⟨w, hw⟩ := cross_min u.val u.val
  rw [hw, dist_comm w.val]
  linarith only [hu, radial_lb u w]

private theorem radial_cross_unique (u w : Disk) (v : Circle) {a : ℝ}
    (ha : 0 < a) (hu : ‖u.val‖ = a) (hvec : u.val = a • v.val)
    (hw : cross u.val w.val = 1-a) : w = rim v := by
  obtain ⟨z, hz⟩ := cross_min u.val w.val
  have he : z.val = w.val := by
    apply eq_of_dist_eq_zero
    linarith only [hw, hz, radial_lb u z, hu, dist_nonneg (x := z.val) (y := w.val)]
  have hdist : dist u.val z.val = 1-a := by
    rw [he, dist_self, add_zero] at hz
    rw [he]
    exact hz.symm.trans hw
  have h₁ : dist (0:ℂ) u.val = a * dist (0:ℂ) z.val := by
    rw [dist_comm 0 u.val, dist_comm 0 z.val]
    simp only [dist_eq_norm, sub_zero, hu, circle_norm, mul_one]
  have h₂ : dist u.val z.val = (1-a) * dist (0:ℂ) z.val := by
    rw [dist_comm 0 z.val]
    simp only [dist_eq_norm z.val 0, sub_zero, circle_norm, mul_one, hdist]
  have hv := complex_between h₁ h₂
  rw [AffineMap.lineMap_apply_module, smul_zero, zero_add, hvec] at hv
  exact Subtype.ext (he.symm.trans (smul_right_injective (M := ℂ) ha.ne' hv.symm))

private theorem disk_forced_mid (u : Disk) (v : Circle) {a : ℝ}
    (ha : 0 < a) (hun : ‖u.val‖ = a) (hvec : u.val = a • v.val)
    (hv : dist u.val v.val = 1-a) (m : Double)
    (hm : dist (sheet false u) m = dist (sheet false u) (sheet true u)/2)
    (hm' : dist m (sheet true u) = dist (sheet false u) (sheet true u)/2) :
    m = sheet false (rim v) := by
  rw [sheet_dist_cross _ _ (by decide), radial_cross v u hun hv] at hm hm'
  obtain ⟨b, w, rfl⟩ := exists_sheet m
  cases b
  · have h := radial_cross_unique u w v ha hun hvec (by
      rw [sheet_dist_cross _ _ (by decide : false ≠ true), cross_comm w.val u.val] at hm'
      linarith only [hm'])
    rw [h]
  · have h := radial_cross_unique u w v ha hun hvec (by
      rw [sheet_dist_cross _ _ (by decide : false ≠ true)] at hm
      linarith only [hm])
    rw [h, sheet_rim true false v]

private def base : Circle := ⟨1, by simp⟩

/-- The two lifts of a radial projection lie strictly closer to the base point
than the point where their connecting segment crosses the rim. -/
private theorem planar_witness (s : ℝ) (hs : 0 < s) (hs' : s ≤ 1) :
    ∃ (v : Circle) (u : Disk) (a : ℝ), 0 < a ∧ ‖u.val‖ = a ∧ u.val = a • v.val ∧
      dist u.val v.val = 1-a ∧ dist v.val base.val ^ 2 = s^2 ∧ dist u.val base.val ^ 2 < s^2 := by
  let a := 1-s^2/2
  have ha : 0 < a := by dsimp [a]; nlinarith [mul_nonneg hs.le (sub_nonneg.mpr hs')]
  have ha' : a < 1 := by dsimp [a]; nlinarith [mul_pos hs hs]
  have hn : 0 ≤ 1-a^2 := by nlinarith [mul_nonneg ha.le (sub_nonneg.mpr ha'.le)]
  let z : ℂ := ⟨a, Real.sqrt (1-a^2)⟩
  have hz : ‖z‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp
    rw [Complex.sq_norm, Complex.normSq_apply]
    change a*a + Real.sqrt (1-a^2)*Real.sqrt (1-a^2) = (1:ℝ)^2
    rw [Real.mul_self_sqrt hn]
    ring
  let v : Circle := ⟨z, by simpa only [Metric.mem_sphere, dist_eq_norm, sub_zero] using hz⟩
  obtain ⟨u, hu, hun, hud⟩ := disk_radial v ha ha'.le
  refine ⟨v,u,a,ha,hun,hu,hud,?_,?_⟩
  · change dist z (1:ℂ)^2 = s^2
    rw [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply]
    change (a-1)*(a-1) + (Real.sqrt (1-a^2)-0)*(Real.sqrt (1-a^2)-0) = s^2
    simp only [sub_zero, ← sq, Real.sq_sqrt hn]
    dsimp [a]
    ring
  · rw [hu]
    change dist (a • z) (1:ℂ)^2 < s^2
    rw [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      Complex.smul_re, Complex.smul_im, smul_eq_mul]
    change (a*a-1)*(a*a-1) + (a*Real.sqrt (1-a^2)-0)*(a*Real.sqrt (1-a^2)-0) < s^2
    simp only [sub_zero, ← sq, mul_pow, Real.sq_sqrt hn]
    have hpos : 0 < (1-a)^2 := sq_pos_of_pos (sub_pos.mpr ha')
    have e : s^2 = 2 * (1-a) := by dsimp [a]; ring
    nlinarith only [hpos, e]

open OMA.S_mo_380483

private theorem cylinder_cbb : AlexandrovAtLeast 0 Cylinder where
  complete := inferInstance
  midpoint := cylinder_mid
  lowerComparison q x y m h₁ h₂ := by
    simpa [MidpointComparison] using cylinder_mid_compare q x m y h₁ h₂

private def cylinderBase : Cylinder := WithLp.toLp 2 (sheet false (rim base), 0)

/-- Choose the common height so the endpoints lie inside the prescribed ball
and their forced midpoint lies strictly outside it. -/
private theorem counterexample (r : ℝ) (hr : 0 < r) :
    ¬ GeodesicallyConvex (Metric.ball cylinderBase r) := by
  let s := min r 1
  have hs := lt_min hr (zero_lt_one : (0:ℝ) < 1)
  have hs' : s ≤ 1 := min_le_right _ _
  have hsr : s ≤ r := min_le_left _ _
  obtain ⟨v, u, a, ha, hun, hu, huv, hva, hua⟩ := planar_witness s hs hs'
  let δ := (s^2 - dist u.val base.val ^ 2) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith only [hua]
  have hn : 0 ≤ r^2 - s^2 := sub_nonneg.mpr (pow_le_pow_left₀ hs.le hsr 2)
  let h := Real.sqrt (r^2 - s^2 + δ)
  have hh : h^2 = r^2 - s^2 + δ := Real.sq_sqrt (add_nonneg hn hδ.le)
  let x : Cylinder := WithLp.toLp 2 (sheet false u, h)
  let y : Cylinder := WithLp.toLp 2 (sheet true u, h)
  let z : Cylinder := WithLp.toLp 2 (sheet false (rim v), h)
  have hx : x ∈ Metric.ball cylinderBase r := by
    apply (sq_lt_sq₀ dist_nonneg hr.le).mp
    rw [prod_sq]
    change dist (sheet false u) (sheet false (rim base)) ^ 2 + dist h 0 ^ 2 < r^2
    rw [sheet_dist, Real.dist_eq, sub_zero, sq_abs, hh]
    change dist u.val base.val ^ 2 + (r^2 - s^2 + δ) < r^2
    dsimp [δ]
    linarith only [hua]
  have hy : y ∈ Metric.ball cylinderBase r := by
    apply (sq_lt_sq₀ dist_nonneg hr.le).mp
    rw [prod_sq]
    change dist (sheet true u) (sheet false (rim base)) ^ 2 + dist h 0 ^ 2 < r^2
    rw [sheet_rim false true base, sheet_dist, Real.dist_eq, sub_zero, sq_abs, hh]
    change dist u.val base.val ^ 2 + (r^2 - s^2 + δ) < r^2
    dsimp [δ]
    linarith only [hua]
  have hz : z ∉ Metric.ball cylinderBase r := by
    have he : r^2 < dist z cylinderBase ^ 2 := by
      rw [prod_sq]
      change r^2 < dist (sheet false (rim v)) (sheet false (rim base)) ^ 2 + dist h 0 ^ 2
      rw [sheet_dist, Real.dist_eq, sub_zero, sq_abs, hh]
      change r^2 < dist v.val base.val ^ 2 + (r^2 - s^2 + δ)
      linarith only [hva, hδ]
    exact not_lt_of_ge ((sq_lt_sq₀ hr.le dist_nonneg).mp he).le
  intro hconv
  obtain ⟨γ, h₀, h₁, hγ, hmem⟩ := hconv x hx y hy
  let t : Set.Icc (0:ℝ) 1 := ⟨1/2, by constructor <;> norm_num⟩
  let m := γ t
  have hm₁ : dist x m = dist x y / 2 := by
    calc
      dist x m = dist (γ ⟨0, by simp⟩) (γ t) := by rw [h₀]
      _ = _ := by
        rw [hγ]
        change |0 - (1/2 : ℝ)| * dist x y = dist x y / 2
        norm_num
        ring
  have hm₂ : dist m y = dist x y / 2 := by
    calc
      dist m y = dist (γ t) (γ ⟨1, by simp⟩) := by rw [h₁]
      _ = _ := by
        rw [hγ]
        change |(1/2 : ℝ) - 1| * dist x y = dist x y / 2
        norm_num
        ring
  obtain ⟨⟨hm₃, hm₄⟩, ⟨hm₅, _⟩⟩ := component_mids x m y hm₁ hm₂
  have hf : m.fst = z.fst := disk_forced_mid u v ha hun hu huv m.fst hm₃ hm₄
  have hh' : m.snd = z.snd := by
    have e : dist h m.snd = 0 := by simpa [x,y] using hm₅
    exact (eq_of_dist_eq_zero e).symm
  have e : m = z := WithLp.ofLp_injective 2 (Prod.ext hf hh')
  exact hz (e ▸ hmem t)

private theorem cylinder_cbb_lift : AlexandrovAtLeast 0 (ULift Cylinder) where
  complete := inferInstance
  midpoint x y := by
    obtain ⟨m, hx, hy⟩ := cylinder_mid x.down y.down
    exact ⟨ULift.up m, hx, hy⟩
  lowerComparison q x y m hx hy :=
    cylinder_cbb.lowerComparison q.down x.down y.down m.down hx hy

private theorem convex_of_lift (r : ℝ)
    (h : GeodesicallyConvex (Metric.ball (ULift.up cylinderBase) r)) :
    GeodesicallyConvex (Metric.ball cylinderBase r) := by
  intro x hx y hy
  obtain ⟨γ, h₀, h₁, hγ, hmem⟩ := h (ULift.up x) hx (ULift.up y) hy
  exact ⟨fun t => (γ t).down, congrArg ULift.down h₀, congrArg ULift.down h₁, hγ, hmem⟩

end Mo380483Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_380483.main) := by
  intro h
  obtain ⟨r, hr, hc⟩ :=
    h 0 (ULift Mo380483Proof.Cylinder) Mo380483Proof.cylinder_cbb_lift
      (ULift.up Mo380483Proof.cylinderBase)
  exact Mo380483Proof.counterexample r hr (Mo380483Proof.convex_of_lift r hc)
