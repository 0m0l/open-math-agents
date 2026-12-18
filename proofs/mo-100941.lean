import OMAStatements.S_mo_100941
open OMA.S_mo_100941
open Set MeasureTheory Real

namespace TwoSquares

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def pt (x y : ℝ) : Plane := WithLp.toLp 2 ![x, y]

@[simp] lemma pt_zero (x y : ℝ) : (pt x y).ofLp 0 = x := rfl
@[simp] lemma pt_one (x y : ℝ) : (pt x y).ofLp 1 = y := rfl

lemma pt_eta (z : Plane) : pt (z.ofLp 0) (z.ofLp 1) = z := by
  change WithLp.toLp 2 ![z.ofLp 0, z.ofLp 1] = WithLp.toLp 2 z.ofLp
  congr 1
  funext i
  fin_cases i <;> rfl

lemma dist_plane (z w : Plane) :
    dist z w = √((z.ofLp 0 - w.ofLp 0)^2 + (z.ofLp 1 - w.ofLp 1)^2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

lemma iso_h (y : ℝ) : Isometry (fun x : ℝ => pt x y) := by
  apply Isometry.of_dist_eq
  intro x t
  simp [dist_plane, Real.dist_eq, Real.sqrt_sq_eq_abs]

lemma iso_v (x : ℝ) : Isometry (pt x) := by
  apply Isometry.of_dist_eq
  intro y t
  simp [dist_plane, Real.dist_eq, Real.sqrt_sq_eq_abs]

def horiz (y a b : ℝ) : Set Plane := (fun x => pt x y) '' Icc a b

def vert (x a b : ℝ) : Set Plane := pt x '' Icc a b

@[simp] lemma mem_horiz (z : Plane) (y a b : ℝ) :
    z ∈ horiz y a b ↔ z.ofLp 1 = y ∧ a ≤ z.ofLp 0 ∧ z.ofLp 0 ≤ b := by
  constructor
  · rintro ⟨t, ⟨ha, hb⟩, rfl⟩
    exact ⟨rfl, ha, hb⟩
  · rintro ⟨hy, ha, hb⟩
    exact ⟨z.ofLp 0, ⟨ha, hb⟩, hy ▸ pt_eta z⟩

@[simp] lemma mem_vert (z : Plane) (x a b : ℝ) :
    z ∈ vert x a b ↔ z.ofLp 0 = x ∧ a ≤ z.ofLp 1 ∧ z.ofLp 1 ≤ b := by
  constructor
  · rintro ⟨t, ⟨ha, hb⟩, rfl⟩
    exact ⟨rfl, ha, hb⟩
  · rintro ⟨hx, ha, hb⟩
    exact ⟨z.ofLp 1, ⟨ha, hb⟩, hx ▸ pt_eta z⟩

def frame : Set Plane :=
  horiz 0 0 102 ∪ vert 0 0 2 ∪ vert 2 0 2 ∪ vert 100 0 2 ∪ vert 102 0 2 ∪
    horiz 2 0 2 ∪ horiz 2 100 102

lemma connected_h (y a b : ℝ) (h : a ≤ b) : IsConnected (horiz y a b) :=
  (isConnected_Icc h).image _ (iso_h y).continuous.continuousOn

lemma connected_v (x a b : ℝ) (h : a ≤ b) : IsConnected (vert x a b) :=
  (isConnected_Icc h).image _ (iso_v x).continuous.continuousOn

lemma frame_connected : IsConnected frame := by
  unfold frame
  refine IsConnected.union ⟨pt 100 2, ?_, ?_⟩
    (IsConnected.union ⟨pt 0 2, ?_, ?_⟩
      (IsConnected.union ⟨pt 102 0, ?_, ?_⟩
        (IsConnected.union ⟨pt 100 0, ?_, ?_⟩
          (IsConnected.union ⟨pt 2 0, ?_, ?_⟩
            (IsConnected.union ⟨pt 0 0, ?_, ?_⟩
              (connected_h _ _ _ (by norm_num)) (connected_v _ _ _ (by norm_num)))
            (connected_v _ _ _ (by norm_num)))
          (connected_v _ _ _ (by norm_num)))
        (connected_v _ _ _ (by norm_num)))
      (connected_h _ _ _ (by norm_num)))
    (connected_h _ _ _ (by norm_num)) <;> norm_num

lemma len_h (y a b : ℝ) : μH[1] (horiz y a b) = ENNReal.ofReal (b - a) := by
  rw [horiz, (iso_h y).hausdorffMeasure_image (Or.inl zero_le_one),
    hausdorffMeasure_real, Real.volume_Icc]

lemma len_v (x a b : ℝ) : μH[1] (vert x a b) = ENNReal.ofReal (b - a) := by
  rw [vert, (iso_v x).hausdorffMeasure_image (Or.inl zero_le_one),
    hausdorffMeasure_real, Real.volume_Icc]

lemma frame_length : μH[1] frame ≤ ENNReal.ofReal 114 := by
  let m := (μH[1] : Measure Plane)
  change m frame ≤ _
  unfold frame
  calc
    _ ≤ m (horiz 0 0 102) + m (vert 0 0 2) + m (vert 2 0 2) +
        m (vert 100 0 2) + m (vert 102 0 2) + m (horiz 2 0 2) +
        m (horiz 2 100 102) := by
      apply (measure_union_le _ _).trans
      gcongr
      apply (measure_union_le _ _).trans
      gcongr
      apply (measure_union_le _ _).trans
      gcongr
      apply (measure_union_le _ _).trans
      gcongr
      apply (measure_union_le _ _).trans
      gcongr
      exact measure_union_le _ _
    _ = _ := by
      dsimp [m]
      simp only [len_h, len_v]
      norm_num

lemma frame_box {z : Plane} (hz : z ∈ frame) :
    z.ofLp 0 ∈ Icc (0 : ℝ) 102 ∧ z.ofLp 1 ∈ Icc (0 : ℝ) 2 := by
  simp only [frame, mem_union, mem_horiz, mem_vert] at hz
  rcases hz with (((((h | h) | h) | h) | h) | h) | h <;>
    rcases h with ⟨h, hl, hu⟩ <;> constructor <;> constructor <;> linarith

lemma outside_line {K : Set Plane} {f : ℝ → Plane} (hf : Isometry f)
    (hK : range f ⊆ Kᶜ) (t : ℝ) : f t ∉ inside K := by
  intro hi
  have hs : range f ⊆ connectedComponentIn Kᶜ (f t) :=
    (isConnected_range hf.continuous).isPreconnected.subset_connectedComponentIn
      (mem_range_self t) hK
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (f 0)).mp (hi.2.subset hs)
  have hh := hr (mem_range_self (r + 1))
  rw [Metric.mem_closedBall, hf.dist_eq, Real.dist_eq, sub_zero] at hh
  have := le_abs_self (r + 1)
  linarith

lemma inside_box {z : Plane} (hz : z ∈ inside frame) :
    z.ofLp 0 ∈ Icc (0 : ℝ) 102 ∧ z.ofLp 1 ∈ Icc (0 : ℝ) 2 := by
  constructor
  · by_contra hn
    have hh : range (pt (z.ofLp 0)) ⊆ frameᶜ := by
      rintro _ ⟨t, rfl⟩ ht
      exact hn (by simpa using (frame_box ht).1)
    exact outside_line (iso_v _) hh (z.ofLp 1) (by simpa only [pt_eta] using hz)
  · by_contra hn
    have hh : range (fun t => pt t (z.ofLp 1)) ⊆ frameᶜ := by
      rintro _ ⟨t, rfl⟩ ht
      exact hn (by simpa using (frame_box ht).2)
    exact outside_line (iso_h _) hh (z.ofLp 0) (by simpa only [pt_eta] using hz)

def wallDistance (a : ℝ) (z : Plane) : ℝ :=
  max |z.ofLp 0 - a| |z.ofLp 1 - 1|

lemma wall_cont (a : ℝ) : Continuous (wallDistance a) := by
  exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.sub
    continuous_const).abs).max
    (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.sub continuous_const).abs)

lemma wall_mem (a : ℝ) (ha : a = 1 ∨ a = 101) {z : Plane}
    (hz : wallDistance a z = 1) : z ∈ frame := by
  unfold wallDistance at hz
  have h0 := abs_le.mp ((le_max_left _ _).trans_eq hz)
  have h1 := abs_le.mp ((le_max_right _ _).trans_eq hz)
  have hd : z.ofLp 0 = a - 1 ∨ z.ofLp 0 = a + 1 ∨ z.ofLp 1 = 0 ∨ z.ofLp 1 = 2 := by
    rcases max_cases |z.ofLp 0 - a| |z.ofLp 1 - 1| with ⟨he, _⟩ | ⟨he, _⟩
    · rw [he, abs_eq (by norm_num : (0 : ℝ) ≤ 1)] at hz
      rcases hz with h | h
      · exact Or.inr (Or.inl (by linarith))
      · exact Or.inl (by linarith)
    · rw [he, abs_eq (by norm_num : (0 : ℝ) ≤ 1)] at hz
      rcases hz with h | h
      · exact Or.inr (Or.inr (Or.inr (by linarith)))
      · exact Or.inr (Or.inr (Or.inl (by linarith)))
  simp only [frame, mem_union, mem_horiz, mem_vert]
  obtain ⟨hx0, hx1⟩ := h0
  obtain ⟨hy0, hy1⟩ := h1
  rcases ha with rfl | rfl <;> rcases hd with hd | hd | hd | hd
  · left; left; left; left; left; right
    exact ⟨by linarith, by linarith, by linarith⟩
  · left; left; left; left; right
    exact ⟨by linarith, by linarith, by linarith⟩
  · left; left; left; left; left; left
    exact ⟨hd, by linarith, by linarith⟩
  · left; right
    exact ⟨hd, by linarith, by linarith⟩
  · left; left; left; right
    exact ⟨by linarith, by linarith, by linarith⟩
  · left; left; right
    exact ⟨by linarith, by linarith, by linarith⟩
  · left; left; left; left; left; left
    exact ⟨hd, by linarith, by linarith⟩
  · right
    exact ⟨hd, by linarith, by linarith⟩

lemma dist_pt_le (z : Plane) (a b : ℝ) :
    dist z (pt a b) ≤ |z.ofLp 0 - a| + |z.ofLp 1 - b| := by
  rw [dist_plane, pt_zero, pt_one]
  conv_rhs => rw [← Real.sqrt_sq (add_nonneg (abs_nonneg _) (abs_nonneg _))]
  apply Real.sqrt_le_sqrt
  rw [← sq_abs (z.ofLp 0 - a), ← sq_abs (z.ofLp 1 - b)]
  nlinarith [mul_nonneg (abs_nonneg (z.ofLp 0 - a)) (abs_nonneg (z.ofLp 1 - b))]

lemma center_inside (a : ℝ) (ha : a = 1 ∨ a = 101) : pt a 1 ∈ inside frame := by
  have hn : pt a 1 ∈ frameᶜ := by
    rcases ha with rfl | rfl <;> norm_num [frame]
  refine ⟨hn, (Metric.isBounded_iff_subset_closedBall (pt a 1)).mpr ⟨2, ?_⟩⟩
  intro z hz
  have hlt : wallDistance a z < 1 := by
    by_contra! hge
    have hc : pt a 1 ∈ connectedComponentIn frameᶜ (pt a 1) :=
      mem_connectedComponentIn hn
    have he : (1 : ℝ) ∈ Icc (wallDistance a (pt a 1)) (wallDistance a z) := by
      exact ⟨by simp [wallDistance], hge⟩
    obtain ⟨w, hw, hwa⟩ := isPreconnected_connectedComponentIn.intermediate_value
      hc hz (wall_cont a).continuousOn he
    exact (connectedComponentIn_subset _ _ hw) (wall_mem a ha hwa)
  have h0 := (le_max_left |z.ofLp 0 - a| |z.ofLp 1 - 1|).trans_lt hlt
  have h1 := (le_max_right |z.ofLp 0 - a| |z.ofLp 1 - 1|).trans_lt hlt
  exact Metric.mem_closedBall.mpr ((dist_pt_le z a 1).trans (by linarith))

lemma outer_ge : 50 ≤ outRadius (inside frame) := by
  unfold outRadius
  apply le_csInf
  · refine ⟨104, pt 0 0, ?_⟩
    intro z hz
    obtain ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩ := inside_box hz
    apply Metric.mem_closedBall.mpr
    apply (dist_pt_le z 0 0).trans
    simp only [sub_zero, abs_of_nonneg hx0, abs_of_nonneg hy0]
    linarith
  · rintro r ⟨c, hc⟩
    have h1 := Metric.mem_closedBall.mp (hc (center_inside 1 (Or.inl rfl)))
    have h2 := Metric.mem_closedBall.mp (hc (center_inside 101 (Or.inr rfl)))
    have ht := dist_triangle (pt 1 1) c (pt 101 1)
    rw [dist_comm c (pt 101 1)] at ht
    have he : dist (pt 1 1) (pt 101 1) = 100 := by
      rw [(iso_h 1).dist_eq]
      norm_num [Real.dist_eq]
    linarith

lemma inner_le : inRadius (inside frame) ≤ 3 := by
  unfold inRadius
  apply csSup_le
  · exact ⟨0, pt 0 0, by simp⟩
  · rintro r ⟨c, hc⟩
    by_contra! hr
    have hcr : c ∈ inside frame := hc (Metric.mem_ball_self (by linarith))
    let z := pt (c.ofLp 0) (c.ofLp 1 + 3)
    have hdist : dist z c = 3 := by
      conv_lhs => rw [← pt_eta c]
      change dist (pt (c.ofLp 0) (c.ofLp 1 + 3)) (pt (c.ofLp 0) (c.ofLp 1)) = 3
      rw [(iso_v (c.ofLp 0)).dist_eq]
      have h : c.ofLp 1 + 3 - c.ofLp 1 = 3 := by ring
      norm_num [Real.dist_eq, h]
    have hz : z ∈ inside frame := hc (Metric.mem_ball.mpr (hdist.trans_lt hr))
    have ht := (inside_box hz).2.2
    have ht' := (inside_box hcr).2.1
    change c.ofLp 1 + 3 ≤ 2 at ht
    linarith

end TwoSquares

open TwoSquares
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_100941.main) := by
  intro h
  have hf : μH[1] frame < ⊤ := frame_length.trans_lt ENNReal.ofReal_lt_top
  have hi := h frame frame_connected hf ⟨pt 1 1, center_inside 1 (Or.inl rfl)⟩
  have hl := ENNReal.toReal_le_of_le_ofReal (by norm_num) frame_length
  have hs : (μH[1] frame).toReal ^ 2 ≤ (114 : ℝ)^2 := by gcongr
  have ha : 0 ≤ 4 * π * (volume (inside frame)).toReal := by positivity
  have hd : 47 ≤ outRadius (inside frame) - inRadius (inside frame) := by
    linarith [outer_ge, inner_le]
  have hp : (3 : ℝ) * 47 ≤ π * (outRadius (inside frame) - inRadius (inside frame)) :=
    mul_le_mul (le_of_lt Real.pi_gt_three) hd (by norm_num) Real.pi_pos.le
  have hlower : ((3 : ℝ) * 47)^2 ≤ π^2 * (outRadius (inside frame) - inRadius (inside frame))^2 := by
    rw [← mul_pow]
    gcongr
  linarith
