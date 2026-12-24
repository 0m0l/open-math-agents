import OMAReductions.R_oeis_a048820_R1_H3_R1

open Set OMA.S_oeis_a048820

private lemma minkowski_R {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    f (1 / (2 - x)) = (1 + f x) / 2 := by
  have h1x_mem : 1 - x ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hstep1 : f ((1 - x) / (1 + (1 - x))) = f (1 - x) / 2 := hf.2.2.2.2 (1 - x) h1x_mem
  have hstep2 : f (1 - x) = 1 - f x := hf.2.2.2.1 x ⟨hx0, hx1⟩
  have hpos : 0 < 2 - x := by linarith
  have hfrac_mem : (1 - x) / (2 - x) ∈ Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (by linarith) hpos.le, ?_⟩
    rw [div_le_one hpos]
    linarith
  have hcompl : 1 - (1 - x) / (2 - x) = 1 / (2 - x) := by
    field_simp
    ring
  have hstep3 : f (1 - (1 - x) / (2 - x)) = 1 - f ((1 - x) / (2 - x)) :=
    hf.2.2.2.1 ((1 - x) / (2 - x)) hfrac_mem
  rw [hcompl] at hstep3
  have h2x : 1 + (1 - x) = 2 - x := by ring
  rw [h2x, hstep2] at hstep1
  linarith

theorem OMA.solution : OMA.R_oeis_a048820_R1_H3_R1.H2 := by
  intro f hf s hs hfs
  have hs0 : 0 < s := hs.1
  have hs1 : s < 1 := hs.2
  have hd_pos : 0 < 12 - 5 * s := by linarith
  have hmem : (5 - 2 * s) / (12 - 5 * s) ∈ Ioo (5 / 12 : ℝ) (3 / 7) := by
    refine ⟨?_, ?_⟩
    · rw [div_lt_div_iff₀ (by norm_num) hd_pos]; linarith
    · rw [div_lt_div_iff₀ hd_pos (by norm_num)]; linarith
  refine ⟨hmem, ?_⟩
  have hx1_pos : 0 < 2 - s := by linarith
  have hx1_mem : 1 / (2 - s) ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hx1_pos).mpr (by linarith)⟩
  have hfx1 : f (1 / (2 - s)) = (8 - 2 * s) / (12 - 5 * s) := by
    rw [minkowski_R hf hs0.le hs1.le, hfs, one_add_div hd_pos.ne', div_div,
      div_eq_div_iff (by positivity) hd_pos.ne']
    ring
  have hx2_pos : 0 < 3 - s := by linarith
  have hx2_eq : (1 / (2 - s)) / (1 + 1 / (2 - s)) = 1 / (3 - s) := by
    rw [one_add_div hx1_pos.ne', div_div_div_cancel_right₀ hx1_pos.ne']
    congr 1; ring
  have hx2_mem : 1 / (3 - s) ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hx2_pos).mpr (by linarith)⟩
  have hfx2 : f (1 / (3 - s)) = (4 - s) / (12 - 5 * s) := by
    have h := hf.2.2.2.2 (1 / (2 - s)) hx1_mem
    rw [hx2_eq, hfx1] at h
    rw [h, div_div, div_eq_div_iff (by positivity) hd_pos.ne']
    ring
  have hx3_pos : 0 < 5 - 2 * s := by linarith
  have hx3_eq : 1 / (2 - 1 / (3 - s)) = (3 - s) / (5 - 2 * s) := by
    rw [sub_div' hx2_pos.ne', one_div_div]
    congr 1; ring
  have hx3_mem : (3 - s) / (5 - 2 * s) ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hx3_pos).mpr (by linarith)⟩
  have hfx3 : f ((3 - s) / (5 - 2 * s)) = (8 - 3 * s) / (12 - 5 * s) := by
    have h := minkowski_R hf hx2_mem.1 hx2_mem.2
    rw [hx3_eq, hfx2] at h
    rw [h, one_add_div hd_pos.ne', div_div, div_eq_div_iff (by positivity) hd_pos.ne']
    ring
  have hx4_pos : 0 < 7 - 3 * s := by linarith
  have hx4_eq : 1 / (2 - (3 - s) / (5 - 2 * s)) = (5 - 2 * s) / (7 - 3 * s) := by
    rw [sub_div' hx3_pos.ne', one_div_div]
    congr 1; ring
  have hx4_mem : (5 - 2 * s) / (7 - 3 * s) ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hx4_pos).mpr (by linarith)⟩
  have hfx4 : f ((5 - 2 * s) / (7 - 3 * s)) = (10 - 4 * s) / (12 - 5 * s) := by
    have h := minkowski_R hf hx3_mem.1 hx3_mem.2
    rw [hx4_eq, hfx3] at h
    rw [h, one_add_div hd_pos.ne', div_div, div_eq_div_iff (by positivity) hd_pos.ne']
    ring
  have hx5_eq : ((5 - 2 * s) / (7 - 3 * s)) / (1 + (5 - 2 * s) / (7 - 3 * s)) =
      (5 - 2 * s) / (12 - 5 * s) := by
    rw [one_add_div hx4_pos.ne', div_div_div_cancel_right₀ hx4_pos.ne']
    congr 1; ring
  have h5 := hf.2.2.2.2 ((5 - 2 * s) / (7 - 3 * s)) hx4_mem
  rw [hx5_eq, hfx4] at h5
  rw [h5, div_div, div_eq_div_iff (by positivity) hd_pos.ne']
  ring
