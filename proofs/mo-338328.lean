import OMAStatements.S_mo_338328

private theorem argument_irrationality (q : ℚ) (hq : q ≠ 0) {x : ℝ} (hx : x ≠ 0) :
    (Irrational ((q : ℝ) * x) ↔ Irrational x) ∧
    (Irrational ((q : ℝ) * x / (1 - x)) ↔ Irrational x) ∧
    (Irrational ((q : ℝ) * x / (1 + x)) ↔ Irrational x) := by
  refine ⟨by simp [hq], ?_, ?_⟩
  · rw [← div_div_eq_mul_div, ← div_sub_one hx, one_div,
      irrational_ratCast_div_iff, and_iff_right hq]
    simpa only [Rat.cast_one] using
      (irrational_sub_ratCast_iff (q := 1)).trans (irrational_inv_iff (x := x))
  · rw [← div_div_eq_mul_div, ← div_add_one hx, one_div,
      irrational_ratCast_div_iff, and_iff_right hq]
    simpa only [Rat.cast_one] using
      (irrational_add_ratCast_iff (q := 1)).trans (irrational_inv_iff (x := x))

open Filter Set
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_338328.main := by
  classical
  let f (x : ℝ) : ℝ := if Irrational x then 1 else 0
  refine ⟨(5 / 4 : ℝ), f, f, by norm_num, by norm_num, ⟨fun _ _ => rfl, ?_⟩, ?_⟩
  · intro x hx
    have hq : (5 / 4 : ℚ) ≠ 0 := by norm_num
    obtain ⟨h₁, h₂, h₃⟩ := argument_irrationality (5 / 4) hq hx.1.ne'
    simp only [Rat.cast_div, Rat.cast_ofNat] at h₁ h₂ h₃
    simp only [f, h₁, h₂, h₃]
    ring
  · rintro ⟨L, hL⟩
    obtain ⟨δ, hδ, hclose⟩ :=
      Metric.tendsto_nhdsWithin_nhds.mp hL (1 / 3) (by norm_num)
    have close {x : ℝ} (hx : 0 < x) (hxd : x < δ) : |f x - L| < 1 / 3 := by
      simpa only [Real.dist_eq] using
        hclose (show x ∈ Ioi (0 : ℝ) from hx)
          (by simpa only [Real.dist_eq, sub_zero, abs_of_pos hx] using hxd)
    obtain ⟨q, hq₀, hqδ⟩ := exists_rat_btwn hδ
    obtain ⟨y, hy, hy₀, hyδ⟩ := exists_irrational_btwn hδ
    have h₀ : |0 - L| < 1 / 3 := by
      simpa only [f, if_neg (Rat.not_irrational q)] using close hq₀ hqδ
    have h₁ : |1 - L| < 1 / 3 := by
      simpa only [f, if_pos hy] using close hy₀ hyδ
    linarith [(abs_lt.mp h₀).1, (abs_lt.mp h₁).2]
