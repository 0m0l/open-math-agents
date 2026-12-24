import OMAStatements.S_arxiv_2609_21794

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_21794.main := by
  intro f t hc hconc ht0 ht1 hf0 hf1
  have hint : ∀ a b : ℝ, IntervalIntegrable f MeasureTheory.volume a b :=
    fun a b => hc.intervalIntegrable a b
  have h1t : (0 : ℝ) < 1 - t := by linarith
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 t) (hint t 1)]
  have hl : ∫ x in (0 : ℝ)..t, x * (f t / t) ≤ ∫ x in (0 : ℝ)..t, f x := by
    apply intervalIntegral.integral_mono_on ht0.le
      ((continuous_id.mul continuous_const).intervalIntegrable _ _) (hint 0 t)
    intro x hx
    have hxt : 0 ≤ x / t := div_nonneg hx.1 ht0.le
    have hxt1 : 0 ≤ 1 - x / t := by
      rw [sub_nonneg, div_le_one ht0]; exact hx.2
    have := hconc.2 (x := 0) (y := t) ⟨le_rfl, zero_le_one⟩ ⟨ht0.le, ht1.le⟩ hxt1 hxt
      (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add] at this
    rw [div_mul_cancel₀ x ht0.ne'] at this
    have e : x * (f t / t) = x / t * f t := by ring
    show x * (f t / t) ≤ f x
    rw [e]
    nlinarith [mul_nonneg hxt1 hf0]
  have hr : ∫ x in t..1, (1 - x) * (f t / (1 - t)) ≤ ∫ x in t..1, f x := by
    apply intervalIntegral.integral_mono_on ht1.le
      (((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable _ _)
      (hint t 1)
    intro x hx
    have ha : 0 ≤ (1 - x) / (1 - t) := div_nonneg (by linarith [hx.2]) h1t.le
    have hb : 0 ≤ (x - t) / (1 - t) := div_nonneg (by linarith [hx.1]) h1t.le
    have hab : (1 - x) / (1 - t) + (x - t) / (1 - t) = 1 := by
      field_simp; ring
    have := hconc.2 (x := t) (y := 1) ⟨ht0.le, ht1.le⟩ ⟨zero_le_one, le_rfl⟩ ha hb hab
    simp only [smul_eq_mul, mul_one] at this
    have hpt : (1 - x) / (1 - t) * t + (x - t) / (1 - t) = x := by
      field_simp; ring
    rw [hpt] at this
    have e : (1 - x) * (f t / (1 - t)) = (1 - x) / (1 - t) * f t := by ring
    show (1 - x) * (f t / (1 - t)) ≤ f x
    rw [e]
    nlinarith [mul_nonneg hb hf1]
  have el : ∫ x in (0 : ℝ)..t, x * (f t / t) = t * f t / 2 := by
    rw [intervalIntegral.integral_mul_const, integral_id]
    field_simp
    ring
  have er : ∫ x in t..1, (1 - x) * (f t / (1 - t)) = (1 - t) * f t / 2 := by
    have hs : ∫ x in t..1, (1 - x) = ∫ x in (1 - 1 : ℝ)..(1 - t), x :=
      intervalIntegral.integral_comp_sub_left (fun x => x) 1
    rw [intervalIntegral.integral_mul_const, hs, integral_id]
    field_simp
    ring
  rw [el] at hl
  rw [er] at hr
  linarith
