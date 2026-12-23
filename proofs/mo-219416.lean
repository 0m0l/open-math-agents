import OMAStatements.S_mo_219416

theorem piece_aux (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (a b x y : ℝ) :
    ∫ t in x..y, (a + b * t) * (-(deriv (deriv f) t)) =
      (-(a + b * y) * deriv f y + b * f y) - (-(a + b * x) * deriv f x + b * f x) := by
  have h1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have h2 : ContDiff ℝ 1 (deriv f) := by
    have := (contDiff_succ_iff_deriv (n := 1) (𝕜 := ℝ) (F := ℝ) (f := f)).1 (by norm_num; exact hf)
    exact this.2.2
  have h3 : Differentiable ℝ (deriv f) := h2.differentiable (by norm_num)
  have h4 : Continuous (deriv (deriv f)) := by
    have := (contDiff_succ_iff_deriv (n := 0) (𝕜 := ℝ) (F := ℝ) (f := deriv f)).1 (by norm_num; exact h2)
    simpa using this.2.2.continuous
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro t _
    have e1 : HasDerivAt f (deriv f t) t := (h1 t).hasDerivAt
    have e2 : HasDerivAt (deriv f) (deriv (deriv f) t) t := (h3 t).hasDerivAt
    have e3 : HasDerivAt (fun t : ℝ => -(a + b * t)) (-b) t := by
      have := ((hasDerivAt_id t).const_mul b |>.const_add a).neg
      convert this using 1 <;> first | (ext; simp) | simp
    have := ((e3.mul e2).add (e1.const_mul b))
    convert this using 1
    · ext u; simp
    · ring
  · exact (by fun_prop : Continuous fun t => (a + b * t) * (-(deriv (deriv f) t))).intervalIntegrable _ _

open OMA.S_mo_219416 in
theorem OMA.solution : type_of% @OMA.S_mo_219416.main := by
  refine ⟨fun s t => min s t - s * t - s * (1 - s) ^ 2 + s * (1 - s) * (1 - 2 * s) * t,
    fun s t => rfl, ?_, ?_⟩
  · intro f hf hf0 hf1 hd0 hd1 s hs
    have hcont : ∀ g : ℝ → ℝ, Continuous g → ∀ a b, IntervalIntegrable g MeasureTheory.volume a b :=
      fun g hg a b => hg.intervalIntegrable a b
    have hc2 : Continuous (deriv (deriv f)) := by
      have h2 : ContDiff ℝ 1 (deriv f) := by
        have := (contDiff_succ_iff_deriv (n := 1) (𝕜 := ℝ) (F := ℝ) (f := f)).1 (by norm_num; exact hf)
        exact this.2.2
      have := (contDiff_succ_iff_deriv (n := 0) (𝕜 := ℝ) (F := ℝ) (f := deriv f)).1 (by norm_num; exact h2)
      simpa using this.2.2.continuous
    have hint : ∀ a b : ℝ, ∀ c d : ℝ, IntervalIntegrable (fun t => (c + d * t) * (-(deriv (deriv f) t))) MeasureTheory.volume a b :=
      fun a b c d => (by fun_prop : Continuous fun t => (c + d * t) * (-(deriv (deriv f) t))).intervalIntegrable _ _
    have hs0 : 0 ≤ s := hs.1
    have hs1 : s ≤ 1 := hs.2
    have e1 : ∫ t in (0:ℝ)..s, (min s t - s * t - s * (1 - s) ^ 2 + s * (1 - s) * (1 - 2 * s) * t) * (-(deriv (deriv f) t))
        = ∫ t in (0:ℝ)..s, ((-(s * (1 - s) ^ 2)) + (1 - s + s * (1 - s) * (1 - 2 * s)) * t) * (-(deriv (deriv f) t)) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le hs0] at ht
      simp only
      rw [min_eq_right ht.2]; ring
    have e2 : ∫ t in s..(1:ℝ), (min s t - s * t - s * (1 - s) ^ 2 + s * (1 - s) * (1 - 2 * s) * t) * (-(deriv (deriv f) t))
        = ∫ t in s..(1:ℝ), ((s - s * (1 - s) ^ 2) + (-s + s * (1 - s) * (1 - 2 * s)) * t) * (-(deriv (deriv f) t)) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le hs1] at ht
      simp only
      rw [min_eq_left ht.1]; ring
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := s)
      ((by fun_prop : Continuous fun t => (min s t - s * t - s * (1 - s) ^ 2 + s * (1 - s) * (1 - 2 * s) * t) * (-(deriv (deriv f) t))).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun t => (min s t - s * t - s * (1 - s) ^ 2 + s * (1 - s) * (1 - 2 * s) * t) * (-(deriv (deriv f) t))).intervalIntegrable _ _)]
    rw [e1, e2, piece_aux f hf, piece_aux f hf, hf0, hf1, hd0, hd1]
    ring
  · intro t ht
    obtain ⟨ht0, ht1⟩ := ht
    refine ⟨by simp [ht0.le], by simp [min_eq_right ht1.le], ?_, ?_⟩
    · have h : HasDerivAt (fun s : ℝ => (2 - 3 * t) * s ^ 2 + (2 * t - 1) * s ^ 3) 0 0 := by
        have := (((hasDerivAt_pow 2 (0:ℝ)).const_mul (2 - 3 * t)).add ((hasDerivAt_pow 3 (0:ℝ)).const_mul (2 * t - 1)))
        refine this.congr_deriv ?_
        norm_num
      refine h.hasDerivWithinAt.congr_of_eventuallyEq ?_ (by simp [ht0.le])
      have : ∀ᶠ s in nhds (0:ℝ), s < t := Iio_mem_nhds ht0
      filter_upwards [nhdsWithin_le_nhds this] with s hs
      rw [min_eq_left hs.le]; ring
    · have h : HasDerivAt (fun s : ℝ => t - s + ((2 - 3 * t) * s ^ 2 + (2 * t - 1) * s ^ 3)) 0 1 := by
        have := ((hasDerivAt_id (1:ℝ)).const_sub t).add ((((hasDerivAt_pow 2 (1:ℝ)).const_mul (2 - 3 * t)).add ((hasDerivAt_pow 3 (1:ℝ)).const_mul (2 * t - 1))))
        refine this.congr_deriv ?_
        norm_num
        ring
      refine h.hasDerivWithinAt.congr_of_eventuallyEq ?_ (by simp [min_eq_right ht1.le]; ring)
      have : ∀ᶠ s in nhds (1:ℝ), t < s := Ioi_mem_nhds ht1
      filter_upwards [nhdsWithin_le_nhds this] with s hs
      rw [min_eq_right hs.le]; ring
