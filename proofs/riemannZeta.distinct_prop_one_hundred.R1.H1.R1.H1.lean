import OMAReductions.R_riemannZeta_distinct_prop_one_hundred_R1_H1_R1

-- Step riemannZeta.distinct_prop_one_hundred.R1.H1.R1.H1: hypothesis H1 of reduction riemannZeta.distinct_prop_one_hundred.R1.H1.R1
-- Credit: @yidakra

theorem OMA.solution : OMA.R_riemannZeta_distinct_prop_one_hundred_R1_H1_R1.H1 := by
  refine ⟨fun a b hab => ?_, fun B ε hB hε => ?_⟩
  · have hc : Continuous fun v : ℝ => 1 - Real.sinc (Real.pi * v) ^ 2 :=
      continuous_const.sub ((Real.continuous_sinc.comp (continuous_const.mul continuous_id)).pow 2)
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 a)
      (hc.intervalIntegrable a b), add_sub_cancel_left]
    simpa using intervalIntegral.integral_mono_on hab (hc.intervalIntegrable a b)
      (intervalIntegrable_const (μ := MeasureTheory.volume)) fun v _ => (by nlinarith [sq_nonneg (Real.sinc (Real.pi * v))] :
        1 - Real.sinc (Real.pi * v) ^ 2 ≤ 1)
  · refine ⟨(Finset.range (⌊(B - 1 / 2) / ε⌋₊ + 1)).image fun k : ℕ => 1 / 2 + k * ε, ?_,
      fun x hx => ⟨1 / 2 + ⌊(x - 1 / 2) / ε⌋₊ * ε, Finset.mem_image.2 ⟨_, Finset.mem_range.2
        (Nat.lt_succ_of_le (Nat.floor_le_floor (div_le_div_of_nonneg_right (by linarith [hx.2])
          hε.le))), rfl⟩, ?_, ?_⟩⟩
    · simp only [Finset.mem_image]
      rintro _ ⟨k, -, rfl⟩
      nlinarith [mul_nonneg k.cast_nonneg hε.le]
    · nlinarith [(le_div_iff₀ hε).1 (Nat.floor_le (div_nonneg (by linarith [hx.1] : 0 ≤ x - 1 / 2) hε.le))]
    · nlinarith [(div_lt_iff₀ hε).1 (Nat.lt_floor_add_one ((x - 1 / 2) / ε))]
