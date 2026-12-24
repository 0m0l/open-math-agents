import OMAReductions.R_oeis_a397150_R1

open Filter
open scoped Topology

theorem OMA.solution : OMA.R_oeis_a397150_R1.H2 := by
  intro b D L hL hD upper lower
  have hc (c : ℝ) : Tendsto (fun n : ℕ => c / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hb : Tendsto (fun n : ℕ => (b n : ℝ) / n) atTop (𝓝 L⁻¹) := by
    refine tendsto_order.mpr ⟨?_,?_⟩
    · intro r hr
      let ε := (L⁻¹-r)/(1+|r|)
      have he : 0 < ε := div_pos (by linarith) (by positivity)
      have hr' : (1+ε)*r < L⁻¹ := by
        have h := mul_lt_mul_of_pos_left
          (show r < 1+|r| by linarith [le_abs_self r]) he
        have eq : ε*(1+|r|) = L⁻¹-r := div_mul_cancel₀ _ (by positivity)
        linarith
      obtain ⟨C,hC⟩ := lower ε he
      have hh := hD.sub (hc C)
      rw [sub_zero] at hh
      filter_upwards [hh.eventually (lt_mem_nhds hr')] with n hn
      change (1+ε)*r < D n/n - C/n at hn
      have h := div_le_div_of_nonneg_right (hC n) (Nat.cast_nonneg (α := ℝ) n)
      rw [add_div, mul_div_assoc] at h
      exact lt_of_mul_lt_mul_left (by linarith : (1+ε)*r < (1+ε)*((b n : ℝ)/n))
        (by positivity)
    · intro r hr
      have hh := hD.add (hc 1)
      rw [add_zero] at hh
      filter_upwards [hh.eventually (gt_mem_nhds hr)] with n hn
      change D n/n + 1/(n:ℝ) < r at hn
      rw [← add_div] at hn
      exact lt_of_le_of_lt (div_le_div_of_nonneg_right (upper n) (by positivity)) hn
  simpa only [inv_div, inv_inv] using hb.inv₀ (by positivity)
