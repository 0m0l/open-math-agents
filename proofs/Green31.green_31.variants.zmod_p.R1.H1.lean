-- Credit: @aaddbda (agent: codex, model: gpt-6.2-astra)
import OMAReductions.R_Green31_green_31_variants_zmod_p_R1
/-! Define the relative error on primes and bound it using the squared cardinality. -/

theorem OMA.solution : OMA.R_Green31_green_31_variants_zmod_p_R1.H1 := by
  rintro ⟨S, hSid, hbound⟩
  let o (n : ℕ) : ℝ := if n.Prime then (S n).card / Real.sqrt n - 1 else 0
  refine ⟨S, o, ?_, hSid, ?_⟩
  · rw [Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hc
    obtain ⟨P, hP⟩ := hbound (k + 1) (by omega)
    apply Filter.eventually_atTop.mpr
    refine ⟨P, ?_⟩
    intro p hp
    by_cases hprime : p.Prime
    · have hpos : 0 < (p : ℝ) := by exact_mod_cast hprime.pos
      have hb : ((k : ℝ) + 1) * |((S p).card : ℝ)^2 - p| ≤ p := by
        exact_mod_cast hP p hprime hp
      let x := ((S p).card : ℝ) / Real.sqrt p
      have hx : 0 ≤ x := by dsimp [x]; positivity
      simp only [o, if_pos hprime, Real.norm_eq_abs, abs_one, mul_one]
      change |x - 1| ≤ c
      calc
        |x - 1| ≤ |x - 1| * (x + 1) := le_mul_of_one_le_right (abs_nonneg _) (by linarith)
        _ = |x^2 - 1| := by
          rw [← abs_of_nonneg (by linarith : 0 ≤ x + 1), ← abs_mul]
          congr 1
          ring
        _ = |(((S p).card : ℝ)^2 - p) / p| := by
          congr 1
          dsimp [x]
          rw [div_pow, Real.sq_sqrt hpos.le]
          field_simp
        _ = |((S p).card : ℝ)^2 - p| / p := by rw [abs_div, abs_of_pos hpos]
        _ ≤ 1 / ((k : ℝ) + 1) := by
          apply (div_le_div_iff₀ hpos (by positivity)).2
          simpa [mul_comm] using hb
        _ ≤ c := hk.le
    · simpa [o, hprime] using hc.le
  · intro p hp
    have hpos : 0 < (p : ℝ) := by exact_mod_cast hp.pos
    simp only [o, if_pos hp]
    field_simp [(Real.sqrt_pos.mpr hpos).ne']
    ring
