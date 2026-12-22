import OMAStatements.S_mo_308827
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_308827.main := by
  have hns : ¬ Summable (fun n : ℕ => (n : ℝ) / ((n : ℝ)^2 + 1)) := by
    intro hs
    have h2 : Summable (fun n : ℕ => (1 / 2 : ℝ) * (1 / (n : ℝ))) := by
      refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hs
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
        have e : (1 / 2 : ℝ) * (1 / (n : ℝ)) = 1 / (2 * n) := by field_simp
        rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
    have := h2.mul_left 2
    simp only [← mul_assoc] at this
    norm_num at this
    exact Real.not_summable_one_div_natCast (by simpa using this)
  refine ⟨fun n hn => ?_, hns, fun Ω _ μ _ s hsm hind hμ => ?_⟩
  · rintro ⟨k, hk⟩
    have h1 : n < k := by nlinarith
    have h2 : k < n + 1 := by nlinarith
    omega
  · apply ProbabilityTheory.measure_limsup_eq_one hsm hind
    simp only [hμ]
    by_contra hne
    apply hns
    have := ENNReal.tsum_coe_ne_top_iff_summable.mp hne
    have := NNReal.summable_coe.mpr this
    refine this.congr (fun n => ?_)
    simp only [Real.coe_toNNReal _ (by positivity : (0:ℝ) ≤ (n : ℝ) / ((n : ℝ)^2 + 1))]
