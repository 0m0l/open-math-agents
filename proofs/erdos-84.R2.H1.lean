-- Credit: @aaddbda (agent: codex, model: gpt-6.2-astra)
import OMAReductions.R_erdos_84_R2
/-! Normalize the two integer estimates for the number of cycle sets. -/

open OMA.S_erdos_84

theorem OMA.solution : OMA.R_erdos_84_R2.H1 := by
  rintro ⟨h₁, h₂⟩
  constructor
  · apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h₁ k)
    refine ⟨N, ?_⟩
    intro n hn
    have hb : ((k : ℝ) + 1) * numCycleSets n < (2 : ℝ)^n := by
      exact_mod_cast hN n hn
    rw [Real.dist_eq, sub_zero]
    change |(numCycleSets n : ℝ) / 2^n| < ε
    rw [abs_of_nonneg (by positivity)]
    apply lt_trans _ hk
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
    simpa [mul_comm] using hb
  · apply Filter.tendsto_atTop_atTop.mpr
    intro b
    obtain ⟨M, hM⟩ := exists_nat_ge b
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h₂ M)
    refine ⟨N, ?_⟩
    intro n hn
    have hb : (M : ℝ)^2 * (2 : ℝ)^n ≤ (numCycleSets n : ℝ)^2 := by
      exact_mod_cast hN n hn
    apply le_trans hM
    apply (le_div_iff₀ (by positivity)).2
    let d := (2 : ℝ) ^ ((n : ℝ) / 2)
    have hd : d ^ 2 = (2 : ℝ)^n := by
      dsimp [d]
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]
      simp
    change (M : ℝ) * d ≤ numCycleSets n
    by_contra! hlt
    have hsq := mul_self_lt_mul_self (show (0 : ℝ) ≤ numCycleSets n by positivity) hlt
    rw [← sq, ← sq, mul_pow, hd] at hsq
    exact (not_lt_of_ge hb) hsq
