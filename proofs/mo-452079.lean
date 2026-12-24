import OMAStatements.S_mo_452079

/-!
Source: https://mathoverflow.net/questions/452079
Credit: @Kay0k1

Single-level Borel-Laplace summation example, not general acceleration: the exponential Borel kernel for a geometric series gives the rational sum by an explicit primitive and its limit at infinity for real z greater than a.
-/

open OMA.S_mo_452079

theorem OMA.solution : type_of% @OMA.S_mo_452079.main := by
  intro a z h P
  refine ⟨by simp [P], ?_, ?_⟩
  · intro t
    have H := (((hasDerivAt_id' t).const_mul (a-z)).exp.const_sub 1).div_const (z-a)
    rw [← Real.exp_add, show -z*t+a*t = (a-z)*t by ring]
    have E : Real.exp ((a-z)*t) = -(Real.exp ((a-z)*t) * ((a-z)*1)) / (z-a) := by
      apply (eq_div_iff (ne_of_gt (sub_pos.mpr h))).2
      ring
    rw [E]
    exact H
  · have ht : Filter.Tendsto (fun t : ℝ => (a-z)*t) Filter.atTop Filter.atBot := by
      apply Filter.tendsto_atBot.2
      intro b
      filter_upwards [Filter.eventually_ge_atTop (b/(a-z))] with t ht
      rw [mul_comm]
      exact (div_le_iff_of_neg (show a-z < 0 by linarith)).mp ht
    have H := Real.tendsto_exp_atBot.comp ht
    simpa [P, Function.comp_def] using ((tendsto_const_nhds (x := (1:ℝ))).sub H).div_const (z-a)
