import OMAStatements.S_mo_398126

open OMA.S_mo_398126
open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_398126.main := by
  intro n hn M A hpos rescale p hcrit
  obtain ⟨ε, γ, hε, hγ, hscale⟩ := rescale p
  let k : ℝ := -(n : ℝ) / 2
  have hlin : HasDerivAt (fun t : ℝ => k * t) k 0 := by
    simpa only [mul_one] using (hasDerivAt_id' (0 : ℝ)).const_mul k
  have hd : HasDerivAt (fun t : ℝ => Real.exp (k * t) * A p) (k * A p) 0 := by
    simpa only [mul_zero, Real.exp_zero, one_mul] using hlin.exp.mul_const (A p)
  have heq : (A ∘ γ) =ᶠ[𝓝 (0 : ℝ)] (fun t => Real.exp (k * t) * A p) := by
    apply Metric.eventually_nhds_iff_ball.mpr
    refine ⟨ε, hε, fun t ht => hscale t ?_⟩
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using ht
  have hz := (hd.congr_of_eventuallyEq heq).unique (hcrit ε γ hε hγ)
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n from hn)
  have hk : k < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos hn') (by norm_num)
  exact (ne_of_lt (mul_neg_of_neg_of_pos hk (hpos p))) hz
