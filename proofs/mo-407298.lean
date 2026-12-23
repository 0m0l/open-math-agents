import OMAStatements.S_mo_407298
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_407298.main := by
  intro X _ _ _ S lap hs hcont hconst hmax hmin t c ht hc
  have hc2 : 0 < c ^ 2 := by positivity
  refine ⟨⟨fun _ => Real.log (4 * t / c ^ 2), hs _, fun x => ?_⟩, fun u hu h x => ?_⟩
  · rw [hconst, Real.exp_log (by positivity), div_mul_cancel₀ _ hc2.ne']
    push_cast
    ring
  have E x : lap u x = 4 * t - Real.exp (u x) * c ^ 2 := by
    have := congrArg Complex.im (h x)
    simp [Complex.exp_ofReal_re, -Complex.ofReal_pow] at this
    linarith
  obtain ⟨a, -, ha⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty (hcont u hu).continuousOn
  obtain ⟨b, -, hb⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty (hcont u hu).continuousOn
  have hA := E a ▸ hmax u hu a fun y => ha trivial
  have hB := E b ▸ hmin u hu b fun y => hb trivial
  have h₁ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (ha (Set.mem_univ x))) hc2.le
  have h₂ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (hb (Set.mem_univ x))) hc2.le
  have h : Real.exp (u x) * c ^ 2 = 4 * t := by linarith
  refine ⟨by rw [h, Real.sqrt_mul (by norm_num)]; norm_num, ?_⟩
  rw [← h, mul_div_cancel_right₀ _ hc2.ne', Real.log_exp]
