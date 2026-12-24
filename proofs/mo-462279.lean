import OMAStatements.S_mo_462279
import Mathlib

-- Refine #128023 by bounding the entire superlevel set of f 0.
-- As observed by Iosif Pinelis, the slice hypotheses are unnecessary.
theorem OMA.solution : type_of% @OMA.S_mo_462279.main := by
  intro f m hm hf _ _
  have hc : Continuous f := continuousOn_univ.mp ((hf.concaveOn fun _ => by positivity).continuousOn isOpen_univ)
  have ballMax (r : ℝ) (hr : 0 ≤ r) : ∃ p, ∀ x, ‖x‖ ≤ r → f x ≤ f p := by
    obtain ⟨p, -, hp⟩ := (isCompact_closedBall (0 : ℝ × ℝ) r).exists_isMaxOn
      ⟨0, Metric.mem_closedBall_self hr⟩ hc.continuousOn
    exact ⟨p, fun x hx => hp (by simpa [Metric.mem_closedBall] using hx)⟩
  obtain ⟨y1, hM⟩ := ballMax 1 zero_le_one
  let M := f y1
  have hM0 : f 0 ≤ M := hM _ (by simp)
  let R0 : ℝ := 1 + 2 * (M - f 0) / m
  have hR0 : 1 ≤ R0 := le_add_of_nonneg_right (div_nonneg (by linarith) hm.le)
  obtain ⟨p, hp⟩ := ballMax R0 (by linarith)
  have hp0 : f 0 ≤ f p := hp 0 (by simp; linarith)
  have hmax (x : ℝ × ℝ) : f x ≤ f p := by
    by_cases hx : ‖x‖ ≤ R0
    · exact hp x hx
    · replace hx := lt_of_not_ge hx
      set R := ‖x‖ with hRd
      have hR : 1 < R := hR0.trans_lt hx
      have hb : 0 ≤ 1 / R := by positivity
      have ha : 0 ≤ 1 - 1 / R := by bound
      have hs := hf.2 (Set.mem_univ (0 : ℝ × ℝ)) (Set.mem_univ x) ha hb (by ring)
      simp only [smul_zero, zero_add, zero_sub, norm_neg, smul_eq_mul, ← hRd] at hs
      have hn : ‖(1 / R) • x‖ ≤ 1 := by
        rw [norm_smul_of_nonneg hb, ← hRd, one_div_mul_cancel (by linarith)]
      have he : (1 - 1 / R) * (1 / R) * (m / 2 * R ^ 2) = m / 2 * (R - 1) := by field_simp
      have hgap := (div_lt_iff₀ hm).mp (lt_sub_iff_add_lt'.mpr hx)
      by_contra! h
      linarith [hM _ hn, mul_le_mul_of_nonneg_left (hp0.trans h.le) hb]
  exact ⟨p, hmax, fun q hq => (hf.strictConcaveOn hm).eq_of_isMaxOn
    (fun _ _ => hq _) (fun _ _ => hmax _) (Set.mem_univ _) (Set.mem_univ _)⟩
