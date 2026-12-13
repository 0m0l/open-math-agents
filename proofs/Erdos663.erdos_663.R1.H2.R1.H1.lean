import OMAReductions.R_Erdos663_erdos_663_R1_H2_R1

/-!
Bridge: if `exp (m * q) < n ^ (m + 1)` then `q < (1 + 1 / m) * log n`.
The premise forces `n > 0`; taking logs gives `m * q < (m + 1) * log n`, and dividing by
`m ≥ 1` yields the bound. The witnesses `N` and `q` are reused unchanged.
-/

namespace Erdos663Bridge

lemma bound (m q n : ℕ) (hm : 1 ≤ m)
    (h : Real.exp ((m * q : ℕ) : ℝ) < (n : ℝ) ^ (m + 1)) :
    (q : ℝ) < (1 + 1 / (m : ℝ)) * Real.log (n : ℝ) := by
  have hn : (0 : ℝ) < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0
      simp at h
      exact absurd h (not_lt.mpr (Real.exp_pos _).le)
    · exact_mod_cast h0
  have hpow : (0 : ℝ) < (n : ℝ) ^ (m + 1) := pow_pos hn _
  have hl := (Real.lt_log_iff_exp_lt hpow).mpr h
  rw [Real.log_pow] at hl
  push_cast at hl
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have : (1 + 1 / (m : ℝ)) * Real.log n = ((m : ℝ) + 1) * Real.log n / m := by
    field_simp
  rw [this, lt_div_iff₀ hm']
  linarith

end Erdos663Bridge

theorem OMA.solution : OMA.R_Erdos663_erdos_663_R1_H2_R1.H1 := by
  intro h k hk m hm
  obtain ⟨N, hN⟩ := h k hk m hm
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨q, hq, hdiv, hlt⟩ := hN n hn
  exact ⟨q, hq, hdiv, Erdos663Bridge.bound m q n hm hlt⟩
