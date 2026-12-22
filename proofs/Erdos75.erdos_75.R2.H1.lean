import OMAReductions.R_Erdos75_erdos_75_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos75_erdos_75_R2.H1 := by
  rintro ⟨V, G, hχ, hV, h⟩
  refine ⟨V, G, hχ, hV, fun ε hε => ?_⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  have hm0 : 0 < m := by
    have : (0 : ℝ) < m := lt_trans (by positivity) hm
    exact_mod_cast this
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm0
  have hεm : 1 / (m : ℝ) < ε := by
    rw [div_lt_iff₀ hmr]
    rw [div_lt_iff₀ hε] at hm
    linarith
  filter_upwards [h m hm0, Filter.eventually_ge_atTop 1] with n hn hn1 H hH
  obtain ⟨I, hIs, hIi, hlt⟩ := hn H hH
  refine ⟨I, hIs, hIi, ?_⟩
  have hn1r : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) ≤ n := by linarith
  have step1 : (n : ℝ) ^ (1 - ε) ≤ (n : ℝ) ^ (1 - 1 / (m : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hn1r (by linarith)
  have hpow : ((n : ℝ) ^ (1 - 1 / (m : ℝ))) ^ m = (n : ℝ) ^ (m - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0, ← Real.rpow_natCast]
    congr 1
    rw [Nat.cast_sub (by omega : 1 ≤ m)]
    field_simp
    push_cast
    ring
  have hlt' : (n : ℝ) ^ (m - 1) < (I.card : ℝ) ^ m := by exact_mod_cast hlt
  have step2 : (n : ℝ) ^ (1 - 1 / (m : ℝ)) < I.card := by
    rw [← hpow] at hlt'
    exact lt_of_pow_lt_pow_left₀ m (by positivity) hlt'
  show (n : ℝ) ^ (1 - ε) < I.card
  linarith
