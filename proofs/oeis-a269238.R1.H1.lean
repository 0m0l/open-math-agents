import OMAReductions.R_oeis_a269238_R1
import Mathlib

open Filter OMA.S_oeis_a269238

theorem OMAProofA269238.mono (Q Q' : ℕ → Prop) (h : ∀ n, Q n → Q' n) (hQ : AlmostAlways Q) :
    AlmostAlways Q' := by
  unfold AlmostAlways at *
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hQ tendsto_const_nhds
  · filter_upwards with N
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have hs : {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ Q n} ⊆ {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ Q' n} :=
      fun n hn => ⟨hn.1, hn.2.1, h n hn.2.2⟩
    have hf : {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ Q' n}.Finite :=
      (Set.finite_Icc 1 N).subset (fun n hn => ⟨hn.1, hn.2.1⟩)
    exact_mod_cast Set.ncard_le_ncard hs hf
  · filter_upwards [eventually_gt_atTop 0] with N hN
    rw [div_le_one (by exact_mod_cast hN)]
    have hsub : {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ Q' n} ⊆ Set.Icc 1 N := fun n hn => ⟨hn.1, hn.2.1⟩
    have hc := Set.ncard_le_ncard hsub (Set.finite_Icc 1 N)
    rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc] at hc
    have : ((Set.ncard {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ Q' n} : ℕ) : ℝ) ≤ ((N + 1 - 1 : ℕ) : ℝ) := by
      exact_mod_cast hc
    simpa using this

theorem OMA.solution : OMA.R_oeis_a269238_R1.H1 := by
  intro h
  apply OMAProofA269238.mono _ _ _ h
  intro n hn
  set x := e n
  set k := Nat.log 3 x with hk
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0] at hn; omega
    · exact h0
  have hx : x ≠ 0 := by
    intro hx0
    rw [hk, hx0, Nat.log_zero_right] at hk0
    omega
  have hpow : 3 ^ k ≤ x := Nat.pow_log_le_self 3 hx
  have hlog : (k : ℝ) * Real.log 3 ≤ Real.log x := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hpow)
  have hl3 : 1 < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have := Real.exp_one_lt_d9
    linarith
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk0
  have hkl : (k : ℝ) ≤ Real.log x := by nlinarith
  have hsq : (k : ℝ) ^ 2 ≤ Real.log x ^ 2 := pow_le_pow_left₀ hk'.le hkl 2
  have hn' : (a n : ℝ) < 4 * (k : ℝ) ^ 2 := by exact_mod_cast hn
  linarith
