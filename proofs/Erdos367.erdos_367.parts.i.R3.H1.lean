import OMAReductions.R_Erdos367_erdos_367_parts_i_R3
import Mathlib

open Filter Asymptotics

lemma OMAProofE367.bridge (P : ℕ → ℕ)
    (h : ∀ j : ℕ, ∃ N : ℕ, ∀ n ≥ N, 1 ≤ P n ∧ P n ^ (j + 1) ≤ n ^ (2 * (j + 1) + 1)) :
    ∃ e : ℕ → ℝ, e =o[atTop] (1 : ℕ → ℝ) ∧
      ∀ᶠ n in atTop, ((P n : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 + e n) := by
  refine ⟨fun n => max (Real.log (P n) / Real.log n - 2) 0, ?_, ?_⟩
  · rw [Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨j, hj⟩ := exists_nat_gt (1 / c)
    obtain ⟨N, hN⟩ := h j
    rw [Filter.eventually_atTop]
    refine ⟨max N 2, fun n hn => ?_⟩
    have hnN : N ≤ n := le_of_max_le_left hn
    have hn2 : 2 ≤ n := le_of_max_le_right hn
    obtain ⟨h1, h2⟩ := hN n hnN
    have hlogn : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hPpos : (0 : ℝ) < P n := by exact_mod_cast (by omega : 0 < P n)
    have hcast : ((P n : ℝ)) ^ (j + 1) ≤ (n : ℝ) ^ (2 * (j + 1) + 1) := by exact_mod_cast h2
    have hlog := Real.log_le_log (by positivity) hcast
    rw [Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog
    have hjc : 1 < c * ((j : ℝ) + 1) := by
      rw [div_lt_iff₀ hc] at hj
      nlinarith
    have hj0 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have hkey : Real.log (P n) ≤ (2 + c) * Real.log n := by
      by_contra hne
      push_neg at hne
      nlinarith [mul_lt_mul_of_pos_left hne hj0, mul_pos (sub_pos.mpr hjc) hlogn]
    simp only [Pi.one_apply, norm_one, mul_one]
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    apply max_le _ hc.le
    rw [sub_le_iff_le_add, div_le_iff₀ hlogn]
    linarith
  · obtain ⟨N, hN⟩ := h 0
    rw [Filter.eventually_atTop]
    refine ⟨max N 2, fun n hn => ?_⟩
    have hn2 : 2 ≤ n := le_of_max_le_right hn
    have h1 := (hN n (le_of_max_le_left hn)).1
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hlogn : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hPpos : (0 : ℝ) < (P n : ℝ) := by exact_mod_cast (by omega : 0 < P n)
    have heq : ((P n : ℕ) : ℝ) = (n : ℝ) ^ (Real.log (P n) / Real.log n) := by
      rw [Real.rpow_def_of_pos (by positivity), mul_div_cancel₀ _ hlogn.ne', Real.exp_log hPpos]
    calc ((P n : ℕ) : ℝ) = (n : ℝ) ^ (Real.log (P n) / Real.log n) := heq
      _ ≤ (n : ℝ) ^ (2 + max (Real.log (P n) / Real.log n - 2) 0) := by
        apply Real.rpow_le_rpow_of_exponent_le hn1
        linarith [le_max_left (Real.log (P n) / Real.log n - 2) 0]

theorem OMA.solution : OMA.R_Erdos367_erdos_367_parts_i_R3.H1 := by
  intro h k hk
  exact OMAProofE367.bridge (fun n => ∏ m ∈ Finset.Ico n (n + k), Erdos367.B 2 m) (h k hk)
