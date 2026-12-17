import OMAStatements.S_mo_78233
import Mathlib

/-!
Take s = 1 and Q = 2^n, m = Q / n. The two odd numbers c = 2 (m/2) + 1 and c + 2 lie in [m, m+3],
so |1/n - d/Q| = |Q - n d| / (n Q) ≤ 3/Q, which is below 1/n^k once 3 n^k < 2^n.
-/

theorem OMA.solution : type_of% @OMA.S_mo_78233.main := by
  intro k
  have hT := tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1:ℝ) < 2)
  have hE := hT.eventually (gt_mem_nhds (show (0:ℝ) < 1/3 by norm_num))
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp hE
  refine ⟨max N0 1, ?_⟩
  intro n hn
  have hn0 : N0 ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hgrow : 3 * n ^ k < 2 ^ n := by
    have h := hN0 n hn0
    have h2 : (0:ℝ) < 2 ^ n := by positivity
    rw [div_lt_iff₀ h2] at h
    exact_mod_cast (by linarith : (3:ℝ) * (n:ℝ) ^ k < 2 ^ n)
  set Q : ℕ := 2 ^ n with hQdef
  set m : ℕ := Q / n with hmdef
  have hnpos : 0 < n := hn1
  have hdm := Nat.div_add_mod Q n
  have hmod := Nat.mod_lt Q hnpos
  have hnq : (0:ℚ) < n := by exact_mod_cast hnpos
  have hQq : (0:ℚ) < (Q:ℚ) := by
    have : 0 < Q := by positivity
    exact_mod_cast this
  have hdmq : (n:ℚ) * m + ((Q % n : ℕ) : ℚ) = Q := by exact_mod_cast hdm
  have hmodq : ((Q % n : ℕ) : ℚ) < n := by exact_mod_cast hmod
  have hmod0 : (0:ℚ) ≤ ((Q % n : ℕ) : ℚ) := by positivity
  have hgq : (3:ℚ) * (n:ℚ) ^ k < Q := by exact_mod_cast hgrow
  have key : ∀ d : ℕ, m ≤ d → d ≤ m + 3 →
      |(1:ℚ) / n - (d:ℚ) / (Q:ℚ)| < 1 / (n:ℚ) ^ k := by
    intro d hd1 hd2
    have hd1q : (m:ℚ) ≤ d := by exact_mod_cast hd1
    have hd2q : (d:ℚ) ≤ m + 3 := by exact_mod_cast hd2
    have habs : |1 * (Q:ℚ) - n * d| ≤ 3 * n := by
      rw [abs_le]
      constructor
      · nlinarith [mul_le_mul_of_nonneg_left hd2q hnq.le]
      · nlinarith [mul_le_mul_of_nonneg_left hd1q hnq.le]
    have hpk : (0:ℚ) < (n:ℚ) ^ k := by positivity
    rw [div_sub_div _ _ hnq.ne' hQq.ne', abs_div, abs_of_pos (by positivity : (0:ℚ) < n * Q),
      div_lt_div_iff₀ (by positivity) hpk]
    nlinarith [mul_le_mul_of_nonneg_right habs hpk.le, mul_lt_mul_of_pos_left hgq hnq]
  set c : ℕ := 2 * (m / 2) + 1 with hcdef
  have hc1 : m ≤ c := by omega
  have hc2 : c ≤ m + 3 := by omega
  have hc3 : c + 2 ≤ m + 3 := by omega
  have hoc : Odd c := ⟨m / 2, rfl⟩
  have hoc2 : Odd (c + 2) := ⟨m / 2 + 1, by omega⟩
  refine ⟨fun _ => 1, fun _ => c, fun _ => c + 2, fun _ => Nat.coprime_one_left n, ?_, ?_, ?_⟩
  · intro h
    have := congrFun h ⟨0, hnpos⟩
    simp at this
  · intro i
    refine ⟨Nat.Coprime.pow_right n hoc.coprime_two_right, ?_⟩
    simpa using key c hc1 hc2
  · intro i
    refine ⟨Nat.Coprime.pow_right n hoc2.coprime_two_right, ?_⟩
    simpa using key (c + 2) (by omega) hc3
