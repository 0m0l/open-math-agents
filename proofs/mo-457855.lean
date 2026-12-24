import OMAStatements.S_mo_457855
import Mathlib

open OMA.S_mo_457855 Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_457855.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k ε hε
    have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k
    have h2 := (h.comp tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds hε)
    obtain ⟨N0, hN0⟩ := eventually_atTop.1 h2
    refine ⟨N0, fun N hN n => ?_⟩
    unfold trunc
    split_ifs with hn
    · simp [hε.le]
    · have := hN0 n (by omega)
      simp only [Function.comp] at this
      rw [sub_zero]
      unfold a
      rw [abs_of_pos (Real.exp_pos _)]
      exact this.le
  · intro N t n hn
    unfold evolve trunc
    rw [if_neg (by omega), mul_zero]
  · intro t ht C
    obtain ⟨n, hn⟩ := exists_nat_gt (max ((|C| + 1) / t) (2 / t))
    refine ⟨n, ?_⟩
    have h1 : (|C| + 1) < n * t := (div_lt_iff₀ ht).1 (lt_of_le_of_lt (le_max_left _ _) hn)
    have h2 : 2 < n * t := (div_lt_iff₀ ht).1 (lt_of_le_of_lt (le_max_right _ _) hn)
    unfold evolve a
    rw [← Real.exp_add]
    have h3 := Real.add_one_le_exp ((n:ℝ)^2 * t + -(n:ℝ))
    have h4 : (n:ℝ) ≤ (n:ℝ)^2 * t + -(n:ℝ) := by
      have : (0:ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    have h5 : (|C|+1) < (n:ℝ) ∨ (n:ℝ) ≤ |C| + 1 := lt_or_ge _ _
    have h6 : |C| + 1 ≤ (n:ℝ)^2 * t + -(n:ℝ) + 1 := by
      rcases h5 with h | h
      · linarith
      · have : (0:ℝ) ≤ n := Nat.cast_nonneg n
        have hC := abs_nonneg C
        have : (n:ℝ) * (|C|+1) ≤ n * (n * t) := mul_le_mul_of_nonneg_left h1.le this
        have : (n:ℝ) * 2 ≤ n * (n*t) := mul_le_mul_of_nonneg_left h2.le ‹_›
        rcases le_or_gt 1 (n:ℝ) with hn1 | hn1
        · have : (|C|+1) * 1 ≤ (|C|+1) * n := mul_le_mul_of_nonneg_left hn1 (by linarith)
          nlinarith
        · have : n = 0 := by
            have : n < 1 := by exact_mod_cast hn1
            omega
          subst this
          simp at h2
          linarith
    linarith [le_abs_self C]
