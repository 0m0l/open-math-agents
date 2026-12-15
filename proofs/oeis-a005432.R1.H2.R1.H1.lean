import OMAReductions.R_oeis_a005432_R1_H2_R1

/-!
# Proof of Step H1 of `oeis-a005432.R1.H2.R1`

Deduces the eventual real-logarithmic upper bound `Real.log (a n) / n ^ 2 < b`
for every `b > Real.log 2 / 16` from the family of pure natural-number power
bounds `a n ^ (16 * k) ≤ 2 ^ ((k + 1) * n ^ 2)`.
-/

namespace OMA.ProofOeisA005432R1H2R1H1

open Filter OMA.S_oeis_a005432

theorem prove_h1 : OMA.R_oeis_a005432_R1_H2_R1.H1 := by
  intro hpow b hb
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hδ : (0 : ℝ) < b - Real.log 2 / 16 := sub_pos.mpr hb
  have hden : (0 : ℝ) < 16 * (b - Real.log 2 / 16) := by positivity
  let k : ℕ := Nat.floor (Real.log 2 / (16 * (b - Real.log 2 / 16))) + 1
  have hk1 : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le _)
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hk_gt : Real.log 2 / (16 * (b - Real.log 2 / 16)) < (k : ℝ) := by
    simpa [k] using Nat.lt_floor_add_one (Real.log 2 / (16 * (b - Real.log 2 / 16)))
  have hk_ineq : ((k : ℝ) + 1) * Real.log 2 < 16 * (k : ℝ) * b := by
    have hmul : Real.log 2 < (k : ℝ) * (16 * (b - Real.log 2 / 16)) :=
      (div_lt_iff₀ hden).mp hk_gt
    linarith
  obtain ⟨N, hN⟩ := hpow k hk1
  refine Filter.eventually_atTop.mpr ⟨max N 1, fun n hn => ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left N 1) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hn
  have hnsq : (0 : ℝ) < (n : ℝ) ^ 2 := by
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    positivity
  by_cases ha0 : a n = 0
  · simp only [ha0, Nat.cast_zero, Real.log_zero, zero_div]
    linarith
  · have hapos : (0 : ℝ) < (a n : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero ha0
    have hnat : a n ^ (16 * k) ≤ 2 ^ ((k + 1) * n ^ 2) := hN n hnN
    have hreal : ((a n : ℝ) ^ (16 * k)) ≤ (2 : ℝ) ^ ((k + 1) * n ^ 2) := by
      exact_mod_cast hnat
    have hlog_le : Real.log ((a n : ℝ) ^ (16 * k)) ≤ Real.log ((2 : ℝ) ^ ((k + 1) * n ^ 2)) :=
      Real.log_le_log (by positivity) hreal
    rw [Real.log_pow, Real.log_pow] at hlog_le
    push_cast at hlog_le
    have hstrict : ((k : ℝ) + 1) * (n : ℝ) ^ 2 * Real.log 2 < 16 * (k : ℝ) * (b * (n : ℝ) ^ 2) := by
      have := mul_lt_mul_of_pos_right hk_ineq hnsq
      linarith
    have hcomb : 16 * (k : ℝ) * Real.log (a n) < 16 * (k : ℝ) * (b * (n : ℝ) ^ 2) := by
      linarith
    have hlt : Real.log (a n) < b * (n : ℝ) ^ 2 := by
      nlinarith
    exact (div_lt_iff₀ hnsq).mpr hlt

end OMA.ProofOeisA005432R1H2R1H1

theorem OMA.solution : OMA.R_oeis_a005432_R1_H2_R1.H1 :=
  OMA.ProofOeisA005432R1H2R1H1.prove_h1
