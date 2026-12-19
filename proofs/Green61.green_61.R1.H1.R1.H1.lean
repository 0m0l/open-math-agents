import OMAReductions.R_Green61_green_61_R1_H1_R1

-- Step Green61.green_61.R1.H1.R1.H1: hypothesis H1 of reduction Green61.green_61.R1.H1.R1
-- Credit: @edward

open Filter Pointwise

theorem OMA.solution : OMA.R_Green61_green_61_R1_H1_R1.H1 := by
  intro hpow ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  let k : ℕ := m + 2
  have hk2 : 2 ≤ k := by omega
  have hkpos : (0 : ℝ) < k := by positivity
  have h1k : (1 : ℝ) / (k : ℝ) ≤ ε := by
    have hle : (m : ℝ) + 1 ≤ (k : ℝ) := by
      dsimp [k]
      exact_mod_cast (by omega : m + 1 ≤ m + 2)
    have hdiv : (1 : ℝ) / (k : ℝ) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) hle
    exact hdiv.trans hm.le
  obtain ⟨N, hN⟩ := hpow k hk2
  rw [eventually_atTop]
  refine ⟨max N 1, fun n hn A hA => ?_⟩
  have hnat : n ^ (k - 1) ≤ A.card ^ k :=
    hN n (le_trans (le_max_left _ _) hn) A hA
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (le_trans (le_max_right _ _) hn)
  have hreal : (n : ℝ) ^ (k - 1) ≤ (A.card : ℝ) ^ k := by
    exact_mod_cast hnat
  have hrpow : ((n : ℝ) ^ (k - 1)) ^ ((1 : ℝ) / (k : ℝ)) ≤
      ((A.card : ℝ) ^ k) ^ ((1 : ℝ) / (k : ℝ)) :=
    Real.rpow_le_rpow (by positivity) hreal (by positivity)
  rw [← Real.rpow_natCast (n : ℝ) (k - 1), ← Real.rpow_mul (Nat.cast_nonneg _),
    mul_one_div, ← Real.rpow_natCast (A.card : ℝ) k,
    ← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel hkpos.ne',
    Real.rpow_one] at hrpow
  have hexp : 1 - ε ≤ ((k - 1 : ℕ) : ℝ) / (k : ℝ) := by
    have hsub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    rw [hsub, sub_div, div_self hkpos.ne']
    linarith
  exact (Real.rpow_le_rpow_of_exponent_le hn1 hexp).trans hrpow
