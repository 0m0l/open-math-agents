import OMAReductions.R_oeis_a120934_R1

-- Step oeis-a120934.R1.H1: hypothesis H1 of reduction oeis-a120934.R1
-- Credit: @58trgrgy2s-oss
-- Witnesses p = 2, 11, 457: floor(log p) = 0, 2, 6 from e-bounds, then count primes in [p, p + floor(log p)].

namespace OMA.P_oeis_a120934_R1_H1

theorem floor_log_eq (p k : ℕ) (hp : 0 < p) (h1 : Real.exp 1 ^ k ≤ p)
    (h2 : (p : ℝ) < Real.exp 1 ^ (k + 1)) : ⌊Real.log (p : ℝ)⌋₊ = k := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  rw [Real.exp_one_pow] at h1 h2
  rw [Nat.floor_eq_iff (Real.log_nonneg (by exact_mod_cast hp))]
  constructor
  · exact (Real.le_log_iff_exp_le hp').mpr h1
  · rw [Real.log_lt_iff_lt_exp hp']
    push_cast at h2
    exact h2

theorem e_lt : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
theorem e_gt : 2.7182818283 < Real.exp 1 := Real.exp_one_gt_d9

theorem f2 : ⌊Real.log ((2 : ℕ) : ℝ)⌋₊ = 0 :=
  floor_log_eq 2 0 (by norm_num) (by norm_num) (by
    have := e_gt; norm_num; linarith)

theorem f11 : ⌊Real.log ((11 : ℕ) : ℝ)⌋₊ = 2 :=
  floor_log_eq 11 2 (by norm_num)
    (by
      have h0 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
      have := pow_le_pow_left₀ h0 e_lt.le 2
      norm_num at this ⊢; linarith)
    (by
      have := pow_le_pow_left₀ (by norm_num) e_gt.le 3
      norm_num at this ⊢; linarith)

theorem f457 : ⌊Real.log ((457 : ℕ) : ℝ)⌋₊ = 6 :=
  floor_log_eq 457 6 (by norm_num)
    (by
      have h0 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
      have := pow_le_pow_left₀ h0 e_lt.le 6
      norm_num at this ⊢; linarith)
    (by
      have := pow_le_pow_left₀ (by norm_num) e_gt.le 7
      norm_num at this ⊢; linarith)

end OMA.P_oeis_a120934_R1_H1

open OMA.S_oeis_a120934 in
theorem OMA.solution : OMA.R_oeis_a120934_R1.H1 := by
  intro n h1 h3
  interval_cases n
  · refine ⟨2, Nat.prime_two, ?_⟩
    unfold primesInLogInterval
    rw [OMA.P_oeis_a120934_R1_H1.f2]
    decide
  · refine ⟨11, by norm_num, ?_⟩
    unfold primesInLogInterval
    rw [OMA.P_oeis_a120934_R1_H1.f11]
    decide +kernel
  · refine ⟨457, by norm_num, ?_⟩
    unfold primesInLogInterval
    rw [OMA.P_oeis_a120934_R1_H1.f457]
    decide +kernel

