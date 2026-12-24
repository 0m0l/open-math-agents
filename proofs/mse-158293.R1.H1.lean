import OMAReductions.R_mse_158293_R1

-- Credit: @science-prince. Shorter proof after @7fff-zip (#160277) and #271986.
-- The shift by 1/3 makes the average increment exactly 2/9 for either parity.
namespace OMA.Dyadic
open OMA.S_mse_158293 OMA.R_mse_158293_R1 Finset

noncomputable def s (n r : ℕ) :=
  ∑ i ∈ range n, ((if Odd (f^[i] r) then (1 : ℝ) else 0) - 2/3)

noncomputable def v (n r : ℕ) := 2 * s (n+1) r ^ 2 + (s n r - 1/3)^2

lemma lift (n r : ℕ) : s (n+1) (2^(n+1)+r) = s (n+1) r := by
  unfold s
  refine sum_congr rfl fun i hi => ?_
  simp only [Nat.odd_iff, add_comm (2^(n+1)), parity_lift (Nat.le_of_lt_succ (mem_range.mp hi))]

lemma step (n r : ℕ) :
    s (n+1) r = s n r + ((if Odd (f^[n] r) then 1 else 0) - 2/3) := sum_range_succ _ _

lemma pair (n r : ℕ) : v (n+1) r + v (n+1) (2^(n+1)+r) = 2 * v n r + 4/9 := by
  have h := iterate_dyadic_shift n r 1
  rw [mul_one, mul_one] at h
  have ht : 3^n % 2 = 1 := by simp [Nat.pow_mod]
  unfold v
  simp only [step (n+1), lift]
  simp only [step n, add_comm (2^(n+1)) r, Function.iterate_succ_apply', h, Nat.odd_iff, parity_next]
  generalize f^[n] r = y
  generalize 3^n = z at ht ⊢
  split_ifs <;> first | (exfalso; omega) | ring

theorem energy (n : ℕ) :
    ∑ r ∈ range (2^(n+1)), v n r = 2^(n+1) * (2*n+6 : ℝ) / 9 := by
  induction n with
  | zero => simp only [v, s, zero_add, sum_range_one]; norm_num [sum_range_succ, Nat.odd_iff]
  | succ n ih =>
    rw [show 2^(n+1+1) = 2^(n+1)+2^(n+1) by rw [pow_succ]; omega,
        sum_range_add, ← sum_add_distrib]
    simp_rw [pair]
    rw [sum_add_distrib, ← mul_sum, ih, sum_const, card_range, nsmul_eq_mul]
    push_cast
    rw [pow_succ _ (n+1)]
    ring

-- The mean square at length n+1 is at most (n+3)/9.
lemma bound (n : ℕ) :
    ∑ r ∈ range (2^(n+1+1)), s (n+1) r ^ 2 ≤ 2^(n+1) * (2*n+6 : ℝ) / 9 := by
  rw [← energy, show 2^(n+1+1) = 2^(n+1)+2^(n+1) by rw [pow_succ]; omega,
      sum_range_add, ← sum_add_distrib]
  apply sum_le_sum
  intro r _
  rw [lift, v]
  linarith [sq_nonneg (s n r - 1/3)]

-- At length one the previous uniform constant 5/18 is attained.
lemma one : ∑ r ∈ range 4, s 1 r ^ 2 = 4 * (5/18 : ℝ) := by
  simp only [s, sum_range_one]; norm_num [sum_range_succ, Nat.odd_iff]

end OMA.Dyadic

theorem OMA.solution : OMA.R_mse_158293_R1.H1 := by
  rintro (_|n) h
  · omega
  dsimp only
  refine (OMA.Dyadic.bound n).trans ?_
  push_cast
  rw [pow_succ _ (n+1)]
  linarith [show (0:ℝ) ≤ 2^(n+1) * n by positivity, show (0:ℝ) ≤ 2^(n+1) by positivity]
