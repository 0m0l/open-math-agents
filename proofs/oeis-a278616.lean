import OMAStatements.S_oeis_a278616

open Finset PowerSeries

-- Same argument as the merged proof (credited to @agchua): the level sums obey a linear recurrence.

namespace N10A278614
open OMA.S_oeis_a278616

theorem T2 (m : ℕ) (hm : 1 ≤ m) : T (2 * m) = F0 (T m) ∧ T (2 * m + 1) = F1 (T m) :=
  ⟨by rw [T, dif_neg (by omega), if_pos (by omega), Nat.mul_div_cancel_left m two_pos],
   by rw [T, dif_neg (by omega), if_neg (by omega), show (2 * m + 1) / 2 = m by omega]⟩

theorem split (f : ℕ → ℕ) (p : ℕ) : ∀ b, p ≤ b →
    ∑ l ∈ Ico (2 * p) (2 * b), f l = ∑ m ∈ Ico p b, (f (2 * m) + f (2 * m + 1)) := by
  intro b hb
  induction b, hb using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, sum_Ico_succ_top (by omega : 2 * p ≤ 2 * k + 1),
      sum_Ico_succ_top (by omega : 2 * p ≤ 2 * k), sum_Ico_succ_top hk, ih]
    ring

def V (n : ℕ) (g : ℕ × ℕ × ℕ → ℕ) : ℕ := ∑ l ∈ Ico (2 ^ n) (2 ^ (n + 1)), g (T l)

theorem step (n : ℕ) (g : ℕ × ℕ × ℕ → ℕ) : V (n + 1) g = V n fun v => g (F0 v) + g (F1 v) := by
  simp only [V, pow_succ']
  rw [split _ _ _ (by omega)]
  exact sum_congr rfl fun m hm => by
    rw [(T2 m (Nat.one_le_two_pow.trans (mem_Ico.1 hm).1)).1, (T2 m (Nat.one_le_two_pow.trans (mem_Ico.1 hm).1)).2]

theorem aV (n : ℕ) : a n = V n fun v => v.1 + v.2.1 + v.2.2 := rfl

theorem a_rec (k : ℕ) : a (k + 3) = a (k + 2) + 4 * a (k + 1) + a k := by
  simp only [aV, step]
  simp only [V, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun l _ => by simp only [F0, F1]; ring

theorem a012 : a 0 = 3 ∧ a 1 = 8 ∧ a 2 = 21 := by
  have : T 1 = (1, 1, 1) := by rw [T]; rfl
  simp only [aV, step]
  simp [V, this, F0, F1]

end N10A278614

open OMA.S_oeis_a278616 N10A278614 in
theorem OMA.solution : type_of% @OMA.S_oeis_a278616.main := by
  rw [show (-1 + X + 4 * X ^ 2 + X ^ 3 : PowerSeries ℚ) =
      X ^ 1 + X ^ 2 + X ^ 2 + X ^ 2 + X ^ 2 + X ^ 3 - X ^ 0 by ring,
    show (-3 - 5 * X - X ^ 2 : PowerSeries ℚ) =
      -(X ^ 0 + X ^ 0 + X ^ 0 + X ^ 1 + X ^ 1 + X ^ 1 + X ^ 1 + X ^ 1 + X ^ 2) by ring]
  ext m
  simp only [mul_add, mul_sub, map_add, map_sub, map_neg, coeff_mul_X_pow', coeff_mk, coeff_X_pow]
  rcases Nat.lt_or_ge m 3 with h | h
  · interval_cases m <;> simp [a012] <;> norm_num
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
    have := congrArg (Nat.cast : ℕ → ℚ) (a_rec k)
    push_cast at this
    simp [show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 = k + 1 by omega]
    linarith
