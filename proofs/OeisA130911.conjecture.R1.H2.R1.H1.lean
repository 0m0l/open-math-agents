import OMAReductions.R_OeisA130911_conjecture_R1_H2_R1
import Mathlib

/-! `a n = a 4 + ∑_{4 ≤ i < n} ±1 = 0 + 2 c - (n - 4)` where `c` counts the odd-weight primes
with index in `[4, n)`; the hypothesis `n ≤ 2 c + 4` makes this nonnegative. -/

namespace OMA.Step_OeisA130911_H2_R1_H1

open OeisA130911

theorem split (n : ℕ) (hn : 4 ≤ n) :
    a n = 2 * (((Finset.Ico 4 n).filter
      (fun i => (Nat.digits 2 (Nat.nth Nat.Prime i)).sum % 2 = 1)).card : ℤ) - ((n - 4 : ℕ) : ℤ) := by
  have h4 := a_4
  unfold a at h4 ⊢
  rw [← Finset.sum_range_add_sum_Ico _ hn, h4, zero_add]
  unfold signWeight
  rw [Finset.sum_ite]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, mul_neg]
  have hc := Finset.card_filter_add_card_filter_not (s := Finset.Ico 4 n)
    (fun i => (Nat.digits 2 (Nat.nth Nat.Prime i)).sum % 2 = 1)
  rw [Nat.card_Ico] at hc
  omega

end OMA.Step_OeisA130911_H2_R1_H1

theorem OMA.solution : OMA.R_OeisA130911_conjecture_R1_H2_R1.H1 := by
  intro h n hn
  rw [OMA.Step_OeisA130911_H2_R1_H1.split n (by omega)]
  have := h n hn
  omega
