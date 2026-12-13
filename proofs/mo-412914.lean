import OMAStatements.S_mo_412914
import Mathlib

/-! The mean of `c - x j` is `c` minus the mean of `x`, so the second factor of every summand is the
opposite of the first one: every summand is minus a square. -/

theorem OMA.solution : type_of% @OMA.S_mo_412914.main := by
  intro n hn x c
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hs : ∑ j, (c - x j) = n * c - ∑ j, x j := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h2 : (n * c - ∑ j, x j) / n = c - (∑ j, x j) / n := by
    rw [sub_div, mul_div_cancel_left₀ c hn']
  have he : ∀ k, (x k - (∑ j, x j) / n) * ((c - x k) - (∑ j, (c - x j)) / n) =
      -(x k - (∑ j, x j) / n) ^ 2 := by
    intro k
    rw [hs, h2]
    ring
  have e : (∑ k, (x k - (∑ j, x j) / n) * ((c - x k) - (∑ j, (c - x j)) / n)) =
      ∑ k, -(x k - (∑ j, x j) / n) ^ 2 := Finset.sum_congr rfl (fun k _ => he k)
  have h1 : (∑ k, (x k - (∑ j, x j) / n) * ((c - x k) - (∑ j, (c - x j)) / n)) / n =
      -((∑ k, (x k - (∑ j, x j) / n) ^ 2) / n) := by
    rw [e, Finset.sum_neg_distrib, neg_div]
  refine ⟨h1, ?_⟩
  rw [h1]
  exact neg_nonpos.2 (div_nonneg (Finset.sum_nonneg (fun k _ => sq_nonneg _)) (Nat.cast_nonneg n))
