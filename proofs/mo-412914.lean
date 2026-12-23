import OMAStatements.S_mo_412914
import Mathlib

-- Problem: mo-412914, finite-sample covariance of x and c - x is minus the variance of x
-- Upstream: formal-conjectures statements/mo-412914.lean:0 (declaration OMA.S_mo_412914.main)
-- Credit: @daniel0tgc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_412914.main := by
  intro n hn x c
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hsum : (∑ j, (c - x j)) = n * c - ∑ j, x j := by
    simp [Finset.sum_sub_distrib]
  have key : ∀ k, (x k - (∑ j, x j) / n) * ((c - x k) - (∑ j, (c - x j)) / n) =
      -(x k - (∑ j, x j) / n) ^ 2 := by
    intro k
    rw [hsum]
    field_simp
    ring
  have e : (∑ k, (x k - (∑ j, x j) / n) * ((c - x k) - (∑ j, (c - x j)) / n)) / n =
      -((∑ k, (x k - (∑ j, x j) / n) ^ 2) / n) := by
    rw [Finset.sum_congr rfl (fun k _ => key k), Finset.sum_neg_distrib, neg_div]
  refine ⟨e, ?_⟩
  rw [e]
  have h0 : 0 ≤ (∑ k, (x k - (∑ j, x j) / n) ^ 2) / n :=
    div_nonneg (Finset.sum_nonneg fun k _ => sq_nonneg _) (Nat.cast_nonneg n)
  linarith
