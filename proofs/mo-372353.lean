import OMAStatements.S_mo_372353
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_372353.main := by
  intro n hn
  have hne : (Finset.range n).Nonempty := Finset.nonempty_range_iff.2 (Nat.pos_iff_ne_zero.1 hn)
  calc _ < ∑ j ∈ Finset.range n, (0:ℝ) := by
        apply Finset.sum_lt_sum_of_nonempty hne
        intro j _
        have hj : (0:ℝ) ≤ j := Nat.cast_nonneg j
        rw [sub_neg]
        apply Real.exp_lt_exp.2
        nlinarith
    _ = 0 := by simp
