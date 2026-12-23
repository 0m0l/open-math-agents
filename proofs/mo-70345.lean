import OMAStatements.S_mo_70345
import Mathlib

theorem OMA.W294.expand (x : ℕ → ℝ) (n : ℕ) (c : ℝ) :
    ∑ i ∈ Finset.Icc 1 n, (x i - c) ^ 2 =
      (∑ i ∈ Finset.Icc 1 n, x i ^ 2) - 2 * c * (∑ i ∈ Finset.Icc 1 n, x i) + n * c ^ 2 := by
  have : ∀ i ∈ Finset.Icc 1 n, (x i - c) ^ 2 = x i ^ 2 - 2 * c * x i + c ^ 2 := by
    intro i _; ring
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_70345.main := by
  intro x n
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    simp [OMA.S_mo_70345.S, OMA.S_mo_70345.mean]
  unfold OMA.S_mo_70345.S
  rw [OMA.W294.expand, OMA.W294.expand]
  unfold OMA.S_mo_70345.mean
  rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
  generalize (∑ i ∈ Finset.Icc 1 n, x i ^ 2) = Q
  generalize (∑ i ∈ Finset.Icc 1 n, x i) = T
  generalize x (n + 1) = z
  have hn : (n : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp
  ring
