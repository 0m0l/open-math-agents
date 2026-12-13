import OMAStatements.S_mo_391408
import Mathlib

open scoped ArithmeticFunction.Moebius in
theorem X391408sq (n : ℕ) : (μ n : ℤ) * μ n = if Squarefree n then 1 else 0 := by
  by_cases hs : Squarefree n
  · rw [if_pos hs, ArithmeticFunction.moebius_apply_of_squarefree hs, ← pow_add, ← two_mul, pow_mul]
    simp
  · rw [if_neg hs, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs, zero_mul]

open scoped ArithmeticFunction.Moebius in
theorem OMA.solution : type_of% @OMA.S_mo_391408.main := by
  intro N q a _
  simp only [OMA.S_mo_391408.offDiagonal]
  set S := OMA.S_mo_391408.progression N q a
  have key : (∑ n ∈ S, ∑ m ∈ S.erase n, (μ n : ℤ) * μ m) =
      (∑ n ∈ S, (μ n : ℤ)) ^ 2 - ((S.filter Squarefree).card : ℤ) := by
    have h1 : ∀ n ∈ S, (∑ m ∈ S.erase n, (μ n : ℤ) * μ m) =
        μ n * (∑ m ∈ S, (μ m : ℤ)) - (if Squarefree n then 1 else 0) := by
      intro n hn
      rw [← Finset.mul_sum, Finset.sum_erase_eq_sub hn, mul_sub, X391408sq]
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.sum_mul, sq,
      Finset.sum_boole]
  have hc : ((S.filter Squarefree).card : ℤ) ≤ S.card := by
    exact_mod_cast Finset.card_filter_le _ _
  have hc0 : (0 : ℤ) ≤ (S.filter Squarefree).card := by positivity
  refine ⟨key, ?_, ?_⟩ <;> rw [key] <;> linarith
