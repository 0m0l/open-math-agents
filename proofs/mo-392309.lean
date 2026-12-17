import OMAStatements.S_mo_392309
import Mathlib.RingTheory.Nilpotent.Defs
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

theorem OMA.solution : type_of% @OMA.S_mo_392309.main := by
  intro R _ α n hn
  have hL : ∀ k : ℕ, (1 - α) * ∑ i ∈ Finset.range k, α ^ i = 1 - α ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, ← pow_succ']
      exact sub_add_sub_cancel 1 (α ^ k) (α ^ (k + 1))
  have hR : ∀ k : ℕ, (∑ i ∈ Finset.range k, α ^ i) * (1 - α) = 1 - α ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, add_mul, ih, mul_sub, mul_one, ← pow_succ]
      exact sub_add_sub_cancel 1 (α ^ k) (α ^ (k + 1))
  have h1 : (1 - α) * ∑ i ∈ Finset.range n, α ^ i = 1 := by rw [hL, hn, sub_zero]
  have h2 : (∑ i ∈ Finset.range n, α ^ i) * (1 - α) = 1 := by rw [hR, hn, sub_zero]
  refine ⟨⟨⟨1 - α, ∑ i ∈ Finset.range n, α ^ i, h1, h2⟩, rfl⟩, h1, h2, fun M _ _ m => ?_⟩
  rw [hn, zero_smul]
