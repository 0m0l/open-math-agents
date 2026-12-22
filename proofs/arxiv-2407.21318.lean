import OMAStatements.S_arxiv_2407_21318
import Mathlib

open OMA.S_arxiv_2407_21318

theorem OMA.solution : type_of% @OMA.S_arxiv_2407_21318.main := by
  intro u hu k l
  unfold quantumInteger
  have hS : ∀ l : ℕ, ∑ j ∈ Finset.range (k * l), (u ^ 2) ^ j =
      (∑ j ∈ Finset.range k, (u ^ 2) ^ j) * ∑ a ∈ Finset.range l, ((u ^ k) ^ 2) ^ a := by
    intro l
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_add]
      congr 1
      have : ((u ^ k) ^ 2) ^ l = (u ^ 2) ^ (k * l) := by
        rw [← pow_mul, ← pow_mul, ← pow_mul]
        ring_nf
      rw [this, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [pow_add]
      ring
  rw [hS l]
  have hz : u ^ (1 - ((k * l : ℕ) : ℤ)) = u ^ (1 - (k : ℤ)) * (u ^ k) ^ (1 - (l : ℤ)) := by
    rw [← zpow_natCast u k, ← zpow_mul, ← zpow_add₀ hu]
    congr 1
    push_cast
    ring
  rw [hz]
  ring
