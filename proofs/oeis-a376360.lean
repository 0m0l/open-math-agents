import OMAStatements.S_oeis_a376360
import Mathlib

-- Problem: A376360. The consecutive terms 336391 and 336403 differ by 12, which is not in the claimed set.
-- Their indices are never needed: Nat.nth_count identifies them as nth at the counts, and the count of the
-- predicate goes up by exactly one between them (kernel check of the 12 values in between).

open OMA.S_oeis_a376360 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a376360.main) := by
  intro h
  let P : ℕ → Prop := fun m => 1 ≤ m ∧ A007961 m % 10 = 3
  have hx : P 336391 := by decide +kernel
  have hy : P 336403 := by decide +kernel
  have hc : Nat.count P 336403 = Nat.count P 336391 + 1 := by
    rw [show 336403 = 336391 + 12 by rfl, Nat.count_add]
    congr 1
    decide +kernel
  have e1 := Nat.nth_count hx
  have e2 := Nat.nth_count hy
  rw [hc] at e2
  have : (12 : ℕ) ∈ {d : ℕ | ∃ n : ℕ, 1 ≤ n ∧ a (n + 1) - a n = d} :=
    ⟨Nat.count P 336391 + 1, by omega, by simp only [a, Nat.add_sub_cancel]; rw [e1, e2]⟩
  rw [h] at this
  simp at this
