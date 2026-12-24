import OMAReductions.R_oeis_a033502_R1
import Mathlib

/-!
  Threshold split for H1 of oeis-a033502.R1 at B = 3.
  For every B ≤ 3, T = 3 satisfies B ≤ 3 and the 9 values
  {3, 13, 52, 58, 82, 102, 128, 133, 137} ⊂ range (3 ^ 5) each make
  6*(14*n+13)+1, 12*(14*n+13)+1, and 18*(14*n+13)+1 prime (hence prime powers).
  The leftover is every B > 3.
-/

namespace OMA.R_oeis_a033502_R1_H1_R1

open scoped Classical

def H1 : Prop :=
  ∀ B : ℕ, B ≤ 3 → ∃ T ≥ B, T ^ 2 ≤ ((Finset.range (T ^ 5)).filter fun n =>
    IsPrimePow (6 * (14 * n + 13) + 1) ∧ IsPrimePow (12 * (14 * n + 13) + 1) ∧
    IsPrimePow (18 * (14 * n + 13) + 1)).card

def H2 : Prop :=
  ∀ B : ℕ, 3 < B → ∃ T ≥ B, T ^ 2 ≤ ((Finset.range (T ^ 5)).filter fun n =>
    IsPrimePow (6 * (14 * n + 13) + 1) ∧ IsPrimePow (12 * (14 * n + 13) + 1) ∧
    IsPrimePow (18 * (14 * n + 13) + 1)).card

theorem H1_holds : H1 := by
  intro B hB
  refine ⟨3, hB, ?_⟩
  let S : Finset ℕ := {3, 13, 52, 58, 82, 102, 128, 133, 137}
  have hcard : S.card = 3 ^ 2 := by decide
  have hsub : S ⊆ (Finset.range (3 ^ 5)).filter (fun n =>
      IsPrimePow (6 * (14 * n + 13) + 1) ∧ IsPrimePow (12 * (14 * n + 13) + 1) ∧
      IsPrimePow (18 * (14 * n + 13) + 1)) := by
    intro n hn
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [Finset.mem_filter, Finset.mem_range];
       exact ⟨by norm_num, (by norm_num : Nat.Prime _).isPrimePow,
         (by norm_num : Nat.Prime _).isPrimePow, (by norm_num : Nat.Prime _).isPrimePow⟩)
  exact hcard ▸ Finset.card_le_card hsub

theorem main : H1 → H2 → OMA.R_oeis_a033502_R1.H1 := by
  intro h1 h2 B
  rcases Nat.lt_or_ge 3 B with h | h
  · exact h2 B h
  · exact h1 B h

end OMA.R_oeis_a033502_R1_H1_R1
