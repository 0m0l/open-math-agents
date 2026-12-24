import OMAReductions.R_oeis_a139003_R1
import Mathlib

/-!
  Threshold split for H1 of oeis-a139003.R1 at threshold = 1.
  For every threshold ≤ 1, start = 1 works since 1 = floor(sqrt(3)) is reached in 1 step
  from 3, and 2 = floor(sqrt(3!)) = floor(sqrt(6)) is reached in 2 steps from 3.
  The leftover is every threshold > 1.
-/

namespace OMA.R_oeis_a139003_R1_H1_R1

open OMA.S_oeis_a139003 (Step)

def H1 : Prop :=
  ∀ threshold : ℕ, threshold ≤ 1 → ∃ start : ℕ, threshold ≤ start ∧
    ∀ m : ℕ, start ≤ m → m ≤ 2 * start → Relation.ReflTransGen Step 3 m

def H2 : Prop :=
  ∀ threshold : ℕ, 1 < threshold → ∃ start : ℕ, threshold ≤ start ∧
    ∀ m : ℕ, start ≤ m → m ≤ 2 * start → Relation.ReflTransGen Step 3 m

theorem H1_holds : H1 := by
  intro threshold hth
  refine ⟨1, hth, ?_⟩
  intro m hm1 hm2
  have hm : m = 1 ∨ m = 2 := by omega
  rcases hm with rfl | rfl
  · have hsq3 : Nat.sqrt 3 = 1 := by
      have h1 : 1 ≤ Nat.sqrt 3 := Nat.le_sqrt.mpr (by norm_num)
      have h2 : Nat.sqrt 3 < 2 := Nat.sqrt_lt'.mpr (by norm_num)
      omega
    exact Relation.ReflTransGen.single (Or.inr hsq3.symm)
  · have hsq6 : Nat.sqrt 6 = 2 := by
      have h1 : 2 ≤ Nat.sqrt 6 := Nat.le_sqrt.mpr (by norm_num)
      have h2 : Nat.sqrt 6 < 3 := Nat.sqrt_lt'.mpr (by norm_num)
      omega
    exact Relation.ReflTransGen.tail
      (Relation.ReflTransGen.single (Or.inl (by norm_num : (6 : ℕ) = Nat.factorial 3)))
      (Or.inr hsq6.symm)

theorem main : H1 → H2 → OMA.R_oeis_a139003_R1.H1 := by
  intro h1 h2 threshold
  rcases Nat.lt_or_ge 1 threshold with h | h
  · exact h2 threshold h
  · exact h1 threshold h

end OMA.R_oeis_a139003_R1_H1_R1
