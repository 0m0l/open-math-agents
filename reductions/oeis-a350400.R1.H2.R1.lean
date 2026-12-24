import OMAReductions.R_oeis_a350400_R1
import Mathlib

/-!
  Threshold split for H2 of oeis-a350400.R1 at m = 3.
  For m ≤ 3, k = 58415 and d = 12 satisfy k % 2 = 1, 0 < d, and for each i < 3
  with t = (i + 1) * d, t^2 < k and k - t, k + t, k - t^2 are all prime.
  The leftover is every m > 3.
-/

namespace OMA.R_oeis_a350400_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, m ≤ 3 → ∃ k d : ℕ, k % 2 = 1 ∧ 0 < d ∧
    ∀ i : Fin m, let t := (i.1 + 1) * d
      t*t < k ∧ (k-t).Prime ∧ (k+t).Prime ∧ (k-t*t).Prime

def H2 : Prop :=
  ∀ m : ℕ, 3 < m → ∃ k d : ℕ, k % 2 = 1 ∧ 0 < d ∧
    ∀ i : Fin m, let t := (i.1 + 1) * d
      t*t < k ∧ (k-t).Prime ∧ (k+t).Prime ∧ (k-t*t).Prime

theorem H1_holds : H1 := by
  intro m hm
  refine ⟨58415, 12, by norm_num, by norm_num, ?_⟩
  intro ⟨i, hi⟩
  have hi3 : i < 3 := lt_of_lt_of_le hi hm
  dsimp only
  interval_cases i <;> refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem main : H1 → H2 → OMA.R_oeis_a350400_R1.H2 := by
  intro h1 h2 m
  rcases Nat.lt_or_ge 3 m with h | h
  · exact h2 m h
  · exact h1 m h

end OMA.R_oeis_a350400_R1_H2_R1
