import OMAReductions.R_oeis_a206246_R1
import Mathlib

/-!
  Threshold split for H1 of oeis-a206246.R1 at B = 28.
  For every B ≤ 28, N = 29 satisfies N > B and Nat.log 2 29 = 4, so
  29 / (10 * Nat.log 2 29) = 29 / 40 = 0 ≤ card. The leftover is every B > 28.
-/

namespace OMA.R_oeis_a206246_R1_H1_R1

def H1 : Prop :=
  ∀ B : ℕ, B ≤ 28 → ∃ N > B,
    N / (10 * Nat.log 2 N) ≤ ((Finset.Ico N (2 * N)).filter
      (fun n => n < 2 * (n ^ 2 + 1).minFac)).card

def H2 : Prop :=
  ∀ B : ℕ, 28 < B → ∃ N > B,
    N / (10 * Nat.log 2 N) ≤ ((Finset.Ico N (2 * N)).filter
      (fun n => n < 2 * (n ^ 2 + 1).minFac)).card

theorem H1_holds : H1 := by
  intro B hB
  refine ⟨29, by omega, ?_⟩
  have hlog : Nat.log 2 29 = 4 := by decide
  rw [hlog]
  norm_num

theorem main : H1 → H2 → OMA.R_oeis_a206246_R1.H1 := by
  intro h1 h2 B
  rcases Nat.lt_or_ge 28 B with h | h
  · exact h2 B h
  · exact h1 B h

end OMA.R_oeis_a206246_R1_H1_R1
