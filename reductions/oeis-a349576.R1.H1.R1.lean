import OMAReductions.R_oeis_a349576_R1
import Mathlib

/-!
  Threshold split for H1 of oeis-a349576.R1 at k = 20.
  For every k ≤ 20, n = 50 has exactly 10 indices i < 50 with 1 < gcd((pair i).2, (pair i).1),
  so 3 * 10 + k ≤ 50. The leftover is every k > 20.
-/

namespace OMA.R_oeis_a349576_R1_H1_R1
open Finset OMA.S_oeis_a349576

private def pairFast : ℕ → ℕ × ℕ
  | 0 => (1, 5)
  | n + 1 => let p := pairFast n; (p.2, (p.2 + p.1) / Nat.gcd p.2 p.1 + 1)

private lemma pair_eq_fast (n : ℕ) : pair n = pairFast n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pair, pairFast, ih]

private lemma card_50 : ((range 50).filter (fun i => 1 < (pair i).2.gcd (pair i).1)).card = 10 := by
  simp_rw [pair_eq_fast]
  decide

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 20 → ∃ n : ℕ,
    3 * ((range n).filter (fun i => 1 < (pair i).2.gcd (pair i).1)).card + k ≤ n

def H2 : Prop :=
  ∀ k : ℕ, 20 < k → ∃ n : ℕ,
    3 * ((range n).filter (fun i => 1 < (pair i).2.gcd (pair i).1)).card + k ≤ n

theorem H1_holds : H1 := by
  intro k hk
  refine ⟨50, ?_⟩
  rw [card_50]
  omega

theorem main : H1 → H2 → OMA.R_oeis_a349576_R1.H1 := by
  intro h1 h2 k
  rcases Nat.lt_or_ge 20 k with h | h
  · exact h2 k h
  · exact h1 k h

end OMA.R_oeis_a349576_R1_H1_R1
