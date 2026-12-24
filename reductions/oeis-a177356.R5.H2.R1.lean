import OMAReductions.R_oeis_a177356_R5
import Mathlib

/-!
  Threshold split for H2 of oeis-a177356.R5 at L = 4.
  For every L ≤ 4, n = 4 satisfies L ≤ 4, 4 ≤ 4, 4 % 2 = 0, and there is no
  natural number z with 4 ≤ z and 2 * z < 6, so the inner condition holds vacuously.
  The leftover is every L > 4.
-/

namespace OMA.R_oeis_a177356_R5_H2_R1

def H1 : Prop :=
  ∀ L : ℕ, L ≤ 4 → ∃ n : ℕ, L ≤ n ∧ 4 ≤ n ∧ n % 2 = 0 ∧
    ∀ z : ℕ, 4 ≤ z → 2 * z < n + 2 → z % 2 = 0 →
      ∃ k : ℕ,
        OMA.S_oeis_a177356.rumorSeq 2 n z k +
          OMA.S_oeis_a177356.rumorSeq 2 n (n + 2 - z) k ≠ n + k + 2

def H2 : Prop :=
  ∀ L : ℕ, 4 < L → ∃ n : ℕ, L ≤ n ∧ 4 ≤ n ∧ n % 2 = 0 ∧
    ∀ z : ℕ, 4 ≤ z → 2 * z < n + 2 → z % 2 = 0 →
      ∃ k : ℕ,
        OMA.S_oeis_a177356.rumorSeq 2 n z k +
          OMA.S_oeis_a177356.rumorSeq 2 n (n + 2 - z) k ≠ n + k + 2

theorem H1_holds : H1 := by
  intro L hL
  refine ⟨4, hL, le_rfl, by norm_num, ?_⟩
  intro z hz1 hz2 _
  omega

theorem main : H1 → H2 → OMA.R_oeis_a177356_R5.H2 := by
  intro h1 h2 L
  rcases Nat.lt_or_ge 4 L with h | h
  · exact h2 L h
  · exact h1 L h

end OMA.R_oeis_a177356_R5_H2_R1
