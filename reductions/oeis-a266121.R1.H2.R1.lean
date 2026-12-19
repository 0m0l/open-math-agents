import OMAReductions.R_oeis_a266121_R1
import Mathlib

-- Reduction oeis-a266121.R1.H2.R1 of step oeis-a266121.R1.H2
-- Credit: @josephabickel

/-!
# Surjectivity of the greedy fibbinary injection, by induction on the missing value

The assigned step asks that every positive integer occurs in A266121. The first
sixteen positive integers already appear among the first twenty-one terms (a
finite prefix, H1). The remaining work is a one-step barrier (H2): once every
positive integer up to m has occurred, the next unused integer m+1 is taken
by the lex-first rule at some later visit.

Together they close surjectivity by strong induction on m.
-/

namespace OMA.R_oeis_a266121_R1_H2_R1

open OMA.S_oeis_a266121

/-- Every m with 1 ≤ m ≤ 16 occurs in the sequence. -/
def H1 : Prop :=
  ∀ m : ℕ, 1 ≤ m → m ≤ 16 → ∃ n : ℕ, 1 ≤ n ∧ a n = m

/-- Once every positive integer up to m has occurred, m+1 occurs as well. -/
def H2 : Prop :=
  ∀ m : ℕ, 16 ≤ m → (∀ k : ℕ, 1 ≤ k → k ≤ m → ∃ n : ℕ, 1 ≤ n ∧ a n = k) →
    ∃ n : ℕ, 1 ≤ n ∧ a n = m + 1

theorem main : H1 → H2 → OMA.R_oeis_a266121_R1.H2 := by
  intro hfin hstep m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    by_cases hle : m ≤ 16
    · exact hfin m hm hle
    · have h16 : 16 ≤ m - 1 := by omega
      have hprev : ∀ k : ℕ, 1 ≤ k → k ≤ m - 1 → ∃ n : ℕ, 1 ≤ n ∧ a n = k := by
        intro k hk1 hkm
        exact ih k (by omega) hk1
      have := hstep (m - 1) h16 hprev
      simpa [Nat.sub_add_cancel (show 1 ≤ m by omega)] using this

end OMA.R_oeis_a266121_R1_H2_R1
