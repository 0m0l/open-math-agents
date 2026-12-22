import OMAStatements.S_oeis_a338347

-- Reduction oeis-a338347.R1 of A338347: a(n) = index k such that A338338(k) = n, or -1 if n does not appear in A338338.
-- Credit: @EN1AK
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a338347_R1

open OMA.S_oeis_a338347

/-- Base case of the induction on a positive integer that has not yet appeared. -/
def H1 : Prop :=
  ∀ s : ℕ → ℕ, IsLexEarliest s → ∃ i : ℕ, s i = 1

/-- Prime case, with every smaller positive integer already available. -/
def H2 : Prop :=
  ∀ s : ℕ → ℕ, IsLexEarliest s → ∀ m : ℕ, m.Prime →
    (∀ k : ℕ, k < m → 0 < k → ∃ i : ℕ, s i = k) → ∃ i : ℕ, s i = m

/-- Composite case, with every smaller positive integer already available. -/
def H3 : Prop :=
  ∀ s : ℕ → ℕ, IsLexEarliest s → ∀ m : ℕ, 1 < m → ¬ m.Prime →
    (∀ k : ℕ, k < m → 0 < k → ∃ i : ℕ, s i = k) → ∃ i : ℕ, s i = m

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a338347.main := by
  intro hbase hprime hcomp s hs m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    by_cases hm1 : m = 1
    · subst m
      exact hbase s hs
    by_cases hp : m.Prime
    · apply hprime s hs m hp
      intro k hkm hk
      exact ih k hkm hk
    · apply hcomp s hs m (by omega) hp
      intro k hkm hk
      exact ih k hkm hk

end OMA.R_oeis_a338347_R1
