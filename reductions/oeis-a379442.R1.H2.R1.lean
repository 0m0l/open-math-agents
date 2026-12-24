import OMAReductions.R_oeis_a379442_R1

/-!
# Reduction oeis-a379442.R1.H2.R1: even vs odd composite moduli

The parent says that terms compatible with a composite `m ≥ 2` recur arbitrarily
often. That family splits into even composite moduli (H1) and odd composite
moduli (H2).
-/

-- Credit: @josephabickel

namespace OMA.R_oeis_a379442_R1_H2_R1

open OMA.S_oeis_a379442

/-- Terms compatible with an even composite recur. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, IsA379442 a → ∀ m : ℕ, Even m → 2 ≤ m → ¬ m.Prime → ∀ K : ℕ,
    ∃ n : ℕ, K ≤ n ∧ ¬ Nat.Coprime m (a n) ∧ ExpDiffOne (a n) m

/-- Terms compatible with an odd composite recur. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, IsA379442 a → ∀ m : ℕ, Odd m → 2 ≤ m → ¬ m.Prime → ∀ K : ℕ,
    ∃ n : ℕ, K ≤ n ∧ ¬ Nat.Coprime m (a n) ∧ ExpDiffOne (a n) m

theorem main : H1 → H2 → OMA.R_oeis_a379442_R1.H2 := by
  intro heven hodd a ha m hm hnp K
  rcases Nat.even_or_odd m with h | h
  · exact heven a ha m h hm hnp K
  · exact hodd a ha m h hm hnp K

end OMA.R_oeis_a379442_R1_H2_R1
