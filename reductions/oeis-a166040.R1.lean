import OMAStatements.S_oeis_a166040

/-!
# Reduction of OEIS A166040

The target makes three claims about which values the sequence attains, and how often:

1. `∀ m, Odd m → ∃ n, a n = m` — every **odd** `m` occurs at least once (surjectivity onto the odds).
2. `∀ m, Odd m → {n | a n = m}.Infinite` — and in fact occurs **infinitely often**.
3. `∀ m, Even m → ∃ n, a n = m` — every **even** `m` occurs at least once.

These are independent: (1) and (3) concern disjoint value classes, so neither implies the other; and (2) is strictly
stronger than (1) — mere occurrence says nothing about repetition, while infinite occurrence presupposes but does not
give the even case. So the conjunction splits into two surjectivity claims over complementary parity classes plus a
repetition statement, each separately attackable; `main` regroups them.
-/

namespace OMA.R_oeis_a166040_R1

open OMA.S_oeis_a166040

/-- Every odd value occurs. -/
def H1 : Prop := ∀ m : ℕ, Odd m → ∃ n, a n = m

/-- Every odd value occurs infinitely often. -/
def H2 : Prop := ∀ m : ℕ, Odd m → {n : ℕ | a n = m}.Infinite

/-- Every even value occurs. -/
def H3 : Prop := ∀ m : ℕ, Even m → ∃ n, a n = m

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a166040.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a166040_R1
