import OMAReductions.R_oeis_a387231_R1

-- Reduction oeis-a387231.R1.H1.R1 of step oeis-a387231.R1.H1
-- Credit: @Genovia35

/-!
# oeis-a387231.R1.H1: split off the finite band of odd `m ≤ 15`

* `H1`: every odd square `m ^ 2` with `m ≤ 15` occurs. This is a finite computation: `225` is
  `a(238)`, so the first `238` terms suffice. Each term can be certified by checking that it is
  admissible and that no smaller number is.
* `H2`: the open tail of odd `m > 15`.
-/

namespace OMA.R_oeis_a387231_R1_H1_R1

open OMA.S_oeis_a387231

/-- Odd squares `m ^ 2` with `m ≤ 15` occur in the sequence. -/
def H1 : Prop := ∀ m : ℕ, 1 ≤ m → m ≤ 15 → Odd m → ∃ n : ℕ, 1 ≤ n ∧ a n = m ^ 2

/-- Odd squares `m ^ 2` with `m > 15` occur in the sequence: the open tail. -/
def H2 : Prop := ∀ m : ℕ, 15 < m → Odd m → ∃ n : ℕ, 1 ≤ n ∧ a n = m ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a387231_R1.H1 := by
  intro h1 h2 m hm hodd
  rcases Nat.lt_or_ge 15 m with c | c
  · exact h2 m c hodd
  · exact h1 m hm c hodd

end OMA.R_oeis_a387231_R1_H1_R1
