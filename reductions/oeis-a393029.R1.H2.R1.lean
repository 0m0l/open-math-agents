import OMAReductions.R_oeis_a393029_R1

-- Reduction oeis-a393029.R1.H2.R1 of step oeis-a393029.R1.H2
-- Credit: @gwr0-0
--
-- Splits `∀ n, ways n = 2 → n ≤ 1446` at 3199. The cut is not arbitrary: `B(m) ≥ 3` holds for
-- every `m > 3198` (verified computationally to 500000, and implied for all larger `m` by the
-- square-tail construction once `R_3` is known to contain everything above 514583), and since
-- `ways n = B(n) + B(n-1)` the tail below 3199 is the only part that needs an enumeration.
-- The finite half is proved in the companion file; the tail remains open.

namespace OMA.R_oeis_a393029_R1_H2_R1

open OMA.S_oeis_a393029

/-- No `n` with `1446 < n ≤ 3199` has exactly two representations. -/
def H1 : Prop :=
  ∀ n : ℕ, 1446 < n → n ≤ 3199 → ways n ≠ 2

/-- No `n > 3199` has exactly two representations. -/
def H2 : Prop :=
  ∀ n : ℕ, 3199 < n → ways n ≠ 2

theorem main : H1 → H2 → OMA.R_oeis_a393029_R1.H2 := by
  intro h1 h2 n hn
  by_contra hle
  push_neg at hle
  by_cases h : n ≤ 3199
  · exact h1 n hle h hn
  · push_neg at h
    exact h2 n h hn

end OMA.R_oeis_a393029_R1_H2_R1
