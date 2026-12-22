import OMAReductions.R_oeis_a349945_R2_H1_R1

-- Reduction oeis-a349945.R2.H1.R1.H1.R1 of step oeis-a349945.R2.H1.R1.H1
-- Credit: @Genovia35

/-!
A349945, existence of a representation `n = x^4 + y^2 + (z^4 + w^2)/5` for odd `n`.

`H1` is the finite head: every odd `n < 1000` has a representation (an explicit table).
`H2` is the tail: every odd `n ≥ 1000` has one. The tail is Sun's conjecture for odd `n`;
it asks that `5n - 5x^4 - z^4` be of the form `5y^2 + w^2` for some `x, z`, a condition on a
binary form for which no covering argument is known.
-/

namespace OMA.R_oeis_a349945_R2_H1_R1_H1_R1

open OMA.S_oeis_a349945

def H1 : Prop := ∀ n : ℕ, Odd n → n < 1000 → ∃ x y z w : ℕ, P n x y z w

def H2 : Prop := ∀ n : ℕ, Odd n → 1000 ≤ n → ∃ x y z w : ℕ, P n x y z w

theorem main : H1 → H2 → OMA.R_oeis_a349945_R2_H1_R1.H1 := by
  intro head tail n odd
  rcases Nat.lt_or_ge n 1000 with small | large
  · exact head n odd small
  · exact tail n odd large

end OMA.R_oeis_a349945_R2_H1_R1_H1_R1
