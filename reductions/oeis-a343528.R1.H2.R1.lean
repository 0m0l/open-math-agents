import OMAReductions.R_oeis_a343528_R1

-- Reduction oeis-a343528.R1.H2.R1 of step oeis-a343528.R1.H2
-- Credit: @Genovia35

/-!
# oeis-a343528.R1.H2: split off a second finite band

* `H1`: the finite band `300 < n ≤ 5000`, a decidable check (one witness per `n`).
* `H2`: the open tail `n > 5000` of Sun's conjecture.
-/

namespace OMA.R_oeis_a343528_R1_H2_R1

open OMA.S_oeis_a343528

/-- The finite band `300 < n ≤ 5000`. -/
def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 5000 →
    ∃ x y z w : ℕ, 0 < w ∧ x ^ 4 + T y ^ 2 + T z + 2 ^ w = n

/-- The open tail `n > 5000`. -/
def H2 : Prop :=
  ∀ n : ℕ, 5000 < n →
    ∃ x y z w : ℕ, 0 < w ∧ x ^ 4 + T y ^ 2 + T z + 2 ^ w = n

theorem main : H1 → H2 → OMA.R_oeis_a343528_R1.H2 := by
  intro h1 h2 n hn _
  rcases Nat.lt_or_ge 5000 n with hN | hN
  · exact h2 n hN
  · exact h1 n hn hN

end OMA.R_oeis_a343528_R1_H2_R1
