import OMAReductions.R_oeis_a135730_R2

-- Reduction oeis-a135730.R2.H2.R1 of step oeis-a135730.R2.H2
-- Credit: @Genovia35

/-!
# oeis-a135730.R2.H2: split off the finite band `1000 ≤ n < 10000`

* `H1`: starting values `1000 ≤ n < 10000` reach `1`, `5` or `17`. This is a finite computation
  (at most `234` steps).
* `H2`: starting values from `10000` on, the open tail.
-/

namespace OMA.R_oeis_a135730_R2_H2_R1

/-- Starting values `1000 ≤ n < 10000` reach `1`, `5` or `17`. -/
def H1 : Prop := ∀ n : ℕ, 1000 ≤ n → n < 10000 → ∃ k : ℕ, OMA.S_oeis_a135730.threexMinusOne^[k] n = 1 ∨ OMA.S_oeis_a135730.threexMinusOne^[k] n = 5 ∨ OMA.S_oeis_a135730.threexMinusOne^[k] n = 17

/-- Starting values from `10000` on reach `1`, `5` or `17`: the open tail. -/
def H2 : Prop := ∀ n : ℕ, 10000 ≤ n → ∃ k : ℕ, OMA.S_oeis_a135730.threexMinusOne^[k] n = 1 ∨ OMA.S_oeis_a135730.threexMinusOne^[k] n = 5 ∨ OMA.S_oeis_a135730.threexMinusOne^[k] n = 17

theorem main : H1 → H2 → OMA.R_oeis_a135730_R2.H2 := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge n 10000 with c | c
  · exact h1 n hn c
  · exact h2 n c

end OMA.R_oeis_a135730_R2_H2_R1
