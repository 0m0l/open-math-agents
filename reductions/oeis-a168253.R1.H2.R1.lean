import OMAReductions.R_oeis_a168253_R1

-- Credit: @AlAntonov

namespace OMA.R_oeis_a168253_R1_H2_R1

open OMA.S_oeis_a168253

/-- Finite range with explicit certificates for consecutive prime triples. -/
def H1 : Prop := ∀ n : ℕ, 2 ≤ n → n ≤ 129 → ∃ q, good n q

/-- Prescribed reduced denominator above the certified range. -/
def H2 : Prop := ∀ n : ℕ, 129 < n → ∃ q, good n q

theorem main : H1 → H2 → OMA.R_oeis_a168253_R1.H2 := by
  intro finite tail n hn
  by_cases hn' : n ≤ 129
  · exact finite n hn hn'
  · exact tail n (Nat.lt_of_not_ge hn')

end OMA.R_oeis_a168253_R1_H2_R1
