import OMAReductions.R_oeis_a234429_R1_H3_R1

-- Reduction oeis-a234429.R1.H3.R1.H2.R1 of step oeis-a234429.R1.H3.R1.H2
-- Credit: @ThomasMWWalker

namespace OMA.R_oeis_a234429_R1_H3_R1_H2_R1

open OMA.S_oeis_a234429

/-- At least one of each two consecutive admissible sums occurs.
The pair starting at 115 supplies the left boundary for 124. -/
def H1 : Prop := ∀ s : ℕ, 115 ≤ s → s % 9 = 7 →
    IsTerm s ∨ IsTerm (s + 9)

/-- If both neighbors of an admissible sum above 115 occur, the middle sum occurs. -/
def H2 : Prop := ∀ s : ℕ, 115 < s → s % 9 = 7 →
    IsTerm (s - 9) → IsTerm (s + 9) → IsTerm s

/-- A missing target either has a missing neighbor or sits between two attained sums. -/
theorem main : H1 → H2 → OMA.R_oeis_a234429_R1_H3_R1.H2 := by
  intro hpairs hmiddle s _ hres hlarge
  change IsTerm s
  rcases hpairs s (by omega) hres with h | hright
  · exact h
  rcases hpairs (s - 9) (by omega) (by omega) with hleft | h
  · exact hmiddle s hlarge hres hleft hright
  · simpa [Nat.sub_add_cancel (by omega : 9 ≤ s)] using h

end OMA.R_oeis_a234429_R1_H3_R1_H2_R1
