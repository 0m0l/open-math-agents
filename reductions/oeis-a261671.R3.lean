import OMAStatements.S_oeis_a261671

/-!
Reduction oeis-a261671.R3 of A261671: iterating 4m+1 -> 12m+3, 4m+3 -> 2m+1 from an odd number
reaches 1, 9 or 33. Split by the residue class modulo 4: the two classes follow different
one-step rules, so they are left as H1 and H2. The target follows by an exhaustive mod-4 split.
Credit: @jacklarmer
-/

namespace OMA.R_oeis_a261671_R3

open OMA.S_oeis_a261671

/-- Odd inputs congruent to 1 modulo 4. -/
def H1 : Prop := ∀ d : ℕ, Odd d → d % 4 = 1 → ∃ k : ℕ, f^[k] d ∈ ({1, 9, 33} : Finset ℕ)

/-- Odd inputs congruent to 3 modulo 4. -/
def H2 : Prop := ∀ d : ℕ, Odd d → d % 4 = 3 → ∃ k : ℕ, f^[k] d ∈ ({1, 9, 33} : Finset ℕ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a261671.main := by
  intro h1 h2 d hd
  have hodd : d % 2 = 1 := Nat.odd_iff.mp hd
  rcases (by omega : d % 4 = 1 ∨ d % 4 = 3) with h | h
  · exact h1 d hd h
  · exact h2 d hd h

end OMA.R_oeis_a261671_R3
