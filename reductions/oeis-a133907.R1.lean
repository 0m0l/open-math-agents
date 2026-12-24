import OMAStatements.S_oeis_a133907

namespace OMA.R_oeis_a133907_R1

open OMA.S_oeis_a133907

/-- The prime-power-sum least prime assertion. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → IsLeast {p : ℕ | p.Prime ∧ powerSum n p ≡ (n : ℤ) [ZMOD (p : ℤ)]} (a n)

/-- The separate lower bound comparing the two sequences. -/
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → A317358 n ≤ a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a133907.main := by
  intro h1 h2 n hn
  exact ⟨h1 n hn, h2 n hn⟩

end OMA.R_oeis_a133907_R1
