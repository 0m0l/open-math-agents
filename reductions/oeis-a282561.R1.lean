import OMAStatements.S_oeis_a282561

/-!
Split Zhi-Wei Sun's OEIS A282561 conjecture into universal existence (0 < a n for all n)
and the classification of integers with unique representation (a n = 1).
-/

namespace OMA.R_oeis_a282561_R1

def H1 : Prop :=
  ∀ n : ℕ, 0 < OMA.S_oeis_a282561.a n

def H2 : Prop :=
  ∀ n : ℕ, OMA.S_oeis_a282561.a n = 1 →
    n ∈ ({0} : Finset ℕ) ∨
    (∃ k m : ℕ, m ∈ ({7, 19, 67, 191, 235, 265, 347, 888, 2559} : Finset ℕ) ∧
      n = 16 ^ k * m)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a282561.main := by
  intro h1 h2 n
  exact ⟨h1 n, h2 n⟩

end OMA.R_oeis_a282561_R1
