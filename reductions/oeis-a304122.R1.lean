import OMAStatements.S_oeis_a304122

/-!
Split the even and odd representation conjectures in OEIS A304122 into H1 and H2.
-/

namespace OMA.R_oeis_a304122_R1

def H1 : Prop :=
  ∀ n : ℕ, Even n → 4 < n → ∃ p t : ℕ, p.Prime ∧ OMA.S_oeis_a304122.InSeq t ∧ n = p + t

def H2 : Prop :=
  ∀ n : ℕ, Odd n → 8 < n → ∃ p t : ℕ, p.Prime ∧ OMA.S_oeis_a304122.InSeq t ∧ n = p + 2 * t

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a304122.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a304122_R1
