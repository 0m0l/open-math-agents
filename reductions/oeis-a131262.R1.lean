import OMAStatements.S_oeis_a131262

namespace OMA.R_oeis_a131262_R1

open OMA.S_oeis_a131262

/-- The proposed least value belongs to the defining set. -/
def H1 : Prop :=
  ∀ n : ℕ, ((2 ^ (2 * n) - 2 ^ n / 2)) ∈ {k : ℕ | 1 ≤ k ∧ A130654 k = n}

/-- Every element of the defining set has the proposed least value as its bound. -/
def H2 : Prop :=
  ∀ n : ℕ, ∀ m ∈ {k : ℕ | 1 ≤ k ∧ A130654 k = n}, ((2 ^ (2 * n) - 2 ^ n / 2)) ≤ m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a131262.main := by
  intro h1 h2 n
  exact ⟨h1 n, fun m hm => h2 n m hm⟩

end OMA.R_oeis_a131262_R1
