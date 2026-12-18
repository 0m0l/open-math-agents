import OMAStatements.S_oeis_a306240

namespace OMA.R_oeis_a306240_R1

open OMA.S_oeis_a306240

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ n : ℕ, 0 < representationCount n)

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (∀ n : ℕ, representationCount n = 1 → n ∈ [0, 11, 17, 18, 47, 108, 109, 234, 359])

/-- Component 3 of the original conjunction. -/
def H3 : Prop :=
  (∀ n : ℕ, ∃ x y z w : ℕ, x ≤ 2 ∧ n = x ^ 6 + y ^ 3 + z * (z + 1) + w * (w + 1))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a306240.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a306240_R1
