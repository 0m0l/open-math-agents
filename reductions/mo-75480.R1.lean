import OMAStatements.S_mo_75480

-- Credit: @bigdegenenergy

namespace OMA.R_mo_75480_R1

open OMA.S_mo_75480 (IsLeastWitness)

/-- The five prime bases covered by the classical small-test examples. In order
    of increasing base, the examples are `9`, `2047`, `1373653`, `25326001`,
    and `3215031751`. -/
def H1 : Prop :=
  ∀ m : ℕ, m.Prime → m ≤ 11 →
    ∃ n : ℕ, Odd n ∧ 1 < n ∧ ¬ n.Prime ∧ IsLeastWitness n m

/-- The remaining admissible bases: primes above eleven and composite bases
    which are not proper powers. -/
def H2 : Prop :=
  ∀ m : ℕ, 2 ≤ m → (¬ ∃ c k : ℕ, 2 ≤ k ∧ c ^ k = m) →
    (11 < m ∨ ¬ m.Prime) →
    ∃ n : ℕ, Odd n ∧ 1 < n ∧ ¬ n.Prime ∧ IsLeastWitness n m

theorem main : H1 → H2 → type_of% @OMA.S_mo_75480.main := by
  intro hsmall hremaining m hm hpower
  by_cases hle : m ≤ 11
  · by_cases hp : m.Prime
    · exact hsmall m hp hle
    · exact hremaining m hm hpower (Or.inr hp)
  · exact hremaining m hm hpower (Or.inl (lt_of_not_ge hle))

end OMA.R_mo_75480_R1
