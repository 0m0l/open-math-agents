import OMAStatements.S_oeis_a123737

namespace OMA.R_oeis_a123737_R1

open OMA.S_oeis_a123737

/-- The positive least-index assertion. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → IsLeast {m : ℕ | 1 ≤ m ∧ a m = n} (A001652 n).toNat

/-- The negative least-index assertion. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → IsLeast {m : ℕ | 1 ≤ m ∧ a m = -(n : ℤ)} (A001108 n).toNat

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a123737.main := by
  intro h1 h2 n hn
  exact ⟨h1 n hn, h2 n hn⟩

end OMA.R_oeis_a123737_R1
