import OMAStatements.S_oeis_a128939

namespace OMA.R_oeis_a128939_R1

open OMA.S_oeis_a128939

/-- The predicted maximum product is attained for every positive `n`. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → prediction n ∈ products n

/-- Every product is bounded by the predicted maximum for every positive `n`. -/
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → ∀ m ∈ products n, m ≤ prediction n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a128939.main := by
  intro h1 h2 n hn
  exact ⟨h1 n hn, fun m hm => h2 n hn m hm⟩

end OMA.R_oeis_a128939_R1
