import OMAStatements.S_oeis_a221130

namespace OMA.R_oeis_a221130_R1

open OMA.S_oeis_a221130

/-- The proposed witness starts a run of `n` consecutive forms. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → (a n) ∈ {w : ℕ | ∀ i < n, IsForm (w + i)}

/-- Every start of a run of `n` consecutive forms is bounded below by the proposed witness. -/
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → ∀ w ∈ {w : ℕ | ∀ i < n, IsForm (w + i)}, a n ≤ w

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a221130.main := by
  intro h1 h2 n hn
  exact ⟨h1 n hn, fun m hm => h2 n hn m hm⟩

end OMA.R_oeis_a221130_R1
