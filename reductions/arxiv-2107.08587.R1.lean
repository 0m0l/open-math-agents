import OMAStatements.S_arxiv_2107_08587

namespace OMA.R_arxiv_2107_08587_R1

open OMA.S_arxiv_2107_08587

/-- The proposed least value belongs to the defining set. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ((2 : ℚ) ^ n * (1 + 8 * (c n : ℚ))) ∈ {t : ℚ | ∃ ε : B n, IsREPlus n ε ∧ ε ≠ 1 ∧ ε ≠ -1 ∧ t = Algebra.trace ℚ (B n) (ε ^ 2)}

/-- Every element of the defining set has the proposed least value as its bound. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ m ∈ {t : ℚ | ∃ ε : B n, IsREPlus n ε ∧ ε ≠ 1 ∧ ε ≠ -1 ∧ t = Algebra.trace ℚ (B n) (ε ^ 2)}, ((2 : ℚ) ^ n * (1 + 8 * (c n : ℚ))) ≤ m

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2107_08587.main := by
  intro h1 h2 n hn
  exact ⟨h1 n hn, fun m hm => h2 n hn m hm⟩

end OMA.R_arxiv_2107_08587_R1
