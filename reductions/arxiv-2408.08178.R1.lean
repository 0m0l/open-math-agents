import OMAStatements.S_arxiv_2408_08178

namespace OMA.R_arxiv_2408_08178_R1

open OMA.S_arxiv_2408_08178

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (HasMatrixCoefficientProperty ℂ (fun z => IsAlgebraic ℚ (Complex.exp z)))

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (∀ (p : ℕ) [Fact p.Prime], HasMatrixCoefficientProperty ℂ_[p] (IsPadicLogValue p))

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2408_08178.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_arxiv_2408_08178_R1
