import OMAStatements.S_arxiv_2212_04444

namespace OMA.R_arxiv_2212_04444_R1

open OMA.S_arxiv_2212_04444
open Filter
open scoped BigOperators

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (MonotoneOn transition (Set.Ici 1))

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (Tendsto transition atTop (nhds 2))

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2212_04444.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_arxiv_2212_04444_R1
