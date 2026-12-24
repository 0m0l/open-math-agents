import OMAStatements.S_aist_border_rank_3x3_matrix_multiplication

namespace OMA.R_aist_border_rank_3x3_matrix_multiplication_R1

open OMA.S_aist_border_rank_3x3_matrix_multiplication

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (HasBorderRankLE 20)

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (¬ HasBorderRankLE 16)

theorem main : H1 → H2 → type_of% @OMA.S_aist_border_rank_3x3_matrix_multiplication.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_aist_border_rank_3x3_matrix_multiplication_R1
