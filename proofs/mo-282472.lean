import OMAStatements.S_mo_282472
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_282472.main := by
  intro X pair P Q proj branch oracle h1 h2 h3 h4
  have hQP : Q = P := by
    apply Set.Subset.antisymm
    · intro A hA; rw [← h4]; exact h3 hA
    · exact h2
  have hO : oracle = P := by
    apply Set.Subset.antisymm
    · intro A hA
      apply hA P subset_rfl
      intro T hT U hU V hV
      rw [hQP] at hT
      exact h1 T hT U hU V hV
    · intro A hA C hPC _
      exact hPC hA
  rw [hO, h4, hQP]
