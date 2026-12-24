import OMAStatements.S_ranking_general_graphs

namespace OMAPf

theorem key (S m F : ℕ) (h : ¬ (10000 * S < 7235 * m * F)) : 64 * m * F ≤ 100 * S := by
  have h' : 7235 * (m * F) ≤ 10000 * S := by
    rw [← Nat.mul_assoc]
    exact Nat.le_of_not_lt h
  rw [Nat.mul_assoc]
  omega

end OMAPf

theorem OMA.solution : type_of% @OMA.S_ranking_general_graphs.main := by
  refine or_iff_not_imp_right.mpr ?_
  intro hB n m E hG hM
  apply OMAPf.key
  intro hlt
  exact hB ⟨n, m, E, hG, hM, hlt⟩
