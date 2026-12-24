import OMAStatements.S_mo_310913

/-! Proof of the two-point transport formula for MathOverflow 310913, by @Cameron-Lyons. -/

open OMA.S_mo_310913 in
theorem OMA.solution : type_of% @OMA.S_mo_310913.main := by
  intro p D hp hp1 hD
  constructor
  · intro a b c d hc
    apply mul_le_mul_of_nonneg_left _ hD
    rw [abs_le]
    grind [coupling]
  · let a := min p (1/2)
    refine ⟨a, 1/2-a, p-a, 1/2-(p-a), ?_⟩
    simp only [a, min_def, abs_eq_max_neg, max_def, coupling]
    split_ifs <;> grind
