import OMAStatements.S_mo_334806

/-
Source: https://mathoverflow.net/questions/334806
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)
-/

open OMA.S_mo_334806

private theorem flat {K L : Type} [Field K] [LieRing L] [LieAlgebra K L]
    (p q r : L) (a b c d : K)
    (h1 : ⁅p, q + r⁆ = 0) (h2 : ⁅q, p + r⁆ = 0) (hc : b * d = a * d + b * c) :
    ⁅a • p + b • q, c • p + d • r⁆ = 0 := by
  have e1 : ⁅p, r⁆ = -⁅p, q⁆ := by
    rw [lie_add] at h1
    exact eq_neg_of_add_eq_zero_right h1
  have e3 : ⁅q, p⁆ = -⁅p, q⁆ := (lie_skew q p).symm
  have e2 : ⁅q, r⁆ = ⁅p, q⁆ := by
    rw [lie_add] at h2
    rw [eq_neg_of_add_eq_zero_right h2, e3, neg_neg]
  have key : ⁅a • p + b • q, c • p + d • r⁆ = (b * d - a * d - b * c) • ⁅p, q⁆ := by
    simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, e1, e2, e3]
    module
  rw [key, hc]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_334806.main := by
  intro K L _ _ _ t12 t13 t23 z1 z2 z3 h1 h2 h3 n12 n13 n23
  have a12 : z1 - z2 ≠ 0 := sub_ne_zero.mpr n12
  have a13 : z1 - z3 ≠ 0 := sub_ne_zero.mpr n13
  have a23 : z2 - z3 ≠ 0 := sub_ne_zero.mpr n23
  have a21 : z2 - z1 ≠ 0 := sub_ne_zero.mpr (Ne.symm n12)
  have a31 : z3 - z1 ≠ 0 := sub_ne_zero.mpr (Ne.symm n13)
  have a32 : z3 - z2 ≠ 0 := sub_ne_zero.mpr (Ne.symm n23)
  refine ⟨?_, ?_, ?_⟩
  · exact flat t12 t13 t23 _ _ _ _ h1 h2 (by field_simp; ring)
  · rw [add_comm (_ • t12) (_ • t13)]
    exact flat t13 t12 t23 _ _ _ _ h2 h1 (by field_simp; ring)
  · rw [add_comm (_ • t12) (_ • t23), add_comm (_ • t13) (_ • t23)]
    exact flat t23 t12 t13 _ _ _ _ h3 (by rw [add_comm]; exact h1) (by field_simp; ring)
