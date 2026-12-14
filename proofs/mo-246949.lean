import OMAStatements.S_mo_246949
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_246949.main := by
  intro R I J _ _ A _ p q d i j a
  have two : ∀ x : ZMod 2, x + x = 0 := by decide
  refine ⟨fun ha M hM k l => ?_, fun hij M => ?_, fun hij => ?_⟩
  · simp only [OMA.S_mo_246949.rowAdd]
    split_ifs with hk
    · subst hk
      refine add_mem (hM k l) ?_
      have := SetLike.GradedMul.mul_mem ha (hM j l)
      rwa [show p k + p j + (p j + q l + d) = p k + q l + d + (p j + p j) by ring, two, add_zero]
        at this
    · exact hM k l
  · ext k l
    simp only [OMA.S_mo_246949.rowAdd, if_neg (Ne.symm hij)]
    split_ifs with hk
    · rw [neg_mul, add_neg_cancel_right]
    · rfl
  · constructor
    · intro h
      have := h i j
      simpa [Matrix.one_apply, Matrix.single_apply, hij] using this
    · intro ha k l
      by_cases hkl : k = l
      · subst hkl
        have hne : ¬ (i = k ∧ j = k) := fun h => hij (h.1.trans h.2.symm)
        simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.single_apply, hne, if_false,
          add_zero, two]
        exact SetLike.GradedOne.one_mem
      · simp only [Matrix.add_apply, Matrix.one_apply_ne hkl, Matrix.single_apply, zero_add]
        split_ifs with h
        · obtain ⟨rfl, rfl⟩ := h; simpa using ha
        · exact zero_mem _
