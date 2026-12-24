import OMAStatements.S_mo_139914

open Polynomial OMA.S_mo_139914

theorem OMA.solution : type_of% @OMA.S_mo_139914.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ _ t y z
    let p : R[X] := C (t ^ 2 * z) * X ^ 2 + C (y ^ 2 * z + t ^ 3 * y * z ^ 2)
    have hp : p.natDegree < 3 := by
      refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt ?_ ?_)
      · exact lt_of_le_of_lt (natDegree_C_mul_le _ _) (by simp)
      · rw [natDegree_C]
        decide
    have hm : (cubic t y z).Monic := by
      exact monic_X_pow_sub (p := p) (degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hp))
    refine ⟨?_, hm.free_adjoinRoot, hm.finite_adjoinRoot⟩
    change (X ^ 3 - p).natDegree = 3
    rw [natDegree_sub_eq_left_of_natDegree_lt (by simpa using hp), natDegree_X_pow]
  · intro K _ t x y z ht
    have h : (cubic t (t ^ 3 * y) z).eval (t ^ 2 * x) =
        t ^ 6 * (cubic 1 y z).eval x := by
      simp [cubic]
      ring
    rw [h, mul_eq_zero, or_iff_right (pow_ne_zero 6 ht)]
  · intro K _ x y
    simp [cubic, sub_eq_zero]
    constructor
    · intro h
      by_cases hx : x = 0
      · subst x
        simp at h
        have hy : y = 0 := (sq_eq_zero_iff).mp h.symm
        exact ⟨0, by simp, by simp [hy]⟩
      have hs : x = (y / x) ^ 2 := by
        rw [div_pow, eq_div_iff (pow_ne_zero 2 hx), ← h]
        ring
      refine ⟨y / x, hs, ?_⟩
      rw [pow_succ, ← hs, mul_div_cancel₀ _ hx]
    · rintro ⟨s, rfl, rfl⟩
      ring
