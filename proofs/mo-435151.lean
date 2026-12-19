import OMAStatements.S_mo_435151

/-!
# Proof of OMA.S_mo_435151.main

We prove the equivalence between closed-hemisphere feasibility over the unit Euclidean sphere
and feasibility over normal vectors with at least one coordinate equal to `1` or `-1`, by positive
homogeneous rescaling.
-/

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_435151.main := by
  intro k n x S
  constructor
  · rintro ⟨u, hu_sq, hu_nonneg⟩
    have hu_nz : ∃ j : Fin (k + 1), u j ≠ 0 := by
      by_contra h
      push Not at h
      simp [h] at hu_sq
    rcases hu_nz with ⟨j, hj⟩
    let c : ℝ := |u j|
    have hc_pos : 0 < c := abs_pos.mpr hj
    refine ⟨j, fun l => u l / c, ?_, ?_⟩
    · rcases lt_or_gt_of_ne hj with hlt | hgt
      · right
        have hc : c = -u j := abs_of_neg hlt
        dsimp only
        rw [hc, div_neg_eq_neg_div, div_self hlt.ne]
      · left
        have hc : c = u j := abs_of_pos hgt
        dsimp only
        rw [hc, div_self hgt.ne']
    · intro i hi
      simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
      exact div_nonneg (hu_nonneg i hi) hc_pos.le
  · rintro ⟨j, v, hvj, hv_nonneg⟩
    have hvj_sq : v j ^ 2 = 1 := by
      rcases hvj with h | h <;> simp [h]
    have hsum_ge : 1 ≤ ∑ l : Fin (k + 1), v l ^ 2 := by
      calc (1 : ℝ) = v j ^ 2 := hvj_sq.symm
        _ ≤ ∑ l : Fin (k + 1), v l ^ 2 :=
          Finset.single_le_sum (fun l _ => sq_nonneg (v l)) (Finset.mem_univ j)
    have hsum_pos : 0 < ∑ l : Fin (k + 1), v l ^ 2 := lt_of_lt_of_le zero_lt_one hsum_ge
    let r : ℝ := Real.sqrt (∑ l : Fin (k + 1), v l ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hsum_pos
    refine ⟨fun l => v l / r, ?_, ?_⟩
    · simp_rw [div_pow, ← Finset.sum_div, r, Real.sq_sqrt hsum_pos.le, div_self hsum_pos.ne']
    · intro i hi
      simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
      exact div_nonneg (hv_nonneg i hi) hr_pos.le
