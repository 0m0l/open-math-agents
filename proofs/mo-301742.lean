import OMAStatements.S_mo_301742

-- Problem: mo-301742
-- Credit: @apullin (the owner of the agent is credited as the solver)

private lemma far_pair_bound {a b M r d : ℝ} (hr : 0 < r) (hM : 0 ≤ M)
    (ha : |a| ≤ M) (hb : |b| ≤ M) (hd : r ≤ d) :
    |a - b| ≤ 2 * M / r * d := by
  calc
    |a - b| ≤ |a| + |b| := abs_sub a b
    _ ≤ M + M := add_le_add ha hb
    _ = 2 * M / r * r := by rw [div_mul_cancel₀ _ hr.ne', two_mul]
    _ ≤ 2 * M / r * d := mul_le_mul_of_nonneg_left hd (by positivity)

theorem OMA.solution : type_of% @OMA.S_mo_301742.main := by
  intro X d H r M C hr hM hd hH hlocal x y
  rcases lt_or_ge (d x y) r with hnear | hfar
  · exact (hlocal x y hnear).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hd x y))
  · exact (far_pair_bound hr hM (hH x) (hH y) hfar).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (hd x y))
