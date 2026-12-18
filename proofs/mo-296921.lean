import OMAStatements.S_mo_296921


theorem OMA.solution : type_of% @OMA.S_mo_296921.main := by
  classical
  let T := fun x => if Irrational x then 0 else x
  refine ⟨T, ⟨Real.sqrt 2, 1, ?_⟩, ?_⟩
  · simp [T, irrational_sqrt_two, (Real.sqrt_pos.2 zero_lt_two).ne]
  · intro N hN a u
    by_cases h : Irrational u
    · obtain ⟨v, hv, hv₁, hv₂⟩ := exists_irrational_btwn (by linarith : a*u < a*u + N)
      refine ⟨v, max_le ?_ ?_⟩
      · rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
      · simpa [T, h, hv] using hN.le
    · obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn (by linarith : a*u < a*u + N)
      have he : ‖a*u - (q : ℝ)‖ ≤ N := by
        rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
      exact ⟨q, max_le he (by simpa [T, h] using he)⟩

