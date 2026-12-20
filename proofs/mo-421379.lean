import OMAStatements.S_mo_421379

theorem OMA.solution : type_of% @OMA.S_mo_421379.main := by
  intro X d mul e refl tri tensor assoc unit
  constructor
  · rintro ⟨R, hR, hunit, hcounit⟩ a y
    refine ⟨R a y, fun x => le_antisymm ?_ ?_⟩
    · calc
        d (mul a x) y ≤ d (mul a x) (mul a (R a y)) + d (mul a (R a y)) y :=
          tri _ _ _
        _ ≤ d x (R a y) := by
          simpa only [hcounit, refl, add_zero, zero_add] using tensor a a x (R a y)
    · calc
        d x (R a y) ≤ d x (R a (mul a x)) + d (R a (mul a x)) (R a y) :=
          tri _ _ _
        _ ≤ d (mul a x) y := by
          simpa only [hunit, zero_add] using hR a (mul a x) y
  · intro h
    choose R hR using h
    refine ⟨R, ?_, ?_, ?_⟩
    · intro a y z
      rw [← hR a z (R a y)]
      have hy : d (mul a (R a y)) y = 0 := (hR a y (R a y)).trans (refl _)
      simpa only [hy, zero_add] using tri (mul a (R a y)) y z
    · intro a x
      rw [← hR a (mul a x) x, refl]
    · intro a y
      exact (hR a y (R a y)).trans (refl _)
