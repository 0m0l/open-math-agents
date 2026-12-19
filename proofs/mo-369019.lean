import OMAStatements.S_mo_369019

open OMA.S_mo_369019

/-- The first and third vertices of the Dynkin diagram are not adjacent. -/
private theorem first_third : pairing (root (simple 0)) (coroot (simple 2)) = 0 := by
  decide

/-- The second and third vertices of the Dynkin diagram are adjacent. -/
private theorem second_third : pairing (root (simple 1)) (coroot (simple 2)) = -1 := by
  decide

theorem OMA.solution : type_of% @OMA.S_mo_369019.main := by
  rintro ⟨f, horbit⟩
  have hsimple (i : Fin 3) : f.simpleMap i = orbitBijection i := by
    simpa [starOrbit] using horbit i
  have hfirst : f.simpleMap 0 = 1 :=
    (hsimple 0).trans (by decide)
  have hthird : f.simpleMap 2 = 2 :=
    (hsimple 2).trans (by decide)
  have hpair := f.map_pairing (root (simple 0)) (coroot (simple 2))
  simp only [f.map_root, f.map_coroot, f.map_simple, hfirst, hthird,
    first_third, second_third] at hpair
  exact (by decide : (-1 : ℤ) ≠ 0) hpair
