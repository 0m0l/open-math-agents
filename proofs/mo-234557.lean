import OMAStatements.S_mo_234557

/-!
Source: https://mathoverflow.net/questions/234557
Credit: @Kay0k1

Two-cell Thom spectrum criterion on stable stems. Given exactness at the bottom cell, injectivity in every degree is equivalent to vanishing of every attaching map on stems. The topological exact sequence is input, not constructed.
-/

theorem OMA.solution : type_of% @OMA.S_mo_234557.main := by
  intro A B C _ _ _ a i ex
  constructor
  · intro h n
    ext y
    apply h n
    change i n (a n y) = i n 0
    rw [map_zero]
    exact (ex n _).2 ⟨y, rfl⟩
  · intro h n x y e
    have z : i n (x - y) = 0 := by rw [map_sub, e, sub_self]
    obtain ⟨w, hw⟩ := (ex n _).1 z
    rw [h n] at hw
    exact sub_eq_zero.mp hw.symm
