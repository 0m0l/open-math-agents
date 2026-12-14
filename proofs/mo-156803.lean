import OMAStatements.S_mo_156803
open OMA.S_mo_156803 PadicInt
-- u = 5 (a unit since its 2-adic norm is 1) and v = 1 agree mod 4; mapping 2*5 = 2*(e 1)^2 to
-- ZMod 16 gives a contradiction checked by decide.
theorem OMA.solution : type_of% @OMA.S_mo_156803.main :=
  ⟨(isUnit_iff.2 ((norm_natCast_eq_one_iff (n := 5)).2 (by norm_num))).unit, 1,
    by unfold discr; simp [map_ofNat]; decide, fun ⟨e, he⟩ => (by decide : ∀ t : ZMod 16, 2 * 5 ≠ 2 * t^2) _
      (by simpa [map_ofNat] using congrArg (toZModPow 4) (he 1))⟩
