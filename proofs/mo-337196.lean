import OMAStatements.S_mo_337196

/-!
Source: https://mathoverflow.net/questions/337196
Credit: @Kay0k1

Conditional pseudo-null ascent over a common commutative coefficient ring. At every tested height-one prime, if the base and the norm kernel have annihilators outside the prime, so does the upstairs module. No arithmetic claim on the norm kernel.
-/

theorem OMA.solution : type_of% @OMA.S_mo_337196.main := by
  intro R X Y _ _ _ _ _ N P hp
  rintro ⟨a, ha, ax⟩ ⟨b, hb, by0⟩
  refine ⟨b*a, fun h => (hp.mem_or_mem h).elim hb ha, fun y => ?_⟩
  rw [mul_smul]
  apply by0
  rw [map_smul, ax]
