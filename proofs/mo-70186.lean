import OMAStatements.S_mo_70186

section
open OMA.S_mo_70186

theorem OMA.solution : type_of% @OMA.S_mo_70186.main := by
  intro R _
  refine ⟨?_, ?_, ?_⟩
  · intro u
    refine ⟨u, rfl, ?_⟩
    intro m hm
    exact Units.ext hm
  · refine ⟨fun x y => ?_⟩
    induction x using Quotient.inductionOn with
    | h a =>
      induction y using Quotient.inductionOn with
      | h b =>
        apply Quotient.sound
        exact ⟨b, a, b.isUnit, a.isUnit, mul_comm a b⟩
  · intro M _ α
    constructor
    · intro hsub m
      have hq : ((charCon α).mk' m) = ((charCon α).mk' 1) := Subsingleton.elim _ _
      have hrel : (charCon α) m 1 := (Con.eq _).mp hq
      rcases hrel with ⟨u, v, hu, hv, huv⟩
      rw [one_mul] at huv
      have hmap : α m * α u = α v := by
        rw [← map_mul, huv]
      exact isUnit_of_mul_isUnit_left (hmap.symm ▸ hv)
    · intro hall
      refine ⟨fun x y => ?_⟩
      induction x using Quotient.inductionOn with
      | h a =>
        induction y using Quotient.inductionOn with
        | h b =>
          apply Quotient.sound
          exact ⟨b, a, hall b, hall a, mul_comm a b⟩

end
