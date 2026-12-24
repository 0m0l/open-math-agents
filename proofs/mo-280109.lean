import OMAStatements.S_mo_280109

open OMA.S_mo_280109

theorem OMA.solution : type_of% @OMA.S_mo_280109.main := by
  intro R _ _ _ t ht
  have hu : ∀ a b : R, a * b = t → (IsUnit a ↔ ¬ IsUnit b) := by
    intro a b hab
    constructor
    · intro ha hb
      exact ht.not_isUnit (hab ▸ ha.mul hb)
    · intro hb
      exact (ht.isUnit_or_isUnit hab.symm).resolve_right hb
  refine ⟨hu, ?_, ?_⟩
  · rintro ⟨a, b, hab, ha, hb⟩
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at ha hb
    exact ha ((hu a b hab).mpr hb)
  · intro S _ _ _ _ s hs
    rw [pow_two] at hs
    refine ⟨hs, ?_⟩
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro h
    exact ht.not_isUnit (IsUnit.of_map (algebraMap R S) t (hs ▸ h.mul h))
