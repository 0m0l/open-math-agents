import OMAStatements.S_mo_475475
open OMA.S_mo_475475

-- Parts one and two are single simp calls (Prod.ext_iff, lie_jacobi, Quotient.eq, eq_sub_iff_add_eq);
-- part two is fed back in to get part three via Quotient induction.
theorem OMA.solution : type_of% @OMA.S_mo_475475.main := fun L _ _ =>
  (fun h => ⟨fun B => by simp [bracket, Prod.ext_iff, lie_jacobi], h, fun _ c => (h c _).1 (Subsingleton.elim _ _),
    fun k => ⟨by rintro ⟨c⟩ ⟨d⟩; exact ((h c _).2 (k c)).trans ((h d _).2 (k d)).symm⟩⟩) fun c d => by
    simp [Quotient.eq, cohomologySetoid, shift, bracket, Prod.ext_iff, eq_sub_iff_add_eq]
