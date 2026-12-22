import OMAStatements.S_mo_392724
open OMA.S_mo_392724 LinearMap

-- Part 1: simp on the shear matrices; part 2: ker cob is the range of the injective funLeft along Quot.mk.
theorem OMA.solution : type_of% @OMA.S_mo_392724.main := by
  refine fun V E _ _ s t => ⟨fun a b => ?_, ?_⟩
  · rw [eq_comm, Submodule.Quotient.eq, mem_range]
    simp [extensionEquiv, shear, funext_iff, cob, sub_eq_sub_iff_add_eq_add, add_comm]
  have h : range (funLeft ℚ ℚ (Quot.mk _ : V → Components s t)) = ker (cob s t) := by
    ext g
    exact ⟨by rintro ⟨f, rfl⟩; ext e; exact sub_eq_zero.2 (congrArg f (Quot.sound ⟨e, rfl, rfl⟩)).symm,
      fun h => ⟨Quot.lift g fun x y ⟨e, hx, hy⟩ => hx ▸ hy ▸ (sub_eq_zero.1 (congrFun h e)).symm, rfl⟩⟩
  have := finrank_range_add_finrank_ker (cob s t)
  have := (range (cob s t)).finrank_quotient_add_finrank
  rw [← h, finrank_range_of_inj (funLeft_injective_of_surjective _ _ _ Quot.mk_surjective), Module.finrank_eq_nat_card_basis (Pi.basisFun _ _)] at *
  simp_all [HOne, Components]
  omega
