import OMAStatements.S_mo_35397

open scoped Pointwise

-- Forward: Subgroup.closure_induction_right, using that S ^ (c + 1) unfolds to S ^ c * S.
-- Backward: induction on c, choosing the factors and commutator entries coordinatewise.
theorem OMA.solution : type_of% @OMA.S_mo_35397.main := by
  intro ι G _ x
  rw [commutator_eq_closure]
  refine ⟨fun h => Subgroup.closure_induction_right ⟨0, fun _ => rfl⟩ (fun _ _ _ ⟨a, b, e⟩ ⟨c, k⟩ => ⟨c + 1, fun i => Set.mul_mem_mul (k i) ⟨a i, b i, e ▸ rfl⟩⟩) (fun _ _ _ ⟨a, b, e⟩ ⟨c, k⟩ => ⟨c + 1, fun i => Set.mul_mem_mul (k i) ⟨b i, a i, e ▸ (commutatorElement_inv ..).symm⟩⟩) h, ?_⟩
  rintro ⟨c, h⟩
  induction c generalizing x with
  | zero => exact funext h ▸ one_mem _
  | succ c ih =>
    choose z hz w hw he using h
    choose a b hab using hw
    exact funext he ▸ mul_mem (ih z hz) (Subgroup.subset_closure ⟨a, b, funext hab⟩)
