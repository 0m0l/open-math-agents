import OMAStatements.S_mo_260796

open OMA.S_mo_260796

theorem OMA.solution : type_of% @OMA.S_mo_260796.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro M V _ L _ loc U x
    simp only [AddSubgroup.mem_iInf, AddMonoidHom.mem_ker, AddSubgroup.mem_comap,
      and_self]
  · intro A _ _ n
    dsimp only
    let μ : A →+ A := nsmulAddMonoidHom n
    change Nat.card μ.range * Nat.card μ.ker = Nat.card A ∧
      Nat.card μ.ker = Nat.card (A ⧸ μ.range)
    have h := Nat.card_congr (QuotientAddGroup.quotientKerEquivRange μ).toEquiv
    have hker := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup μ.ker
    rw [h] at hker
    refine ⟨hker.symm, ?_⟩
    apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := μ.range))
    calc
      Nat.card μ.range * Nat.card μ.ker = Nat.card A := hker.symm
      _ = Nat.card μ.range * Nat.card (A ⧸ μ.range) := by
        rw [mul_comm]
        exact AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup μ.range
  · intro p _
    exact IsLocalization.Away.algebraMap_isUnit _
