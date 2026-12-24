import OMAStatements.S_mo_218630

-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)

open OMA.S_mo_218630

theorem OMA.solution : type_of% @OMA.S_mo_218630.main := by
  intro M k
  have identity (x : Conf M k) : permAct 1 x = x := by
    apply Subtype.ext
    rfl
  have orbitInjective (x : Conf M k) :
      Function.Injective (fun σ : Equiv.Perm (Fin k) => permAct σ x) := by
    intro σ τ h
    apply inv_injective
    apply Equiv.ext
    intro i
    apply x.property
    exact congrArg (fun y : Conf M k => y.val i) h
  refine ⟨identity, ?_, ?_, ?_⟩
  · intro σ τ x
    apply Subtype.ext
    funext i
    change x.val ((σ * τ)⁻¹ i) = x.val (τ⁻¹ (σ⁻¹ i))
    rw [mul_inv_rev]
    rfl
  · intro σ x h
    exact orbitInjective x (h.trans (identity x).symm)
  · intro x
    rw [← Nat.card_congr (Equiv.ofInjective _ (orbitInjective x)),
      Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
