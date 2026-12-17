import OMAStatements.S_mo_61097
-- Term-mode proof; the restriction of a setwise-stable sigma is subalgebraMap composed with equivOfEq,
-- and every automorphism of B extends via IsFractionRing.algEquivOfAlgEquiv.
theorem OMA.solution : type_of% @OMA.S_mo_61097.main := fun _ _ _ _ _ B _ =>
  ⟨fun σ => ⟨fun he => ⟨(σ.subalgebraMap B).trans (Subalgebra.equivOfEq _ _ he), fun _ => rfl, fun g hg => by ext; apply hg⟩,
    fun ⟨e, h, _⟩ => by ext y; exact ⟨fun ⟨x, hx, hy⟩ => hy ▸ h ⟨x,hx⟩ ▸ (e _).2, fun hy => ⟨_, (e.symm ⟨y,hy⟩).2, by simp [← h]⟩⟩⟩,
   fun e => ⟨_, (IsFractionRing.algEquivOfAlgEquiv_algebraMap e · |>.symm)⟩⟩
