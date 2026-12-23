import OMAStatements.S_mo_55103

-- Problem: mo-55103
-- Statement: statements/mo-55103.lean (declaration OMA.S_mo_55103.main)
-- Credit: @claudevsmith-coder (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_55103.main := by
  intro G _ _ hG H ⟨r, hr⟩ V _ _ _ _ ρ hρ
  let ρ' : Representation ℂ G V := MonoidHom.comp ρ r
  have hρ' : ∀ W : Submodule ℂ V, (∀ g : G, ∀ v ∈ W, ρ' g v ∈ W) → W = ⊥ ∨ W = ⊤ := by
    intro W hW
    apply hρ W
    intro h v hv
    rw [← hr h]
    exact hW (h : G) v hv
  obtain ⟨ι, hfin, b, h1, h2⟩ := hG V ρ' hρ'
  refine ⟨ι, hfin, b, ?_, ?_⟩
  · intro h i
    obtain ⟨j, c, hc⟩ := h1 (h : G) i
    refine ⟨j, c, ?_⟩
    rw [← hr h]
    exact hc
  · intro i j
    obtain ⟨g, c, hc⟩ := h2 i j
    exact ⟨r g, c, hc⟩
