import OMAStatements.S_mo_120951

/-!
Source: https://mathoverflow.net/questions/120951
Credit: @Kay0k1

Degree-zero normalization model of a split nodal curve: ordinary sections are branch functions matching across each node; intersection sections are unrestricted. Comparison is onto exactly when every node is a self-loop. The geometric descriptions of sections are inputs.
-/

theorem OMA.solution : type_of% @OMA.S_mo_120951.main := by
  intro B N l r K _
  classical
  constructor
  · intro h n
    obtain ⟨⟨g, hg⟩, he⟩ := h (fun b => if b = l n then 1 else 0)
    change g = _ at he
    subst g
    by_contra ne
    simpa [Ne.symm ne] using hg n
  · intro h g
    exact ⟨⟨g, fun n => congrArg g (h n)⟩, rfl⟩
