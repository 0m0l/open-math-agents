import OMAStatements.S_mo_185425

open OMA.S_mo_185425

theorem OMA.solution : type_of% @OMA.S_mo_185425.main := by
  intro V _ G T hT
  classical
  have hex : ∀ x y : V, ∃ b ∈ T.attach, ∀ a ∈ T.attach,
      G.dist x b.val + G.dist y b.val ≤ G.dist x a.val + G.dist y a.val :=
    fun x y => Finset.exists_min_image T.attach
      (fun a => G.dist x a.val + G.dist y a.val) hT.attach
  refine ⟨fun x y X Y => (X (Classical.choose (hex x y))).append
      (Y (Classical.choose (hex x y))).reverse, ?_⟩
  intro x y X Y hX hY a
  have h := (Classical.choose_spec (hex x y)).2 a (Finset.mem_attach _ _)
  simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse, hX, hY]
  exact h
