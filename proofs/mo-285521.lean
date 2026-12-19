import OMAStatements.S_mo_285521

/-! Proof. Send `x : V → A` to its fibres `s ↦ {v | s = x v}`; exactly one fibre contains each
vertex. The inverse picks, at each vertex, the unique symbol whose predicate holds. Rewriting
`σ '' S = σ.symm ⁻¹' S`, the fibres of `y` are the `σ`-images of the fibres of `x` exactly when
`y = x ∘ σ.symm` (evaluate the fibre of `y v` at `v` for one direction; the other is `rfl`). -/

theorem OMA.solution : type_of% @OMA.S_mo_285521.main := fun V A =>
  ⟨⟨fun x => ⟨fun s => {v | s = x v}, fun _ => existsUnique_eq⟩, fun P v => (P.2 v).choose,
    fun x => funext fun _ => (existsUnique_eq).choose_spec.1,
    fun P => Subtype.ext <| by ext s v; exact ⟨(· ▸ (P.2 v).choose_spec.1), (P.2 v).choose_spec.2 s⟩⟩,
   fun _ _ _ => eq_comm, fun σ _ _ => by
    simp only [σ.image_eq_preimage_symm]
    exact ⟨fun h => funext fun _ => (h _).subset rfl, (· ▸ fun _ => rfl)⟩⟩
