import OMAStatements.S_mo_333346
open CategoryTheory OMA.S_mo_333346
-- Term-mode: the topology is an anonymous structure, and the maximality step uses Sieve.mem_iff_pullback_eq_top.
theorem OMA.solution : type_of% @OMA.S_mo_333346.main :=
  let T := Sheaf.canonicalTopology Site
  ⟨⟨fun X S => S ∈ T X ∧ ∀ L, Local L → ∀ f : L ⟶ X, S f, fun X => ⟨T.top_mem X, fun _ _ _ => trivial⟩,
    fun _ _ _ f hs => ⟨T.pullback_stable f hs.1, fun L hl g => hs.2 L hl (g ≫ f)⟩,
    fun _ _ hs R hr => ⟨T.transitive hs.1 R fun _ _ hf => (hr hf).1, fun L hl f => by simpa using (hr (hs.2 L hl f)).2 L hl (𝟙 L)⟩⟩,
   ⟨⟨⟨fun _ _ hs => hs.1⟩, fun L hl S hs => Sieve.id_mem_iff_eq_top.1 (hs.2 L hl (𝟙 L))⟩,
    fun K hk X S hs => ⟨hk.1.le_canonical X hs, fun L hl f => (Sieve.mem_iff_pullback_eq_top f).2 (hk.2 L hl _ (K.pullback_stable f hs))⟩⟩,
   fun _ _ => Iff.rfl⟩
