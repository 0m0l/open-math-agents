import FormalConjectures.ErdosProblems.«554»

/-! Builds on the proof by @eitanteperman, with later shortenings by
@VestigeClub, @katiem08 and @tannerbahora (Apache-2.0). In one colour the edge
label is forced by subsingleton elimination. -/

theorem OMA.solution : type_of% @Erdos554.multicolourGraphRamsey_one_cycleGraph_five :=
  IsLeast.csInf_eq ⟨λ _ ↦ ⟨0, .of_le λ _ _ h ↦ ⟨⟨h.ne,by lia⟩,h.ne⟩⟩,
    λ _ h ↦ Fin.le_of_embedding (h λ _ ↦ 0).choose_spec.some.toEmbedding⟩

