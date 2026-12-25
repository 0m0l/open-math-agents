import OMAStatements.S_mo_343199

/-!
Source: https://mathoverflow.net/questions/343199
Credit: @Kay0k1

Dimension zero mapping sets only. Between discrete manifolds open embeddings are exactly injections, giving the underlying morphisms for the trivial rank zero tangential structure. No infinity categorical pullback assertion.
-/

theorem OMA.solution : type_of% @OMA.S_mo_343199.main := by
  intro X Y _ _ _ _ f
  constructor
  · exact fun h => h.injective
  · intro h
    exact Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
      continuous_of_discreteTopology h (fun _ _ => isOpen_discrete _)
