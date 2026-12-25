import OMAStatements.S_mo_120147

/-!
Source: https://mathoverflow.net/questions/120147
Credit: @Kay0k1

Closed embedding formulation of realcompactness: products of two spaces admitting closed embeddings into real powers have one indexed by the disjoint union. Structural result, not a bibliography.
-/

open OMA.S_mo_120147

theorem OMA.solution : type_of% @OMA.S_mo_120147.main := by
  intro X Y I J _ _ f g hf hg
  let e := Homeomorph.sumPiEquivProdPi I J (fun _ : I ⊕ J => ℝ)
  exact ⟨_, e.symm.isClosedEmbedding.comp (hf.prodMap hg)⟩
