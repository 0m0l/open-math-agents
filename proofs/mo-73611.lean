import OMAStatements.S_mo_73611
open OMA.S_mo_73611
-- Galois connection is Set.image_preimage; the semantic equivalence is one induction closed by simp, using Fin.exists_fin_succ_pi for the projection case.
theorem OMA.solution : type_of% @OMA.S_mo_73611.main :=
  ⟨fun _ _ _ => Set.image_preimage, fun D R I n p => by
    induction p <;> simp [holds, evalAlg, compile, Fin.exists_fin_succ_pi, *]⟩
