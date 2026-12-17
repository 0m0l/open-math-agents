import OMAStatements.S_mo_369806
import Mathlib

-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_369806.main := by
  intro G X _ _ _ _ _ _
  have hc : Continuous (fun p : G × X => (p.1 • p.2, p.2)) :=
    (continuous_fst.smul continuous_snd).prodMk continuous_snd
  have hp : IsProperMap (fun p : G × X => (p.1 • p.2, p.2)) :=
    isProperMap_of_comp_of_t2 hc continuous_snd (isProperMap_snd_of_compactSpace (X := G) (Y := X))
  exact ⟨hp, fun K hK => hp.isCompact_preimage hK⟩
