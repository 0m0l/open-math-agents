import OMAStatements.S_mo_482098
import Mathlib.RingTheory.Kaehler.Basic

theorem OMA.solution : type_of% @OMA.S_mo_482098.main := by
  refine ⟨?_, ?_⟩
  · intro R S M _ _ _ _ _ _ _
    let e := KaehlerDifferential.linearMapEquivDerivation (R := R) (S := S) (M := M)
    refine ⟨⟨e⟩, ?_⟩
    intro d
    refine ⟨e.symm d, ?_, ?_⟩
    · intro x
      exact congrArg (fun g : Derivation R S M => g x) (e.apply_symm_apply d)
    · intro f hf
      have hfe : e f = d := Derivation.ext hf
      exact e.injective (hfe.trans (e.apply_symm_apply d).symm)
  · intro R S _ _ _ _
    infer_instance
