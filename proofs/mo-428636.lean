import OMAStatements.S_mo_428636
import Mathlib

/-!
The first three parts are the Mathlib facts `ι_isOpenImmersion`, `ι_jointly_surjective` and
`ι_eq_iff` (whose relation `Rel` unfolds to the stated condition). The glued scheme is the
multicoequalizer of the gluing diagram, so the universal property comes from
`Multicoequalizer.desc`, `Multicoequalizer.π_desc` and `Multicoequalizer.hom_ext`.
-/

open CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_428636.main := by
  intro D
  refine ⟨fun i => inferInstance, fun z => D.ι_jointly_surjective z,
    fun i j x y => D.ι_eq_iff i j x y, ?_⟩
  intro Y g hg
  refine ⟨Multicoequalizer.desc D.toGlueData.diagram Y g (fun ⟨i, j⟩ => hg i j),
    fun i => Multicoequalizer.π_desc D.toGlueData.diagram Y g (fun ⟨i, j⟩ => hg i j) i, ?_⟩
  intro h' hh
  apply Multicoequalizer.hom_ext
  intro b
  exact (hh b).trans
    (Multicoequalizer.π_desc D.toGlueData.diagram Y g (fun ⟨i, j⟩ => hg i j) b).symm
