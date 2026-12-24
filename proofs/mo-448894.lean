import OMAStatements.S_mo_448894
import Mathlib

/-!
Use the canonical comparison and Fubini isomorphism. The injections and projections jointly determine the comparison.
-/

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_448894.main := by
  intro J K C _ _ _ _ _ _ _ F
  refine ⟨⟨colimitLimitToLimitColimit F, ι_colimitLimitToLimitColimit_π F, ?_⟩,
    colimitCurrySwapCompColimIsoColimitCurryCompColim F,
    fun j k => colimitCurrySwapCompColimIsoColimitCurryCompColim_ι_ι_hom F (j := j) (k := k)⟩
  intro f hf
  apply colimit.hom_ext
  intro k
  apply limit.hom_ext
  intro j
  rw [Category.assoc, Category.assoc, hf, ι_colimitLimitToLimitColimit_π]
