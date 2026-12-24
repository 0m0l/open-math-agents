import OMAStatements.S_mo_480891
-- Upstream: lefttosolve statements/mo-480891.lean (declaration OMA.S_mo_480891.main)
-- Credit: @TataSatyaPratheek
-- Idea: preserving a colimit of D gives IsIso (colimit.post D F); conversely IsIso of the comparison
-- map gives preservation when the colimit exists, and preservation is vacuous when no colimit exists.

open CategoryTheory CategoryTheory.Limits Opposite in
open OMA.S_mo_480891 in
theorem OMA.solution : type_of% @OMA.S_mo_480891.main := by
  intro C _ X
  constructor
  · intro h J _ _ D _
    haveI := h.preserves_filtered_colimits J
    infer_instance
  · intro h
    constructor
    intro J _ _
    constructor
    intro D
    by_cases hD : HasColimit D
    · haveI := h J D
      exact preservesColimit_of_isIso_post (coyoneda.obj (op X)) D
    · exact ⟨fun {c} hc => (hD (HasColimit.mk ⟨c, hc⟩)).elim⟩
