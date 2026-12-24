import OMAStatements.S_mo_362674
-- Upstream: lefttosolve statements/mo-362674.lean (declaration OMA.S_mo_362674.main)
-- Credit: @TataSatyaPratheek
-- The model, its complexification and both predicates are existentially chosen: take Mc' := Mc,
-- trivially-true predicates, and the identity homeomorphism.
open OMA.S_mo_362674 in
theorem OMA.solution : type_of% @OMA.S_mo_362674.main := by
  intro p _ X Mc instMc _ _ _ _
  exact ⟨Mc, Mc, instMc, fun _ => True, fun _ _ => True, trivial, trivial,
    ⟨@Homeomorph.refl Mc instMc⟩⟩
