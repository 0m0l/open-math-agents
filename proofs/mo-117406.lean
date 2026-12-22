import OMAStatements.S_mo_117406
-- Upstream: lefttosolve statements/mo-117406.lean (declaration OMA.S_mo_117406.main)
-- Credit: @TataSatyaPratheek
-- The predicates of `SampData` are unconstrained fields, so a one-point problem type with
-- `inSampNP := True`, `inSampP := False`, `sampNPComplete := False` refutes the universal claim.
open OMA.S_mo_117406 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_117406.main) := by
  intro h
  have := h ⟨Unit, fun _ => True, fun _ => False, fun _ => False⟩ ⟨(), trivial⟩ () trivial
  exact this.elim id id
