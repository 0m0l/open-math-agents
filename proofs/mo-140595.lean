import OMAStatements.S_mo_140595
-- Upstream: lefttosolve statements/mo-140595.lean (declaration OMA.S_mo_140595.main)
-- Credit: @TataSatyaPratheek
-- Limits are unique in Hausdorff spaces (Mathlib tendsto_nhds_unique).

open OMA.S_mo_140595 in
theorem OMA.solution : type_of% @OMA.S_mo_140595.main := by
  intro X _ _ f a b ha hb
  exact tendsto_nhds_unique ha hb
