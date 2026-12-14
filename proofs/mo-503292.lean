import OMAStatements.S_mo_503292

-- Problem: Seifert matrix of a twisted Whitehead double (MathOverflow 503292)
-- Upstream: formal-conjectures statements/mo-503292.lean (declaration OMA.S_mo_503292.main)
-- Credit: @yhay81
-- det !![n - t n, -t; 1, t - 1] = (n - t n)(t - 1) + t.

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_503292.main := by
  intro n
  rw [Matrix.det_fin_two]
  simp [OMA.S_mo_503292.V, Matrix.transpose_apply]
  ring
