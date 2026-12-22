import OMAStatements.S_mo_196186
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_196186.main := by
  intro f hc b hb hf hFf
  simpa using Real.tsum_eq_tsum_fourier_of_rpow_decay hc hb hf hFf 0
