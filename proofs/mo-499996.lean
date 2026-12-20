import OMAStatements.S_mo_499996
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_499996.main := by
  intro p hp F hF hc a b
  simp [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul F, CharP.cast_eq_zero F p]
