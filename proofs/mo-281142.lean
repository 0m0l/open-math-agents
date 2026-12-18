import OMAStatements.S_mo_281142
import Mathlib

/-!
The Hahn-Banach extension theorem with norm preservation, which Mathlib proves as
`exists_extension_norm_eq` for any `RCLike`-type field, in particular for `ℝ`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_281142.main := by
  intro E _ _ p f
  exact exists_extension_norm_eq p f
