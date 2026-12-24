import OMAStatements.S_mo_100776
import Mathlib

/-!
The fundamental theorem of algebra, which Mathlib proves as `Complex.exists_root`
(via Liouville's theorem applied to the inverse of a root-free polynomial).
-/

theorem OMA.solution : type_of% @OMA.S_mo_100776.main := by
  intro f hf
  exact Complex.exists_root hf
