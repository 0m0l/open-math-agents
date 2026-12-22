import OMAStatements.S_mo_234651
import Mathlib

open OMA.S_mo_234651

theorem OMA.solution : type_of% @OMA.S_mo_234651.main := by
  intro a b c d e p q r s x y k hk hdet
  unfold quartic
  field_simp
