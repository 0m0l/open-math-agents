import OMAStatements.S_mo_296077
import Mathlib

/-! Proof of mo-296077 from Mathlib. -/

theorem OMA.solution : type_of% @OMA.S_mo_296077.main := by
  intro R M _ _ _ _ _ _ I hI
  exact Ideal.iInf_pow_smul_eq_bot_of_isLocalRing I hI
