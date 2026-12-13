import OMAReductions.R_Erdos382_erdos_382_parts_ii_R3
import Mathlib

/-! The one-term block `u = v = 4`: the product is `4 = 2^2` and its largest prime factor `2`
appears squared. -/

theorem OMA.solution : OMA.R_Erdos382_erdos_382_parts_ii_R3.H1 :=
  ⟨4, 4, ⟨by norm_num, le_rfl, by norm_num, by decide +kernel⟩, Nat.zero_le _⟩
