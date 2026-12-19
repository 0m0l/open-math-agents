import OMAReductions.R_Erdos985_erdos_985_variants_two_three_five_primitive_root_R3
import Mathlib

/-! Step Erdos985.erdos_985.variants.two_three_five_primitive_root.R3.H1: hypothesis H1 of
reduction Erdos985.erdos_985.variants.two_three_five_primitive_root.R3
Credit: @nunukim
`3 = 1` has order `1` in `ZMod 2`, `2` has order `2` in `ZMod 3`, `2` has order `4` in `ZMod 5`. -/

theorem OMA.solution :
    OMA.R_Erdos985_erdos_985_variants_two_three_five_primitive_root_R3.H1 := by
  refine ⟨Nat.prime_two, Or.inr (Or.inl ?_), Nat.prime_three, Or.inl ?_, Nat.prime_five,
    Or.inl ?_⟩
  · rw [orderOf_eq_iff (by norm_num)]
    decide
  · rw [orderOf_eq_iff (by norm_num)]
    decide
  · rw [orderOf_eq_iff (by norm_num)]
    decide
