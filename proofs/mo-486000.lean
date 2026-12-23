import OMAStatements.S_mo_486000
import Mathlib.FieldTheory.Finite.Basic

theorem OMA.solution : type_of% @OMA.S_mo_486000.main := by
  intro p hp hp5 h
  obtain ⟨x, y, z, hn, he⟩ := h p hp (by omega)
  have := Fact.mk hp
  simp only [mul_ne_zero_iff] at hn
  rw [ZMod.pow_card_sub_one_eq_one hn.1.1, ZMod.pow_card_sub_one_eq_one hn.1.2,
    ZMod.pow_card_sub_one_eq_one hn.2] at he
  exact one_ne_zero (add_left_cancel (he.trans (add_zero 1).symm))
