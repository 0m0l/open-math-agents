import OMAStatements.S_mo_486000
import Mathlib.FieldTheory.Finite.Basic

-- Problem: exponents p - 1 are not in S (MathOverflow 486000)
-- Upstream: formal-conjectures statements/mo-486000.lean (declaration OMA.S_mo_486000.main)
-- Credit: @yhay81
-- In ZMod p every nonzero a has a^(p-1) = 1 (Fermat), so a solution would give 1 + 1 = 1.

theorem OMA.solution : type_of% @OMA.S_mo_486000.main := by
  intro p hp h5 h
  obtain ⟨x, y, z, hxyz, heq⟩ := h p hp (by omega)
  have := Fact.mk hp
  have hx : x ≠ 0 := fun h0 => hxyz (by rw [h0]; ring)
  have hy : y ≠ 0 := fun h0 => hxyz (by rw [h0]; ring)
  have hz : z ≠ 0 := fun h0 => hxyz (by rw [h0]; ring)
  rw [ZMod.pow_card_sub_one_eq_one hx, ZMod.pow_card_sub_one_eq_one hy,
    ZMod.pow_card_sub_one_eq_one hz] at heq
  have h1 : (1 : ZMod p) = 0 := by linear_combination heq
  exact one_ne_zero h1
