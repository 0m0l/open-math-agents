import OMAReductions.R_oeis_a372707_R1_H1_R1
import Mathlib.FieldTheory.Finite.Basic

/-! In `ZMod q` (q prime), `2^(q p) = (2^p)^q = (p + 2)^q = p + 2` and `p + 2^q = p + 2`,
both by Fermat's little theorem `x^q = x` (`ZMod.pow_card`). -/

theorem OMA.solution : OMA.R_oeis_a372707_R1_H1_R1.H2 := by
  unfold OMA.R_oeis_a372707_R1_H1_R1.H2
  intro q p hq _ _ h
  have := Fact.mk hq
  rw [← ZMod.natCast_eq_natCast_iff] at h ⊢
  push_cast at h ⊢
  rw [mul_comm q p, pow_mul, h, ZMod.pow_card, ZMod.pow_card]
