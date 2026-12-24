import OMAStatements.S_mo_339500
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_339500.main := by
  intro K _ _ t a b x hx
  induction hx with
  | one a b h ha hb => exact ⟨ha, hb, by rw [h]; simp⟩
  | @glue a b c x y _ _ ih1 ih2 =>
    obtain ⟨ha, hb, rfl⟩ := ih1
    obtain ⟨_, hc, rfl⟩ := ih2
    refine ⟨ha, hc, ?_⟩
    have key : (OMA.S_mo_339500.det a c : K) * OMA.S_mo_339500.w t b
        = OMA.S_mo_339500.det a b * OMA.S_mo_339500.w t c
          + OMA.S_mo_339500.det b c * OMA.S_mo_339500.w t a := by
      simp only [OMA.S_mo_339500.det, OMA.S_mo_339500.w]
      push_cast
      ring
    generalize OMA.S_mo_339500.w t a = A at *
    generalize OMA.S_mo_339500.w t b = B at *
    generalize OMA.S_mo_339500.w t c = C at *
    rw [div_add_div _ _ (mul_ne_zero ha (neg_ne_zero.2 hb)) (mul_ne_zero hb (neg_ne_zero.2 hc)),
      div_eq_div_iff (mul_ne_zero (mul_ne_zero ha (neg_ne_zero.2 hb)) (mul_ne_zero hb (neg_ne_zero.2 hc))) (mul_ne_zero ha (neg_ne_zero.2 hc))]
    linear_combination (-(A * B * C)) * key
