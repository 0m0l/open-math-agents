import OMAStatements.S_mo_440654

open OMA.S_mo_440654

-- Compare the two minimizers as in #248008. For s = 0 the comparison is already the goal.
theorem OMA.solution : type_of% @OMA.S_mo_440654.main := by
  rintro H _ _ _ f x P ⟨hb, ⟨z, hz⟩, _⟩ h s (hs : 0 ≤ s) t ht hst
  rcases hs.eq_or_lt with rfl | hs
  · simpa [objective] using h 0 le_rfl (P t)
  rcases hst.eq_or_lt with rfl | hst
  · exact le_rfl
  have finite (r : ℝ) (hr : 0 < r) : ((f (P r)).toReal : EReal) = f (P r) := by
    refine EReal.coe_toReal ?_ (hb _)
    intro e
    have l := h r hr.le z
    unfold objective at l
    rw [e, EReal.coe_mul_top_of_pos hr, EReal.coe_add_top, ← EReal.coe_toReal hz (hb z),
      ← EReal.coe_mul, ← EReal.coe_add] at l
    exact EReal.coe_ne_top _ (top_le_iff.mp l)
  have h₁ := h s hs.le (P t)
  have h₂ := h t ht (P s)
  unfold objective at h₁ h₂
  rw [← finite s hs, ← finite t (hs.trans hst)] at h₁ h₂
  simp only [← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at h₁ h₂
  have : (f (P t)).toReal ≤ (f (P s)).toReal := by nlinarith
  nlinarith
