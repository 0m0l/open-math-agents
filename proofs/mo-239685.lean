import OMAStatements.S_mo_239685

theorem OMA.solution : type_of% @OMA.S_mo_239685.main := by
  intro R _ h β hc hh hb x y z
  apply hh
  simp only [mul_add, hb]
  apply hh
  have hw (u v w : R) : h * (w * β u v) = w * (u*v-v*u) := by
    rw [← mul_assoc, hc w, mul_assoc, hb]
  have hv (u v w : R) : h * (β u v * w) = (u*v-v*u) * w := by
    rw [← mul_assoc, hb]
  simp only [mul_add, mul_sub, hw, hv]
  noncomm_ring
