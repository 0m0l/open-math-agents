import OMAStatements.S_mo_439114

-- Flat: test the commutation on (0,1) and (1,0) and let simp_all solve for g = g 1 1 times the identity.
-- Non-invariance: the coboundary of (1,0) is sent by A to a pair that is not a coboundary.

open OMA.S_mo_439114

theorem OMA.solution : type_of% @OMA.S_mo_439114.main :=
  ⟨fun g => ⟨fun h => ⟨g 1 1, by have := h (0,1); have := h (1,0); simp_all [A, B, act, Prod.ext_iff, mul_comm]⟩,
    fun ⟨c, h⟩ v => by simp only [h]; simp [act, A, B, mul_add, mul_left_comm]⟩,
   by simp [A],
   fun h => (h _ 0 ⟨(1,0), sub_zero _⟩).elim fun w hw => by simp [Prod.ext_iff, onPeriods, boundary, act, A, B] at hw⟩
