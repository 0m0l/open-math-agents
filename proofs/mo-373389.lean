import OMAStatements.S_mo_373389

/-!
Source: https://mathoverflow.net/questions/373389
Credit: @Kay0k1

Total oddness in coordinates for every odd prime: inversion on the nondegenerate alternating pairing forces determinant minus one, distinct from one. No modularity lifting.
-/

open OMA.S_mo_373389

theorem OMA.solution : type_of% @OMA.S_mo_373389.main := by
  intro p hp h a b c d u hu e
  have E : a*d-b*c = -1 := mul_right_cancel₀ hu (by linear_combination e)
  refine ⟨E, ?_⟩
  rw [E]
  intro he
  have hz : ((2 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination -he
  exact (not_le.mpr h) (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff _ _).mp hz))
