import OMAStatements.S_mo_331339
open OMA.S_mo_331339
-- Points t is equivalent to Option (PLift (t = 0)); transport finrank along funCongrLeft and
-- compare the zero name with a name of 1/2^N that agrees with it on the first N entries.
private def e2 (t : ℂ) : Points t ≃ Option (PLift (t = 0)) :=
 ⟨fun p => if h : p.1 = none then some ⟨by simpa [h] using p.2⟩ else none, fun | none => ⟨some 0, by simp⟩ | some h => ⟨none, by simp [h.1]⟩, fun p => Subtype.ext (by rcases p with ⟨_|z,h⟩ <;> simp; simpa [eq_comm] using h.1), by rintro (_|⟨h⟩) <;> simp⟩
theorem OMA.solution : type_of% @OMA.S_mo_331339.main := by
 rintro ⟨A,h,c⟩
 classical
 obtain ⟨N,H⟩ := h 0 0 fun n => by simp
 have r : Name (fun i => if i < N then 0 else (2^N)⁻¹) (2^N)⁻¹ := fun i => by by_cases hi : i < N <;> simp [*, inv_le_inv₀, pow_le_pow_iff_right₀, le_of_lt]
 simpa [← (LinearEquiv.funCongrLeft ℚ ℚ (e2 _)).finrank_eq, c _ _ r, c 0 0 fun n => by simp] using H _ _ r fun i hi => by simp [hi]
