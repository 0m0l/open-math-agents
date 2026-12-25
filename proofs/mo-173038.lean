import OMAStatements.S_mo_173038

/-!
Source: https://mathoverflow.net/questions/173038
Credit: @Kay0k1

Field-spectrum interpretation only: any multiplicative seminorm dominated by a fixed multiplicative absolute value on a field equals it, and the fixed value itself is a point. Applies if a real-valued norm is chosen; does not construct a transseries completion or surreal embedding.
-/

open OMA.S_mo_173038

theorem OMA.solution : type_of% @OMA.S_mo_173038.main := by
  intro K inst v hz ho hn hm ht
  refine ⟨v, ⟨hz, ho, hn, hm, ht, fun _ => le_rfl⟩, ?_⟩
  rintro w ⟨wz, wo, wn, wm, _, h⟩
  funext x
  refine le_antisymm (h x) ?_
  by_cases hx : x = 0
  · simp [hx, hz, wz]
  have a := mul_le_mul_of_nonneg_left (h x⁻¹) (wn x)
  rw [← wm, mul_inv_cancel₀ hx, wo] at a
  calc
    v x = v x * 1 := by ring
    _ ≤ v x * (w x * v x⁻¹) := mul_le_mul_of_nonneg_left a (hn x)
    _ = w x := by rw [mul_left_comm, ← hm, mul_inv_cancel₀ hx, ho, mul_one]
