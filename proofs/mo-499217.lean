import OMAStatements.S_mo_499217
import Mathlib
open OMA.S_mo_499217
theorem OMA.solution : type_of% @OMA.S_mo_499217.main := by
  rintro n A B ⟨⟨a, ha⟩, ⟨b, hb⟩, hAB, hpos, htr⟩ opt
  refine le_antisymm htr (not_lt.1 fun hlt => ?_)
  have hd : (0:ℝ) < (n + 1 : ℕ) := by positivity
  have ht := hpos.inv.trace_pos
  set c := (B⁻¹).trace / (n + 1 : ℕ)
  have hc : 0 < c := div_pos ht hd
  let _ : Invertible c := invertibleOfNonzero hc.ne'
  have := opt (c • A) (c • B) ⟨⟨fun i => c * a i, fun i j => by by_cases h : i ≤ j <;> simp [ha, h]⟩, ⟨fun i => c * b i, fun i j => by simp [hb]⟩, by rw [← smul_sub]; exact hAB.smul hc.le, hpos.smul hc, by
    rw [Matrix.inv_smul B c (B.isUnit_iff_isUnit_det.mp hpos.isUnit), Matrix.trace_smul, invOf_eq_inv, smul_eq_mul]
    field_simp [ht.ne']; exact (div_mul_cancel₀ _ hd.ne').ge⟩
  have hA : 0 < ∑ i, ∑ j, A i j := by
    simpa [dotProduct, Matrix.mulVec] using (by simpa [add_comm B (A - B)] using hpos.add_posSemidef hAB : A.PosDef).dotProduct_mulVec_pos (x := fun _ => 1) fun h => by simpa using congrFun h 0
  simp only [objective, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum] at this
  rw [div_le_div_iff_of_pos_right hd] at this
  nlinarith [(div_lt_one hd).2 hlt]
