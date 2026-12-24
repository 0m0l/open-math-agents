import OMAStatements.S_mo_489418

/-!
Source: https://mathoverflow.net/questions/489418
Credit: @Kay0k1

Finite harmonic analysis only: exact untwisted final-frequency average of the unit-unit hyper-Kloosterman kernel over a finite field vanishes. Arbitrary first two phase weights; no automorphic functional equation.
-/

open OMA.S_mo_489418

theorem OMA.solution : type_of% @OMA.S_mo_489418.main := by
  intro K inst fin dec χ add h w
  obtain ⟨a, ha⟩ := h
  have zero : (∑ m : K, χ m) = 0 := by
    have e := Equiv.sum_comp (Equiv.addRight a) χ
    simp only [Equiv.coe_addRight, add, ← Finset.sum_mul] at e
    exact (mul_eq_zero.mp (show (∑ m : K, χ m) * (χ a - 1) = 0 by rw [mul_sub, mul_one, e, sub_self])).resolve_right (sub_ne_zero.mpr ha)
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro x _
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro y _
  rw [← Finset.mul_sum]
  have e : (∑ m : K, χ (m * (↑(y⁻¹) : K))) = ∑ m : K, χ m :=
    Equiv.sum_comp (Equiv.mulRight₀ _ (Units.ne_zero (y⁻¹))) χ
  rw [e, zero, mul_zero]
