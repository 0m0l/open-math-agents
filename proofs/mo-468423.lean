import OMAStatements.S_mo_468423
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_468423.main := by
  intro F G _ _ e hm hi
  have h0 : e 0 = 0 := by
    obtain ⟨z, hz⟩ := e.surjective 0
    have := hm 0 z
    rw [zero_mul, hz, mul_zero] at this
    exact this
  have h1 : e 1 = 1 := by simpa [h0] using hi 0
  have hinv : ∀ x : F, x ≠ 0 → e x⁻¹ = (e x)⁻¹ := by
    intro x hx
    have h : e x * e x⁻¹ = 1 := by rw [← hm, mul_inv_cancel₀ hx, h1]
    exact eq_inv_of_mul_eq_one_right h
  have hex : ∀ x : F, x ≠ 0 → e x ≠ 0 := by
    intro x hx h
    apply hx
    apply e.injective
    rw [h, h0]
  have hsub : ∀ x y : F, x ≠ 0 → e (x - y) = e x - e y := by
    intro x y hx
    have hxy : x - y = x * (1 - x⁻¹ * y) := by
      rw [mul_sub, mul_one, ← mul_assoc, mul_inv_cancel₀ hx, one_mul]
    rw [hxy, hm, hi, hm, hinv x hx, mul_sub, mul_one, ← mul_assoc,
      mul_inv_cancel₀ (hex x hx), one_mul]
  have hneg1 : e (-1) = -1 := by
    obtain ⟨z, hz⟩ := e.surjective (-1)
    have hzz : z * z = 1 := by
      apply e.injective
      rw [hm, hz, h1]
      simp
    rcases mul_self_eq_one_iff.mp hzz with h | h
    · subst h
      have hG : (-1 : G) = 1 := by rw [← hz, h1]
      have hc : e (-1) * e (-1) = 1 := by rw [← hm, neg_one_mul, neg_neg, h1]
      rcases mul_self_eq_one_iff.mp hc with h' | h'
      · rw [h', hG]
      · exact h'
    · rw [← h, hz]
  have hneg : ∀ y : F, e (-y) = -e y := by
    intro y
    rw [neg_eq_neg_one_mul, hm, hneg1, neg_one_mul]
  intro x y
  by_cases hx : x = 0
  · subst hx
    rw [zero_add, h0, zero_add]
  · rw [← sub_neg_eq_add, hsub x (-y) hx, hneg, sub_neg_eq_add]
