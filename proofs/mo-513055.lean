import OMAStatements.S_mo_513055

theorem OMA.solution : type_of% @OMA.S_mo_513055.main := by
  intro A _ u a ε hε hu hv ha
  have aux (x y : A) (hxy : x * y = 1) (hyx : y * x = 1)
      (hx : x * ε = ε * x) (hy : y * ε = ε * y) :
      (x + a * ε) * (y - y * a * y * ε) = 1 ∧
      (y - y * a * y * ε) * (x + a * ε) = 1 ∧ IsUnit (x + a * ε) := by
    have hz : ε * (y * a * y * ε) = 0 := by
      rw [mul_assoc (y * a), mul_assoc y a, ← mul_assoc, ← hy,
        mul_assoc y ε, ← mul_assoc ε, ← ha, mul_assoc a ε,
        ← mul_assoc ε, ← hy, mul_assoc y ε, hε, mul_zero, mul_zero, mul_zero]
    have hl : (x + a * ε) * (y - y * a * y * ε) = 1 := by
      rw [add_mul, mul_sub, mul_sub, hxy, ← mul_assoc x, ← mul_assoc x,
        ← mul_assoc x, hxy, one_mul, mul_assoc a ε, ← hy,
        mul_assoc a ε, hz, mul_zero, sub_zero, mul_assoc a y, sub_add_cancel]
    have hr : (y - y * a * y * ε) * (x + a * ε) = 1 := by
      rw [sub_mul, mul_add, mul_add, hyx, mul_assoc _ ε x, ← hx,
        ← mul_assoc _ x ε, mul_assoc (y * a) y x, hyx, mul_one,
        mul_assoc _ ε (a * ε), ← mul_assoc ε, ← ha, mul_assoc a ε,
        hε, mul_zero, mul_zero, add_zero, mul_assoc y a, add_sub_cancel_right]
    exact ⟨hl, hr, ⟨⟨_, _, hl, hr⟩, rfl⟩⟩
  refine ⟨aux _ _ u.mul_inv u.inv_mul hu hv, ?_⟩
  have hc : 1 * ε = ε * 1 := by rw [one_mul, mul_one]
  simpa only [one_mul, mul_one] using aux 1 1 (one_mul _) (one_mul _) hc hc
