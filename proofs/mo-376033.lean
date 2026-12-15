import OMAStatements.S_mo_376033

/-!
Perspective duality g t = t * f (1/t). Convexity of g: the point 1/(a x + b y) is the convex
combination of 1/x and 1/y with weights a x / m and b y / m, so convexity of f, multiplied by
m = a x + b y, gives the inequality. The involution and the epigraph claim follow by the
substitution x = 1/y and multiplying by a positive number.
-/

open Set OMA.S_mo_376033

theorem OMA.solution : type_of% @OMA.S_mo_376033.main := fun f hf hf1 =>
  ⟨⟨convex_Ioi 0, fun x (hx : 0 < x) y (hy : 0 < y) a b ha hb hab => by
    have hm : 0 < a * x + b * y := by simpa using convex_Ioi (0 : ℝ) hx hy ha hb hab
    have := hf.2 (inv_pos.2 hx) (inv_pos.2 hy) (by positivity : 0 ≤ a * x / (a * x + b * y)) (by positivity : 0 ≤ b * y / (a * x + b * y)) (by field_simp)
    simp only [perspectiveDual, smul_eq_mul] at this ⊢
    rw [← le_div_iff₀' hm]
    convert this using 2 <;> field_simp <;> linarith⟩,
   by simp [perspectiveDual, hf1], fun t (ht : 0 < t) => by simp [perspectiveDual, ht.ne'], fun u v => ⟨fun h y hy => by
    have := h y⁻¹ (inv_pos.2 hy)
    simp only [perspectiveDual, inv_inv] at this
    rw [show u * y⁻¹ - y⁻¹ * f y = (u - f y) / y by ring, div_le_iff₀ hy] at this
    linarith, fun h x hx => by
    have := h x⁻¹ (inv_pos.2 hx)
    rw [show -v * x⁻¹ - f x⁻¹ = (-v - x * f x⁻¹) / x by field_simp, div_le_iff₀ hx] at this
    show u * x - x * f x⁻¹ ≤ v
    linarith⟩⟩
