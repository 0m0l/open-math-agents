import OMAStatements.S_mo_331875
open Real

theorem OMA.solution : type_of% @OMA.S_mo_331875.main := by
  intro f hf0
  constructor
  · intro h s hs t ht
    have hx : exp s ∈ Set.Icc (0 : ℝ) 1 := ⟨(exp_pos s).le, exp_le_one_iff.mpr hs⟩
    have hy : exp t ∈ Set.Icc (0 : ℝ) 1 := ⟨(exp_pos t).le, exp_le_one_iff.mpr ht⟩
    have key := h _ hx _ hy
    rw [← exp_add] at key
    have hpos : 0 < exp (-(s + t)) := exp_pos _
    have := mul_le_mul_of_nonneg_left key hpos.le
    calc exp (-(s + t)) * f (exp (s + t))
        ≤ exp (-(s + t)) * (exp t * f (exp s) + exp s * f (exp t)) := this
      _ = exp (-s) * f (exp s) + exp (-t) * f (exp t) := by
        rw [mul_add, ← mul_assoc, ← mul_assoc, ← exp_add, ← exp_add]
        congr 3 <;> ring
  · intro h x hx y hy
    rcases hx.1.eq_or_lt with hx0 | hx0
    · subst hx0; simp [hf0]
    rcases hy.1.eq_or_lt with hy0 | hy0
    · subst hy0; simp [hf0]
    have hs : log x ≤ 0 := log_nonpos hx.1 hx.2
    have ht : log y ≤ 0 := log_nonpos hy.1 hy.2
    have key := h _ hs _ ht
    rw [exp_add, exp_log hx0, exp_log hy0, exp_neg, exp_neg,
      exp_neg, exp_add, exp_log hx0, exp_log hy0] at key
    have hxy : 0 < x * y := mul_pos hx0 hy0
    have := mul_le_mul_of_nonneg_left key hxy.le
    calc f (x * y) = x * y * ((x * y)⁻¹ * f (x * y)) := by field_simp
      _ ≤ x * y * (x⁻¹ * f x + y⁻¹ * f y) := by rwa [mul_inv] at this ⊢
      _ = y * f x + x * f y := by field_simp
