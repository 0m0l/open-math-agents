import OMAStatements.S_arxiv_2412_04298
import Mathlib

lemma OMA.arxiv_2412_04298_sub_ne (α β : ℝ)
    (h : Real.sin (β - α) ≠ 0) :
    Real.sin β * Real.cos α - Real.cos β * Real.sin α ≠ 0 := by
  rwa [Real.sin_sub] at h

theorem OMA.solution : type_of% @OMA.S_arxiv_2412_04298.main := by
  refine ⟨?_, ?_⟩
  · intro a1 b1 a2 b2 ca1 cb1 ca2 cb2 s1 s2 t1 t2
    have d1 := OMA.arxiv_2412_04298_sub_ne a1 b1 s1
    have d2 := OMA.arxiv_2412_04298_sub_ne a2 b2 s2
    have sb1 : Real.sin b1 ≠ 0 := by
      rw [Real.tan_eq_sin_div_cos] at t1; exact (div_ne_zero_iff.mp t1).1
    have sb2 : Real.sin b2 ≠ 0 := by
      rw [Real.tan_eq_sin_div_cos] at t2; exact (div_ne_zero_iff.mp t2).1
    unfold OMA.S_arxiv_2412_04298.involutionFactor
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos,
      Real.tan_eq_sin_div_cos, Real.sin_add, Real.sin_sub, Real.sin_add, Real.sin_sub]
    rw [div_eq_div_iff d1 d2, div_div_div_eq, div_div_div_eq,
      div_eq_div_iff (mul_ne_zero ca1 sb1) (mul_ne_zero ca2 sb2)]
    constructor
    · intro h
      linear_combination h / 2
    · intro h
      linear_combination (2 : ℝ) * h
  · intro a b ca cb s
    have d := OMA.arxiv_2412_04298_sub_ne a b s
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, Real.sin_sub]
    have e : Real.sin b / Real.cos b - Real.sin a / Real.cos a =
        (Real.sin b * Real.cos a - Real.cos b * Real.sin a) / (Real.cos b * Real.cos a) := by
      field_simp
    have e2 : Real.sin b / Real.cos b + Real.sin a / Real.cos a =
        (Real.sin b * Real.cos a + Real.cos b * Real.sin a) / (Real.cos b * Real.cos a) := by
      field_simp
    rw [e, e2, div_div_div_cancel_right₀ (mul_ne_zero cb ca)]
    have hX : Real.sin b * Real.cos a + Real.cos b * Real.sin a =
        (Real.sin b * Real.cos a - Real.cos b * Real.sin a) + 2 * (Real.sin a * Real.cos b) := by
      ring
    rw [hX, add_div, div_self d]
    generalize Real.sin b * Real.cos a - Real.cos b * Real.sin a = D at d ⊢
    field_simp
    ring
