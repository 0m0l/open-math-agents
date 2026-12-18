import OMAStatements.S_mo_52143
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_52143.main := by
  intro d₁ d₂ c h1 h2 u
  have hd : d₁ + d₂ ≠ 0 := by positivity
  refine ⟨fun x y => ⟨?_, ?_⟩, fun x y => ⟨?_, ?_, ?_⟩, fun x y hxy => ?_⟩
  · exact (((((hasDerivAt_pow 2 x).add_const (y ^ 2)).sub_const 1).const_mul c).div_const
      (2 * (d₁ + d₂))).congr_deriv (by norm_num <;> field_simp <;> ring_nf)
  · exact (((((hasDerivAt_pow 2 y).const_add (x ^ 2)).sub_const 1).const_mul c).div_const
      (2 * (d₁ + d₂))).congr_deriv (by norm_num <;> field_simp <;> ring_nf)
  · field_simp
  · have := ((hasDerivAt_id x).const_mul c).div_const (d₁ + d₂)
    simpa using this
  · have := ((hasDerivAt_id y).const_mul c).div_const (d₁ + d₂)
    simpa using this
  · simp only [u]; rw [hxy]; simp
