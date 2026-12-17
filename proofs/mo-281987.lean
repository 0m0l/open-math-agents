import OMAStatements.S_mo_281987
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_281987.main := by
  refine ⟨?_, ?_⟩
  · intro H V _ _ y x u v _ _
    constructor
    · rintro ⟨a, b, h⟩ i i' j j'
      have e1 := h i j
      have e2 := h i j'
      have e3 := h i' j
      have e4 := h i' j'
      simp only [div_eq_mul_inv] at e1 e2 e3 e4
      linear_combination e1 - e2 - e3 + e4
    · intro hr
      obtain ⟨i0⟩ := ‹Nonempty H›
      obtain ⟨j0⟩ := ‹Nonempty V›
      refine ⟨fun i => -((x j0 / u i - y i / v j0) - (x j0 / u i0 - y i0 / v j0)),
        fun j => x j / u i0 - y i0 / v j, ?_⟩
      intro i j
      have := hr i i0 j j0
      simp only [div_eq_mul_inv] at this ⊢
      linear_combination this
  · refine ⟨![0, 1], ![0, 1], ![1, Real.sqrt 2], ![1, Real.sqrt 2], ![0, 1], ![0, 1],
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j h; fin_cases i <;> fin_cases j <;> simp_all
    · intro i j h; fin_cases i <;> fin_cases j <;> simp_all
    · intro i; fin_cases i <;> simp
    · intro i; fin_cases i <;> simp
    · intro i j; fin_cases i <;> fin_cases j <;> simp
    · simpa using irrational_sqrt_two

