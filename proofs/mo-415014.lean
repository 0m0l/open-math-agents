import OMAStatements.S_mo_415014
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_415014.main := by
  refine ⟨fun a b u v => a*v - b*u, Polynomial.X, Polynomial.X, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b u v; rfl
  · intro a b t
    simp only [Polynomial.eval_X]
    constructor
    · intro h; linear_combination -h
    · intro h; linear_combination -h
  · intro a b s
    simp only [Polynomial.eval_X]
    constructor
    · intro h; linear_combination h
    · intro h; linear_combination h
  · intro a b; ring
  · intro a b u v hab huv hF
    simp only at hF
    by_cases ha : a = 0
    · subst ha
      have hb : b ≠ 0 := by
        rcases hab with h | h
        · exact absurd rfl h
        · exact h
      have hu : u = 0 := by
        have : b * u = 0 := by linear_combination -hF
        rcases mul_eq_zero.mp this with h | h
        · exact absurd h hb
        · exact h
      refine ⟨v / b, ?_, ?_, ?_⟩
      · intro hc
        rw [div_eq_zero_iff] at hc
        rcases hc with h | h
        · rcases huv with h' | h'
          · exact h' hu
          · exact h' h
        · exact hb h
      · simp [hu]
      · field_simp
    · refine ⟨u / a, ?_, ?_, ?_⟩
      · intro hc
        rw [div_eq_zero_iff] at hc
        rcases hc with h | h
        · subst h
          have : a * v = 0 := by linear_combination hF
          rcases mul_eq_zero.mp this with h | h
          · exact ha h
          · rcases huv with h' | h'
            · exact h' rfl
            · exact h' h
        · exact ha h
      · field_simp
      · field_simp
        linear_combination hF
  · intro R x t p _
    apply le_antisymm
    · rw [Ideal.span_le]
      intro y hy
      rcases hy with rfl | hy
      · exact Ideal.subset_span rfl
      · rw [Set.mem_singleton_iff] at hy
        subst hy
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    · apply Ideal.span_mono
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      subst hy
      exact Set.mem_insert _ _
  · intro u v; simp
