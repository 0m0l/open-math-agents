import OMAStatements.S_mo_111235
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_111235.main := by
  intro K _ _ _ _ p n q _ _ _
  have key : ∀ (σ : K →+* ℂ) (x : K), σ (x * NumberField.IsCMField.complexConj K x) =
      ((‖σ x‖ ^ 2 : ℝ) : ℂ) := by
    intro σ x
    rw [map_mul, NumberField.IsCMField.complexEmbedding_complexConj, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
  ext x
  simp only [OMA.S_mo_111235.WeilNumbers, OMA.S_mo_111235.RelativeNormSolutions, Set.mem_setOf_eq]
  apply and_congr_right
  intro _
  constructor
  · intro h
    obtain ⟨σ⟩ : Nonempty (K →+* ℂ) := inferInstance
    apply σ.injective
    rw [key, h σ, map_natCast]
    push_cast; rfl
  · intro h σ
    have := key σ x
    rw [h, map_natCast] at this
    exact_mod_cast this.symm
