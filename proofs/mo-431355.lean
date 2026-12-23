import OMAStatements.S_mo_431355
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_431355.main := by
  intro nodes ω hω f hf target
  set P : ℂ → ℂ := fun z => ∏ x ∈ nodes, (z - (x : ℂ)) with hPdef
  have hP0 : P (Complex.I * (ω : ℂ)) ≠ 0 := by
    rw [hPdef]
    refine Finset.prod_ne_zero_iff.mpr ?_
    intro x _ h
    have := congrArg Complex.im h
    simp at this
    exact hω this
  have hPd : Differentiable ℂ P := by
    rw [hPdef]
    fun_prop
  refine ⟨fun z => f z + (target - f (Complex.I * (ω : ℂ))) * (P z / P (Complex.I * (ω : ℂ))), ?_, ?_, ?_⟩
  · exact hf.add ((hPd.div_const _).const_mul _)
  · intro x hx
    have : P (x : ℂ) = 0 := by
      rw [hPdef]
      exact Finset.prod_eq_zero hx (sub_self _)
    simp [this]
  · simp only
    rw [div_self hP0]
    ring
