import OMAStatements.S_mo_314498
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_314498.main := by
  refine ⟨fun x ⟨h2, _⟩ => ?_, ?_⟩
  · have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (x i))).mp h2
    funext i
    simpa using this i (Finset.mem_univ _)
  · simp only [Fin.sum_univ_five]
    refine ⟨?_, ?_, ?_⟩ <;> simp <;> ring_nf <;> simp [Complex.I_sq, pow_three] <;> ring_nf
