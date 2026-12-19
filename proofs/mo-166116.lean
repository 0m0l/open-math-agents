import OMAStatements.S_mo_166116
import Mathlib

/-!
The bounds and the two sums are direct computations. For the negation, the second
coordinate gives 0 = s * q 1 with s nonzero, so q 1 = 0, and then 1 = s⁻¹ * q 1 = 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_166116.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [OMA.S_mo_166116.u, OMA.S_mo_166116.v]
  · simp [OMA.S_mo_166116.u, OMA.S_mo_166116.v, Fin.sum_univ_two]
  · rintro ⟨s, hs, q, hu, hv⟩
    have h1 : (0 : ℝ) = s * q 1 := hu 1
    have h2 : (1 : ℝ) = s⁻¹ * q 1 := hv 1
    have hq : q 1 = 0 := by
      rcases mul_eq_zero.1 h1.symm with h | h
      · exact absurd h hs
      · exact h
    rw [hq, mul_zero] at h2
    exact one_ne_zero h2
