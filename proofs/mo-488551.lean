import OMAStatements.S_mo_488551
import Mathlib

namespace OMA.Aux488551

theorem key {K : Type} [Field K] (a b c : K) :
    (!![1, a; 0, 1] * !![1, b; 0, 1] * !![1, 0; c, 1] : Matrix (Fin 2) (Fin 2) K)
      = !![1 + (a + b) * c, a + b; c, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
    first | ring1 | (left; ring1) | simp [add_comm]

end OMA.Aux488551

theorem OMA.solution : type_of% @OMA.S_mo_488551.main := by
  intro K _
  refine ⟨?_, ?_, ?_⟩
  · ext g
    simp only [Set.mem_range, Set.mem_setOf_eq]
    constructor
    · rintro ⟨⟨t1, t2, t3⟩, rfl⟩
      simp only [OMA.Aux488551.key]
      constructor
      · rw [Matrix.det_fin_two_of]
        ring
      · simp
    · rintro ⟨hdet, h11⟩
      refine ⟨(g 0 1, 0, g 1 0), ?_⟩
      simp only [OMA.Aux488551.key]
      rw [Matrix.det_fin_two] at hdet
      ext i j
      fin_cases i <;> fin_cases j
      · simp
        linear_combination (-1 : K) * hdet + g 0 0 * h11
      · simp
      · simp
      · simp [h11]
  · simp [Matrix.det_fin_two]
  · intro a b c h
    rw [OMA.Aux488551.key] at h
    have h2 := congrFun (congrFun h 1) 1
    simp at h2
