import OMAStatements.S_mo_394853
import Mathlib

/-!
Coordinate vectors detect every component and exhibit both signs.
The positive time coordinate selects the positive square root.
-/

open OMA.S_mo_394853 in
theorem OMA.solution : type_of% @OMA.S_mo_394853.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p x
    unfold lorentz
    ring
  · intro p h
    funext i
    fin_cases i
    · simpa [lorentz] using h ![1, 0, 0, 0]
    · simpa [lorentz] using h ![0, 1, 0, 0]
    · simpa [lorentz] using h ![0, 0, 1, 0]
    · simpa [lorentz] using h ![0, 0, 0, 1]
  · exact ⟨![1, 0, 0, 0], ![0, 1, 0, 0], by
      change 0 < (1 : ℝ) * 1 - 0 * 0 - 0 * 0 - 0 * 0
      norm_num, by
      change (0 : ℝ) * 0 - 1 * 1 - 0 * 0 - 0 * 0 < 0
      norm_num⟩
  · intro m hm p
    have hp : 0 < m ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 := by positivity
    have hs := Real.sq_sqrt hp.le
    change lorentz p p = m ^ 2 ∧ 0 < p 0 ↔ _
    unfold lorentz
    constructor
    · rintro ⟨he, ht⟩
      exact (Real.sqrt_eq_iff_eq_sq hp.le ht.le).mpr (by nlinarith) |>.symm
    · intro he
      rw [he]
      exact ⟨by nlinarith, Real.sqrt_pos.2 hp⟩
