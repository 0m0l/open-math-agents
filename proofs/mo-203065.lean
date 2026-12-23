import OMAStatements.S_mo_203065

-- Problem: projective representation of supergroup
-- Upstream: formal-conjectures statements/mo-203065.lean:0 (declaration OMA.S_mo_203065.main)
-- Credit: @joehalloweenflorida (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_203065 in
theorem OMA.solution : type_of% @OMA.S_mo_203065.main := by
  let P : G → M := fun g =>
    if g = (false, false) then 1 else if g = (true, false) then !![0, 1; 1, 0]
    else if g = (false, true) then !![1, 0; 0, -1] else !![0, -1; 1, 0]
  refine ⟨P, by simp [P], ?_, ?_, ?_⟩
  · rintro ⟨_ | _, _ | _⟩ <;> rw [Matrix.isUnit_iff_isUnit_det] <;>
      simp [P, Matrix.det_fin_two]
  · rintro ⟨_ | _, _ | _⟩ ⟨_ | _, _ | _⟩ <;>
      first
      | (refine ⟨1, one_ne_zero, ?_⟩
         ext i j
         fin_cases i <;> fin_cases j <;> simp [P, mul, Matrix.mul_apply, Fin.sum_univ_two] <;> done)
      | (refine ⟨-1, by norm_num, ?_⟩
         ext i j
         fin_cases i <;> fin_cases j <;> simp [P, mul, Matrix.mul_apply, Fin.sum_univ_two] <;> done)
  · rintro ⟨s, hs, h⟩
    have h1 := congrFun (congrFun (h (true, false) (false, true)) 1) 0
    have h2 := congrFun (congrFun (h (false, true) (true, false)) 1) 0
    simp [P, mul, Matrix.mul_apply, Fin.sum_univ_two] at h1 h2
    apply hs (true, true)
    linear_combination -(h1 + h2) / 2
