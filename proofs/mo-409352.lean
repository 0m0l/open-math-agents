import OMAStatements.S_mo_409352

open OMA.S_mo_409352 in
/-- Counterexample: the punctured line `{0}ᶜ` in dimension one. Inflating it by any `r > 0`
gives the whole line, and eroding the whole line gives the whole line again, not `{0}ᶜ`. -/
theorem OMA.solution : type_of% @OMA.S_mo_409352.main := by
  refine ⟨1, {0}ᶜ, isOpen_compl_singleton, fun ⟨r, hr, h1, _⟩ => ?_⟩
  have : (0 : EuclideanSpace ℝ (Fin 1)) ∈ erode r (inflate r {0}ᶜ) := fun y _ => by
    by_cases hy : y = 0
    · subst hy
      exact Set.mem_biUnion (x := EuclideanSpace.single 0 r) (by simp [hr.ne'])
        (by simp [abs_of_pos hr])
    · exact Set.mem_biUnion hy (Metric.mem_closedBall_self hr.le)
  exact (h1 ▸ this) rfl
