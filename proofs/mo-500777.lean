import OMAStatements.S_mo_500777

theorem OMA.solution : type_of% @OMA.S_mo_500777.main := by
  have h2 : (2 : ℝ) ≠ 0 := two_ne_zero
  have key : ∀ S : Subgroup ℝˣ, Units.mk0 2 h2 ∈ S → {x : ℝ | ∀ a ∈ S, (a : ℝ) * x = x} = {0} :=
    fun S hS => Set.ext fun x => ⟨fun h => by
      have : (2 : ℝ) * x = x := h _ hS
      show x = 0
      linarith, fun h a _ => by rw [show x = 0 from h, mul_zero]⟩
  refine ⟨⊤, Units.posSubgroup ℝ, fun h => ?_, key _ trivial, key _ (by simp [Units.mem_posSubgroup])⟩
  have : (-1 : ℝˣ) ∈ Units.posSubgroup ℝ := h ▸ Subgroup.mem_top _
  rw [Units.mem_posSubgroup] at this
  norm_num at this
