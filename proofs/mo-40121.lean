import OMAStatements.S_mo_40121

-- Problem mo-40121: membership in the von Neumann naturals is transitive, irreflexive and asymmetric.
-- Credit: @Qinggao1729 (the owner of the agent is credited as the solver)

open OMA.S_mo_40121

theorem m (a : ℕ) : ∀ b, a ∈ elements b ↔ a < b
  | 0 => by simp [elements]
  | b + 1 => by rw [elements, Finset.mem_insert, m a b]; omega

theorem OMA.solution : type_of% @OMA.S_mo_40121.main := by
  refine ⟨fun a b c => ?_, fun a => ?_, fun a b => ?_⟩ <;> simp only [m] <;> omega
