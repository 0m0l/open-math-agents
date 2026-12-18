import OMAStatements.S_mo_260431

-- Reduction mo-260431.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_260431_R1

open OMA.S_mo_260431

def H1 : Prop := (∃ P : Finset ℝ, P.card = 3 ∧ (P : Set ℝ) ⊆ Set.Icc 0 1 ∧ Shatters D P)

def H2 : Prop := (∀ P : Finset ℝ, 4 ≤ P.card → (P : Set ℝ) ⊆ Set.Icc 0 1 → ¬ Shatters D P)

theorem main : H1 → H2 → type_of% @OMA.S_mo_260431.main := by
  intro h1 h2
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2⟩

end OMA.R_mo_260431_R1
