import OMAStatements.S_mo_86067

namespace OMA.R_mo_86067_R1

open OMA.S_mo_86067

-- Credit: @bigdegenenergy.

/-- In the hook `(n − 1, 1)`, straightening uses coefficients of magnitude at most one. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ (shape : YoungDiagram),
    (∀ i j : ℕ, (i, j) ∈ shape.cells ↔ (i = 0 ∧ j < n - 1) ∨ (i = 1 ∧ j = 0)) →
    ∀ T : Tableau shape n,
      ∃ c : StandardTableau shape n → ℤ,
        (∀ U : Tableau shape n, polytabloidCoefficient T U = straightenedCoefficient c U) ∧
        ∀ S : StandardTableau shape n, |c S| ≤ 1

/-- A single exponent constant for the shapes outside the hook family. -/
def H2 : Prop :=
  ∃ C : ℕ, 0 < C ∧
    ∀ n : ℕ, 2 ≤ n → ∀ (shape : YoungDiagram),
      (¬ (∀ i j : ℕ, (i, j) ∈ shape.cells ↔ (i = 0 ∧ j < n - 1) ∨ (i = 1 ∧ j = 0))) →
      ∀ T : Tableau shape n,
        ∃ c : StandardTableau shape n → ℤ,
          (∀ U : Tableau shape n, polytabloidCoefficient T U = straightenedCoefficient c U) ∧
          ∀ S : StandardTableau shape n, |c S| ≤ (n : ℤ) ^ (C * n)

theorem main : H1 → H2 → type_of% @OMA.S_mo_86067.main := by
  intro hook other
  obtain ⟨C, hC, hother⟩ := other
  refine ⟨C, hC, ?_⟩
  intro n hn shape T
  by_cases h : ∀ i j : ℕ, (i, j) ∈ shape.cells ↔ (i = 0 ∧ j < n - 1) ∨ (i = 1 ∧ j = 0)
  · obtain ⟨c, hc, hb⟩ := hook n hn shape h T
    refine ⟨c, hc, fun S => (hb S).trans ?_⟩
    have hn' : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast (show 1 ≤ n by omega)
    exact one_le_pow₀ hn'
  · exact hother n hn shape h T

end OMA.R_mo_86067_R1
