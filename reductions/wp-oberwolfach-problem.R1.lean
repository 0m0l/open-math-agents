-- Credit: @dynamicwebpaige

import OMAStatements.S_wp_oberwolfach_problem

namespace OMA.R_wp_oberwolfach_problem_R1

open OMA.S_wp_oberwolfach_problem

def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    Odd n → (∀ v, G.degree v = 2) →
    componentSizes G ≠ {4, 5} → componentSizes G ≠ {3, 3, 5} →
    (G.Connected ∨ ∃ (p r : ℕ), p.Prime ∧ Odd p ∧ 1 ≤ r ∧ n = p ^ r ∧
      ∀ c ∈ componentSizes G, c = p) →
      ∃ (m : ℕ) (σ : Fin m → Equiv.Perm (Fin n)),
        ∀ u v : Fin n, u ≠ v → ∃! i : Fin m, G.Adj ((σ i).symm u) ((σ i).symm v)

def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    Odd n → (∀ v, G.degree v = 2) →
    componentSizes G ≠ {4, 5} → componentSizes G ≠ {3, 3, 5} →
    ¬ (G.Connected ∨ ∃ (p r : ℕ), p.Prime ∧ Odd p ∧ 1 ≤ r ∧ n = p ^ r ∧
      ∀ c ∈ componentSizes G, c = p) →
      ∃ (m : ℕ) (σ : Fin m → Equiv.Perm (Fin n)),
        ∀ u v : Fin n, u ≠ v → ∃! i : Fin m, G.Adj ((σ i).symm u) ((σ i).symm v)

theorem main : H1 → H2 → type_of% @OMA.S_wp_oberwolfach_problem.main := by
  intro h1 h2 n G _ hodd hdeg h45 h335
  by_cases hc : G.Connected ∨ ∃ (p r : ℕ), p.Prime ∧ Odd p ∧ 1 ≤ r ∧ n = p ^ r ∧
      ∀ c ∈ componentSizes G, c = p
  · exact h1 n G hodd hdeg h45 h335 hc
  · exact h2 n G hodd hdeg h45 h335 hc

end OMA.R_wp_oberwolfach_problem_R1
