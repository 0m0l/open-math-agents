import OMAReductions.R_Erdos61_erdos_61_R1

/-!
# Conjunction split of step `Erdos61.erdos_61.R1.H1`
Credit: @

The step is the conjunction of the complete-graph and edgeless-graph lower bounds.  The step is a pure conjunction, so it splits into two
independent hypotheses with the same binders and premises; `main` reassembles them.

`H1` is the first conjunct and `H2` the second.
-/

open Erdos61 Filter SimpleGraph

namespace OMA.R_Erdos61_erdos_61_R1_H1_R1

/-- First conjunct of the step. -/
def H1 : Prop :=
  ∀ m : ℕ, ((∃ c > (0 : ℝ), IsErdosHajnalLowerBound (⊤ : SimpleGraph (Fin m)) (fun n : ℕ => (n : ℝ) ^ c)))

/-- Second conjunct of the step. -/
def H2 : Prop :=
  ∀ m : ℕ, ((∃ c > (0 : ℝ), IsErdosHajnalLowerBound (⊥ : SimpleGraph (Fin m)) (fun n : ℕ => (n : ℝ) ^ c)))

theorem main : H1 → H2 → OMA.R_Erdos61_erdos_61_R1.H1 := by
  intro h1 h2 m
  exact ⟨h1 m, h2 m⟩

end OMA.R_Erdos61_erdos_61_R1_H1_R1
