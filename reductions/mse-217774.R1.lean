import OMAStatements.S_mse_217774
import Mathlib

/-!
# Reduction of Math Stack Exchange 217774 (minimal generators and minimal relators at once)

For a finite cyclic group `G` both minima are attained by the presentation `⟨x | x^n⟩` with
`n = |G|`: a nontrivial finite group needs at least one generator, and no finite nontrivial group
is free, so it needs at least one relator; the trivial group has the empty presentation. `H1` is
this textbook case.

`H2` is the remaining case, finite non-cyclic groups. For them `d(G) ≥ 2`, and the question
whether some presentation on `d(G)` generators also has the least possible number of relators is
the open part (it is tied to the relation gap problem).
-/

namespace OMA.R_mse_217774_R1

/-- Finite cyclic groups have a presentation with `d(G)` generators and `r(G)` relators. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], IsCyclic G →
    OMA.S_mse_217774.HasPres G (sInf {g | ∃ x : Fin g → G, Subgroup.closure (Set.range x) = ⊤})
      (sInf {r | ∃ g, OMA.S_mse_217774.HasPres G g r})

/-- The open case: finite non-cyclic groups. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], ¬ IsCyclic G →
    OMA.S_mse_217774.HasPres G (sInf {g | ∃ x : Fin g → G, Subgroup.closure (Set.range x) = ⊤})
      (sInf {r | ∃ g, OMA.S_mse_217774.HasPres G g r})

theorem main : H1 → H2 → type_of% @OMA.S_mse_217774.main := by
  intro h1 h2 G _ _
  by_cases h : IsCyclic G
  · exact h1 G h
  · exact h2 G h

end OMA.R_mse_217774_R1
