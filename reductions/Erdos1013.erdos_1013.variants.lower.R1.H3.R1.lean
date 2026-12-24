import OMAReductions.R_Erdos1013_erdos_1013_variants_lower_R1

/-!
# Conjunction split of step `Erdos1013.erdos_1013.variants.lower.R1.H3`
Credit: @

The step is the conjunction of the vertex lower bound `k ≤ h₃(k)` and the chromatic bound at `h₃(k)`.  The step is a pure conjunction, so it splits into two
independent hypotheses with the same binders and premises; `main` reassembles them.

`H1` is the first conjunct and `H2` the second.
-/

open Filter

namespace OMA.R_Erdos1013_erdos_1013_variants_lower_R1_H3_R1

/-- First conjunct of the step. -/
def H1 : Prop :=
  ∀ k : ℕ, (1 ≤ k) → ((∃ n : ℕ, ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧ G.chromaticNumber = k)) → (k ≤ Erdos1013.h3 k)

/-- Second conjunct of the step. -/
def H2 : Prop :=
  ∀ k : ℕ, (1 ≤ k) → ((∃ n : ℕ, ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧ G.chromaticNumber = k)) → (k ≤ sSup {χ : ℕ | ∃ G : SimpleGraph (Fin (Erdos1013.h3 k)),
      G.CliqueFree 3 ∧ G.chromaticNumber = χ})

theorem main : H1 → H2 → OMA.R_Erdos1013_erdos_1013_variants_lower_R1.H3 := by
  intro h1 h2 k hk hex
  exact ⟨h1 k hk hex, h2 k hk hex⟩

end OMA.R_Erdos1013_erdos_1013_variants_lower_R1_H3_R1
