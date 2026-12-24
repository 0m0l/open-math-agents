import OMAReductions.R_Erdos307_erdos_307_R2

/-!
# Conjunction split of step `Erdos307.erdos_307.R2.H1`
Credit: @

The step concludes both coordinates of the unordered certificate; the two equalities are independent conclusions.  The step is a pure conjunction, so it splits into two
independent hypotheses with the same binders and premises; `main` reassembles them.

`H1` is the first conjunct and `H2` the second.
-/

open BigOperators Finset

namespace OMA.R_Erdos307_erdos_307_R2_H1_R1

/-- First conjunct of the step. -/
def H1 : Prop :=
  ∀ a b c d l : ℕ, (a.Coprime b) → (0 < b) → (b ≤ a) → (1 < l) → (a ^ 2 + b ^ 2 < l * (a * b)) → (b * c + a * d = a ^ 2 + b ^ 2) → ((l ∣ a ∧ l ∣ d ∨ l ∣ b ∧ l ∣ c)) → (c = b)

/-- Second conjunct of the step. -/
def H2 : Prop :=
  ∀ a b c d l : ℕ, (a.Coprime b) → (0 < b) → (b ≤ a) → (1 < l) → (a ^ 2 + b ^ 2 < l * (a * b)) → (b * c + a * d = a ^ 2 + b ^ 2) → ((l ∣ a ∧ l ∣ d ∨ l ∣ b ∧ l ∣ c)) → (d = a)

theorem main : H1 → H2 → OMA.R_Erdos307_erdos_307_R2.H1 := by
  intro h1 h2 a b c d l hab hb hba hl hlt hbc hdiv
  exact ⟨h1 a b c d l hab hb hba hl hlt hbc hdiv, h2 a b c d l hab hb hba hl hlt hbc hdiv⟩

end OMA.R_Erdos307_erdos_307_R2_H1_R1
