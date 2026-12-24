import OMAReductions.R_mo_330350_R2

namespace OMA.R_mo_330350_R2_H2_R1

/-- Small clique-count case (`k ≤ 3`). -/
def H1 : Prop :=
  ∀ (k : ℕ), k ≤ 3 → ∀ (V : Type) [Fintype V] [DecidableEq V] (D : Fin k → Finset V),
    1 ≤ k → (∀ i, (D i).card < k) → (∀ i j, i ≠ j → (D i ∩ D j).card ≤ 1) →
    (∀ i v, v ∈ D i → ∃ j, j ≠ i ∧ v ∈ D j) →
    (¬ ∃ p : V, ∀ i, p ∈ D i) →
    ∃ f : V → Fin k, ∀ i, Set.InjOn f (D i : Set V)

/-- Larger clique-count case (`4 ≤ k`). -/
def H2 : Prop :=
  ∀ (k : ℕ), 4 ≤ k → ∀ (V : Type) [Fintype V] [DecidableEq V] (D : Fin k → Finset V),
    (∀ i, (D i).card < k) → (∀ i j, i ≠ j → (D i ∩ D j).card ≤ 1) →
    (∀ i v, v ∈ D i → ∃ j, j ≠ i ∧ v ∈ D j) →
    (¬ ∃ p : V, ∀ i, p ∈ D i) →
    ∃ f : V → Fin k, ∀ i, Set.InjOn f (D i : Set V)

theorem main : H1 → H2 → OMA.R_mo_330350_R2.H2 := by
  intro h1 h2 k V _ _ D hk hlt hinter hsh hnp
  by_cases h3 : k ≤ 3
  · exact h1 k h3 V D hk hlt hinter hsh hnp
  · exact h2 k (by omega) V D hlt hinter hsh hnp

end OMA.R_mo_330350_R2_H2_R1
