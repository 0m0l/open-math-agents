import OMAReductions.R_Erdos813_erdos_813_R1

/-!
# Substantive split of step `Erdos813.erdos_813.R1.H2`
Credit: @

Branch A is the upper bound on the clique size in C7-free graphs, and branch B is the matching lower construction. These are the two sides of the open Erdős–Hajnal problem for C7-free graphs.  The step is a pure conjunction (or iff), so the split is exact;
`main` reassembles the two branches.

`H1` is the first branch and `H2` the second.
-/

open Filter Asymptotics

namespace OMA.R_Erdos813_erdos_813_R1_H2_R1

/-- First branch of the step. -/
def H1 : Prop :=
  (∃ a K₁ N₁ : ℕ, 1 ≤ a ∧ 1 ≤ K₁ ∧ ∀ n : ℕ, N₁ ≤ n → ∀ G : SimpleGraph (Fin n),
    (∀ S : Finset (Fin n), S.card = 7 → ∃ u ∈ S, ∃ v ∈ S, ∃ w ∈ S,
      G.Adj u v ∧ G.Adj v w ∧ G.Adj u w) →
    ∃ C : Finset (Fin n), (∀ u ∈ C, ∀ v ∈ C, u ≠ v → G.Adj u v) ∧
      n ^ (a + 3) ≤ (K₁ * C.card) ^ (3 * a))

/-- Second branch of the step. -/
def H2 : Prop :=
  (∃ b K₂ N₂ : ℕ, 3 ≤ b ∧ 1 ≤ K₂ ∧ ∀ n : ℕ, N₂ ≤ n → ∃ G : SimpleGraph (Fin n),
    (∀ S : Finset (Fin n), S.card = 7 → ∃ u ∈ S, ∃ v ∈ S, ∃ w ∈ S,
      G.Adj u v ∧ G.Adj v w ∧ G.Adj u w) ∧
    ∀ C : Finset (Fin n), (∀ u ∈ C, ∀ v ∈ C, u ≠ v → G.Adj u v) →
      C.card ^ (2 * b) ≤ K₂ ^ (2 * b) * n ^ (b - 2))

theorem main : H1 → H2 → OMA.R_Erdos813_erdos_813_R1.H2 := by
  rintro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_Erdos813_erdos_813_R1_H2_R1
