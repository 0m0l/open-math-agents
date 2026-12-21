import OMAReductions.R_Erdos917_erdos_917_parts_ii_R1

/-!
# Substantive split of step `Erdos917.erdos_917.parts.ii.R1.H2`
Credit: @

Branch A is the upper bound on the edge density of C5-free, C6-colourable graphs; branch B is the existence of a graph attaining the matching lower bound. These are the two sides of the open asymptotic `f(6,n) ~ n^2/4`.  The step is a pure conjunction (or iff), so the split is exact;
`main` reassembles the two branches.

`H1` is the first branch and `H2` the second.
-/

open Filter Asymptotics
open scoped Classical

namespace OMA.R_Erdos917_erdos_917_parts_ii_R1_H2_R1

/-- First branch of the step. -/
def H1 : Prop :=
  (∀ m : ℕ, 1 ≤ m → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ G : SimpleGraph (Fin n),
    (¬ ∃ f : Fin n → Fin 5, ∀ u v : Fin n, G.Adj u v → f u ≠ f v) →
    (∃ f : Fin n → Fin 6, ∀ u v : Fin n, G.Adj u v → f u ≠ f v) →
    (∀ u v : Fin n, G.Adj u v →
      ∃ f : Fin n → Fin 5, ∀ x y : Fin n, G.Adj x y → s(x, y) ≠ s(u, v) → f x ≠ f y) →
    2 * m * (Finset.univ.filter fun p : Fin n × Fin n => G.Adj p.1 p.2).card ≤
      (m + 4) * n ^ 2)

/-- Second branch of the step. -/
def H2 : Prop :=
  (∀ m : ℕ, 1 ≤ m → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ G : SimpleGraph (Fin n),
    (∀ v : Fin n, ∃ w : Fin n, G.Adj v w) ∧
    (¬ ∃ f : Fin n → Fin 5, ∀ u v : Fin n, G.Adj u v → f u ≠ f v) ∧
    (∃ f : Fin n → Fin 6, ∀ u v : Fin n, G.Adj u v → f u ≠ f v) ∧
    (∀ u v : Fin n, G.Adj u v →
      ∃ f : Fin n → Fin 5, ∀ x y : Fin n, G.Adj x y → s(x, y) ≠ s(u, v) → f x ≠ f y) ∧
    m * n ^ 2 ≤
      2 * m * (Finset.univ.filter fun p : Fin n × Fin n => G.Adj p.1 p.2).card + 4 * n ^ 2)

theorem main : H1 → H2 → OMA.R_Erdos917_erdos_917_parts_ii_R1.H2 := by
  rintro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_Erdos917_erdos_917_parts_ii_R1_H2_R1
