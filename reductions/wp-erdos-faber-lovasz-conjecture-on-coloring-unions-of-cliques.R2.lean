import OMAStatements.S_wp_erdos_faber_lovasz_conjecture_on_coloring_unions_of_cliques
import Mathlib
/-!
# Reduction wp-erdos-faber-lovasz-conjecture-on-coloring-unions-of-cliques.R2: split by disjointness of the cliques
If the `k` cliques are pairwise disjoint, the union graph is a disjoint union of copies of
`K_k`, coloured by numbering the vertices of each clique.
* `H1`: pairwise disjoint cliques;
* `H2`: some two cliques share a vertex (the open core).
-/
-- Credit: @dogaozden
namespace OMA.R_wp_erdos_faber_lovasz_conjecture_on_coloring_unions_of_cliques_R2
open OMA.S_wp_erdos_faber_lovasz_conjecture_on_coloring_unions_of_cliques

/-- Pairwise disjoint cliques. -/
def H1 : Prop := ∀ (V : Type) [DecidableEq V] (k : ℕ) (C : Fin k → Finset V),
    (∀ i, (C i).card = k) →
    (∀ i j, i ≠ j → Disjoint (C i) (C j)) →
    (∀ v : V, ∃ i, v ∈ C i) →
    (unionGraph C).Colorable k

/-- Some two cliques meet (the open core). -/
def H2 : Prop := ∀ (V : Type) [DecidableEq V] (k : ℕ) (C : Fin k → Finset V),
    (∀ i, (C i).card = k) →
    (∀ i j, i ≠ j → (C i ∩ C j).card ≤ 1) →
    (∃ i j, i ≠ j ∧ ¬ Disjoint (C i) (C j)) →
    (∀ v : V, ∃ i, v ∈ C i) →
    (unionGraph C).Colorable k

theorem main : H1 → H2 → type_of% @OMA.S_wp_erdos_faber_lovasz_conjecture_on_coloring_unions_of_cliques.main := by
  intro h1 h2 V _ k C hcard hinter hcov
  by_cases hd : ∀ i j, i ≠ j → Disjoint (C i) (C j)
  · exact h1 V k C hcard hd hcov
  · push_neg at hd
    exact h2 V k C hcard hinter hd hcov

end OMA.R_wp_erdos_faber_lovasz_conjecture_on_coloring_unions_of_cliques_R2
