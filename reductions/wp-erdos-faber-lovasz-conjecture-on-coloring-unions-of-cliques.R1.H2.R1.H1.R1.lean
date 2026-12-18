import OMAReductions.R_wp_erdos_faber_lovasz_conjecture_on_coloring_unions_of_cliques_R1_H2_R1
import Mathlib

/-!
Erdős–Faber–Lovász conjecture for non-sunflower intersecting families (`3 ≤ k ≤ 10`):
decomposition into `3 ≤ k ≤ 6` or bounded high-multiplicity vertex count `≤ 1` (`H1`)
versus the residual `7 ≤ k ≤ 10` multi-hub regime (`H2`).

- `H1`: every non-sunflower Erdős–Faber–Lovász family of `3 ≤ k ≤ 10` cliques satisfying either
  `k ≤ 6` (arbitrary vertex multiplicities) or having at most one vertex contained in `3` or more
  cliques (covering all pairwise-simple `mult(v) ≤ 2` families and all single-hub families up to
  `k = 10`) is properly `k`-colorable.
- `H2`: every non-sunflower Erdős–Faber–Lovász family of `7 ≤ k ≤ 10` cliques with at least two
  vertices each contained in `3` or more cliques is properly `k`-colorable.
-/

namespace OMA.R_wp_erdos_faber_lovasz_conjecture_on_coloring_unions_of_cliques_R1_H2_R1_H1_R1

open OMA.S_wp_erdos_faber_lovasz_conjecture_on_coloring_unions_of_cliques

/-- Every non-sunflower Erdős–Faber–Lovász family with `3 ≤ k ≤ 10` and either `k ≤ 6` or at most
one vertex of clique-multiplicity `≥ 3` is `k`-colorable. -/
def H1 : Prop :=
  ∀ (V : Type) [DecidableEq V] (k : ℕ) (C : Fin k → Finset V),
    3 ≤ k → k ≤ 10 →
    (∀ i, (C i).card = k) →
    (∀ i j, i ≠ j → (C i ∩ C j).card ≤ 1) →
    (∀ v : V, ∃ i, v ∈ C i) →
    (∃ i j, i ≠ j ∧ ¬ Disjoint (C i) (C j)) →
    ¬ (∃ v₀ : V, ∀ i j : Fin k, i ≠ j → C i ∩ C j ⊆ {v₀}) →
    (k ≤ 6 ∨
      (((Finset.univ : Finset (Fin k)).biUnion C).filter
        (fun v => 3 ≤ ((Finset.univ : Finset (Fin k)).filter (fun i => v ∈ C i)).card)).card ≤ 1) →
    (unionGraph C).Colorable k

/-- Residual `7 ≤ k ≤ 10` multi-hub regime: at least two vertices have clique-multiplicity `≥ 3`. -/
def H2 : Prop :=
  ∀ (V : Type) [DecidableEq V] (k : ℕ) (C : Fin k → Finset V),
    7 ≤ k → k ≤ 10 →
    (∀ i, (C i).card = k) →
    (∀ i j, i ≠ j → (C i ∩ C j).card ≤ 1) →
    (∀ v : V, ∃ i, v ∈ C i) →
    (∃ i j, i ≠ j ∧ ¬ Disjoint (C i) (C j)) →
    ¬ (∃ v₀ : V, ∀ i j : Fin k, i ≠ j → C i ∩ C j ⊆ {v₀}) →
    2 ≤ (((Finset.univ : Finset (Fin k)).biUnion C).filter
      (fun v => 3 ≤ ((Finset.univ : Finset (Fin k)).filter (fun i => v ∈ C i)).card)).card →
    (unionGraph C).Colorable k

theorem main : H1 → H2 → OMA.R_wp_erdos_faber_lovasz_conjecture_on_coloring_unions_of_cliques_R1_H2_R1.H1 := by
  intro h1 h2 V _ k C hk3 hk10 hcard hint hcov hex hnsun
  by_cases hk6 : k ≤ 6
  · exact h1 V k C hk3 hk10 hcard hint hcov hex hnsun (Or.inl hk6)
  · by_cases hhub :
      (((Finset.univ : Finset (Fin k)).biUnion C).filter
        (fun v => 3 ≤ ((Finset.univ : Finset (Fin k)).filter (fun i => v ∈ C i)).card)).card ≤ 1
    · exact h1 V k C hk3 hk10 hcard hint hcov hex hnsun (Or.inr hhub)
    · exact h2 V k C (by omega) hk10 hcard hint hcov hex hnsun (by omega)

end OMA.R_wp_erdos_faber_lovasz_conjecture_on_coloring_unions_of_cliques_R1_H2_R1_H1_R1
