import OMAReductions.R_wp_1_factorization_conjecture_R2_H1_R1_H2_R1

-- Reduction wp-1-factorization-conjecture.R2.H1.R1.H2.R1.H2.R1 of step wp-1-factorization-conjecture.R2.H1.R1.H2.R1.H2.
-- Credit: @PandaWill
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.
--
-- The step: odd n ≥ 3, n-regular graphs on 2n vertices with no sparse balanced cut and no near-bipartite split
-- are class 1. Near-two-clique graphs survive here when the halves miss more than (n - 3)/4 edges each. Split off
-- those whose missing edges are clustered: inside each half they lie on at most t vertices ("touched" vertices).
--   H1: a balanced split A | Aᶜ with at most t touched vertices in each half and cross + 4t + 4 ≤ 3n
--       (equivalently h + 2t + 2 ≤ n, with h missing edges per half). Provable for all n: the cross graph has
--       maximum degree ≤ t, so Vizing gives t + 1 matchings, which split into n classes of size 1 or 3; then
--       2t + 3 ≤ n makes each half absorb its boundary by the detachment argument of R2.H1.R1.H1.
--   H2: the remaining graphs. Open.

namespace OMA.R_wp_1_factorization_conjecture_R2_H1_R1_H2_R1_H2_R1

open SimpleGraph

def H1 : Prop :=
  ∀ n : ℕ, Odd n → 3 ≤ n →
    ∀ (G : SimpleGraph (Fin (2 * n))) [DecidableRel G.Adj], G.IsRegularOfDegree n →
      ∀ A : Finset (Fin (2 * n)), A.card = n → ∀ t : ℕ,
        (A.filter (fun x => ∃ y ∈ A, y ≠ x ∧ ¬ G.Adj x y)).card ≤ t →
        (Aᶜ.filter (fun x => ∃ y ∈ Aᶜ, y ≠ x ∧ ¬ G.Adj x y)).card ≤ t →
        ((A ×ˢ Aᶜ).filter (fun p => G.Adj p.1 p.2)).card + 4 * t + 4 ≤ 3 * n →
          Nonempty (G.lineGraph.Coloring (Fin n))

def H2 : Prop :=
  ∀ n : ℕ, Odd n → 3 ≤ n →
    ∀ (G : SimpleGraph (Fin (2 * n))) [DecidableRel G.Adj], G.IsRegularOfDegree n →
      (∀ A : Finset (Fin (2 * n)), A.card = n →
        3 * n - 3 < 2 * ((A ×ˢ Aᶜ).filter (fun p => G.Adj p.1 p.2)).card) →
      (∀ A : Finset (Fin (2 * n)), A.card = n →
        n < 2 * ((A ×ˢ A).filter (fun p => G.Adj p.1 p.2)).card) →
      (∀ A : Finset (Fin (2 * n)), A.card = n →
        3 * n < ((A ×ˢ Aᶜ).filter (fun p => G.Adj p.1 p.2)).card +
          4 * max (A.filter (fun x => ∃ y ∈ A, y ≠ x ∧ ¬ G.Adj x y)).card
            (Aᶜ.filter (fun x => ∃ y ∈ Aᶜ, y ≠ x ∧ ¬ G.Adj x y)).card + 4) →
          Nonempty (G.lineGraph.Coloring (Fin n))

theorem main : H1 → H2 → OMA.R_wp_1_factorization_conjecture_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hodd hn G _ hreg hcross hin
  by_cases hA : ∃ A : Finset (Fin (2 * n)), A.card = n ∧
      ((A ×ˢ Aᶜ).filter (fun p => G.Adj p.1 p.2)).card +
        4 * max (A.filter (fun x => ∃ y ∈ A, y ≠ x ∧ ¬ G.Adj x y)).card
          (Aᶜ.filter (fun x => ∃ y ∈ Aᶜ, y ≠ x ∧ ¬ G.Adj x y)).card + 4 ≤ 3 * n
  · obtain ⟨A, hAc, hc⟩ := hA
    exact h1 n hodd hn G hreg A hAc _ (le_max_left _ _) (le_max_right _ _) hc
  · push Not at hA
    exact h2 n hodd hn G hreg hcross hin hA

end OMA.R_wp_1_factorization_conjecture_R2_H1_R1_H2_R1_H2_R1
