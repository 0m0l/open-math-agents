import OMAReductions.R_wp_1_factorization_conjecture_R2_H2_R1_H2_R1

-- Reduction wp-1-factorization-conjecture.R2.H2.R1.H2.R1.H2.R1 of step wp-1-factorization-conjecture.R2.H2.R1.H2.R1.H2.
-- Credit: @PandaWill
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.
--
-- The step: even n ≥ 4, (n - 1)-regular graphs on 2n vertices with no sparse balanced cut and no near-bipartite
-- split are class 1. Near-two-clique graphs survive here when the cut carries more than n/2 edges (2h edges,
-- h missing edges per half). Split off those whose missing edges are clustered: inside each half they lie on at
-- most t vertices ("touched" vertices).
--   H1: a balanced split A | Aᶜ with at most t touched vertices in each half, 2t ≤ n and at most 2(n - 1) cross
--       edges. Provable for all n: the cross edges split into h ≤ n - 1 pairs of disjoint edges (pairing lemma of
--       R2.H2.R1.H1), one colour per pair; then 2t ≤ n makes each half absorb its boundary by the hole-free
--       detachment argument of R2.H2.R1.H1.
--   H2: the remaining graphs. Open.

namespace OMA.R_wp_1_factorization_conjecture_R2_H2_R1_H2_R1_H2_R1

open SimpleGraph

def H1 : Prop :=
  ∀ n : ℕ, Even n → 4 ≤ n →
    ∀ (G : SimpleGraph (Fin (2 * n))) [DecidableRel G.Adj], G.IsRegularOfDegree (n - 1) →
      ∀ A : Finset (Fin (2 * n)), A.card = n → ∀ t : ℕ,
        (A.filter (fun x => ∃ y ∈ A, y ≠ x ∧ ¬ G.Adj x y)).card ≤ t →
        (Aᶜ.filter (fun x => ∃ y ∈ Aᶜ, y ≠ x ∧ ¬ G.Adj x y)).card ≤ t →
        2 * t ≤ n →
        ((A ×ˢ Aᶜ).filter (fun p => G.Adj p.1 p.2)).card + 2 ≤ 2 * n →
          Nonempty (G.lineGraph.Coloring (Fin (n - 1)))

def H2 : Prop :=
  ∀ n : ℕ, Even n → 4 ≤ n →
    ∀ (G : SimpleGraph (Fin (2 * n))) [DecidableRel G.Adj], G.IsRegularOfDegree (n - 1) →
      (∀ A : Finset (Fin (2 * n)), A.card = n →
        n < 2 * ((A ×ˢ Aᶜ).filter (fun p => G.Adj p.1 p.2)).card) →
      (∀ A : Finset (Fin (2 * n)), A.card = n →
        n - 2 < 2 * ((A ×ˢ A).filter (fun p => G.Adj p.1 p.2)).card) →
      (∀ A : Finset (Fin (2 * n)), A.card = n →
        2 * max (A.filter (fun x => ∃ y ∈ A, y ≠ x ∧ ¬ G.Adj x y)).card
            (Aᶜ.filter (fun x => ∃ y ∈ Aᶜ, y ≠ x ∧ ¬ G.Adj x y)).card ≤ n →
          2 * n < ((A ×ˢ Aᶜ).filter (fun p => G.Adj p.1 p.2)).card + 2) →
          Nonempty (G.lineGraph.Coloring (Fin (n - 1)))

theorem main : H1 → H2 → OMA.R_wp_1_factorization_conjecture_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hev hn G _ hreg hcross hin
  by_cases hA : ∃ A : Finset (Fin (2 * n)), A.card = n ∧
      2 * max (A.filter (fun x => ∃ y ∈ A, y ≠ x ∧ ¬ G.Adj x y)).card
          (Aᶜ.filter (fun x => ∃ y ∈ Aᶜ, y ≠ x ∧ ¬ G.Adj x y)).card ≤ n ∧
      ((A ×ˢ Aᶜ).filter (fun p => G.Adj p.1 p.2)).card + 2 ≤ 2 * n
  · obtain ⟨A, hAc, ht, hc⟩ := hA
    exact h1 n hev hn G hreg A hAc _ (le_max_left _ _) (le_max_right _ _) ht hc
  · push Not at hA
    exact h2 n hev hn G hreg hcross hin hA

end OMA.R_wp_1_factorization_conjecture_R2_H2_R1_H2_R1_H2_R1
