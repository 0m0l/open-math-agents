import OMAReductions.R_wp_1_factorization_conjecture_R2_H2_R1_H2_R1

-- Reduction wp-1-factorization-conjecture.R2.H2.R1.H2.R1.H2.R2 of step wp-1-factorization-conjecture.R2.H2.R1.H2.R1.H2.
-- Credit: @PandaWill
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.
--
-- The step: even n ≥ 4, (n - 1)-regular graphs on 2n vertices with no sparse balanced cut that are not near-bipartite.
-- Split off graphs with a balanced split of bounded internal degree.
--   H1: a balanced split A | Aᶜ (n vertices each) in which every vertex has at most d neighbours in its own half,
--       with n ≥ 28d + 3. Provable for all n: pair the internal edges of A with those of Aᶜ (both sides have
--       the same number), colour the pairs greedily with 6d colours so that each colour class is a matching of at
--       most (n + 3)/4 edges on each side, extend each class to a perfect matching by cross edges (Hall, by minimum
--       degree), and colour the remaining regular bipartite graph by König.
--   H2: the remaining graphs. Open.

namespace OMA.R_wp_1_factorization_conjecture_R2_H2_R1_H2_R1_H2_R2

open SimpleGraph

def H1 : Prop :=
  ∀ n : ℕ, Even n → 4 ≤ n →
    ∀ (G : SimpleGraph (Fin (2 * n))) [DecidableRel G.Adj], G.IsRegularOfDegree (n - 1) →
      ∀ (A : Finset (Fin (2 * n))) (d : ℕ), A.card = n →
        (∀ x ∈ A, (A.filter (G.Adj x)).card ≤ d) →
        (∀ x ∈ Aᶜ, (Aᶜ.filter (G.Adj x)).card ≤ d) →
        28 * d + 3 ≤ n → Nonempty (G.lineGraph.Coloring (Fin (n - 1)))

def H2 : Prop :=
  ∀ n : ℕ, Even n → 4 ≤ n →
    ∀ (G : SimpleGraph (Fin (2 * n))) [DecidableRel G.Adj], G.IsRegularOfDegree (n - 1) →
      (∀ A : Finset (Fin (2 * n)), A.card = n →
        n < 2 * ((A ×ˢ Aᶜ).filter (fun p => G.Adj p.1 p.2)).card) →
      (∀ A : Finset (Fin (2 * n)), A.card = n →
        n - 2 < 2 * ((A ×ˢ A).filter (fun p => G.Adj p.1 p.2)).card) →
      (¬ ∃ (A : Finset (Fin (2 * n))) (d : ℕ), A.card = n ∧
        (∀ x ∈ A, (A.filter (G.Adj x)).card ≤ d) ∧
        (∀ x ∈ Aᶜ, (Aᶜ.filter (G.Adj x)).card ≤ d) ∧
        28 * d + 3 ≤ n) →
          Nonempty (G.lineGraph.Coloring (Fin (n - 1)))

theorem main : H1 → H2 → OMA.R_wp_1_factorization_conjecture_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hpar hn G _ hreg hc1 hc2
  by_cases hX : ∃ (A : Finset (Fin (2 * n))) (d : ℕ), A.card = n ∧
      (∀ x ∈ A, (A.filter (G.Adj x)).card ≤ d) ∧
      (∀ x ∈ Aᶜ, (Aᶜ.filter (G.Adj x)).card ≤ d) ∧
      28 * d + 3 ≤ n
  · obtain ⟨A, d, hA, hdA, hdB, hlarge⟩ := hX
    exact h1 n hpar hn G hreg A d hA hdA hdB hlarge
  · exact h2 n hpar hn G hreg hc1 hc2 hX

end OMA.R_wp_1_factorization_conjecture_R2_H2_R1_H2_R1_H2_R2
