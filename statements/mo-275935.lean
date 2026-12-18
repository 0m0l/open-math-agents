import Mathlib.Analysis.Convex.Mul
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs

/-!
# Expected clique density in binomial random graphs
The expected proportion of r-subsets that are cliques is p to the power r choose two.
In particular the dependence on edge density is globally convex.
Source: https://mathoverflow.net/questions/275935
-/

namespace OMA.S_mo_275935

open MeasureTheory unitInterval

noncomputable def cliqueDensity {n : ℕ} (r : ℕ) (G : SimpleGraph (Fin n)) : ℝ := by
  classical
  exact (G.cliqueFinset r).card / (n.choose r : ℝ)

noncomputable def expectedDensity (n r : ℕ) (p : I) : ℝ :=
  ∫ G, cliqueDensity r G ∂SimpleGraph.binomialRandom (Fin n) p

theorem main :
    ∀ n r : ℕ, r ≤ n →
      (∀ p : I, expectedDensity n r p = (p : ℝ) ^ r.choose 2) ∧
      ConvexOn ℝ (Set.Icc 0 1) (fun p : ℝ =>
        if h : p ∈ Set.Icc 0 1 then expectedDensity n r ⟨p, h⟩ else 0) :=
  by sorry

end OMA.S_mo_275935
