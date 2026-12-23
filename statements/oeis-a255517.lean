import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.SetTheory.Cardinal.Finite

/-!
# A255517: growth constants of rooted identity trees with colored non-root vertices

Source: https://oeis.org/A255517 (Václav Kotešovec's conjecture, 2015).
Credit: @darbybailey
-/

namespace OMA.S_oeis_a255517

/-- A rooted tree presented on labeled vertices. The root alone has color
`none`; every other vertex has one of the `k` named colors. -/
structure Presentation (n k : ℕ) where
  graph : SimpleGraph (Fin n)
  tree : graph.IsTree
  root : Fin n
  color : Fin n → Option (Fin k)
  uncolored : ∀ v, color v = none ↔ v = root

/-- The identity condition is imposed after coloring. In particular, two
leaves with different colors cannot be exchanged by an automorphism. -/
def Rigid {n k : ℕ} (t : Presentation n k) : Prop :=
  ∀ p : Equiv.Perm (Fin n), p t.root = t.root →
    (∀ v, t.color (p v) = t.color v) →
    (∀ v w, t.graph.Adj (p v) (p w) ↔ t.graph.Adj v w) →
    ∀ v, p v = v

/-- There are exactly n! labeled presentations of each rigid isomorphism
class: its relabeling action has trivial stabilizer. -/
noncomputable def A (n k : ℕ) : ℕ :=
  Nat.card {t : Presentation n k // Rigid t} / n.factorial

/-- For each positive number of colors take the growth constant in the
number of vertices; these constants are asymptotic to k exp(1). -/
theorem main :
    ∃ d : ℕ → ℝ,
      (∀ k : ℕ, 0 < k → Filter.Tendsto
        (fun n : ℕ => (A n k : ℝ) ^ (1 / (n : ℝ))) Filter.atTop (nhds (d k))) ∧
      Filter.Tendsto (fun k : ℕ => d k / ((k : ℝ) * Real.exp 1))
        Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a255517
