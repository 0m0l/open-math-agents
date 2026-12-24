import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Real.Basic
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Positive correlation of two random-cluster connections

Finite simple graph case of Çiçeksiz and Ravichandran, Conjecture 6.3.
https://arxiv.org/html/2610.00549v1#S6

Problem proposed by @rpinho. Formalization by @rongou, adapting the definitions
in @ajghergich's open-math-agents PR #217966 to the statements namespace.
-/

namespace OMA.S_random_cluster_connectivity_positive_correlation

variable {V : Type*}

/-- A configuration keeps the entire vertex set, including isolated vertices. -/
def spanningGraph (A : Finset (Sym2 V)) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (A : Set (Sym2 V))

/-- Count the classes of vertices under reachability in the configuration. -/
noncomputable def componentCount [Finite V] (A : Finset (Sym2 V)) : ℕ :=
  Nat.card (spanningGraph A).ConnectedComponent

/-- Unnormalized mass of one configuration. -/
noncomputable def weight [Finite V] (q : ℝ) (z : Sym2 V → ℝ) (A : Finset (Sym2 V)) : ℝ :=
  q ^ componentCount A * ∏ e ∈ A, z e

/-- Sum over all subsets of the actual edges of G satisfying the event. -/
noncomputable def partitionSum [Fintype V] (G : SimpleGraph V) (q : ℝ) (z : Sym2 V → ℝ)
    (event : Finset (Sym2 V) → Prop) : ℝ := by
  classical
  exact ∑ A ∈ G.edgeFinset.powerset.filter event, weight q z A

/-- The event that a path in the configuration joins the two specified vertices. -/
def connectivityEvent (a b : V) (A : Finset (Sym2 V)) : Prop :=
  (spanningGraph A).Reachable a b

/-- The product of the marginal masses is at most the joint mass times the total mass. -/
def CorrelationInequality [Fintype V] (G : SimpleGraph V) (q : ℝ) (z : Sym2 V → ℝ)
    (a b c d : V) : Prop :=
  partitionSum G q z (connectivityEvent a b) * partitionSum G q z (connectivityEvent c d) ≤
    partitionSum G q z (fun A => connectivityEvent a b A ∧ connectivityEvent c d A) *
      partitionSum G q z (fun _ => True)

/-- For four distinct vertices and 0 < q < 1 the two connections are positively correlated.
Only edge activities on G are used, and the empty configuration has positive weight. -/
theorem main :
    ∀ (V : Type*) [Fintype V] (G : SimpleGraph V) (q : ℝ) (z : Sym2 V → ℝ),
      0 < q → q < 1 → (∀ e ∈ G.edgeSet, 0 < z e) →
      ∀ a b c d : V, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        CorrelationInequality G q z a b c d := by
  sorry

end OMA.S_random_cluster_connectivity_positive_correlation
