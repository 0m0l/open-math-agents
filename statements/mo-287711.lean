import Mathlib

/-!
# Small cardinals related to topological convergence

Source: https://mathoverflow.net/questions/287711
Credit: @vince-gonzalez

The post opens by recalling two definitions: a space is *sequential* when a set is closed if and
only if it contains all limits of convergent sequences lying inside it, and a space is *Frechet*
(Frechet-Urysohn) when for every non-closed $A$ and every $x \in \overline{A}\setminus A$ some
sequence in $A$ converges to $x$. It notes that every Frechet space is sequential but not
conversely, builds the Arens space on $(\omega+1)\times\omega \cup \{\infty\}$ as the simplest
sequential non-Frechet example, observes that every point of it except $\infty$ has countable
character, and goes on to ask about the small cardinal invariants governing that character.

Formalized here are the recalled facts, and only those: in a sequential space sequential closedness
and closedness agree; in a Frechet-Urysohn space a point lies in the closure of a set exactly when
some sequence in the set converges to it; every Frechet-Urysohn space is sequential; and every
first-countable space is Frechet-Urysohn, which is what makes the character of a point the relevant
quantity. NOT captured: the Arens space, the failure of the converse implication, and the cardinal
invariants the post actually asks about. Hausdorffness, which the post assumes throughout, is not
needed for any of this and is not assumed.
-/

namespace OMA.S_mo_287711

open Filter Topology

theorem main : ∀ (X : Type) [TopologicalSpace X],
    (∀ [SequentialSpace X] (s : Set X), IsSeqClosed s ↔ IsClosed s) ∧
      (∀ [FrechetUrysohnSpace X] (s : Set X) (a : X),
          a ∈ closure s ↔ ∃ u : ℕ → X, (∀ n, u n ∈ s) ∧ Tendsto u atTop (𝓝 a)) ∧
        (∀ [FrechetUrysohnSpace X] (s : Set X), IsSeqClosed s → IsClosed s) ∧
          (∀ [FirstCountableTopology X] (s : Set X) (a : X), a ∈ closure s →
              ∃ u : ℕ → X, (∀ n, u n ∈ s) ∧ Tendsto u atTop (𝓝 a)) := by
  sorry

end OMA.S_mo_287711
