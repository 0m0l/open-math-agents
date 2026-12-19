import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Computability.ContextFreeGrammar

/-!
# Self-avoiding walks and context-free languages

Source: Florian Lehner, https://mathoverflow.net/questions/364657.

The target is the question about removing quasi-transitivity from the
transfer of context-freeness between starting vertices. The underlying
graph is simple, as in Lindorfer and Woess, https://arxiv.org/abs/1903.02368.
The labels distinguish arcs leaving each vertex, as stated by Lehner.
-/

namespace OMA.S_mo_364657

/-- Read the directed arc labels in order along a walk that visits each
vertex at most once. The zero-length walk contributes the empty word. -/
def selfAvoidingLanguage {V : Type*} {Alphabet : Type*} (G : SimpleGraph V)
    (label : G.Dart → Alphabet) (origin : V) : Language Alphabet :=
  { word | ∃ (endpoint : V) (walk : G.Walk origin endpoint),
    walk.IsPath ∧ walk.darts.map label = word }

/-- Context-freeness at one origin implies context-freeness at every origin. -/
theorem main :
    ∀ (V : Type*) (Alphabet : Type*) [Infinite V] [Finite Alphabet]
      (G : SimpleGraph V) (label : G.Dart → Alphabet),
      G.Connected →
      (∀ v : V, Finite (G.neighborSet v)) →
      (∀ d e : G.Dart, d.fst = e.fst → label d = label e → d = e) →
      ∀ origin other : V,
        (selfAvoidingLanguage G label origin).IsContextFree →
        (selfAvoidingLanguage G label other).IsContextFree := by
  sorry

end OMA.S_mo_364657
