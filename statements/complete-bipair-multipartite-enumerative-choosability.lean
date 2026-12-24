import Mathlib

/-!
# Enumerative chromatic choosability of the complete multipartite graphs K_{2*r}

Source: https://arxiv.org/abs/2611.28340 (v1, Section 1.2: the question whether K_{2*m} is
enumeratively chromatic-choosable, also raised in the abstract; the paper states no numbered
conjecture or question)

All graphs are finite, nonempty and simple. For r ≥ 1, K_{2*r} is the complete r-partite graph
in which every partite set has size 2. A list assignment L for a graph G assigns to each vertex v
a list L(v) of available colours; L is a k-assignment if |L(v)| = k for each vertex v. A proper
L-colouring of G is a proper colouring f of G (adjacent vertices receive different colours) with
f(v) ∈ L(v) for each vertex v, and P(G, L) is the number of proper L-colourings of G. The list
colour function of Kostochka and Sidorenko is P_ℓ(G, k) = min P(G, L), the minimum over all
k-assignments L for G. The chromatic polynomial P(G, k) is the number of proper k-colourings of G,
i.e. of proper colourings with colours from the fixed k-element set [k] = {1, …, k}; giving every
vertex the list [k] shows P_ℓ(G, k) ≤ P(G, k). A graph G is enumeratively chromatic-choosable if
P_ℓ(G, k) = P(G, k) for every k ∈ ℕ = {1, 2, 3, …} (equivalently for every k ≥ χ(G), since both
sides vanish below χ(G)).

Erdős, Rubin and Taylor showed that K_{2*m} is chromatic-choosable. The source asks whether K_{2*m}
has the stronger property of being enumeratively chromatic-choosable: is it true that for every
r ≥ 1 and every k ≥ 1, P_ℓ(K_{2*r}, k) = P(K_{2*r}, k)? (Known: r = 1, 2, where K_{2*r} is chordal
or a cycle; the source proves equality at k = χ = r for r = 3 and r = 4.)

Conventions:
- The source asks a yes/no question and conjectures neither answer. main states the affirmative
  answer (every K_{2*r} with r ≥ 1 is enumeratively chromatic-choosable); a disproof of main
  answers no.
- K_{2*r} is Mathlib's SimpleGraph.completeEquipartiteGraph r 2 on the vertex type Fin r × Fin 2:
  (i, a) and (j, b) are adjacent iff i ≠ j, so the partite sets are the r pairs {(i, 0), (i, 1)}.
- Colours are natural numbers, and a k-assignment is a map L : V → Finset ℕ with (L v).card = k
  for every vertex v. Nothing is lost: an assignment with colours from any set uses finitely many
  colours, and relabelling them injectively into ℕ preserves P(G, L).
- A proper L-colouring is a Mathlib colouring c : G.Coloring ℕ (so c u ≠ c v whenever u and v are
  adjacent) with c v ∈ L v for every vertex v. P(G, L) is the Nat.card of the type of these. For
  finite V that type is finite (a colouring is determined by its values, which lie in the finite
  lists), so Nat.card is the exact count.
- P_ℓ(G, k) is the sInf in ℕ of the set of values P(G, L) over all k-assignments L. The set is
  nonempty (constant lists {0, …, k - 1}), so sInf is its minimum, as in the source.
- P(G, k) is Fintype.card (G.Coloring (Fin k)), the number of proper colourings with colours from
  the k-element set Fin k (a relabelling of [k]). Mathlib has no chromatic polynomial; the source
  defines P(G, k) as this count.
- r and k are natural numbers restricted to the source's ranges r ≥ 1 and k ≥ 1.

Not stated here: the weaker question whether K_{2*m} is at least weakly enumeratively
chromatic-choosable (equality only at k = χ(K_{2*m}) = m), the source's theorems on K_{2*3},
K_{2*4} and on joins K_p ∨ G, and the conjecture of Allred and Mudrock on such joins.

Credit: @cenyejinxi
-/

namespace OMA.S_complete_bipair_multipartite_enumerative_choosability

/-- P(G, L): the number of proper L-colourings of G, i.e. of colourings c : G.Coloring ℕ
(c u ≠ c v whenever u and v are adjacent) with c v ∈ L v for every vertex v. -/
noncomputable def numListColorings {V : Type*} (G : SimpleGraph V) (L : V → Finset ℕ) : ℕ :=
  Nat.card {c : G.Coloring ℕ // ∀ v, c v ∈ L v}

/-- The list colour function P_ℓ(G, k): the minimum of P(G, L) over all k-assignments L for G,
i.e. over all L with (L v).card = k for every vertex v. -/
noncomputable def listColorFunction {V : Type*} (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sInf {n : ℕ | ∃ L : V → Finset ℕ, (∀ v, (L v).card = k) ∧ numListColorings G L = n}

/-- P(G, k), the chromatic polynomial of G evaluated at k: the number of proper colourings of G
with colours from the k-element set Fin k. -/
noncomputable def chromaticCount {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) : ℕ :=
  Fintype.card (G.Coloring (Fin k))

/-- G is enumeratively chromatic-choosable: P_ℓ(G, k) = P(G, k) for every k ≥ 1. -/
def EnumerativelyChromaticChoosable {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∀ k : ℕ, 1 ≤ k → listColorFunction G k = chromaticCount G k

theorem main :
    ∀ r : ℕ, 1 ≤ r →
      EnumerativelyChromaticChoosable (SimpleGraph.completeEquipartiteGraph r 2) := by
  sorry

end OMA.S_complete_bipair_multipartite_enumerative_choosability
