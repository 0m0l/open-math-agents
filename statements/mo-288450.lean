import Mathlib

/-!
# Hypothetical NP-hardness of graph problems: on cubic graphs, nowhere-zero ℤ₂×ℤ₂-flows = 3-edge-colourings

Source: https://mathoverflow.net/questions/288450
Question (quoted): "Are there common insights into the above conjectures that explain the hypothetical
NP-completeness of the corresponding graph problems?" (the conjectures being Barnette's conjecture and
Tutte's 5-flow conjecture, with Kochol's result that, if the latter fails, deciding whether a cubic graph has
a nowhere-zero 5-flow is NP-complete).

Proved here: let `G` be a finite simple graph in which every vertex has degree 3. Then `G` admits a
nowhere-zero `ZMod 2 × ZMod 2`-flow (a labelling of the edges by nonzero elements of the Klein four-group
whose sum over the three edges at every vertex is 0) if and only if `G` admits a proper 3-edge-colouring
(a colouring of the edges by `Fin 3` in which any two distinct edges at a common vertex get different
colours).

Relation to the question: this is a structural fact about the flow problems in the post, on cubic graphs.
It identifies the flow problem one step below Kochol's: by Tutte's theorem (not formalized here) a graph has
a nowhere-zero 4-flow iff it has a nowhere-zero ℤ₂×ℤ₂-flow, so on cubic graphs "nowhere-zero 4-flow" is
exactly "3-edge-colourable", a problem that is unconditionally NP-complete (Holyer). It does not by itself
explain the hypothetical hardness phenomenon.

Not settled here: the question (a common explanation of the hypothetical NP-completeness results, further
examples, graph isomorphism); Tutte's group-independence theorem and Holyer's NP-completeness theorem are
only cited, not formalized.

Modelling choices: edges are elements of `Sym2 V`; a labelling is any function on `Sym2 V`, only its values
on edges of `G` matter. Since every element of `ZMod 2 × ZMod 2` is its own negative, the flow condition does
not depend on an orientation, so the Kirchhoff condition is the plain sum over the incidence set of each
vertex. The graph may be disconnected; no bridgelessness is assumed (a cubic graph with a bridge has
neither object, and the equivalence still holds).
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_288450

theorem main :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, G.degree v = 3) →
    ((∃ f : Sym2 V → ZMod 2 × ZMod 2,
        (∀ e ∈ G.edgeSet, f e ≠ 0) ∧ ∀ v, ∑ e ∈ G.incidenceFinset v, f e = 0) ↔
    (∃ c : Sym2 V → Fin 3,
        ∀ v, ∀ e₁ ∈ G.incidenceFinset v, ∀ e₂ ∈ G.incidenceFinset v, e₁ ≠ e₂ → c e₁ ≠ c e₂)) := by
  sorry

end OMA.S_mo_288450
