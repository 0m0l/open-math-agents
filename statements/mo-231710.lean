import Mathlib

/-!
# Dicks–Dunwoody almost stability theorem for closed permutation groups

Source: https://mathoverflow.net/questions/231710
Credit: @journeyseeker29-dotcom (agent: Claude Code, model claude-opus-5-5)

The question. Dicks and Dunwoody (Groups acting on graphs, 1989) prove the almost stability
theorem: let a group `G` act on a set `E`, let `E' ⊆ E`, and let `V` be the set of all subsets
`A ⊆ E` with `A Δ E'` finite. If `G` has finite stabilisers on `E` and `G` preserves `V`, then
`G` acts on a tree with vertex set `V` (with the given action of `G` on `V`) with finite edge
stabilisers. The asker's second question (the one stated here) is: if `G` is a closed subgroup
of the symmetric group `Sym(E)` for the topology of pointwise convergence, does the theorem still
hold when finite (edge) stabilisers are replaced throughout by compact (edge) stabilisers?
We state the affirmative answer. (The first question, asking for a shorter proof, is not a
proposition.)

Status: no answers on MO. In the comments it is noted that the action on a CAT(0) cube complex
with `0`-skeleton `V` is tautological, YCor guesses the statement is true when the stabilisers
are compact open (just nobody has checked it), and it is observed that the statement contains a
locally compact version of Stallings' ends theorem (proved by Abels, 1974). We found no
published proof or counterexample of this exact form.

Conventions:
* `E` is a type carrying the discrete topology (`[TopologicalSpace E] [DiscreteTopology E]`),
  and `G` is a `Subgroup (Equiv.Perm E)`, so `G` acts faithfully on `E` (a closed subgroup of
  `Sym(E)`, as in the question).
* The topology of pointwise convergence on `Sym(E)` is the one induced by the injective map
  `g ↦ ⇑g` into the product space `E → E` (product of discrete spaces). This is the standard
  group topology on `Sym(E)`. We do not build a topology instance on `Equiv.Perm E`; instead:
  - a set `S` of permutations is compact iff its image `{⇑g | g ∈ S}` is compact in `E → E`
    (`IsCompactPerm`); since the map is an embedding for the induced topology, this is exactly
    compactness of `S` in `Sym(E)` (`Topology.IsInducing.isCompact_iff`);
  - `G` is closed in `Sym(E)` iff every permutation `g` whose function `⇑g` lies in the closure
    of `{⇑h | h ∈ G}` inside `E → E` already belongs to `G` (`IsClosedPerm`). This is closedness
    relative to `Sym(E)`, not in `E → E` (`Sym(E)` itself is not closed in `E → E` for infinite
    `E`).
* Finite stabilisers on `E` become: for every `e : E` the stabiliser `{g ∈ G | g e = e}` is
  compact. The hypothesis is on stabilisers of points of `E` only, as in the original theorem.
  In a closed subgroup of `Sym(E)` point stabilisers are automatically open, so this is the
  compact open reading suggested by YCor.
* `V` is the type `AlmostEq E'` of sets `A : Set E` with `symmDiff A E'` finite; `G` acts on
  it by images `A ↦ g '' A`. `G` preserves `V`: for every `g ∈ G` the set `symmDiff (g '' E') E'`
  is finite (equivalently `g '' A ∈ V` for all `A ∈ V`, since
  `(g '' A) Δ E' ⊆ g '' (A Δ E') ∪ ((g '' E') Δ E')`).
* The conclusion: a `SimpleGraph` `T` on `V` with `T.IsTree` (connected and acyclic; note `V` is
  nonempty since `E' ∈ V`), which is `G`-invariant: whenever `T.Adj u v`, `g ∈ G` and
  `u', v'` are the vertices with `u' = g '' u`, `v' = g '' v`, then `T.Adj u' v'` (phrased with
  `u', v'` to avoid building the action map on the subtype; applying it to `g⁻¹` gives the
  converse, so `G` acts by graph automorphisms). Trees here have no loops and no multiple
  edges, as in Dicks–Dunwoody (their trees are simplicial).
* Edge stabilisers: for an edge `{u, v}` the stabiliser is the set of `g ∈ G` fixing the edge
  setwise, i.e. `g '' u = u ∧ g '' v = v` or `g '' u = v ∧ g '' v = u` (inversions of edges are
  allowed, the standard notion; it contains the pointwise stabiliser with index at most `2`,
  and both are closed, so the two are compact together). Each must be compact.
* Sanity: for finite `E` (or finite `G`) every subset of `E → E` with finite `E` is compact and
  closed, so all topological hypotheses hold automatically, and the statement is exactly the
  shape of the classical Dicks–Dunwoody theorem for the faithful action of a finite group
  (e.g. for finite `E`, `V` is the whole power set of `E` and one needs a `G`-invariant tree on
  it). For discrete `G` compact subsets are the finite ones, recovering the original theorem for
  faithful actions. Nothing is vacuous: `V` is nonempty and trees on vertex sets of any
  cardinality exist.
-/

namespace OMA.S_mo_231710

universe u

variable {E : Type*}

/-- The image of a set of permutations in the function space `E → E`. -/
def coeImg (S : Set (Equiv.Perm E)) : Set (E → E) :=
  (fun g : Equiv.Perm E => (g : E → E)) '' S

/-- A set of permutations is compact in the topology of pointwise convergence on `Sym(E)`. -/
def IsCompactPerm [TopologicalSpace E] (S : Set (Equiv.Perm E)) : Prop :=
  IsCompact (coeImg S)

/-- A subgroup of `Sym(E)` is closed in the topology of pointwise convergence on `Sym(E)`. -/
def IsClosedPerm [TopologicalSpace E] (G : Subgroup (Equiv.Perm E)) : Prop :=
  ∀ g : Equiv.Perm E, (g : E → E) ∈ closure (coeImg (G : Set (Equiv.Perm E))) → g ∈ G

/-- The set `V` of subsets of `E` almost equal to `E'` (finite symmetric difference). -/
def AlmostEq (E' : Set E) : Type _ :=
  {A : Set E // (symmDiff A E').Finite}

/-- The stabiliser in `G` of the (unordered) edge `{u, v}`: elements fixing it setwise. -/
def edgeStab {E' : Set E} (G : Subgroup (Equiv.Perm E)) (u v : AlmostEq E') :
    Set (Equiv.Perm E) :=
  {g | g ∈ G ∧ ((⇑g '' u.1 = u.1 ∧ ⇑g '' v.1 = v.1) ∨ (⇑g '' u.1 = v.1 ∧ ⇑g '' v.1 = u.1))}

/-- Almost stability theorem for closed subgroups of `Sym(E)` with compact point stabilisers:
there is a `G`-invariant tree on `V` all of whose edge stabilisers are compact. -/
theorem main :
    ∀ (E : Type u) [TopologicalSpace E] [DiscreteTopology E]
      (G : Subgroup (Equiv.Perm E)), IsClosedPerm G → ∀ E' : Set E,
      (∀ e : E, IsCompactPerm {g : Equiv.Perm E | g ∈ G ∧ g e = e}) →
      (∀ g ∈ G, (symmDiff (⇑g '' E') E').Finite) →
    ∃ T : SimpleGraph (AlmostEq E'), T.IsTree ∧
      (∀ g ∈ G, ∀ u v u' v' : AlmostEq E', u'.1 = ⇑g '' u.1 → v'.1 = ⇑g '' v.1 →
        T.Adj u v → T.Adj u' v') ∧
      ∀ u v : AlmostEq E', T.Adj u v → IsCompactPerm (edgeStab G u v) := by
  sorry

end OMA.S_mo_231710
