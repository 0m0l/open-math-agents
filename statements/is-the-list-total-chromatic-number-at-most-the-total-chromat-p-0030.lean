import Mathlib

/-!
# List total chromatic number at most the total chromatic number plus one

Source: https://arxiv.org/abs/2609.38417 (v2 of J. A. Noel, The List Total Colouring Conjecture is
False: the question that closes Section 2, just before the acknowledgements)

A total colouring of a loopless multigraph `G` assigns a colour to each vertex and edge so that
adjacent vertices receive different colours, edges sharing an endpoint receive different colours,
and each edge receives a colour different from those of its endpoints. The total chromatic number
`χ''(G)` is the minimum number of colours in any total colouring of `G`. The list total chromatic
number `χ''_ℓ(G)` is the minimum `k` such that, for every assignment of lists of `k` colours to the
vertices and edges of `G`, there exists a total colouring in which each vertex and edge receives a
colour from its list. The List Total Colouring Conjecture `χ''_ℓ(G) = χ''(G)` is false: Noel gives
a simple cubic graph with `χ''(G) = 4` and `χ''_ℓ(G) = 5`. The paper then asks: perhaps
`χ''_ℓ(G) ≤ χ''(G) + 1` holds for all multigraphs `G`?

Conventions:
- The yes/no question is stated as the proposition it asks about (the positive answer): every
  finite loopless multigraph `G` satisfies `χ''_ℓ(G) ≤ χ''(G) + 1`.
- A finite loopless multigraph is given by finite types `V` (vertices) and `E` (edges) and a map
  `ends : E → Sym2 V` sending each edge to its unordered pair of endpoints, with no loops
  (`¬ (ends e).IsDiag`); parallel edges are allowed. Its elements are the terms of `V ⊕ E`.
- Vertices `u` and `v` are adjacent when `ends e = s(u, v)` for some edge `e`. Two edges are two
  distinct edges `e ≠ f`, and they share an endpoint when some vertex lies in both `ends e` and
  `ends f`; so parallel edges must receive different colours.
- `totalChromaticNumber` counts colours with the colour set `Fin k`; a total colouring with `k`
  colours from any other set gives one into `Fin k` and back.
- A `k`-list assignment gives each element a `Finset ℕ` of cardinality exactly `k`. Drawing colours
  from `ℕ` loses nothing: the graph is finite, so the colours in any list assignment can be renamed
  injectively into `ℕ`.
- Both numbers are the `sInf` of a set of natural numbers. For a finite loopless multigraph both
  sets are nonempty (an injective colouring with `|V| + |E|` colours is a total colouring, and lists
  of size `|V| + |E|` can be coloured greedily), so `sInf` is the least element and the value
  `sInf ∅ = 0` is never used.

Credit: @cenyejinxi
-/

namespace OMA.S_is_the_list_total_chromatic_number_at_most_the_total_chromat_p_0030

/-- `c` is a total colouring of the loopless multigraph with edge map `ends`: adjacent vertices
get different colours, two distinct edges sharing an endpoint get different colours, and every
edge gets a colour different from the colours of its endpoints. -/
def IsTotalColouring {V E α : Type*} (ends : E → Sym2 V) (c : V ⊕ E → α) : Prop :=
  (∀ (e : E) (u v : V), ends e = s(u, v) → c (Sum.inl u) ≠ c (Sum.inl v)) ∧
  (∀ e f : E, e ≠ f → ∀ v : V, v ∈ ends e → v ∈ ends f → c (Sum.inr e) ≠ c (Sum.inr f)) ∧
  (∀ (e : E) (v : V), v ∈ ends e → c (Sum.inr e) ≠ c (Sum.inl v))

/-- The total chromatic number `χ''`: the least `k` such that there is a total colouring with a
set of `k` colours (here `Fin k`). -/
noncomputable def totalChromaticNumber {V E : Type*} (ends : E → Sym2 V) : ℕ :=
  sInf {k : ℕ | ∃ c : V ⊕ E → Fin k, IsTotalColouring ends c}

/-- The multigraph is totally `L`-colourable: some total colouring gives every element `x` a
colour from its list `L x`. -/
def IsTotallyListColourable {V E : Type*} (ends : E → Sym2 V) (L : V ⊕ E → Finset ℕ) : Prop :=
  ∃ c : V ⊕ E → ℕ, IsTotalColouring ends c ∧ ∀ x, c x ∈ L x

/-- The list total chromatic number `χ''_ℓ`: the least `k` such that the multigraph is totally
`L`-colourable for every assignment `L` of lists of `k` colours to its elements. -/
noncomputable def listTotalChromaticNumber {V E : Type*} (ends : E → Sym2 V) : ℕ :=
  sInf {k : ℕ | ∀ L : V ⊕ E → Finset ℕ, (∀ x, (L x).card = k) → IsTotallyListColourable ends L}

theorem main :
    ∀ (V E : Type) [Finite V] [Finite E] (ends : E → Sym2 V),
      (∀ e, ¬ (ends e).IsDiag) →
      listTotalChromaticNumber ends ≤ totalChromaticNumber ends + 1 := by
  sorry

end OMA.S_is_the_list_total_chromatic_number_at_most_the_total_chromat_p_0030
