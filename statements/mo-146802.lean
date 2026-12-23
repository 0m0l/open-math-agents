import Mathlib

/-!
# "Special" meanders

Source: https://mathoverflow.net/questions/146802
Credit: @HaZeLnU7

The meanders of Dergachev and Kirillov ("Index of Lie algebras of seaweed type", J. Lie Theory
10 (2000)) are given by two compositions `a₁ + ⋯ + a_k = n` and `b₁ + ⋯ + b_l = n` of the same
number `n`. Put the points `1, …, n` on a line. Each part of `a`, occupying a block of consecutive
points, joins the first point of its block to the last, the second to the second-to-last, and so
on, by arcs above the line; the parts of `b` do the same below the line. The meander is *good* if
it consists of a single interval, i.e. it is connected and has no cycle. `a(n)` is the number of
pairs of compositions of `n` whose meander is good: `1, 2, 6, 14, 34, 68, 150, …`
(OEIS A230439). The question lists `a(n)` for `n ≤ 111` and asks what can be said about this
sequence, for example its asymptotics.

The question has no answer on the site, and no asymptotic result is known to us. The listed
values suggest that `a(n+1)/a(n)` converges (to about `1.74865`; at `n = 109, 110` the ratios are
`1.748648…`). `main` states the precise claim that the ratio of consecutive terms has a limit
`L > 1`, i.e. that `a(n)` has a genuine exponential growth rate. A refutation (the ratio does not
converge, or tends to `1`) would equally settle the question about the asymptotics.

Formalization notes:
* Points are `0, …, n-1` (type `Fin n`). A composition is Mathlib's `Composition n`; its
  `blocks` list the parts in order. `arcs c s` lists the arcs of the parts `c`, the first part
  starting at point `s`: a part of size `k` starting at `s` gives the arcs `(s+j, s+k-1-j)` for
  `j < k / 2` (the middle point of an odd part has no arc).
* The meander is a multigraph in which every point has degree at most `2`; the same pair may be
  joined above and below (for example `2 = 2`), which is a cycle. Such a multigraph is a single
  interval exactly when it is connected and has `n - 1` arcs counted with multiplicity. `Good`
  states this: connectivity is that of the simple graph `meanderGraph` with the same adjacency,
  and the arcs are counted in the lists. (A connected multigraph on `n` points with `n - 1`
  edges is a tree, so it has neither a doubled arc nor a cycle.)
* With this definition the counts for `n = 1, …, 13` agree with the values in the question.
-/

namespace OMA.S_mo_146802

open Filter Topology

/-- The arcs of one side of a meander: the parts `c` occupy consecutive blocks of points, the
first one starting at point `s`; a part of size `k` starting at `s` joins `s + j` and
`s + k - 1 - j` for every `j < k / 2`. -/
def arcs : List ℕ → ℕ → List (ℕ × ℕ)
  | [], _ => []
  | k :: c, s => (List.range (k / 2)).map (fun j => (s + j, s + k - 1 - j)) ++ arcs c (s + k)

/-- All arcs of the meander of the pair of compositions `a`, `b` (above and below the line). -/
def allArcs {n : ℕ} (a b : Composition n) : List (ℕ × ℕ) :=
  arcs a.blocks 0 ++ arcs b.blocks 0

/-- The points `0, …, n-1`, two of them adjacent when an arc of the meander joins them. -/
def meanderGraph {n : ℕ} (a b : Composition n) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun u v => ((u : ℕ), (v : ℕ)) ∈ allArcs a b

/-- The meander of `a` and `b` is good: a single interval (connected, without cycles). -/
def Good {n : ℕ} (a b : Composition n) : Prop :=
  (meanderGraph a b).Connected ∧ (allArcs a b).length = n - 1

/-- `a(n)`: the number of pairs of compositions of `n` whose meander is good. -/
noncomputable def goodCount (n : ℕ) : ℕ :=
  Nat.card {p : Composition n × Composition n // Good p.1 p.2}

/-- The number of good special meanders grows at a genuine exponential rate: the ratio
`a(n+1) / a(n)` of consecutive terms converges to a limit `L > 1`. -/
theorem main :
    ∃ L : ℝ, 1 < L ∧
      Tendsto (fun n : ℕ => (goodCount (n + 1) : ℝ) / (goodCount n : ℝ)) atTop (𝓝 L) := by
  sorry

end OMA.S_mo_146802
