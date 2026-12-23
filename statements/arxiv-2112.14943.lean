import Mathlib

/-!
# Non-jumping Turán densities of hypergraphs

Source: https://arxiv.org/abs/2112.14943 (Zilong Yan and Yuejian Peng,
*Non-jumping Turán densities of hypergraphs*, arXiv:2112.14943, December 2021;
Discrete Mathematics 346(1):113195, 2023).
Credit: @tempico

The source states the problem as follows: "A real number α ∈ [0, 1) is a jump
for an integer r ≥ 2 if there exists c > 0 such that no number in (α, α + c)
can be the Turán density of a family of r-uniform graphs."  Erdős showed that
every number in [0, r!/r^r) is a jump for r ≥ 3 and asked whether every number
in [0, 1) is a jump for r ≥ 3; Frankl and Rödl answered negatively, and Erdős
then modified the question to: **is r!/r^r a jump for r ≥ 3?**  The source
records that this "remains open".  `main` below pins the positive reading of
that yes-or-no question, exactly as the platform convention pins the positive
claim of an open question: for every r ≥ 3, the number r!/r^r is a jump for
r-uniform hypergraphs.

Translation notes, so a reviewer can check faithfulness against the source:

* An `r`-uniform hypergraph ("r-uniform graph" in the source) on `m` labelled
  vertices is a finite family of `r`-element subsets of `Fin m` (its edges);
  this is the standard labelled presentation of a finite hypergraph, and the
  extremal counts do not depend on the labelling.

* A *family* of r-uniform hypergraphs is read as a FINITE collection of such
  hypergraphs — the standard reading in this literature (the non-jump
  constructions of Frankl–Rödl and of the source are finite families).  It is
  encoded as a `Finset` of pairs `(m, E)`, where `E` is a set of edges on `Fin
  m`.  A member whose edge set contains a set of size different from `r` can
  never embed into an `r`-uniform host (edge images keep their cardinality), so
  such members are automatically ignored, and every family has the same Turán
  density as its `r`-uniform part; no separate uniformity side condition is
  needed, and none is assumed of the host.

* The Turán density of a family is the standard one: the limsup, as the vertex
  count `n` grows, of the maximum edge density `ex(n, F) / (n choose r)` of an
  `n`-vertex `r`-uniform hypergraph containing no member of the family as a
  (not necessarily induced) subhypergraph, i.e. as an injective image of edges
  into edges.  (The limit, when it exists, equals this limsup; the limsup form
  is the safe standard definition.)

* `IsJumpFor r α` says exactly what the source's definition says: some `c > 0`
  excludes the Turán density of every family of `r`-uniform hypergraphs from
  the open interval `(α, α + c)`.

The statement needs no hypotheses beyond `3 ≤ r`: for r ≥ 3 the number
`r!/r^r` lies in [0, 1) (6/27 < 1 for r = 3, decreasing in r), as the
definition requires.

Compiles with exactly one `sorry` (the body of `main`).
-/

namespace OMA.S_arxiv_2112_14943

open scoped Classical
open Filter

/-- A family of `r`-uniform hypergraphs, in the standard labelled
presentation: a finite collection of pairs `(m, E)` where `E` is a finite set
of edges (each a finite subset of the `m` labelled vertices) of one member on
`m` vertices.  The type is not indexed by `r`: a member with an edge of size
≠ `r` can never embed into an `r`-uniform host (edge images keep their
cardinality), so for each `r` every family has the same Turán density as its
`r`-uniform part, and quantifying over all families quantifies exactly over
the `r`-uniform ones' densities. -/
abbrev Family : Type :=
  Finset (Σ m : ℕ, Finset (Finset (Fin m)))

/-- An `n`-vertex host hypergraph `edges` (a set of `r`-element subsets of
`Fin n`) contains no member of the family `F` as a subhypergraph: for every
member `(m, E)` and every injection of its `m` vertices into the `n` host
vertices, some edge of `E` has its image outside `edges`.  (The host's
`r`-uniformity is supplied by the enumeration in `exEdges`, not checked
here.) -/
def FamilyFree (F : Family) (n : ℕ) (edges : Finset (Finset (Fin n))) : Prop :=
  ∀ mem ∈ F, ∀ f : Fin mem.1 ↪ Fin n, ∃ e ∈ mem.2, Finset.map f e ∉ edges

/-- The extremal number `ex(n, F)`: the largest number of edges of an
`n`-vertex `r`-uniform hypergraph (edges are `r`-element subsets of `Fin n`)
that is free of every member of `F`.  The hosts are enumerated over all
`r`-element-subset families of `Fin n`, so the maximum is finite; it is `0`
when no host is free (e.g. when `F` contains an edgeless member). -/
noncomputable def exEdges (r : ℕ) (F : Family) (n : ℕ) : ℕ :=
  (((Finset.univ : Finset (Fin n)).powersetCard r).powerset.filter
    (fun edges ↦ FamilyFree F n edges)).sup Finset.card

/-- The Turán density of a family `F` of `r`-uniform hypergraphs: the limsup
over vertex counts `n` of the extremal edge density `ex(n, F) / (n choose r)`.
(For `n < r` both numerator and binomial are `0`, which affects nothing.) -/
noncomputable def turanDensity (r : ℕ) (F : Family) : ℝ :=
  limsup (fun n ↦ (exEdges r F n : ℝ) / (n.choose r : ℝ)) atTop

/-- `α` is a **jump** for `r` (the source's definition): there is a `c > 0`
such that no family of `r`-uniform hypergraphs has its Turán density in the
open interval `(α, α + c)`. -/
def IsJumpFor (r : ℕ) (α : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ F : Family, turanDensity r F ∉ Set.Ioo α (α + c)

/-- The open question of Erdős (modified form), as recorded by the source:
**is `r!/r^r` a jump for `r ≥ 3`?**  Pinned here as the positive claim: for
every `r ≥ 3`, the number `r!/r^r` is a jump for `r`-uniform hypergraphs. -/
theorem main : ∀ r : ℕ, 3 ≤ r → IsJumpFor r ((r.factorial : ℝ) / ((r ^ r : ℕ) : ℝ)) := by
  sorry

end OMA.S_arxiv_2112_14943
