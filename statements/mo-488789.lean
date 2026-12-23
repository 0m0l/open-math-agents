import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Probability.Distributions.Uniform

/-!
# Extremal combinatorics results matched closely by probabilistic constructions

Source: https://mathoverflow.net/questions/488789

The question asks for an extremal example with a probabilistic construction that matches
more than the leading term. The example here is the maximum number of edges one can draw
without crossings on the vertices of a convex polygon. For a polygon on `m + 1` vertices,
label the vertices in cyclic order by `0` through `m` and encode an edge with endpoints
`i < j` by the nonempty interval `Ico i j`. Two edges do not cross in their interiors
exactly when their intervals are disjoint or one contains the other. The boundary edges
are the singleton intervals and the full interval.

The extremum ranges over all such noncrossing edge families. In the random construction,
each subpolygon's closing edge gets an independent, uniform choice of an interior split
vertex. The construction draws the closing edge and recursively splits at the chosen
vertex until only boundary segments remain. Every outcome matches the full extremal
count `2 * (m + 1) - 3`, including the constant term.
-/

namespace OMA.S_mo_488789

/-- A family of pairwise noncrossing edges on the consecutive vertices from `a` to `b`. -/
def NoncrossingBetween (a b : ℕ) (edges : Finset (Finset ℕ)) : Prop :=
  (∀ s ∈ edges, ∃ i j : ℕ, a ≤ i ∧ i < j ∧ j ≤ b ∧ s = Finset.Ico i j) ∧
  (∀ s ∈ edges, ∀ t ∈ edges, s ⊆ t ∨ t ⊆ s ∨ Disjoint s t)

/-- Independent uniform coordinates specify one cut for each interval with interior vertices.
Intervals with no available cut have a singleton coordinate. -/
abbrev SplitChoices (m : ℕ) :=
  (a b : Fin (m + 1)) → Fin (b.val - a.val - 2 + 1)

/-- The interior vertex chosen by the coordinate for the interval from `a` to `b`. -/
def splitVertex {m : ℕ} (choices : SplitChoices m) (a b : Fin (m + 1))
    (h : a.val + 1 < b.val) : Fin (m + 1) :=
  ⟨a.val + 1 + (choices a b).val, by
    have hchoice := (choices a b).isLt
    have hb := b.isLt
    omega⟩

/-- Draw the closing edge and recurse on both sides of its prescribed split. -/
def drawEdges {m : ℕ} (choices : SplitChoices m) (a b : Fin (m + 1)) :
    Finset (Finset ℕ) :=
  if h : a.val + 1 < b.val then
    let c := splitVertex choices a b h
    insert (Finset.Ico a.val b.val) (drawEdges choices a c ∪ drawEdges choices c b)
  else
    {Finset.Ico a.val b.val}
termination_by b.val - a.val
decreasing_by
  all_goals
    dsimp [splitVertex]
    have hchoice := (choices a b).isLt
    omega

/-- The law of the recursively drawn noncrossing edges of the entire polygon. -/
noncomputable def randomEdges (m : ℕ) : PMF (Finset (Finset ℕ)) :=
  (PMF.uniformOfFintype (SplitChoices m)).map (fun choices => drawEdges choices 0 (Fin.last m))

/-- The extremal upper bound is attained by the random construction with probability one. -/
theorem main :
    ∀ m : ℕ, 2 ≤ m →
      (∀ edges : Finset (Finset ℕ), NoncrossingBetween 0 m edges →
        edges.card ≤ 2 * (m + 1) - 3) ∧
      (randomEdges m).toOuterMeasure
        {edges | NoncrossingBetween 0 m edges ∧ edges.card = 2 * (m + 1) - 3} = 1 := by sorry

end OMA.S_mo_488789
