import Mathlib

/-!
# Alternative parallel paths

Source: https://mathoverflow.net/questions/237695 (nim, 2016-04-29; CC BY-SA).
Credit: @Toolbloxindex

The graph is the union of $n$ mutually disjoint strings and one additional string, with a pair of opposite edges for each string at a crossing. The paths in a replacement family must connect the original endpoint pairs, share no edges, and never both go straight through a common vertex. “Is there a number $N=N(n)$ such that if the number of intersections of the additional string with the other strings is greater than $N$, we can find a set of $n$ paths that satisfies the conditions and differs from the original strings?”

Conventions: Counts and thresholds are natural numbers. The original strings are indexed by `Fin n` and are simple finite paths oriented from their first end to their second end. The additional string is also simple and is indexed separately. The crossing vertices are numbered in order along the additional string. Each occurs once on exactly one original string. Original strings with no crossings have empty crossing lists. All ends are distinct. Consecutive vertices on each string determine a separate edge. These edges are each subdivided once in a Mathlib `SimpleGraph` to preserve parallel edges. The candidate paths are `SimpleGraph.Walk`s satisfying `IsPath`, with exactly one path for each original pair of ends. A path uses an edge when it visits its subdivision vertex, and goes straight at a crossing when it uses the two incident edges of the same string there. Edge sets determine the paths with these ends. The model uses the graph and its opposite pairs without an ambient embedding or a monotonicity condition.

Not stated here: The illustrated example and the answer's claims about assembling paths and minimal height.
-/

namespace OMA.S_mo_237695

/-- A crossing, or the first or second end of a string. The additional string has index `none`. -/
abbrev StringVertex (n m : ℕ) := Fin m ⊕ (Option (Fin n) × Bool)

/-- The order of the crossings on each original string, numbered along the additional string. -/
structure Configuration (n : ℕ) where
  crossings : ℕ
  originalOrder : Fin n → List (Fin crossings)

/-- Each crossing is visited once on exactly one original string. -/
def Configuration.WellFormed {n : ℕ} (C : Configuration n) : Prop :=
  (∀ i, (C.originalOrder i).Nodup) ∧
  (∀ c, ∃! i, c ∈ C.originalOrder i)

/-- The vertices of a string, from its first end to its second end. -/
def Configuration.vertices {n : ℕ} (C : Configuration n) (s : Option (Fin n)) :
    List (StringVertex n C.crossings) :=
  let interior := s.elim (List.finRange C.crossings) C.originalOrder
  Sum.inr (s, false) :: (interior.map Sum.inl ++ [Sum.inr (s, true)])

/-- Consecutive vertices give the ordered ends of the segments of a string. -/
def Configuration.segments {n : ℕ} (C : Configuration n) (s : Option (Fin n)) :
    List (StringVertex n C.crossings × StringVertex n C.crossings) :=
  let vs := C.vertices s
  vs.zip vs.tail

/-- An edge in the string graph, marked with the string it lies on. -/
abbrev Configuration.Segment {n : ℕ} (C : Configuration n) :=
  {e : Option (Fin n) × (StringVertex n C.crossings × StringVertex n C.crossings) //
    e.2 ∈ C.segments e.1}

/-- Whether a vertex is an end of a segment. -/
def Configuration.incident {n : ℕ} {C : Configuration n}
    (v : StringVertex n C.crossings) (e : C.Segment) : Prop :=
  v = e.val.2.1 ∨ v = e.val.2.2

/-- The simple graph obtained by subdividing each segment at its own new vertex. -/
def Configuration.graph {n : ℕ} (C : Configuration n) :
    SimpleGraph (StringVertex n C.crossings ⊕ C.Segment) :=
  SimpleGraph.fromRel fun a b =>
    match a, b with
    | .inl v, .inr e => C.incident v e
    | _, _ => False

/-- A walk between the two prescribed ends of an original string. -/
abbrev Configuration.EndWalk {n : ℕ} (C : Configuration n) (i : Fin n) :=
  C.graph.Walk (.inl (.inr (some i, false))) (.inl (.inr (some i, true)))

/-- A walk uses a segment if its support contains that segment's subdivision vertex. -/
def Configuration.usesSegment {n : ℕ} {C : Configuration n} {i : Fin n}
    (p : C.EndWalk i) (e : C.Segment) : Prop :=
  Sum.inr e ∈ p.support

/-- A walk goes straight at a crossing if it uses an opposite pair there. -/
def Configuration.goesStraight {n : ℕ} {C : Configuration n} {i : Fin n}
    (p : C.EndWalk i) (c : Fin C.crossings) : Prop :=
  ∃ e f : C.Segment,
    e ≠ f ∧ e.val.1 = f.val.1 ∧ C.incident (.inl c) e ∧ C.incident (.inl c) f ∧
      C.usesSegment p e ∧ C.usesSegment p f

theorem main : ∀ n : ℕ, ∃ N : ℕ, ∀ C : Configuration n,
    ((C.WellFormed ∧ N < C.crossings) →
      ∃ P : ∀ i, C.EndWalk i,
        (∀ i, (P i).IsPath) ∧
        (∀ i j, (i ≠ j → ∀ e : C.Segment,
          ¬ (C.usesSegment (P i) e ∧ C.usesSegment (P j) e))) ∧
        (∀ i j, (i ≠ j → ∀ c : Fin C.crossings,
          ¬ (C.goesStraight (P i) c ∧ C.goesStraight (P j) c))) ∧
        ¬ (∀ i (e : C.Segment), (C.usesSegment (P i) e ↔ e.val.1 = some i))) := by
  sorry

end OMA.S_mo_237695
