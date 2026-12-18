import Mathlib

/-!
# Component test for partially smoothed link diagrams

Source: https://mathoverflow.net/questions/491314

This answers the question about deciding whether each selected 0-tangle is traversed twice
by one link component and each selected infinity-tangle is traversed by two components.
The four ports at a crossing are top left, top right, bottom left, and bottom right.
The strands outside the crossing disks pair the ports. Inside a disk we use the
horizontal matching for 0, the vertical matching for infinity, and the diagonal matching
for an intact crossing. The two strands at an intact crossing pass through independently.
A link component is found by following these inside and outside connections. Circles
disjoint from all the crossing disks cannot traverse any selected tangle.

The finite test works on the partially smoothed diagram itself. It also applies when
enumerating full completions of a prescribed partial state.

On the ordinary closure of the five-crossing two-strand braid, smooth the second crossing
vertically and keep the last three crossings intact. The two arcs at the first crossing
belong to one component both before and after changing its smoothing from 0 to infinity.
This gives a one-to-one change, a third case beyond the merge and split in Turner's
Example 2.1 (https://arxiv.org/abs/1409.6442). The analogous case in virtual Khovanov
homology is discussed by Tubbenhauer (https://arxiv.org/abs/1111.0609), cited in the
original discussion.
-/

namespace OMA.S_mo_491314

abbrev Port (n : ℕ) := Fin n × Fin 4

structure Wiring (n : ℕ) where
  strand : Port n → Port n
  involutive : Function.Involutive strand
  noLoop : ∀ port, strand port ≠ port

def localMate (state : Option Bool) (port : Fin 4) : Fin 4 :=
  match state with
  | none => ![3, 2, 1, 0] port
  | some false => ![1, 0, 3, 2] port
  | some true => ![2, 3, 0, 1] port

def otherArc (vertical : Bool) : Fin 4 :=
  if vertical then 1 else 2

def touches {n : ℕ} (wiring : Wiring n) (state : Fin n → Option Bool)
    (u v : Port n) : Prop :=
  wiring.strand u = v ∨
    (u.1 = v.1 ∧ localMate (state u.1) u.2 = v.2)

instance {n : ℕ} (wiring : Wiring n) (state : Fin n → Option Bool) :
    DecidableRel (touches wiring state) :=
  fun u v => inferInstanceAs (Decidable (wiring.strand u = v ∨
    (u.1 = v.1 ∧ localMate (state u.1) u.2 = v.2)))

def circleGraph {n : ℕ} (wiring : Wiring n) (state : Fin n → Option Bool) :
    SimpleGraph (Port n) :=
  SimpleGraph.fromRel (touches wiring state)

instance {n : ℕ} (wiring : Wiring n) (state : Fin n → Option Bool) :
    DecidableRel (circleGraph wiring state).Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.fromRel (touches wiring state)).Adj)

def shortWalk {n : ℕ} (wiring : Wiring n) (state : Fin n → Option Bool)
    (u v : Port n) : Bool :=
  decide (∃ length : Fin (Fintype.card (Port n)),
    ((circleGraph wiring state).finsetWalkLength length u v).Nonempty)

/-- Compare the components of the two arcs at each marked crossing in the given state. -/
def checkCrossing {n : ℕ} (wiring : Wiring n) (state marked : Fin n → Option Bool)
    (crossing : Fin n) : Bool :=
  match marked crossing with
  | none => true
  | some vertical =>
      shortWalk wiring state (crossing, 0) (crossing, otherArc vertical) == !vertical

def checkAll {n : ℕ} (wiring : Wiring n) (state marked : Fin n → Option Bool) : Bool :=
  decide (∀ crossing, checkCrossing wiring state marked crossing = true)

def componentCondition {n : ℕ} (wiring : Wiring n)
    (state marked : Fin n → Option Bool) : Prop :=
  ∀ crossing vertical, marked crossing = some vertical →
    ((circleGraph wiring state).Reachable (crossing, 0) (crossing, otherArc vertical) ↔
      vertical = false)

def agrees {n : ℕ} (marked : Fin n → Option Bool) (complete : Fin n → Bool)
    (crossing : Fin n) : Bool :=
  match marked crossing with
  | none => true
  | some vertical => vertical == complete crossing

def respects {n : ℕ} (marked : Fin n → Option Bool) (complete : Fin n → Bool) : Prop :=
  ∀ crossing vertical, marked crossing = some vertical → complete crossing = vertical

def satisfyingCompletions {n : ℕ} (wiring : Wiring n) (marked : Fin n → Option Bool) :
    Finset (Fin n → Bool) :=
  Finset.univ.filter fun complete =>
    (∀ crossing, agrees marked complete crossing = true) ∧
      checkAll wiring (some ∘ complete) marked = true

/-- The exterior strands of the five-crossing two-strand braid join lower ports to upper
ports on the same side at the next crossing, including the last-to-first closure. -/
def closedBraidStrand (port : Port 5) : Port 5 :=
  (if port.2.val < 2 then port.1 - 1 else port.1 + 1, ![2, 3, 0, 1] port.2)

/-- Smooth the first two crossings and retain the remaining three. -/
def firstTwo (vertical : Bool) (crossing : Fin 5) : Option Bool :=
  if crossing = 0 then some vertical else if crossing = 1 then some true else none

theorem main :
    (∀ n (wiring : Wiring n) (state : Fin n → Option Bool),
      checkAll wiring state state = true ↔ componentCondition wiring state state) ∧
    (∀ n (wiring : Wiring n) (state : Fin n → Option Bool) (complete : Fin n → Bool),
      complete ∈ satisfyingCompletions wiring state ↔
        respects state complete ∧ componentCondition wiring (some ∘ complete) state) ∧
    ∃ wiring : Wiring 5, wiring.strand = closedBraidStrand ∧ ∀ vertical : Bool,
      (circleGraph wiring (firstTwo vertical)).Reachable (0, 0) (0, otherArc vertical) := by
  sorry

end OMA.S_mo_491314
