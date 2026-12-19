import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Logic.Relation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The neighbor probability in Schelling's segregation model

Source: https://mathoverflow.net/questions/23837

The example has forty-five agents of each color and ten vacancies, with
nonperiodic Moore neighborhoods. Both interpretations of the fifty-percent
threshold are covered. The standard rule requires that at least half of the
occupied neighbors have the same color. The rule written as a ratio requires
the number of same-color neighbors to be at least half the number of other-color
neighbors. An agent with no other-color neighbors is satisfied.

The initial placement is uniform. Conditional on a terminal outcome, count
the favorable ordered pairs and divide by the number of eligible ordered
pairs. This covers a uniformly sampled pair and the possible color classes
of a specified pair. Within each color, assigning agent labels uniformly
leaves the terminal labels exchangeable under a color-based rule.

Two admissible choices of destinations produce different conditional
probabilities, even when the rules agree on which starts converge. Terminal
outcomes are reached by legal relocations. The witness has only one
unsatisfied agent, and the dynamics use a fixed row-major scan before each
move. An outcome selection can be realized by choosing a finite legal path
to its selected configuration. Without a reachable stable outcome, any
sequence of legal moves fails to reach convergence.

For mathematical analyses of Schelling dynamics, see Brandt, Immorlica, Kamath
and Kleinberg (https://arxiv.org/abs/1203.6346) and Barmpalias, Elwes and
Lewis-Pye (https://arxiv.org/abs/1504.03809).
-/

namespace OMA.S_mo_23837

open scoped BigOperators

abbrev Cell := Fin 10 × Fin 10

inductive Color where
  | empty | red | green
  deriving DecidableEq

instance : Fintype Color where
  elems := {.empty, .red, .green}
  complete c := by cases c <;> simp

abbrev Board := Cell → Color

def colorCount (b : Board) (color : Color) : ℕ :=
  ∑ p : Cell, if b p = color then 1 else 0

def Balanced (b : Board) : Prop :=
  colorCount b .red = 45 ∧ colorCount b .green = 45 ∧ colorCount b .empty = 10

instance (b : Board) : Decidable (Balanced b) := by
  unfold Balanced
  infer_instance

def nearbyCoordinates (i : Fin 10) : List (Fin 10) :=
  (if h : 0 < i.val then [⟨i.val - 1, by omega⟩] else []) ++
    [i] ++ (if h : i.val + 1 < 10 then [⟨i.val + 1, h⟩] else [])

/-- The nonperiodic Moore neighborhood, excluding the center. -/
def neighbors (p : Cell) : List Cell :=
  ((nearbyCoordinates p.1).flatMap fun x =>
    (nearbyCoordinates p.2).map fun y => (x, y)).filter fun q => decide (p ≠ q)

def same (b : Board) (p : Cell) : ℕ :=
  (neighbors p).countP fun q => decide (b q = b p)

def other (b : Board) (p : Cell) : ℕ :=
  (neighbors p).countP fun q => decide (b q ≠ .empty ∧ b q ≠ b p)

def Happy (k : ℕ) (b : Board) (p : Cell) : Prop :=
  b p = .empty ∨ other b p ≤ k * same b p

instance (k : ℕ) (b : Board) (p : Cell) : Decidable (Happy k b p) :=
  inferInstanceAs (Decidable (_ ∨ _))

def Stable (k : ℕ) (b : Board) : Prop :=
  ∀ p, Happy k b p

instance (k : ℕ) (b : Board) : Decidable (Stable k b) :=
  inferInstanceAs (Decidable (∀ p : Cell, Happy k b p))

/-- Swap the occupied origin and empty destination. -/
def relocate (b : Board) (src dst : Cell) : Board :=
  b ∘ Equiv.swap src dst

def scanIndex (p : Cell) : ℕ := 10 * p.1.val + p.2.val

def CanMove (k : ℕ) (b : Board) (src dst : Cell) : Prop :=
  ¬ Happy k b src ∧ b dst = .empty ∧ Happy k (relocate b src dst) dst

/-- Scan in row-major order until an agent can make a legal relocation. -/
def Move (k : ℕ) (b b' : Board) : Prop :=
  ∃ src dst : Cell, CanMove k b src dst ∧ b' = relocate b src dst ∧
    ∀ p, scanIndex p < scanIndex src → ∀ q, ¬ CanMove k b p q

def Terminal (k : ℕ) (b t : Board) : Prop :=
  Relation.ReflTransGen (Move k) b t ∧ Stable k t

/-- A selection among reachable stable outcomes, with no outcome if none is reachable. -/
def Admissible (k : ℕ) (outcome : Board → Option Board) : Prop :=
  ∀ b, match outcome b with
    | some t => Terminal k b t
    | none => ¬ ∃ t, Terminal k b t

inductive PairKind where
  | any | redRed | greenGreen | mixed
  deriving DecidableEq

def eligible : PairKind → Color → Color → Prop
  | .any, a, b => a ≠ .empty ∧ b ≠ .empty
  | .redRed, a, b => a = .red ∧ b = .red
  | .greenGreen, a, b => a = .green ∧ b = .green
  | .mixed, a, b => (a = .red ∧ b = .green) ∨ (a = .green ∧ b = .red)

instance (kind : PairKind) (a b : Color) : Decidable (eligible kind a b) := by
  cases kind <;> unfold eligible <;> infer_instance

def pairCount : PairKind → ℕ
  | .any => 90 * 89
  | .redRed | .greenGreen => 45 * 44
  | .mixed => 2 * 45 * 45

def neighborPairs (kind : PairKind) (b : Board) : ℕ :=
  ∑ p : Cell, (neighbors p).countP fun q => decide (eligible kind (b p) (b q))

noncomputable def convergedStarts (outcome : Board → Option Board) : Finset Board := by
  classical
  exact Finset.univ.filter fun b => Balanced b ∧ (outcome b).isSome

def hits (kind : PairKind) (outcome : Board → Option Board) (b : Board) : ℕ :=
  ((outcome b).map (neighborPairs kind)).getD 0

/-- Conditional probability of adjacency given convergence. -/
noncomputable def neighborProbability
    (kind : PairKind) (outcome : Board → Option Board) : ℚ :=
  ((∑ b ∈ convergedStarts outcome, hits kind outcome b : ℕ) : ℚ) /
    ((convergedStarts outcome).card * pairCount kind : ℚ)

/-- Population counts are preserved, but the legal relocation rule does not by itself
determine the adjacency probability. -/
theorem main :
    (∀ k b t, Balanced b → Terminal k b t → Balanced t) ∧
    ∀ k : ℕ, (k = 1 ∨ k = 2) → ∀ kind : PairKind,
      ∃ f g : Board → Option Board,
        Admissible k f ∧ Admissible k g ∧
        convergedStarts f = convergedStarts g ∧ (convergedStarts f).Nonempty ∧
        neighborProbability kind f ≠ neighborProbability kind g := by
  sorry

end OMA.S_mo_23837
