import Mathlib

/-!
# Can a game of Savage Go repeat?

Source: https://mathoverflow.net/questions/455291
Rules: https://www.marksteeregames.com/Savage_Go_rules.pdf
Game designed by Mark Steere. Formalization credit: @grp06.

On a nonempty rectangular grid, start from the empty board with Black entitled
to one placement. An entire turn places stones before removing any enemy
groups. A choice of placements is legal if every friendly group has a liberty
after those removals. The player must place as many stones as legally possible
up to the turn allowance. A capture of all existing enemies ends play.

The question asks whether cooperative play can give a repeated position with
captures. A position includes both colors, the side to move and its allowance.
The distinguished edge in the cycle makes a capture.
-/

namespace OMA.S_mo_455291

abbrev Point (w h : ℕ) := Fin w × Fin h
abbrev Stones (w h : ℕ) := Finset (Point w h)

def adjacent {w h : ℕ} (p q : Point w h) : Prop :=
  p.1.val.dist q.1.val + p.2.val.dist q.2.val = 1

instance {w h : ℕ} (p q : Point w h) : Decidable (adjacent p q) :=
  inferInstanceAs (Decidable (_ + _ = 1))

/-- Spread through vertices of one color. On a board with w*h vertices this
many expansions suffice to reach every vertex of the starting group. -/
def groupAt {w h : ℕ} (stones : Stones w h) (p : Point w h) : Stones w h :=
  ((fun s : Stones w h => s ∪ stones.filter (fun q => ∃ r ∈ s, adjacent r q))^[w*h]) {p}

/-- Stones in groups having no adjacent empty point. -/
def bounded {w h : ℕ} (stones empty : Stones w h) : Stones w h :=
  stones.filter (fun p => ¬ ∃ q ∈ groupAt stones p, ∃ r ∈ empty, adjacent q r)

structure Position (w h : ℕ) where
  black : Stones w h
  white : Stones w h
  blackToMove : Bool
  allowance : ℕ
  deriving DecidableEq

def start (w h : ℕ) : Position w h := ⟨∅, ∅, true, 1⟩

def own {w h : ℕ} (s : Position w h) : Stones w h :=
  if s.blackToMove then s.black else s.white

def enemy {w h : ℕ} (s : Position w h) : Stones w h :=
  if s.blackToMove then s.white else s.black

def free {w h : ℕ} (s : Position w h) : Stones w h :=
  Finset.univ \ (s.black ∪ s.white)

def captured {w h : ℕ} (s : Position w h) (m : Stones w h) : Stones w h :=
  bounded (enemy s) (free s \ m)

def legalPlacement {w h : ℕ} (s : Position w h) (m : Stones w h) : Prop :=
  m ⊆ free s ∧ m.card ≤ s.allowance ∧
    bounded (own s ∪ m) ((free s \ m) ∪ captured s m) = ∅

def afterMove {w h : ℕ} (s : Position w h) (m : Stones w h) : Position w h :=
  let gone := captured s m
  if s.blackToMove then ⟨s.black ∪ m, s.white \ gone, false, gone.card + 1⟩
  else ⟨s.black \ gone, s.white ∪ m, true, gone.card + 1⟩

/-- A legal turn after which play can continue, including a forced skip.
Winning plays still count when comparing the numbers of available placements. -/
def plays {w h : ℕ} (s : Position w h) (m : Stones w h) : Prop :=
  legalPlacement s m ∧
  (∀ m' : Stones w h, legalPlacement s m' → m'.card ≤ m.card) ∧
  (captured s m = ∅ ∨ (enemy s \ captured s m).Nonempty)

def step {w h : ℕ} (s t : Position w h) : Prop :=
  ∃ m : Stones w h, plays s m ∧ afterMove s m = t

theorem main : ∃ w h : ℕ, 0 < w ∧ 0 < h ∧
    ∃ s : Position w h, Relation.ReflTransGen step (start w h) s ∧
      ∃ m : Stones w h, plays s m ∧ (captured s m).Nonempty ∧
        Relation.ReflTransGen step (afterMove s m) s := by
  sorry

end OMA.S_mo_455291
