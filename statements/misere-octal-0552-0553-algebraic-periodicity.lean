import Mathlib.Data.List.Basic

/-!
# Proposed algebraic periods for the misère octal games 0.552 and 0.553

Source: Kai Liang, *A Finite Automaton Approach to Combinatorial Games*,
Definition 3.4 and the table of algebraic periodicity parameters,
https://arxiv.org/pdf/2608.13273v2.

The octal digits 5, 5 and 2 allow a move to remove one or two tokens and leave
zero or two heaps, or remove three tokens and leave one heap. The last digit
of 0.553 also permits removing three tokens and leaving no heap. Empty remnants
are allowed only when the removal exhausts the original heap, and all remaining
heaps must have positive size.

We use ordered lists as representatives of positions; moves may act on any
heap, so their outcomes do not depend on the list order. The reduction starts
with the heaps in nonincreasing order; the resulting position need not be
resorted to take its outcome. In misère play a player unable to move wins.
-/

namespace OMA.S_misere_octal_0552_0553_algebraic_periodicity

/-- Legal replacements for a single heap; `true` selects game 0.553. -/
inductive HeapMove : Bool → ℕ → List ℕ → Prop where
  | takeOne (g : Bool) : HeapMove g 1 []
  | takeTwo (g : Bool) : HeapMove g 2 []
  | takeThree : HeapMove true 3 []
  | splitOne (g : Bool) (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
      HeapMove g (a + b + 1) [a, b]
  | splitTwo (g : Bool) (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
      HeapMove g (a + b + 2) [a, b]
  | keepAfterThree (g : Bool) (a : ℕ) (ha : 0 < a) :
      HeapMove g (a + 3) [a]

/-- One move replaces exactly one heap by a legal list of remnants. -/
def Move (g : Bool) (u v : List ℕ) : Prop :=
  ∃ (pre post new : List ℕ) (h : ℕ),
    u = pre ++ (h :: post) ∧ v = pre ++ new ++ post ∧ HeapMove g h new

mutual
  /-- A losing position has a legal move, but all moves give the next player a win. -/
  inductive Losing (g : Bool) : List ℕ → Prop where
    | ofAll (u : List ℕ) (hasMove : ∃ v, Move g u v)
        (allWin : ∀ v, Move g u v → Winning g v) : Losing g u

  /-- A winning position is terminal or permits a move to a losing position. -/
  inductive Winning (g : Bool) : List ℕ → Prop where
    | terminal (u : List ℕ) (noMove : ∀ v, ¬ Move g u v) : Winning g u
    | ofMove (u v : List ℕ) (step : Move g u v) (next : Losing g v) : Winning g u
end

/-- The reduction with `(p₁,t₁,p₂,t₂) = (16,6,1,3)`. -/
def reduce : List ℕ → List ℕ
  | [] => []
  | [a] => [a - 6]
  | a :: b :: tail =>
      if b < 4 then (a - 6) :: b :: tail else (a - 3) :: (b - 3) :: tail

theorem main :
    ∀ (g : Bool) (a : ℕ) (tail : List ℕ),
      22 ≤ a → (∀ h ∈ a :: tail, 0 < h) → (a :: tail).Pairwise (fun x y => y ≤ x) →
      (Losing g (a :: tail) ↔ Losing g (reduce (a :: tail))) := by
  sorry

end OMA.S_misere_octal_0552_0553_algebraic_periodicity
