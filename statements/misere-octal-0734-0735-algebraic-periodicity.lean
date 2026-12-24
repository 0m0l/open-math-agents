import Mathlib.Data.List.Basic

/-!
# Proposed algebraic periods for the misère octal games 0.734 and 0.735

Source: Kai Liang, *A Finite Automaton Approach to Combinatorial Games*,
Definition 3.4 and the table of algebraic periodicity parameters,
https://arxiv.org/pdf/2608.13273v2.

The digits 7, 3 and 4 allow removal of one token leaving zero, one or
two heaps, two tokens leaving zero or one heap, or three tokens leaving
two heaps. In 0.735 the final digit also allows removing the whole heap
of size three. All nonempty remnants have positive size.

Positions are ordered lists of heaps, and a move can act at any index.
The input is sorted from largest to smallest. The prescribed reduction
removes zero heaps and sorts the result before its outcome is compared.
In misère play the player unable to move wins.
-/

namespace OMA.S_misere_octal_0734_0735_algebraic_periodicity

/-- Legal replacements for a single heap; `true` selects game 0.735. -/
inductive HeapMove : Bool → ℕ → List ℕ → Prop where
  | takeOne (g : Bool) : HeapMove g 1 []
  | takeTwo (g : Bool) : HeapMove g 2 []
  | takeThree : HeapMove true 3 []
  | splitOne (g : Bool) (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
      HeapMove g (a + b + 1) [a, b]
  | keepAfterOne (g : Bool) (a : ℕ) (ha : 0 < a) :
      HeapMove g (a + 1) [a]
  | keepAfterTwo (g : Bool) (a : ℕ) (ha : 0 < a) :
      HeapMove g (a + 2) [a]
  | splitThree (g : Bool) (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
      HeapMove g (a + b + 3) [a, b]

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

/-- The two branches of Liang's reduction with parameters `(4, 4, 0, 2)`. -/
def reduceRaw : List ℕ → List ℕ
  | [] => []
  | [a] => [a - 4]
  | a :: b :: tail =>
      if b < 2 then (a - 4) :: b :: tail else (a - 2) :: (b - 2) :: tail

/-- Remove zero heaps and sort in nonincreasing order. -/
def reduce (u : List ℕ) : List ℕ :=
  ((reduceRaw u).filter (fun h => decide (0 < h))).mergeSort (fun a b => decide (b ≤ a))

theorem main :
    ∀ (g : Bool) (a : ℕ) (tail : List ℕ),
      8 ≤ a → (∀ h ∈ a :: tail, 0 < h) → (a :: tail).Pairwise (fun x y => y ≤ x) →
      (Losing g (a :: tail) ↔ Losing g (reduce (a :: tail))) := by
  sorry

end OMA.S_misere_octal_0734_0735_algebraic_periodicity
