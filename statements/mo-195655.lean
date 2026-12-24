import Mathlib

namespace OMA.S_mo_195655

/--
The Grassmannian model for the type A4 orbit of 5ω₂. Columns are two-element subsets
of the five coordinate positions, listed in lexicographic order with zero-based entries.
The parabolic Bruhat order is the componentwise order on their increasing entries.
The weight of a column has value 3 on the column and -2 off it, since
3α₁ + 6α₂ + 4α₃ + 2α₄ = (3, 3, -2, -2, -2) = 5ω₂.
-/
abbrev Column := Fin 10

def left (c : Column) : Fin 5 :=
  if c.val < 4 then 0 else if c.val < 7 then 1 else if c.val < 9 then 2 else 3

def right (c : Column) : Fin 5 :=
  match c.val with
  | 0 => 1
  | 1 | 4 => 2
  | 2 | 5 | 7 => 3
  | _ => 4

abbrev Below (a b : Column) : Prop := left a ≤ left b ∧ right a ≤ right b

/-- The sum of entries differs from the quotient length by one. -/
def rank (a : Column) : ℕ := (left a).val + (right a).val

abbrev Above (a b : Column) : Prop := Below b a ∧ rank b < rank a

def wordOn : List (Fin 4) → Fin 5 → Fin 5
  | [], k => k
  | i :: is, k => Equiv.swap i.castSucc i.succ (wordOn is k)

def endpoint (word : List (Fin 4)) (c : Column) : Prop :=
  let i := wordOn word 0
  let j := wordOn word 1
  left c = min i j ∧ right c = max i j

/-- The Bruhat interval from s₂ to s₂s₁s₄s₃s₂. -/
abbrev InInterval (c : Column) : Prop := Below 1 c ∧ Below c 8

abbrev InColumn (c : Column) (i : Fin 5) : Prop := i = left c ∨ i = right c

def weight (c : Column) (i : Fin 5) : ℤ := if InColumn c i then 3 else -2

def pairing (c : Column) (i j : Fin 5) : ℤ := weight c i - weight c j

abbrev RootMove (a b : Column) (i j : Fin 5) : Prop :=
  Above a b ∧ i < j ∧
    ∀ k : Fin 5, InColumn b k ↔ InColumn a (Equiv.swap i j k)

/-- A descending reflection chain, recording the number of steps and all integrality tests. -/
inductive RootChain (t : ℚ) : Column → Column → ℕ → Prop
  | nil (a : Column) : RootChain t a a 0
  | cons {a b c : Column} {n : ℕ} (i j : Fin 5)
      (move : RootMove a b i j) (integral : ∃ m : ℤ, t * (pairing a i j : ℚ) = m)
      (rest : RootChain t b c n) : RootChain t a c (n + 1)

abbrev Changes := List (ℚ × Column)

def LSTail (a : Column) (p : ℚ) : Changes → Prop
  | [] => p < 1
  | (q, b) :: rest =>
    p < q ∧ q < 1 ∧ InInterval b ∧ Above a b ∧
      RootChain q a b (rank a - rank b) ∧ LSTail b q rest

abbrev IsLS (a : Column) (rest : Changes) : Prop := InInterval a ∧ LSTail a 0 rest

/-- In ordinary numbering the columns are 13, 14, 15, 23, 24, 25, 34, 35. -/
def columns : List Column := [1, 2, 3, 4, 5, 6, 7, 8]

def times : List ℚ := [1 / 5, 2 / 5, 3 / 5, 4 / 5]

/--
The enumeration starts with any listed column and repeatedly chooses a later listed
time and a strictly lower listed column. Stopping is allowed at every stage.
-/
def ListedTail (a : Column) (p : ℚ) : Changes → Prop
  | [] => True
  | (q, b) :: rest =>
    p < q ∧ q ∈ times ∧ b ∈ columns ∧ Above a b ∧ ListedTail b q rest

def directionAt (a : Column) (t : ℚ) : Changes → Column
  | [] => a
  | (q, b) :: rest => if t < q then a else directionAt b t rest

/-- Each of the five equal time slots contributes the column of its slope. -/
def slotColumn (a : Column) (rest : Changes) (j : Fin 5) : Column :=
  directionAt a ((j.val : ℚ) / 5) rest

abbrev MatrixPoint := Matrix (Fin 2) (Fin 5) ℚ

def plucker (M : MatrixPoint) (c : Column) : ℚ :=
  M 0 (left c) * M 1 (right c) - M 0 (right c) * M 1 (left c)

def monomial (a : Column) (rest : Changes) (M : MatrixPoint) : ℚ :=
  ∏ j : Fin 5, plucker M (slotColumn a rest j)

/--
The affine cone over this Richardson variety is represented by matrices whose two
out-of-interval Plücker coordinates vanish. Products indexed by a chain in the
interval are its standard monomials, as in Kreiman and Lakshmibai, arXiv:math/0203278.
-/
abbrev OnRichardson (M : MatrixPoint) : Prop := plucker M 0 = 0 ∧ plucker M 9 = 0

theorem main :
    endpoint [1] 1 ∧ endpoint [1, 0, 3, 2, 1] 8 ∧
    (∀ a : Column, ∀ rest : Changes,
      IsLS a rest ↔ a ∈ columns ∧ ListedTail a 0 rest) ∧
    (∀ a : Column, ∀ rest : Changes, IsLS a rest →
      (∀ i : Fin 5, InInterval (slotColumn a rest i)) ∧
      (∀ i j : Fin 5, i ≤ j → Below (slotColumn a rest j) (slotColumn a rest i)) ∧
      ∃ M : MatrixPoint, OnRichardson M ∧ monomial a rest M ≠ 0) := by
  sorry

end OMA.S_mo_195655
