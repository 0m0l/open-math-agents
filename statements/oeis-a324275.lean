import Mathlib

/-!
# A324275: Infinite pawn walks on the diagonally numbered board

Source: https://oeis.org/A324275
-- Credit: @julianibarz

Statement:
Every starting square in A324274 has a finite path or belongs to the single
sequence whose prefixes, reversed, are the paths back to square 2. Colin
Barker conjectures the ordinary generating function, complex closed form,
and seven-term recurrence given below.

Conventions:
- The offset is 1,1. The term a(n) is the nth positive label, in increasing
  order, whose walk never stops, corresponding to A324274(k) = 0.
- Index 0 and any absent rank have value 0 for the total Lean function.
- The board starts at label 1 and is numbered in antidiagonals as in A324273.
  A pawn moves orthogonally by one square from an even label and by two from
  an odd label. It takes the least unvisited destination of opposite parity.
- The source observes the reversed-prefix property for the known terms.
  The conjecture that every infinite start belongs to this single sequence
  is read as membership in that chain. At rank n the walk visits
  a(n), a(n-1), ..., a(1) in its first n squares, ending the prefix at 2.
- The generating function is an identity of rational formal power series
  with the denominator cleared. The closed form is over ℂ for n ≥ 1
  and the recurrence is over ℤ for n > 7.
-/

namespace OMA.S_oeis_a324275

abbrev Square := ℕ × ℕ

def label (s : Square) : ℕ :=
  let d := s.1 + s.2
  d * (d + 1) / 2 + s.1 + 1

def square (k : ℕ) : Square :=
  let d := Nat.findGreatest (fun d => d * (d + 1) / 2 < k) k
  let row := k - 1 - d * (d + 1) / 2
  (row, d - row)

/-- Candidates are in increasing label order, with moves off the board omitted. -/
def destinations (s : Square) (d : ℕ) : List Square :=
  (if d ≤ s.1 then [(s.1 - d, s.2)] else []) ++
  (if d ≤ s.2 then [(s.1, s.2 - d)] else []) ++
  [(s.1, s.2 + d), (s.1 + d, s.2)]

/-- Histories list the current square first. -/
def advance : List Square → Option (List Square)
  | [] => none
  | s :: visited => do
      let parity := label s % 2
      let dest ← (destinations s (1 + parity)).find? fun t =>
        label t % 2 != parity && !(s :: visited).contains t
      pure (dest :: s :: visited)

def walk (k : ℕ) : ℕ → Option (List Square)
  | 0 => some [square k]
  | j + 1 => (walk k j).bind advance

def stops (k : ℕ) : Prop := ∃ j : ℕ, walk k j = none

def squareAt (k j : ℕ) : Option ℕ :=
  ((walk k j).bind List.head?).map label

noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else Nat.nth (fun k => 0 < k ∧ ¬ stops k) (n - 1)

noncomputable def generatingFunction : PowerSeries ℚ :=
  PowerSeries.mk fun n => (a n : ℚ)

noncomputable def closedForm (n : ℕ) : ℂ :=
  let i := Complex.I
  (5 + 7 * (-1 : ℂ) ^ n + (2 - 2 * i) * (-i) ^ n + (2 + 2 * i) * i ^ n +
    (26 + 6 * (-1 : ℂ) ^ n) * (n : ℂ) + 18 * (n : ℂ) ^ 2) / 16

open PowerSeries

theorem main :
    (∀ k : ℕ, 1 ≤ k → stops k ∨
      ∃ n : ℕ, 1 ≤ n ∧ a n = k ∧ squareAt k (n - 1) = some 2 ∧
        ∀ j : ℕ, j < n → squareAt k j = some (a (n - j))) ∧
    (generatingFunction * ((1 - X) ^ 3 * (1 + X) ^ 2 * (1 + X ^ 2)) =
      X * (2 + 7 * X + 3 * X ^ 2 + 6 * X ^ 3 - X ^ 5 + X ^ 6)) ∧
    (∀ n : ℕ, 1 ≤ n → (a n : ℂ) = closedForm n) ∧
    (∀ n : ℕ, 7 < n → (a n : ℤ) =
      (a (n - 1) : ℤ) + (a (n - 2) : ℤ) - (a (n - 3) : ℤ) + (a (n - 4) : ℤ) -
        (a (n - 5) : ℤ) - (a (n - 6) : ℤ) + (a (n - 7) : ℤ)) := by
  sorry

end OMA.S_oeis_a324275
