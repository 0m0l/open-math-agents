import Mathlib

/-!
# Divisibility of record indices for lattice triangle counts

Sources: https://oeis.org/A372916 and https://oeis.org/A372915.
OEIS text: OEIS Foundation, CC BY-SA 4.0.
Credit: @AlfredMelson

The grid consists of the lattice points in a square of side length `n`.
The determinant gives twice the triangle's area. Sorted squared side lengths
identify congruence classes by the side-side-side criterion. Degenerate
triangles are excluded, so the count on the side-zero grid is zero.

A strict record at index `n` has one-based rank one more than the number
of strict records below `n`. This gives index zero rank one, as in A372916.
-/

namespace OMA.S_oeis_a372916

abbrev GridPoint (n : ℕ) := Fin (n + 1) × Fin (n + 1)

def twiceArea {n : ℕ} (a b c : GridPoint n) : ℕ :=
  Int.natAbs
    (((b.1.val : ℤ) - a.1.val) * ((c.2.val : ℤ) - a.2.val) -
      ((b.2.val : ℤ) - a.2.val) * ((c.1.val : ℤ) - a.1.val))

def squaredLength {n : ℕ} (a b : GridPoint n) : ℕ :=
  Int.natAbs ((a.1.val : ℤ) - b.1.val) ^ 2 +
    Int.natAbs ((a.2.val : ℤ) - b.2.val) ^ 2

def triangleSignature {n : ℕ} (a b c : GridPoint n) : List ℕ :=
  [squaredLength a b, squaredLength a c, squaredLength b c].mergeSort (· ≤ ·)

def triangleCount (n : ℕ) : ℕ :=
  let triples : Finset (GridPoint n × GridPoint n × GridPoint n) := Finset.univ
  ((triples.filter fun (a, b, c) => 0 < n ∧ twiceArea a b c = 2 * n).image
    fun (a, b, c) => triangleSignature a b c).card

def IsRecord (n : ℕ) : Prop :=
  ∀ j < n, triangleCount j < triangleCount n

noncomputable def priorRecordCount (n : ℕ) : ℕ := by
  classical
  exact ((Finset.range n).filter IsRecord).card

theorem main :
    IsRecord 5 ∧ priorRecordCount 5 = 4 ∧
      (∀ n, IsRecord n → ((¬ 2 ∣ n ∧ ¬ 3 ∣ n) ↔ n = 5)) ∧
      (∀ n, IsRecord n → 32 ≤ priorRecordCount n → 6 ∣ n) := by
  sorry

end OMA.S_oeis_a372916
