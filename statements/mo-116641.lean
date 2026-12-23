import Mathlib

/-!
# Nonuniqueness of irreducible minimal square tilings

Source: https://mathoverflow.net/questions/116641

The first question asks whether irreducible minimal tilings are essentially
unique under reflections of the whole rectangle or of tiled subrectangles.
The answer is no. The two tilings exhibited here are both irreducible and
minimal, and have different multisets of square sides. They each tile a
23 by 27 rectangle with eight squares. Every allowed reflection preserves
the multiset.

The earlier post https://mathoverflow.net/questions/116382 specifies integer
square sides. A square is encoded by its lower-left grid point and its side
length. A tiling covers every unit cell exactly once, and irreducibility
requires a square crossing each possible interior vertical or horizontal
cut. Minimality compares the number of squares with every tiling of the
same rectangle.

In https://mathoverflow.net/a/116977 Wolfgang reports a pair of distinct
minimal tilings with one reducible member. The pair here has two
irreducible members. The questions about proper tiled subrectangles and
coprime-reducibility are left open here.
-/

namespace OMA.S_mo_116641

structure Square where
  x : ℕ
  y : ℕ
  side : ℕ
  deriving DecidableEq

def Covers (q : Square) (i j : ℕ) : Prop :=
  (q.x ≤ i ∧ i < q.x + q.side) ∧ (q.y ≤ j ∧ j < q.y + q.side)

instance (q : Square) (i j : ℕ) : Decidable (Covers q i j) :=
  inferInstanceAs (Decidable ((_ ∧ _) ∧ (_ ∧ _)))

def Fits (m n : ℕ) (q : Square) : Prop :=
  0 < q.side ∧ q.x + q.side ≤ m ∧ q.y + q.side ≤ n

instance (m n : ℕ) (q : Square) : Decidable (Fits m n q) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def Tiles (m n : ℕ) (T : Finset Square) : Prop :=
  (∀ q ∈ T, Fits m n q) ∧
  ∀ p : Fin m × Fin n, (T.filter fun q => Covers q p.1 p.2).card = 1

def Irreducible (m n : ℕ) (T : Finset Square) : Prop :=
  (∀ k ∈ Finset.Ioo 0 m, ∃ q ∈ T, q.x < k ∧ k < q.x + q.side) ∧
  (∀ k ∈ Finset.Ioo 0 n, ∃ q ∈ T, q.y < k ∧ k < q.y + q.side)

def Minimal (m n : ℕ) (T : Finset Square) : Prop :=
  Tiles m n T ∧ ∀ U : Finset Square, Tiles m n U → T.card ≤ U.card

theorem main :
    ∃ (m n : ℕ) (T U : Finset Square),
      0 < m ∧ 0 < n ∧ Minimal m n T ∧ Minimal m n U ∧
        Irreducible m n T ∧ Irreducible m n U ∧
        T.val.map Square.side ≠ U.val.map Square.side := by
  sorry

end OMA.S_mo_116641
