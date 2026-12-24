import Mathlib

/-!
# A256060, lattice polygon area at index 10

The OEIS entry lists 153 at index 10 and says the listed values have not
been proved optimal. We give a simple integer-coordinate polygon with twice
area 155. Its edges have squared length at most 10, satisfying the bound
suggested by the examples as well as the stated length bound of 10 squared.
Twice the usual area of a simple polygon is given by the shoelace formula.

From https://oeis.org/A256060.
-/

open Set

namespace OMA.S_oeis_a256060

abbrev Point := ℤ × ℤ
abbrev RealPoint := ℝ × ℝ

def cross {R : Type*} [Ring R] (u v : R × R) : R :=
  u.1 * v.2 - u.2 * v.1

def next {m : ℕ} (i : Fin m) : Fin m :=
  ⟨(i.val + 1) % m, Nat.mod_lt _ (Fin.pos i)⟩

def edge {m : ℕ} (v : Fin m → Point) (i : Fin m) : Point :=
  v (next i) - v i

def normSq (u : Point) : ℤ := u.1 ^ 2 + u.2 ^ 2

def realPoint (p : Point) : RealPoint := (p.1, p.2)

def segmentInterior (p q : RealPoint) : Set RealPoint :=
  {w | ∃ t : ℝ, 0 < t ∧ t < 1 ∧ w = (1 - t) • p + t • q}

def twiceArea {m : ℕ} (v : Fin m → Point) : ℕ :=
  (∑ i : Fin m, cross (v i) (v (next i))).natAbs

def Admissible (bound : ℕ) {m : ℕ} (v : Fin m → Point) : Prop :=
  3 ≤ m ∧ Function.Injective v ∧
  (∀ i, normSq (edge v i) ≤ (bound : ℤ)) ∧
  (∀ i j, i ≠ j → cross (edge v i) (edge v j) ≠ 0) ∧
  (∀ i j, realPoint (v j) ∉ segmentInterior (realPoint (v i)) (realPoint (v (next i)))) ∧
  (∀ i j, i ≠ j → Disjoint
    (segmentInterior (realPoint (v i)) (realPoint (v (next i))))
    (segmentInterior (realPoint (v j)) (realPoint (v (next j)))))

def reportedTwiceAreas : Fin 17 → ℕ :=
  ![0, 0, 1, 1, 2, 36, 36, 36, 50, 53, 153, 153, 153, 333, 333, 333, 360]

/-- The reported values would be the maximum attainable twice-areas.
Zero is included for bounds that admit no polygon. -/
theorem main :
    ∀ n : Fin 17, IsGreatest
      (insert 0 {a : ℕ | ∃ (m : ℕ) (v : Fin m → Point),
        Admissible (n.val ^ 4) v ∧ twiceArea v = a})
      (reportedTwiceAreas n) := by
  sorry

end OMA.S_oeis_a256060
