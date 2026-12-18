import Mathlib.GroupTheory.Index
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Dense and decodable lattices in high dimensions

Source: https://mathoverflow.net/questions/393175 (Kaiyi Zhang)
Credit: @samuelkahessay

For n = 2^m, including 128 and 512, use Construction A on the extended
binary Hamming code. The question specifies no density threshold. We give
the packing parameters explicitly. Minimum squared distance 4 and index
2n in ℤⁿ give packing radius 1 and center density 1/(2n).

The decoder is a dynamic program. Tabulate each layer once, starting with
the empty suffix. Each state takes two transitions, one per parity, and
compares at most two squared distances. The theorem counts transitions
in the full table and proves exact CVP for every real target and every
coordinate order. Even copying and scoring entire vectors costs O(n³)
arithmetic operations in total, counting rounding as one operation.
-/

namespace OMA.S_mo_393175

noncomputable section

abbrev Coord (m : ℕ) := Fin m → ZMod 2
abbrev State (m : ℕ) := ZMod 2 × Coord m
abbrev Point (m : ℕ) := Coord m → ℤ

variable {m : ℕ}

def column (i : Coord m) (z : ℤ) : State m :=
  (z, fun j => (z : ZMod 2) * i j)

def syndrome (m : ℕ) : Point m →+ State m where
  toFun x := ∑ i, column i (x i)
  map_zero' := by
    apply Finset.sum_eq_zero
    intro i _
    ext <;> simp [column]
  map_add' x y := by
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ext <;> simp [column, add_mul]

def cost (t : Coord m → ℝ) (x : Point m) : ℝ :=
  ∑ i, (t i - (x i : ℝ)) ^ 2

def nearest (r : ℝ) (b : ℤ) : ℤ :=
  b + 2 * round ((r - b) / 2)

def better (t : Coord m → ℝ) : Option (Point m) → Option (Point m) → Option (Point m)
  | none, v => v
  | some x, none => some x
  | some x, some y => if cost t x ≤ cost t y then some x else some y

abbrev Table (m : ℕ) := State m → Option (Point m)

def step (t : Coord m → ℝ) (i : Coord m) (prev : Table m) (s : State m) : Option (Point m) :=
  let via (b : ℤ) := (prev (s - column i b)).map fun x =>
    Function.update x i (nearest (t i) b)
  better t (via 0) (via 1)

def tabulate (f : Table m) : Table m :=
  let e := Fintype.equivFin (State m)
  let values := Vector.ofFn (fun j => f (e.symm j))
  fun s => values[e s]

def decode (t : Coord m → ℝ) (order : List (Coord m)) : Table m :=
  order.foldr (fun i prev => tabulate (step t i prev)) (fun s => if s = 0 then some 0 else none)

theorem main :
    ∀ m : ℕ, let n := 2 ^ m
      Fintype.card (Coord m) = n ∧
      (syndrome m).ker.index = 2 * n ∧
      IsLeast {d : ℤ | ∃ x ∈ (syndrome m).ker, x ≠ 0 ∧ (∑ i, x i ^ 2) = d} 4 ∧
      ∀ (order : List (Coord m)), order.Nodup → (∀ i, i ∈ order) →
        order.length * Fintype.card (State m) * 2 = 4 * n ^ 2 ∧
        ∀ t : Coord m → ℝ, ∃ x ∈ (syndrome m).ker, decode t order 0 = some x ∧
          ∀ y ∈ (syndrome m).ker, cost t x ≤ cost t y := by
  sorry

end

end OMA.S_mo_393175
