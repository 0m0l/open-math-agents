import Mathlib

/-!
# Expected shortest braid length after twisting on both sides

Source: https://mathoverflow.net/questions/248443/

We take the explicitly requested case s = 2 and use the freedom to choose the
distribution. Sample the destination j of the first strand uniformly among the
n positions and take the positive braid that moves it there one crossing at a
time. Arbitrary left and right twists in the two prescribed subgroups may be
inserted before measuring the minimum. Positions and generators are numbered
from zero, so generator i interchanges positions i and i+1.
-/

open scoped BigOperators

namespace OMA.S_mo_248443

def rels (n : ℕ) : Set (FreeGroup (Fin (n - 1))) :=
  {w | (∃ i j : Fin (n - 1), i.val + 1 < j.val ∧
      w = (FreeGroup.of i * FreeGroup.of j) *
        (FreeGroup.of j * FreeGroup.of i)⁻¹) ∨
    (∃ i j : Fin (n - 1), i.val + 1 = j.val ∧
      w = (FreeGroup.of i * FreeGroup.of j * FreeGroup.of i) *
        (FreeGroup.of j * FreeGroup.of i * FreeGroup.of j)⁻¹)}

abbrev Braid (n : ℕ) := PresentedGroup (rels n)

def gen {n : ℕ} (i : Fin (n - 1)) : Braid n := PresentedGroup.of i

def leftTwists (n r : ℕ) : Subgroup (Braid n) :=
  Subgroup.closure {g | ∃ i : Fin (n - 1), i.val + 1 < r ∧ gen i = g}

def rightTwists (n : ℕ) : Subgroup (Braid n) :=
  Subgroup.closure {g | ∃ i : Fin (n - 1), 0 < i.val ∧ gen i = g}

def letter {n : ℕ} (i : Fin (n - 1) × Bool) : Braid n :=
  if i.2 then gen i.1 else (gen i.1)⁻¹

def shortestLengths (n r : ℕ) (b : Braid n) : Set ℕ :=
  {l | ∃ a : leftTwists n r, ∃ c : rightTwists n,
    ∃ w : List (Fin (n - 1) × Bool),
      (w.map letter).prod = a.val * b * c.val ∧ w.length = l}

def sweep (n : ℕ) : ℕ → Braid n
  | 0 => 1
  | j + 1 => if h : j < n - 1 then gen ⟨j, h⟩ * sweep n j else sweep n j

theorem main :
    ∀ n r : ℕ, 2 < r → r < n →
    ∀ b : Fin n → Braid n,
    (∀ j, ∃ a : leftTwists n r, ∃ c : rightTwists n,
      b j = a.val * sweep n j.val * c.val) →
    (∀ j, IsLeast (shortestLengths n r (b j)) (if j.val < r then 0 else j.val)) ∧
    (∑ j : Fin n, ((sInf (shortestLengths n r (b j)) : ℕ) : ℚ)) / (n : ℚ) =
      ((n : ℚ) - r) * ((n : ℚ) + r - 1) / (2 * (n : ℚ)) := by
  sorry

end OMA.S_mo_248443
