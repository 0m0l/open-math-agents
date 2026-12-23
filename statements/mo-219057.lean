import Mathlib

/-! Source: https://mathoverflow.net/questions/219057 -/

namespace OMA.S_mo_219057

open scoped BigOperators

-- Read the displayed constraints as signed linear inequalities in the coordinates of x.
def signedValue {n : ℕ} (x : Fin n → ℝ) (row : (Fin n → ℝ) × Bool) : ℝ :=
  let value := ∑ j, row.1 j * x j
  if row.2 then value else -value

abbrev inHalfspace {n : ℕ} (x : Fin n → ℝ) (row : (Fin n → ℝ) × Bool) : Prop :=
  signedValue x row ≤ 0

noncomputable def scan {n : ℕ} (x : Fin n → ℝ) :
    List ((Fin n → ℝ) × Bool) → Bool × ℕ
  | [] => (true, 0)
  | row :: rows =>
      if inHalfspace x row then
        let result := scan x rows
        (result.1, result.2 + 1)
      else (false, 1)

/-- Membership in an intersection of signed halfspaces can be decided by a single scan, with at most one dot product per halfspace. -/
theorem main : ∀ (n : ℕ) (rows : List ((Fin n → ℝ) × Bool)) (x : Fin n → ℝ),
    ((scan x rows).1 = true ↔ ∀ row ∈ rows, inHalfspace x row) ∧
      (scan x rows).2 ≤ rows.length := by sorry

end OMA.S_mo_219057
