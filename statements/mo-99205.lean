import Mathlib

namespace OMA.S_mo_99205

def eisensteinWeight (d : ℕ) : ℤ :=
  match d % 7 with
  | 1 => 1
  | 2 => -1
  | 3 => -2
  | 4 => 2
  | 5 => 1
  | 6 => -1
  | _ => 0

def coeff (n : ℕ) : ℤ :=
  ∑ d ∈ n.divisors, eisensteinWeight d

theorem main :
    (∀ a b : ℤ, a + b = 2 → ¬ (24 ∣ (a + 7 * b))) ∧
    ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10].map coeff = [1, 0, -1, 2, 2, -3, 1, 3, -2, -1]) := by
  sorry

end OMA.S_mo_99205
