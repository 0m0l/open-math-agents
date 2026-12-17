import OMAStatements.S_oeis_a225551

namespace OMA.R_oeis_a225551_R2

open OMA.S_oeis_a225551

def H1 : Prop := ∀ n : ℕ, 18 ≤ n → 2 * (n : ℤ) - 3 - ((n / 2 : ℕ) : ℤ) ≤ (a n : ℤ)

def H2 : Prop := ∀ n : ℕ, 18 ≤ n → (a n : ℤ) ≤ 2 * (n : ℤ) - 3 - ((n / 2 : ℕ) : ℤ)

def H3 : Prop := ∀ n : ℕ, 8 < n → n ≤ 17 → (a n : ℤ) = 2 * (n : ℤ) - 3 - ((n / 2 : ℕ) : ℤ)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a225551.main := by
  intro lower upper small n hn
  by_cases h : 18 ≤ n
  · exact le_antisymm (upper n h) (lower n h)
  · exact small n hn (by omega)

end OMA.R_oeis_a225551_R2
