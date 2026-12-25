import OMAReductions.R_mo_383495_R1

/-!
Split tail 1 < n at n = 300.
-/

namespace OMA.R_mo_383495_R1_H2_R1

open Polynomial

def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 300 → ¬ IsPrimePow n → ∃ q : ℕ, q.Prime ∧ 2*q < n*(n+3) ∧ Irreducible (X^n-X-1 : (ZMod q)[X])

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → ¬ IsPrimePow n → ∃ q : ℕ, q.Prime ∧ 2*q < n*(n+3) ∧ Irreducible (X^n-X-1 : (ZMod q)[X])

theorem main : H1 → H2 → OMA.R_mo_383495_R1.H2 := by
  intro h1 h2 n hn hpp
  by_cases hle : n ≤ 300
  · exact h1 n hn hle hpp
  · exact h2 n (by omega) hpp

end OMA.R_mo_383495_R1_H2_R1
