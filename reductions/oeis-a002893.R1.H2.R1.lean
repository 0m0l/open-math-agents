import OMAReductions.R_oeis_a002893_R1

-- Reduction oeis-a002893.R1.H2.R1 of step oeis-a002893.R1.H2
-- Credit: @AaronChapman
-- check-proof

/-!
Index bands for the irreducibility step; open rest beyond `10 000`.
-/

namespace OMA.R_oeis_a002893_R1_H2_R1

open OMA.S_oeis_a002893

/-- Indices `2 ≤ n ≤ 100`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 100 → (∀ p r : ℕ, p.Prime → n ≠ p ^ (r + 1)) → Irreducible (g n)

/-- Indices `100 < n ≤ 1 000`. -/
def H2 : Prop :=
  ∀ n : ℕ, 100 < n → n ≤ 1000 → (∀ p r : ℕ, p.Prime → n ≠ p ^ (r + 1)) → Irreducible (g n)

/-- Indices `1 000 < n ≤ 10 000`. -/
def H3 : Prop :=
  ∀ n : ℕ, 1000 < n → n ≤ 10000 → (∀ p r : ℕ, p.Prime → n ≠ p ^ (r + 1)) → Irreducible (g n)

/-- The open rest: indices `n > 10 000`. -/
def H4 : Prop :=
  ∀ n : ℕ, 10000 < n → (∀ p r : ℕ, p.Prime → n ≠ p ^ (r + 1)) → Irreducible (g n)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a002893_R1.H2 := by
  intro h1 h2 h3 h4 n hn hpq
  by_cases c1 : n ≤ 100
  · exact h1 n hn c1 hpq
  by_cases c2 : n ≤ 1000
  · exact h2 n (by omega) c2 hpq
  by_cases c3 : n ≤ 10000
  · exact h3 n (by omega) c3 hpq
  exact h4 n (by omega) hpq

end OMA.R_oeis_a002893_R1_H2_R1