import OMAReductions.R_oeis_a346643_R1

-- The inert-prime idea was noted in desk note #1630970.
-- For an odd part congruent to 1 or 3 modulo eight, no test above its square root is needed.
namespace OMA.R_oeis_a346643_R1_H1_R1
open OMA.S_oeis_a346643

/-- Finite window, with the original exceptional value excluded. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 1000000 → n ≠ 158 → ∃ w x y z : ℕ, P n w x y z

/-- Characterization of binary norms by a bounded prime sieve. -/
def H2 : Prop :=
  ∀ r : ℕ, (∃ x y : ℕ, r = x^2+2*y^2) ↔
    (r = 0 ∨ ∃ k m : ℕ, r = 2^k*m ∧ (m%8 = 1 ∨ m%8 = 3) ∧
      ∀ p : ℕ, p.Prime → p^2 ≤ m → (p%8=5 ∨ p%8=7) → Even (m.factorization p))

/-- Find a quartic shift passing the sieve. This is the remaining existence problem. -/
def H3 : Prop :=
  ∀ n : ℕ, Odd n → 1000000 < n →
    ∃ y z r : ℕ, r + 3*y^4 + 4*z^4 = n ∧
    (r = 0 ∨ ∃ k m : ℕ, r = 2^k*m ∧ (m%8 = 1 ∨ m%8 = 3) ∧
      ∀ p : ℕ, p.Prime → p^2 ≤ m → (p%8=5 ∨ p%8=7) → Even (m.factorization p))

theorem main : H1 → H2 → H3 → OMA.R_oeis_a346643_R1.H1 := by
  intro small norms shift n hn
  by_cases h : n ≤ 1000000
  · exact small n h (by rw [Nat.odd_iff] at hn; omega)
  obtain ⟨y,z,r,he,hr⟩ := shift n hn (by omega)
  obtain ⟨w,x,hx⟩ := (norms r).mpr hr
  exact ⟨w,x,y,z, by unfold P; rwa [← hx]⟩

end OMA.R_oeis_a346643_R1_H1_R1
