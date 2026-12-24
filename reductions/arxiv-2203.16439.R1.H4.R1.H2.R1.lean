import OMAReductions.R_arxiv_2203_16439_R1_H4_R1

/-!
# Regular Hadamard matrices for prime parameters outside 7 modulo 8

The first step covers odd primes in the classes 1, 3 and 5 modulo 8
via complementary functions on the additive group of the field of
square order. The second keeps the remaining prime and composite
parameters from the parent.
-/

namespace OMA.R_arxiv_2203_16439_R1_H4_R1_H2_R1
open OMA.S_arxiv_2203_16439

def H1 : Prop :=
  ∀ p : ℕ, Nat.Prime p → 2 < p → p % 8 ≠ 7 →
    ∃ H : Matrix (Fin ((2 * p) ^ 2)) (Fin ((2 * p) ^ 2)) ℤ,
      IsHadamardMatrix H ∧ H.mulVec (fun _ => 1) = ((2 * p : ℕ) : ℤ) • (fun _ => 1)

def H2 : Prop :=
  ∀ m : ℕ, 9 ≤ m → Odd m → (¬ ∃ a k : ℕ, m = 3 ^ a * k ^ 2) →
    (Nat.Prime m → m % 8 = 7) →
    ∃ H : Matrix (Fin ((2 * m) ^ 2)) (Fin ((2 * m) ^ 2)) ℤ,
      IsHadamardMatrix H ∧ H.mulVec (fun _ => 1) = ((2 * m : ℕ) : ℤ) • (fun _ => 1)

theorem main : H1 → H2 → OMA.R_arxiv_2203_16439_R1_H4_R1.H2 := by
  intro h₁ h₂ m hm ho hn
  by_cases h : Nat.Prime m → m % 8 = 7
  · exact h₂ m hm ho hn h
  · push Not at h
    exact h₁ m h.1 (by omega) h.2

end OMA.R_arxiv_2203_16439_R1_H4_R1_H2_R1
