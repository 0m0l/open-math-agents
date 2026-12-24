import OMAReductions.R_arxiv_2203_16439_R1_H4_R1_H2_R1

/-!
# Regular Hadamard matrices over odd prime powers

For prime powers in classes 1, 3 and 5 modulo 8, the field
construction uses the quadratic extension of the field with that
many elements. The second step handles all p with 2p−1 a prime power and p+1 a power of two times
r+1 for a prime power r congruent to 3 modulo 4. We double the order
of the skew conference matrix as often as needed.
-/

namespace OMA.R_arxiv_2203_16439_R1_H4_R1_H2_R1_H2_R1
open OMA.S_arxiv_2203_16439

def H1 : Prop :=
  ∀ p : ℕ, IsPrimePow p → Odd p → p % 8 ≠ 7 →
    ∃ H : Matrix (Fin ((2 * p) ^ 2)) (Fin ((2 * p) ^ 2)) ℤ,
      IsHadamardMatrix H ∧ H.mulVec (fun _ => 1) = ((2 * p : ℕ) : ℤ) • (fun _ => 1)

def H2 : Prop :=
  ∀ p : ℕ, (∃ r a : ℕ, IsPrimePow r ∧ r % 4 = 3 ∧ p+1 = 2^a * (r+1)) →
    IsPrimePow (2*p-1) →
    ∃ H : Matrix (Fin ((2 * p) ^ 2)) (Fin ((2 * p) ^ 2)) ℤ,
      IsHadamardMatrix H ∧ H.mulVec (fun _ => 1) = ((2 * p : ℕ) : ℤ) • (fun _ => 1)

def H3 : Prop :=
  ∀ m : ℕ, 9 ≤ m → Odd m → (¬ ∃ a k : ℕ, m = 3 ^ a * k ^ 2) →
    (IsPrimePow m → m % 8 = 7) →
    ((∃ r a : ℕ, IsPrimePow r ∧ r % 4 = 3 ∧ m+1 = 2^a * (r+1)) →
      ¬ IsPrimePow (2*m-1)) →
    ∃ H : Matrix (Fin ((2 * m) ^ 2)) (Fin ((2 * m) ^ 2)) ℤ,
      IsHadamardMatrix H ∧ H.mulVec (fun _ => 1) = ((2 * m : ℕ) : ℤ) • (fun _ => 1)

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2203_16439_R1_H4_R1_H2_R1.H2 := by
  intro h₁ h₂ h₃ m hm ho hn _
  by_cases h : IsPrimePow m → m % 8 = 7
  · by_cases d : (∃ r a : ℕ, IsPrimePow r ∧ r % 4 = 3 ∧ m+1 = 2^a * (r+1)) →
        ¬ IsPrimePow (2*m-1)
    · exact h₃ m hm ho hn h d
    · by_contra hf
      exact d (fun h₀ h₁ => hf (h₂ m h₀ h₁))
  · push Not at h
    exact h₁ m h.1 ho h.2

end OMA.R_arxiv_2203_16439_R1_H4_R1_H2_R1_H2_R1
