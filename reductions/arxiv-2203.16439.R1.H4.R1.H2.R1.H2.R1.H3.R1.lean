import OMAReductions.R_arxiv_2203_16439_R1_H4_R1_H2_R1_H2_R1

/-!
# Further regular Hadamard parameters

The first step uses signed half-lines for seven primes in the class 7 modulo 8.
The second constructs products using disjoint ternary functions on one
factor and even complementary signs on the other. The last step retains
the parameters still outside the covered families.
-/

namespace OMA.R_arxiv_2203_16439_R1_H4_R1_H2_R1_H2_R1_H3_R1

open OMA.S_arxiv_2203_16439

def H1 : Prop :=
  ∀ m : ℕ, (m = 23 ∨ m = 47 ∨ m = 71 ∨ m = 151 ∨ m = 167 ∨ m = 263 ∨ m = 311) →
    ∃ H : Matrix (Fin ((2 * m) ^ 2)) (Fin ((2 * m) ^ 2)) ℤ, IsHadamardMatrix H ∧
      H.mulVec (fun _ => 1) = ((2 * m : ℕ) : ℤ) • (fun _ => 1)

def H2 : Prop :=
  ∀ p q : ℕ, (p = 5 ∨ p = 7 ∨ (IsPrimePow p ∧ p % 8 = 3)) →
    (q = 3 ∨ q = 7 ∨ (IsPrimePow q ∧ q % 4 = 1)) →
    ∃ H : Matrix (Fin ((2 * (p * q)) ^ 2)) (Fin ((2 * (p * q)) ^ 2)) ℤ, IsHadamardMatrix H ∧
      H.mulVec (fun _ => 1) = ((2 * (p * q) : ℕ) : ℤ) • (fun _ => 1)

def H3 : Prop :=
  ∀ m : ℕ, 9 ≤ m → Odd m → (¬ ∃ a k : ℕ, m = 3 ^ a * k ^ 2) →
    (IsPrimePow m → m % 8 = 7) →
    ((∃ r a : ℕ, IsPrimePow r ∧ r % 4 = 3 ∧ m+1 = 2^a * (r+1)) →
      ¬ IsPrimePow (2*m-1)) →
    ¬ (m = 23 ∨ m = 47 ∨ m = 71 ∨ m = 151 ∨ m = 167 ∨ m = 263 ∨ m = 311) →
    (¬ ∃ p q : ℕ, m = p * q ∧
      (p = 5 ∨ p = 7 ∨ (IsPrimePow p ∧ p % 8 = 3)) ∧
      (q = 3 ∨ q = 7 ∨ (IsPrimePow q ∧ q % 4 = 1))) →
    ∃ H : Matrix (Fin ((2 * m) ^ 2)) (Fin ((2 * m) ^ 2)) ℤ, IsHadamardMatrix H ∧
      H.mulVec (fun _ => 1) = ((2 * m : ℕ) : ℤ) • (fun _ => 1)

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2203_16439_R1_H4_R1_H2_R1_H2_R1.H3 := by
  intro h₁ h₂ h₃ m hm ho hn hc hd
  by_cases hs : m = 23 ∨ m = 47 ∨ m = 71 ∨ m = 151 ∨ m = 167 ∨ m = 263 ∨ m = 311
  · exact h₁ m hs
  by_cases h : ∃ p q : ℕ, m = p * q ∧
      (p = 5 ∨ p = 7 ∨ (IsPrimePow p ∧ p % 8 = 3)) ∧
      (q = 3 ∨ q = 7 ∨ (IsPrimePow q ∧ q % 4 = 1))
  · obtain ⟨p,q,rfl,hp,hq⟩ := h
    exact h₂ p q hp hq
  · exact h₃ m hm ho hn hc hd hs h

end OMA.R_arxiv_2203_16439_R1_H4_R1_H2_R1_H2_R1_H3_R1
