import OMAReductions.R_arxiv_2203_16439_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

/-!
# Unequal lengths in the Cooper–Wallis construction and new products

We separate three explicit Cooper–Wallis instances, including 345
using lengths 1035 and 115. A cyclic design obtained from near-normal
sequences handles products of 45 including 315. A periodic normal triple
of order 121 combines with seven cyclic designs, including 45 for 495.
The final hypothesis retains all remaining parameters.
-/

namespace OMA.R_arxiv_2203_16439_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1
open OMA.S_arxiv_2203_16439

def H1 : Prop :=
  ∀ m : ℕ, (m = 345 ∨ m = 465 ∨ m = 517) →
    ∃ H : Matrix (Fin ((2 * m) ^ 2)) (Fin ((2 * m) ^ 2)) ℤ, IsHadamardMatrix H ∧
      H.mulVec (fun _ => 1) = ((2 * m : ℕ) : ℤ) • (fun _ => 1)

def H2 : Prop :=
  ∀ q : ℕ, (q = 3 ∨ q = 7 ∨ (IsPrimePow q ∧ q % 4 = 1)) →
    ∃ H : Matrix (Fin ((2 * (45 * q)) ^ 2)) (Fin ((2 * (45 * q)) ^ 2)) ℤ, IsHadamardMatrix H ∧
      H.mulVec (fun _ => 1) = ((2 * (45 * q) : ℕ) : ℤ) • (fun _ => 1)

def H3 : Prop :=
  ∀ p : ℕ, (p = 21 ∨ p = 25 ∨ p = 33 ∨ p = 37 ∨ p = 39 ∨ p = 41 ∨ p = 45) →
    ∃ H : Matrix (Fin ((2 * (p * 11)) ^ 2)) (Fin ((2 * (p * 11)) ^ 2)) ℤ, IsHadamardMatrix H ∧
      H.mulVec (fun _ => 1) = ((2 * (p * 11) : ℕ) : ℤ) • (fun _ => 1)

def H4 : Prop :=
  ∀ m : ℕ, 191 ≤ m → Odd m → (¬ ∃ a k : ℕ, m = 3 ^ a * k ^ 2) →
    (IsPrimePow m → m % 8 = 7) →
    ((∃ r a : ℕ, IsPrimePow r ∧ r % 4 = 3 ∧ m+1 = 2^a * (r+1)) →
      ¬ IsPrimePow (2*m-1)) →
    ¬ (m = 263 ∨ m = 311 ∨ m = 385) →
    (¬ ∃ p q : ℕ, m = p * q ∧
      (p = 5 ∨ p = 7 ∨ (IsPrimePow p ∧ p % 8 = 3)) ∧
      (q = 3 ∨ q = 7 ∨ (IsPrimePow q ∧ q % 4 = 1))) →
    (¬ ∃ q : ℕ, m = 23 * q ∧ (q = 3 ∨ q = 7 ∨ (IsPrimePow q ∧ q % 4 = 1))) →
    (¬ ∃ p q : ℕ, m = p * q ∧
      (p = 9 ∨ p = 15 ∨ p = 17 ∨ p = 21 ∨ p = 25 ∨ p = 31 ∨ p = 33 ∨ p = 37 ∨ p = 39 ∨ p = 41) ∧
      (q = 3 ∨ q = 7 ∨ (IsPrimePow q ∧ q % 4 = 1))) →
    (¬ ∃ p : ℕ, m = p * 11 ∧ (p = 23 ∨ p = 31 ∨ (IsPrimePow p ∧ p % 8 = 3))) →
    (¬ ∃ q : ℕ, m = 13 * q ∧ (q = 3 ∨ q = 7 ∨ (IsPrimePow q ∧ q % 4 = 1))) →
    (¬ ∃ p : ℕ, m = p * 19 ∧ (p = 15 ∨ p = 21 ∨ p = 23 ∨ p = 31 ∨ p = 33 ∨ p = 39 ∨ (IsPrimePow p ∧ p % 8 = 3))) →
    ¬ (m = 345 ∨ m = 465 ∨ m = 517) →
    (¬ ∃ q : ℕ, m = 45 * q ∧ (q = 3 ∨ q = 7 ∨ (IsPrimePow q ∧ q % 4 = 1))) →
    (¬ ∃ p : ℕ, m = p * 11 ∧ (p = 21 ∨ p = 25 ∨ p = 33 ∨ p = 37 ∨ p = 39 ∨ p = 41 ∨ p = 45)) →
    ∃ H : Matrix (Fin ((2 * m) ^ 2)) (Fin ((2 * m) ^ 2)) ℤ, IsHadamardMatrix H ∧
      H.mulVec (fun _ => 1) = ((2 * m : ℕ) : ℤ) • (fun _ => 1)

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2203_16439_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H4 := by
  intro h₁ h₂ h₃ h₄ m hm ho hn hc hd hs ht hu hy hx ha hb
  by_cases hj : (m = 345 ∨ m = 465 ∨ m = 517)
  · exact h₁ m hj
  by_cases hk : ∃ q : ℕ, m = 45 * q ∧ (q = 3 ∨ q = 7 ∨ (IsPrimePow q ∧ q % 4 = 1))
  · obtain ⟨q,rfl,hq⟩ := hk
    exact h₂ q hq
  by_cases hl : ∃ p : ℕ, m = p * 11 ∧ (p = 21 ∨ p = 25 ∨ p = 33 ∨ p = 37 ∨ p = 39 ∨ p = 41 ∨ p = 45)
  · obtain ⟨p,rfl,hp⟩ := hl
    exact h₃ p hp
  exact h₄ m hm ho hn hc hd hs ht hu hy hx ha hb hj hk hl

end OMA.R_arxiv_2203_16439_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1
