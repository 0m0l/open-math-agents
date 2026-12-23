import OMAReductions.R_arxiv_2203_16439_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

/-!
# Three binary quartic prime families for regular Hadamard matrices

We separate odd primes `p ≡ 7 (mod 8)` represented by any of the three binary
quartic forms:
1. `p = 2 u⁴ + 4 u² v² + v⁴`,
2. `p = 14 u⁴ + 8 u³ v + v⁴`,
3. `2 p = 7 u⁴ + 4 u³ v + 6 u² v² - 4 u v³ + v⁴`.

Every such prime satisfies `p ≡ 7 (mod 16)` and admits an order-8 equivariant
projection-to-Goethals-Seidel family on `𝔽_p²`, covering 20 distinct primes below
10000 (including 631, 727, 919, 2087, 2423, 2503, 4327, 4967, 4999, 6311, 7879,
8087). H2 retains all remaining odd parameters.
-/

namespace OMA.R_arxiv_2203_16439_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1
open OMA.S_arxiv_2203_16439

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p % 8 = 7 →
    (∃ u v : ℤ,
      (p : ℤ) = 2 * u ^ 4 + 4 * u ^ 2 * v ^ 2 + v ^ 4 ∨
      (p : ℤ) = 14 * u ^ 4 + 8 * u ^ 3 * v + v ^ 4 ∨
      2 * (p : ℤ) = 7 * u ^ 4 + 4 * u ^ 3 * v + 6 * u ^ 2 * v ^ 2 - 4 * u * v ^ 3 + v ^ 4) →
    ∃ H : Matrix (Fin ((2 * p) ^ 2)) (Fin ((2 * p) ^ 2)) ℤ, IsHadamardMatrix H ∧
      H.mulVec (fun _ => 1) = ((2 * p : ℕ) : ℤ) • (fun _ => 1)

def H2 : Prop :=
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
    (¬ ∃ p q : ℕ, m = p * q ∧ ((p = 29 ∨ p = 49 ∨ p = 53 ∨ p = 57 ∨ p = 61) ∨ (p = 65 ∨ p = 69)) ∧
      (q = 3 ∨ q = 7 ∨ q = 11 ∨ q = 19 ∨ (IsPrimePow q ∧ q % 4 = 1))) →
    m ≠ 355 →
    (¬ ∃ p q : ℕ, m = p * q ∧ (p = 311 ∨ p = 73 ∨ p = 77 ∨ p = 81) ∧
      (q = 3 ∨ q = 7 ∨ q = 11 ∨ q = 19 ∨ (IsPrimePow q ∧ q % 4 = 1))) →
    m ≠ 235 →
    (m.Prime → ¬ ∃ u v : ℤ,
      (m : ℤ) = 2 * u ^ 4 + 4 * u ^ 2 * v ^ 2 + v ^ 4 ∨
      (m : ℤ) = 14 * u ^ 4 + 8 * u ^ 3 * v + v ^ 4 ∨
      2 * (m : ℤ) = 7 * u ^ 4 + 4 * u ^ 3 * v + 6 * u ^ 2 * v ^ 2 - 4 * u * v ^ 3 + v ^ 4) →
    ∃ H : Matrix (Fin ((2 * m) ^ 2)) (Fin ((2 * m) ^ 2)) ℤ, IsHadamardMatrix H ∧
      H.mulVec (fun _ => 1) = ((2 * m : ℕ) : ℤ) • (fun _ => 1)

theorem main : H1 → H2 → OMA.R_arxiv_2203_16439_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1.H2 := by
  intro h₁ h₂ m hm ho hn hc hd hs ht hu hy hx ha hb hj hk hl h h355 h311 h235
  by_cases hp : m.Prime ∧ ∃ u v : ℤ,
      (m : ℤ) = 2 * u ^ 4 + 4 * u ^ 2 * v ^ 2 + v ^ 4 ∨
      (m : ℤ) = 14 * u ^ 4 + 8 * u ^ 3 * v + v ^ 4 ∨
      2 * (m : ℤ) = 7 * u ^ 4 + 4 * u ^ 3 * v + 6 * u ^ 2 * v ^ 2 - 4 * u * v ^ 3 + v ^ 4
  · exact h₁ m hp.1 (hc hp.1.isPrimePow) hp.2
  · exact h₂ m hm ho hn hc hd hs ht hu hy hx ha hb hj hk hl h h355 h311 h235
      (fun hmp hq => hp ⟨hmp, hq⟩)

end OMA.R_arxiv_2203_16439_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1
