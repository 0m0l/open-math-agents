import OMAReductions.R_arxiv_2203_16439_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1
import Mathlib

/-!
# Periodic normal triples for regular Hadamard matrices

The first step is a product theorem for any periodic normal triple
of order q² with sums (q,q,0) and disjoint symmetric supports of
the last two entries. The signs on these supports may be asymmetric.
The second step realizes this condition for q = 11. In particular
this handles 209, 253, 341 and 473. The final step retains the
cases outside these products and the preceding families.
-/

namespace OMA.R_arxiv_2203_16439_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1

open OMA.S_arxiv_2203_16439

def H1 : Prop :=
  ∀ p q : ℕ, (p = 23 ∨ p = 31 ∨ (IsPrimePow p ∧ p % 8 = 3)) →
    (∃ (H : Type) (_ : AddCommGroup H) (_ : Fintype H) (_ : DecidableEq H)
        (f g h : H → ℤ), Fintype.card H = q^2 ∧
        (∀ y, f y = 1 ∨ f y = -1) ∧ (∀ y, g y * g y + h y * h y = 1) ∧
        (∀ y, g (-y)*g (-y) = g y*g y) ∧
        (∑ y, f y = (q:ℤ)) ∧ (∑ y, g y = (q:ℤ)) ∧ (∑ y, h y = 0) ∧
        (∀ s, (∑ y, f y * f (y+s)) + (∑ y, g y * g (y+s)) + (∑ y, h y * h (y+s)) =
           if s=0 then 2*(q:ℤ)^2 else 0)) →
    ∃ H : Matrix (Fin ((2 * (p * q)) ^ 2)) (Fin ((2 * (p * q)) ^ 2)) ℤ, IsHadamardMatrix H ∧
      H.mulVec (fun _ => 1) = ((2 * (p * q) : ℕ) : ℤ) • (fun _ => 1)

def H2 : Prop :=
  ∃ (H : Type) (_ : AddCommGroup H) (_ : Fintype H) (_ : DecidableEq H)
    (f g h : H → ℤ), Fintype.card H = 11^2 ∧
    (∀ y, f y = 1 ∨ f y = -1) ∧ (∀ y, g y * g y + h y * h y = 1) ∧
    (∀ y, g (-y)*g (-y) = g y*g y) ∧
    (∑ y, f y = (11:ℤ)) ∧ (∑ y, g y = (11:ℤ)) ∧ (∑ y, h y = 0) ∧
    (∀ s, (∑ y, f y * f (y+s)) + (∑ y, g y * g (y+s)) + (∑ y, h y * h (y+s)) =
       if s=0 then 2*(11:ℤ)^2 else 0)

def H3 : Prop :=
  ∀ m : ℕ, 141 ≤ m → Odd m → (¬ ∃ a k : ℕ, m = 3 ^ a * k ^ 2) →
    (IsPrimePow m → m % 8 = 7) →
    ((∃ r a : ℕ, IsPrimePow r ∧ r % 4 = 3 ∧ m+1 = 2^a * (r+1)) →
      ¬ IsPrimePow (2*m-1)) →
    ¬ (m = 23 ∨ m = 47 ∨ m = 71 ∨ m = 151 ∨ m = 167 ∨ m = 263 ∨ m = 311) →
    (¬ ∃ p q : ℕ, m = p * q ∧
      (p = 5 ∨ p = 7 ∨ (IsPrimePow p ∧ p % 8 = 3)) ∧
      (q = 3 ∨ q = 7 ∨ (IsPrimePow q ∧ q % 4 = 1))) →
    (¬ ∃ q : ℕ, m = 23 * q ∧ (q = 3 ∨ q = 7 ∨ (IsPrimePow q ∧ q % 4 = 1))) →
    ¬ (m = 93 ∨ m = 103) →
    (¬ ∃ p q : ℕ, m = p * q ∧
      (p = 9 ∨ p = 15 ∨ p = 17 ∨ p = 21 ∨ p = 25 ∨ p = 31 ∨ p = 33 ∨ p = 37 ∨ p = 39 ∨ p = 41) ∧
      (q = 3 ∨ q = 7 ∨ (IsPrimePow q ∧ q % 4 = 1))) →
    m ≠ 127 →
    (¬ ∃ p : ℕ, m = p * 11 ∧ (p = 23 ∨ p = 31 ∨ (IsPrimePow p ∧ p % 8 = 3))) →
    ∃ H : Matrix (Fin ((2 * m) ^ 2)) (Fin ((2 * m) ^ 2)) ℤ, IsHadamardMatrix H ∧
      H.mulVec (fun _ => 1) = ((2 * m : ℕ) : ℤ) • (fun _ => 1)

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2203_16439_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1.H3 := by
  intro h₁ h₂ h₃ m hm ho hn hc hd hs ht hu hw hy hz
  by_cases h : ∃ p : ℕ, m = p * 11 ∧ (p = 23 ∨ p = 31 ∨ (IsPrimePow p ∧ p % 8 = 3))
  · obtain ⟨p,rfl,hp⟩ := h
    exact h₁ p 11 hp h₂
  · exact h₃ m hm ho hn hc hd hs ht hu hw hy hz h

end OMA.R_arxiv_2203_16439_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1
