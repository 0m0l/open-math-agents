import OMAReductions.R_arxiv_2203_16439_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1
import Mathlib

/-!
# The parameter 355 and further factors for regular products

We use a Cooper–Wallis construction at 355, near-normal sequences
for the factors 73, 77 and 81 and a four-sign transform for 311.
The final hypothesis retains all remaining parameters.
-/

namespace OMA.R_arxiv_2203_16439_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1
open OMA.S_arxiv_2203_16439

def H1 : Prop :=
    ∃ H : Matrix (Fin ((2 * 355) ^ 2)) (Fin ((2 * 355) ^ 2)) ℤ, IsHadamardMatrix H ∧
      H.mulVec (fun _ => 1) = ((2 * 355 : ℕ) : ℤ) • (fun _ => 1)

def H2 : Prop :=
  ∀ p : ℕ, (p = 73 ∨ p = 77 ∨ p = 81) →
    ∃ (F : Type) (_ : AddCommGroup F) (_ : Fintype F) (_ : DecidableEq F)
      (T : Fin 4 → F → ℤ), Fintype.card F = p^2 ∧
      (∀ x, T 0 x*T 0 x + T 1 x*T 1 x + T 2 x*T 2 x + T 3 x*T 3 x = 1) ∧
      (∀ i, ∑ x, T i x = if i=0 then (p:ℤ) else 0) ∧
      (∀ s, (∑ i, ∑ x, T i x * T i (x+s)) = if s=0 then (p:ℤ)^2 else 0)

def H3 : Prop :=
  ∀ p q : ℕ, (q = 3 ∨ q = 7 ∨ q = 11 ∨ q = 19 ∨ (IsPrimePow q ∧ q % 4 = 1)) →
    (p = 311 ∨ ∃ (F : Type) (_ : AddCommGroup F) (_ : Fintype F) (_ : DecidableEq F)
      (T : Fin 4 → F → ℤ), Fintype.card F = p^2 ∧
      (∀ x, T 0 x*T 0 x + T 1 x*T 1 x + T 2 x*T 2 x + T 3 x*T 3 x = 1) ∧
      (∀ i, ∑ x, T i x = if i=0 then (p:ℤ) else 0) ∧
      (∀ s, (∑ i, ∑ x, T i x * T i (x+s)) = if s=0 then (p:ℤ)^2 else 0)) →
    ∃ H : Matrix (Fin ((2 * (p * q)) ^ 2)) (Fin ((2 * (p * q)) ^ 2)) ℤ, IsHadamardMatrix H ∧
      H.mulVec (fun _ => 1) = ((2 * (p * q) : ℕ) : ℤ) • (fun _ => 1)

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
    (¬ ∃ p q : ℕ, m = p * q ∧ ((p = 29 ∨ p = 49 ∨ p = 53 ∨ p = 57 ∨ p = 61) ∨ (p = 65 ∨ p = 69)) ∧
      (q = 3 ∨ q = 7 ∨ q = 11 ∨ q = 19 ∨ (IsPrimePow q ∧ q % 4 = 1))) →
    m ≠ 355 →
    (¬ ∃ p q : ℕ, m = p * q ∧ (p = 311 ∨ p = 73 ∨ p = 77 ∨ p = 81) ∧
      (q = 3 ∨ q = 7 ∨ q = 11 ∨ q = 19 ∨ (IsPrimePow q ∧ q % 4 = 1))) →
    ∃ H : Matrix (Fin ((2 * m) ^ 2)) (Fin ((2 * m) ^ 2)) ℤ, IsHadamardMatrix H ∧
      H.mulVec (fun _ => 1) = ((2 * m : ℕ) : ℤ) • (fun _ => 1)

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2203_16439_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1.H4 := by
  intro h₁ h₂ h₃ h₄ m hm ho hn hc hd hs ht hu hy hx ha hb hj hk hl h
  by_cases e : m = 355
  · subst m
    exact h₁
  by_cases f : ∃ p q : ℕ, m = p * q ∧ (p = 311 ∨ p = 73 ∨ p = 77 ∨ p = 81) ∧
      (q = 3 ∨ q = 7 ∨ q = 11 ∨ q = 19 ∨ (IsPrimePow q ∧ q % 4 = 1))
  · obtain ⟨p,q,rfl,hp,hq⟩ := f
    exact h₃ p q hq (hp.imp_right (h₂ p))
  exact h₄ m hm ho hn hc hd hs ht hu hy hx ha hb hj hk hl h e f

end OMA.R_arxiv_2203_16439_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1
