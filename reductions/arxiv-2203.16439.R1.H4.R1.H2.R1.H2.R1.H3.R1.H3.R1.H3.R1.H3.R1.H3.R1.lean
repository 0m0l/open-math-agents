import OMAReductions.R_arxiv_2203_16439_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

/-!
# Products at thirteen and nineteen and two Cooper–Wallis examples

One family uses a signed ternary design on the plane of order 13.
The second uses a periodic normal triple on the plane of order 19.
Together they cover 377, 285, 437 and further examples. Explicit
Cooper–Wallis inputs settle 141 and 385. The remaining cases start
at 191 after accounting for the previous reductions.
-/

namespace OMA.R_arxiv_2203_16439_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
open OMA.S_arxiv_2203_16439

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 8192 in
private theorem lower_bound :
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
    ¬ (m = 141 ∨ m = 385) → 191 ≤ m := by
  intro m hm ho hn hc _ hs ht hu _ hy hj
  have p9 : IsPrimePow (9 : ℕ) :=
    (isPrimePow_nat_iff 9).mpr ⟨3,2,by decide,by decide,rfl⟩
  by_contra h
  obtain ⟨k,rfl⟩ := ho
  have hk : 70 ≤ k := by omega
  have hl : k ≤ 94 := by omega
  interval_cases k
  · exact hj (Or.inl rfl)
  · exact ht ⟨11,13,rfl,Or.inr (Or.inr ⟨Nat.Prime.isPrimePow (by decide),rfl⟩),
      Or.inr (Or.inr ⟨Nat.Prime.isPrimePow (by decide),rfl⟩)⟩
  · exact ht ⟨5,29,rfl,Or.inl rfl,
      Or.inr (Or.inr ⟨Nat.Prime.isPrimePow (by decide),rfl⟩)⟩
  · exact hn ⟨1,7,rfl⟩
  · exact (by decide : (149 : ℕ) % 8 ≠ 7) (hc (Nat.Prime.isPrimePow (by decide)))
  · exact hs (by decide)
  · exact hy ⟨9,17,rfl,by decide,
      Or.inr (Or.inr ⟨Nat.Prime.isPrimePow (by decide),rfl⟩)⟩
  · exact hy ⟨31,5,rfl,by decide,
      Or.inr (Or.inr ⟨Nat.Prime.isPrimePow (by decide),rfl⟩)⟩
  · exact (by decide : (157 : ℕ) % 8 ≠ 7) (hc (Nat.Prime.isPrimePow (by decide)))
  · exact ht ⟨3,53,rfl,Or.inr (Or.inr ⟨Nat.Prime.isPrimePow (by decide),rfl⟩),
      Or.inr (Or.inr ⟨Nat.Prime.isPrimePow (by decide),rfl⟩)⟩
  · exact hu ⟨7,rfl,Or.inr (Or.inl rfl)⟩
  · exact (by decide : (163 : ℕ) % 8 ≠ 7) (hc (Nat.Prime.isPrimePow (by decide)))
  · exact hy ⟨33,5,rfl,by decide,
      Or.inr (Or.inr ⟨Nat.Prime.isPrimePow (by decide),rfl⟩)⟩
  · exact hs (by decide)
  · exact hn ⟨0,13,rfl⟩
  · exact ht ⟨19,9,rfl,Or.inr (Or.inr ⟨Nat.Prime.isPrimePow (by decide),rfl⟩),
      Or.inr (Or.inr ⟨p9,rfl⟩)⟩
  · exact (by decide : (173 : ℕ) % 8 ≠ 7) (hc (Nat.Prime.isPrimePow (by decide)))
  · exact hy ⟨25,7,rfl,by decide,
      Or.inr (Or.inl rfl)⟩
  · exact ht ⟨59,3,rfl,Or.inr (Or.inr ⟨Nat.Prime.isPrimePow (by decide),rfl⟩),
      Or.inl rfl⟩
  · exact (by decide : (179 : ℕ) % 8 ≠ 7) (hc (Nat.Prime.isPrimePow (by decide)))
  · exact (by decide : (181 : ℕ) % 8 ≠ 7) (hc (Nat.Prime.isPrimePow (by decide)))
  · exact ht ⟨3,61,rfl,Or.inr (Or.inr ⟨Nat.Prime.isPrimePow (by decide),rfl⟩),
      Or.inr (Or.inr ⟨Nat.Prime.isPrimePow (by decide),rfl⟩)⟩
  · exact ht ⟨5,37,rfl,Or.inl rfl,
      Or.inr (Or.inr ⟨Nat.Prime.isPrimePow (by decide),rfl⟩)⟩
  · exact ht ⟨11,17,rfl,Or.inr (Or.inr ⟨Nat.Prime.isPrimePow (by decide),rfl⟩),
      Or.inr (Or.inr ⟨Nat.Prime.isPrimePow (by decide),rfl⟩)⟩
  · exact hy ⟨21,9,rfl,by decide,
      Or.inr (Or.inr ⟨p9,rfl⟩)⟩

def H1 : Prop :=
  ∀ q : ℕ, (q = 3 ∨ q = 7 ∨ (IsPrimePow q ∧ q % 4 = 1)) →
    ∃ H : Matrix (Fin ((2 * (13 * q)) ^ 2)) (Fin ((2 * (13 * q)) ^ 2)) ℤ, IsHadamardMatrix H ∧
      H.mulVec (fun _ => 1) = ((2 * (13 * q) : ℕ) : ℤ) • (fun _ => 1)

def H2 : Prop :=
  ∀ p : ℕ, (p = 15 ∨ p = 21 ∨ p = 23 ∨ p = 31 ∨ p = 33 ∨ p = 39 ∨ (IsPrimePow p ∧ p % 8 = 3)) →
    ∃ H : Matrix (Fin ((2 * (p * 19)) ^ 2)) (Fin ((2 * (p * 19)) ^ 2)) ℤ, IsHadamardMatrix H ∧
      H.mulVec (fun _ => 1) = ((2 * (p * 19) : ℕ) : ℤ) • (fun _ => 1)

def H3 : Prop :=
  ∀ m : ℕ, (m = 141 ∨ m = 385) →
    ∃ H : Matrix (Fin ((2 * m) ^ 2)) (Fin ((2 * m) ^ 2)) ℤ, IsHadamardMatrix H ∧
      H.mulVec (fun _ => 1) = ((2 * m : ℕ) : ℤ) • (fun _ => 1)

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
    ∃ H : Matrix (Fin ((2 * m) ^ 2)) (Fin ((2 * m) ^ 2)) ℤ, IsHadamardMatrix H ∧
      H.mulVec (fun _ => 1) = ((2 * m : ℕ) : ℤ) • (fun _ => 1)

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2203_16439_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3 := by
  intro h₁ h₂ h₃ h₄ m hm ho hn hc hd hs ht hu hw hy _ hx
  by_cases ha : ∃ q : ℕ, m = 13 * q ∧ (q = 3 ∨ q = 7 ∨ (IsPrimePow q ∧ q % 4 = 1))
  · obtain ⟨q,rfl,hq⟩ := ha
    exact h₁ q hq
  by_cases hb : ∃ p : ℕ, m = p * 19 ∧ (p = 15 ∨ p = 21 ∨ p = 23 ∨ p = 31 ∨ p = 33 ∨ p = 39 ∨ (IsPrimePow p ∧ p % 8 = 3))
  · obtain ⟨p,rfl,hp⟩ := hb
    exact h₂ p hp
  by_cases hj : m = 141 ∨ m = 385
  · exact h₃ m hj
  · apply h₄ m (lower_bound m hm ho hn hc hd hs ht hu hw hy hj) ho hn hc hd _ ht hu hy hx ha hb
    omega

end OMA.R_arxiv_2203_16439_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
