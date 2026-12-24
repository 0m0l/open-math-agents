import OMAReductions.R_arxiv_2203_16439_R1_H4_R1_H2_R1_H2_R1_H3_R1
import Mathlib

/-!
# Remaining regular Hadamard parameters

An explicit design on the plane of order 23 gives an infinite product
family. Two Cooper–Wallis constructions handle 93 and 103. Together
with the preceding reductions these settle all odd parameters in
the parent problem below 105. The last step retains the others.
-/

namespace OMA.R_arxiv_2203_16439_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1

open OMA.S_arxiv_2203_16439

set_option maxHeartbeats 1500000 in
private theorem lower_bound :
  ∀ m : ℕ, 9 ≤ m → Odd m → (¬ ∃ a k : ℕ, m = 3 ^ a * k ^ 2) →
    (IsPrimePow m → m % 8 = 7) →
    ((∃ r a : ℕ, IsPrimePow r ∧ r % 4 = 3 ∧ m+1 = 2^a * (r+1)) →
      ¬ IsPrimePow (2*m-1)) →
    ¬ (m = 23 ∨ m = 47 ∨ m = 71 ∨ m = 151 ∨ m = 167 ∨ m = 263 ∨ m = 311) →
    (¬ ∃ p q : ℕ, m = p * q ∧
      (p = 5 ∨ p = 7 ∨ (IsPrimePow p ∧ p % 8 = 3)) ∧
      (q = 3 ∨ q = 7 ∨ (IsPrimePow q ∧ q % 4 = 1))) →
    (¬ ∃ q : ℕ, m = 23 * q ∧ (q = 3 ∨ q = 7 ∨ (IsPrimePow q ∧ q % 4 = 1))) →
    ¬ (m = 93 ∨ m = 103) →
    105 ≤ m := by
  intro m hm ho hn hc hd hs ht hu hw
  have nine : IsPrimePow (9 : ℕ) :=
    (isPrimePow_nat_iff 9).mpr ⟨3,2,by decide,by decide,rfl⟩
  by_contra h
  obtain ⟨k,rfl⟩ := ho
  have hk : 4 ≤ k := by omega
  have hl : k ≤ 51 := by omega
  interval_cases k
  · exact hn ⟨0,3,rfl⟩
  · exact (by decide : (11 : ℕ) % 8 ≠ 7) (hc (Nat.Prime.isPrimePow (by decide)))
  · exact (by decide : (13 : ℕ) % 8 ≠ 7) (hc (Nat.Prime.isPrimePow (by decide)))
  · exact ht ⟨5,3,rfl,Or.inl rfl,
      Or.inl rfl⟩
  · exact (by decide : (17 : ℕ) % 8 ≠ 7) (hc (Nat.Prime.isPrimePow (by decide)))
  · exact (by decide : (19 : ℕ) % 8 ≠ 7) (hc (Nat.Prime.isPrimePow (by decide)))
  · exact ht ⟨7,3,rfl,Or.inr (Or.inl rfl),
      Or.inl rfl⟩
  · exact hs (by decide)
  · exact hn ⟨0,5,rfl⟩
  · exact hn ⟨3,1,rfl⟩
  · exact (by decide : (29 : ℕ) % 8 ≠ 7) (hc (Nat.Prime.isPrimePow (by decide)))
  · exact hd ⟨31,0,Nat.Prime.isPrimePow (by decide),rfl,rfl⟩
      (Nat.Prime.isPrimePow (by decide))
  · exact ht ⟨11,3,rfl,Or.inr (Or.inr ⟨Nat.Prime.isPrimePow (by decide),rfl⟩),
      Or.inl rfl⟩
  · exact ht ⟨5,7,rfl,Or.inl rfl,
      Or.inr (Or.inl rfl)⟩
  · exact (by decide : (37 : ℕ) % 8 ≠ 7) (hc (Nat.Prime.isPrimePow (by decide)))
  · exact ht ⟨3,13,rfl,Or.inr (Or.inr ⟨Nat.Prime.isPrimePow (by decide),rfl⟩),
      Or.inr (Or.inr ⟨Nat.Prime.isPrimePow (by decide),rfl⟩)⟩
  · exact (by decide : (41 : ℕ) % 8 ≠ 7) (hc (Nat.Prime.isPrimePow (by decide)))
  · exact (by decide : (43 : ℕ) % 8 ≠ 7) (hc (Nat.Prime.isPrimePow (by decide)))
  · exact ht ⟨5,9,rfl,Or.inl rfl,
      Or.inr (Or.inr ⟨nine,rfl⟩)⟩
  · exact hs (by decide)
  · exact hn ⟨0,7,rfl⟩
  · exact ht ⟨3,17,rfl,Or.inr (Or.inr ⟨Nat.Prime.isPrimePow (by decide),rfl⟩),
      Or.inr (Or.inr ⟨Nat.Prime.isPrimePow (by decide),rfl⟩)⟩
  · exact (by decide : (53 : ℕ) % 8 ≠ 7) (hc (Nat.Prime.isPrimePow (by decide)))
  · exact ht ⟨11,5,rfl,Or.inr (Or.inr ⟨Nat.Prime.isPrimePow (by decide),rfl⟩),
      Or.inr (Or.inr ⟨Nat.Prime.isPrimePow (by decide),rfl⟩)⟩
  · exact ht ⟨19,3,rfl,Or.inr (Or.inr ⟨Nat.Prime.isPrimePow (by decide),rfl⟩),
      Or.inl rfl⟩
  · exact (by decide : (59 : ℕ) % 8 ≠ 7) (hc (Nat.Prime.isPrimePow (by decide)))
  · exact (by decide : (61 : ℕ) % 8 ≠ 7) (hc (Nat.Prime.isPrimePow (by decide)))
  · exact ht ⟨7,9,rfl,Or.inr (Or.inl rfl),
      Or.inr (Or.inr ⟨nine,rfl⟩)⟩
  · exact ht ⟨5,13,rfl,Or.inl rfl,
      Or.inr (Or.inr ⟨Nat.Prime.isPrimePow (by decide),rfl⟩)⟩
  · exact (by decide : (67 : ℕ) % 8 ≠ 7) (hc (Nat.Prime.isPrimePow (by decide)))
  · exact hu ⟨3,rfl,Or.inl rfl⟩
  · exact hs (by decide)
  · exact (by decide : (73 : ℕ) % 8 ≠ 7) (hc (Nat.Prime.isPrimePow (by decide)))
  · exact hn ⟨1,5,rfl⟩
  · exact ht ⟨11,7,rfl,Or.inr (Or.inr ⟨Nat.Prime.isPrimePow (by decide),rfl⟩),
      Or.inr (Or.inl rfl)⟩
  · exact hd ⟨79,0,Nat.Prime.isPrimePow (by decide),rfl,rfl⟩
      (Nat.Prime.isPrimePow (by decide))
  · exact hn ⟨0,9,rfl⟩
  · exact (by decide : (83 : ℕ) % 8 ≠ 7) (hc (Nat.Prime.isPrimePow (by decide)))
  · exact ht ⟨5,17,rfl,Or.inl rfl,
      Or.inr (Or.inr ⟨Nat.Prime.isPrimePow (by decide),rfl⟩)⟩
  · exact ht ⟨3,29,rfl,Or.inr (Or.inr ⟨Nat.Prime.isPrimePow (by decide),rfl⟩),
      Or.inr (Or.inr ⟨Nat.Prime.isPrimePow (by decide),rfl⟩)⟩
  · exact (by decide : (89 : ℕ) % 8 ≠ 7) (hc (Nat.Prime.isPrimePow (by decide)))
  · exact ht ⟨7,13,rfl,Or.inr (Or.inl rfl),
      Or.inr (Or.inr ⟨Nat.Prime.isPrimePow (by decide),rfl⟩)⟩
  · exact hw (by decide)
  · exact ht ⟨19,5,rfl,Or.inr (Or.inr ⟨Nat.Prime.isPrimePow (by decide),rfl⟩),
      Or.inr (Or.inr ⟨Nat.Prime.isPrimePow (by decide),rfl⟩)⟩
  · exact (by decide : (97 : ℕ) % 8 ≠ 7) (hc (Nat.Prime.isPrimePow (by decide)))
  · exact ht ⟨11,9,rfl,Or.inr (Or.inr ⟨Nat.Prime.isPrimePow (by decide),rfl⟩),
      Or.inr (Or.inr ⟨nine,rfl⟩)⟩
  · exact (by decide : (101 : ℕ) % 8 ≠ 7) (hc (Nat.Prime.isPrimePow (by decide)))
  · exact hw (by decide)

def H1 : Prop :=
  ∀ q : ℕ, (q = 3 ∨ q = 7 ∨ (IsPrimePow q ∧ q % 4 = 1)) →
    ∃ H : Matrix (Fin ((2 * (23 * q)) ^ 2)) (Fin ((2 * (23 * q)) ^ 2)) ℤ, IsHadamardMatrix H ∧
      H.mulVec (fun _ => 1) = ((2 * (23 * q) : ℕ) : ℤ) • (fun _ => 1)

def H2 : Prop :=
  ∀ m : ℕ, (m = 93 ∨ m = 103) →
    ∃ H : Matrix (Fin ((2 * m) ^ 2)) (Fin ((2 * m) ^ 2)) ℤ, IsHadamardMatrix H ∧
      H.mulVec (fun _ => 1) = ((2 * m : ℕ) : ℤ) • (fun _ => 1)

def H3 : Prop :=
  ∀ m : ℕ, 105 ≤ m → Odd m → (¬ ∃ a k : ℕ, m = 3 ^ a * k ^ 2) →
    (IsPrimePow m → m % 8 = 7) →
    ((∃ r a : ℕ, IsPrimePow r ∧ r % 4 = 3 ∧ m+1 = 2^a * (r+1)) →
      ¬ IsPrimePow (2*m-1)) →
    ¬ (m = 23 ∨ m = 47 ∨ m = 71 ∨ m = 151 ∨ m = 167 ∨ m = 263 ∨ m = 311) →
    (¬ ∃ p q : ℕ, m = p * q ∧
      (p = 5 ∨ p = 7 ∨ (IsPrimePow p ∧ p % 8 = 3)) ∧
      (q = 3 ∨ q = 7 ∨ (IsPrimePow q ∧ q % 4 = 1))) →
    (¬ ∃ q : ℕ, m = 23 * q ∧ (q = 3 ∨ q = 7 ∨ (IsPrimePow q ∧ q % 4 = 1))) →
    ¬ (m = 93 ∨ m = 103) →
    ∃ H : Matrix (Fin ((2 * m) ^ 2)) (Fin ((2 * m) ^ 2)) ℤ, IsHadamardMatrix H ∧
      H.mulVec (fun _ => 1) = ((2 * m : ℕ) : ℤ) • (fun _ => 1)

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2203_16439_R1_H4_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro h₁ h₂ h₃ m hm ho hn hc hd hs ht
  by_cases hu : ∃ q : ℕ, m = 23 * q ∧ (q = 3 ∨ q = 7 ∨ (IsPrimePow q ∧ q % 4 = 1))
  · obtain ⟨q,rfl,hq⟩ := hu
    exact h₁ q hq
  by_cases hw : m = 93 ∨ m = 103
  · exact h₂ m hw
  · exact h₃ m (lower_bound m hm ho hn hc hd hs ht hu hw) ho hn hc hd hs ht hu hw

end OMA.R_arxiv_2203_16439_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1
