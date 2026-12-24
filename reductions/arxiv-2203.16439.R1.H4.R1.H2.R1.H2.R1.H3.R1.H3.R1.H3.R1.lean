import OMAReductions.R_arxiv_2203_16439_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1
import Mathlib

/-!
# Yang product cases and an example at 127

Use ten families obtained by squaring normal sequences, and an
explicit Cooper–Wallis design for 127. After accounting for the
previous reductions the remaining parameters start at 141.
-/

namespace OMA.R_arxiv_2203_16439_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1

open OMA.S_arxiv_2203_16439

set_option maxHeartbeats 1400000 in
private theorem lower_bound :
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
    (¬ ∃ p q : ℕ, m = p * q ∧
      (p = 9 ∨ p = 15 ∨ p = 17 ∨ p = 21 ∨ p = 25 ∨ p = 31 ∨ p = 33 ∨ p = 37 ∨ p = 39 ∨ p = 41) ∧
      (q = 3 ∨ q = 7 ∨ (IsPrimePow q ∧ q % 4 = 1))) →
    m ≠ 127 →
    141 ≤ m := by
  intro m hm ho hn hc _ _ ht hu _ hy hz
  have p27 : IsPrimePow (27 : ℕ) :=
    (isPrimePow_nat_iff 27).mpr ⟨3,3,by decide,by decide,rfl⟩
  have p125 : IsPrimePow (125 : ℕ) :=
    (isPrimePow_nat_iff 125).mpr ⟨5,3,by decide,by decide,rfl⟩
  by_contra h
  obtain ⟨k,rfl⟩ := ho
  have hk : 52 ≤ k := by omega
  have hl : k ≤ 69 := by omega
  interval_cases k
  · exact hy ⟨21,5,rfl,by decide,
      Or.inr (Or.inr ⟨Nat.Prime.isPrimePow (by decide),rfl⟩)⟩
  · exact (by decide : (107 : ℕ) % 8 ≠ 7) (hc (Nat.Prime.isPrimePow (by decide)))
  · exact (by decide : (109 : ℕ) % 8 ≠ 7) (hc (Nat.Prime.isPrimePow (by decide)))
  · exact ht ⟨3,37,rfl,Or.inr (Or.inr ⟨Nat.Prime.isPrimePow (by decide),rfl⟩),
      Or.inr (Or.inr ⟨Nat.Prime.isPrimePow (by decide),rfl⟩)⟩
  · exact (by decide : (113 : ℕ) % 8 ≠ 7) (hc (Nat.Prime.isPrimePow (by decide)))
  · exact hu ⟨5,rfl,Or.inr (Or.inr ⟨Nat.Prime.isPrimePow (by decide),rfl⟩)⟩
  · exact hy ⟨9,13,rfl,by decide,
      Or.inr (Or.inr ⟨Nat.Prime.isPrimePow (by decide),rfl⟩)⟩
  · exact ht ⟨7,17,rfl,Or.inr (Or.inl rfl),
      Or.inr (Or.inr ⟨Nat.Prime.isPrimePow (by decide),rfl⟩)⟩
  · exact hn ⟨0,11,rfl⟩
  · exact ht ⟨3,41,rfl,Or.inr (Or.inr ⟨Nat.Prime.isPrimePow (by decide),rfl⟩),
      Or.inr (Or.inr ⟨Nat.Prime.isPrimePow (by decide),rfl⟩)⟩
  · exact (by decide : (125 : ℕ) % 8 ≠ 7) (hc p125)
  · exact hz rfl
  · exact ht ⟨43,3,rfl,Or.inr (Or.inr ⟨Nat.Prime.isPrimePow (by decide),rfl⟩),
      Or.inl rfl⟩
  · exact (by decide : (131 : ℕ) % 8 ≠ 7) (hc (Nat.Prime.isPrimePow (by decide)))
  · exact ht ⟨19,7,rfl,Or.inr (Or.inr ⟨Nat.Prime.isPrimePow (by decide),rfl⟩),
      Or.inr (Or.inl rfl)⟩
  · exact ht ⟨27,5,rfl,Or.inr (Or.inr ⟨p27,rfl⟩),
      Or.inr (Or.inr ⟨Nat.Prime.isPrimePow (by decide),rfl⟩)⟩
  · exact (by decide : (137 : ℕ) % 8 ≠ 7) (hc (Nat.Prime.isPrimePow (by decide)))
  · exact (by decide : (139 : ℕ) % 8 ≠ 7) (hc (Nat.Prime.isPrimePow (by decide)))

def H1 : Prop :=
  ∀ p q : ℕ, (p = 9 ∨ p = 15 ∨ p = 17 ∨ p = 21 ∨ p = 25 ∨ p = 31 ∨ p = 33 ∨ p = 37 ∨ p = 39 ∨ p = 41) →
    (q = 3 ∨ q = 7 ∨ (IsPrimePow q ∧ q % 4 = 1)) →
    ∃ H : Matrix (Fin ((2 * (p * q)) ^ 2)) (Fin ((2 * (p * q)) ^ 2)) ℤ, IsHadamardMatrix H ∧
      H.mulVec (fun _ => 1) = ((2 * (p * q) : ℕ) : ℤ) • (fun _ => 1)

def H2 : Prop :=
  ∃ H : Matrix (Fin ((2 * 127) ^ 2)) (Fin ((2 * 127) ^ 2)) ℤ, IsHadamardMatrix H ∧
    H.mulVec (fun _ => 1) = ((2 * 127 : ℕ) : ℤ) • (fun _ => 1)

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
    ∃ H : Matrix (Fin ((2 * m) ^ 2)) (Fin ((2 * m) ^ 2)) ℤ, IsHadamardMatrix H ∧
      H.mulVec (fun _ => 1) = ((2 * m : ℕ) : ℤ) • (fun _ => 1)

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2203_16439_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1.H3 := by
  intro h₁ h₂ h₃ m hm ho hn hc hd hs ht hu hw
  by_cases hy : ∃ p q : ℕ, m = p * q ∧
      (p = 9 ∨ p = 15 ∨ p = 17 ∨ p = 21 ∨ p = 25 ∨ p = 31 ∨ p = 33 ∨ p = 37 ∨ p = 39 ∨ p = 41) ∧
      (q = 3 ∨ q = 7 ∨ (IsPrimePow q ∧ q % 4 = 1))
  · obtain ⟨p,q,rfl,hp,hq⟩ := hy
    exact h₁ p q hp hq
  by_cases hz : m = 127
  · subst m
    exact h₂
  · exact h₃ m (lower_bound m hm ho hn hc hd hs ht hu hw hy hz) ho hn hc hd hs ht hu hw hy hz

end OMA.R_arxiv_2203_16439_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1
