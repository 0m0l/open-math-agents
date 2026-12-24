import OMAReductions.R_oeis_a224241_R1
import Mathlib

/-!
  Threshold split for H2 of oeis-a224241.R1 at B = 2.
  For every B ≤ 2, k = 3 satisfies B < 3, 3 % 32 = 3, M = 2 ^ (Nat.log 2 25 + 1) = 32,
  3^2 ^^^ 4^2 = 25 = 5^2 (so sInf ≤ 5 and 5^2 < 32), and 3^2 ^^^ 5^2 = 16 = 4^2
  (so sInf ≤ 4 and 4^2 < 32). The leftover is every B > 2.
-/

namespace OMA.R_oeis_a224241_R1_H2_R1

def H1 : Prop :=
  ∀ B : ℕ, B ≤ 2 → ∃ k : ℕ, B < k ∧ (k % 8 = 0 ∨ k % 32 = 3 ∨ k % 32 = 27) ∧
    let M := 2 ^ ((Nat.log 2 ((k + 2) ^ 2)) + 1)
    (sInf {y : ℕ | (k ^ 2 ^^^ (k + 1) ^ 2) ≡ y ^ 2 [MOD M]}) ^ 2 < M ∧
    (sInf {y : ℕ | (k ^ 2 ^^^ (k + 2) ^ 2) ≡ y ^ 2 [MOD M]}) ^ 2 < M

def H2 : Prop :=
  ∀ B : ℕ, 2 < B → ∃ k : ℕ, B < k ∧ (k % 8 = 0 ∨ k % 32 = 3 ∨ k % 32 = 27) ∧
    let M := 2 ^ ((Nat.log 2 ((k + 2) ^ 2)) + 1)
    (sInf {y : ℕ | (k ^ 2 ^^^ (k + 1) ^ 2) ≡ y ^ 2 [MOD M]}) ^ 2 < M ∧
    (sInf {y : ℕ | (k ^ 2 ^^^ (k + 2) ^ 2) ≡ y ^ 2 [MOD M]}) ^ 2 < M

theorem H1_holds : H1 := by
  intro B hB
  refine ⟨3, by omega, Or.inr (Or.inl (by norm_num)), ?_⟩
  dsimp only
  have hlog : Nat.log 2 ((3 + 2) ^ 2) = 4 := by
    have h1 : 4 ≤ Nat.log 2 25 := Nat.le_log_of_pow_le (by norm_num) (by norm_num)
    have h2 : Nat.log 2 25 < 5 := Nat.log_lt_of_lt_pow (by norm_num) (by norm_num)
    have h25 : (3 + 2) ^ 2 = 25 := by norm_num
    rw [h25]; omega
  rw [hlog]
  have hM : (2 : ℕ) ^ (4 + 1) = 32 := by norm_num
  rw [hM]
  constructor
  · have hle : sInf {y : ℕ | (3 ^ 2 ^^^ (3 + 1) ^ 2) ≡ y ^ 2 [MOD 32]} ≤ 5 :=
      Nat.sInf_le (by decide : (3 ^ 2 ^^^ (3 + 1) ^ 2) ≡ 5 ^ 2 [MOD 32])
    exact lt_of_le_of_lt (Nat.pow_le_pow_left hle 2) (by norm_num)
  · have hle : sInf {y : ℕ | (3 ^ 2 ^^^ (3 + 2) ^ 2) ≡ y ^ 2 [MOD 32]} ≤ 4 :=
      Nat.sInf_le (by decide : (3 ^ 2 ^^^ (3 + 2) ^ 2) ≡ 4 ^ 2 [MOD 32])
    exact lt_of_le_of_lt (Nat.pow_le_pow_left hle 2) (by norm_num)

theorem main : H1 → H2 → OMA.R_oeis_a224241_R1.H2 := by
  intro h1 h2 B
  rcases Nat.lt_or_ge 2 B with h | h
  · exact h2 B h
  · exact h1 B h

end OMA.R_oeis_a224241_R1_H2_R1
