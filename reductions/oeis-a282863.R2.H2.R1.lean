import OMAReductions.R_oeis_a282863_R2
import Mathlib

/-
  Every n with 0 < n ≤ 150 satisfying the side condition of claim H2 of oeis-a282863.R2 satisfies it, by explicit witnesses.
  The leftover is every such n > 150.
-/

namespace OMA.R_oeis_a282863_R2_H2_R1

private theorem exists_1 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*1)) : (∃ a b c d : ℕ, 1 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 1 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨0, 0, 0, 1, by norm_num, 0, by norm_num⟩
private theorem exists_2 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*2)) : (∃ a b c d : ℕ, 2 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 2 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨0, 1, 1, 0, by norm_num, 0, by norm_num⟩
private theorem exists_3 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*3)) : (∃ a b c d : ℕ, 3 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 3 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨0, 1, 1, 1, by norm_num, 0, by norm_num⟩
private theorem exists_4 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*4)) : (∃ a b c d : ℕ, 4 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 4 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact absurd (by decide) (hp 2 (by decide))
private theorem exists_5 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*5)) : (∃ a b c d : ℕ, 5 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 5 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨0, 2, 0, 1, by norm_num, 2, by norm_num⟩
private theorem exists_6 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*6)) : (∃ a b c d : ℕ, 6 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 6 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨0, 1, 1, 2, by norm_num, 0, by norm_num⟩
private theorem exists_7 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*7)) : (∃ a b c d : ℕ, 7 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 7 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨1, 1, 1, 2, by norm_num, 6, by norm_num⟩
private theorem exists_8 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*8)) : (∃ a b c d : ℕ, 8 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 8 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact absurd (by decide) (hp 2 (by decide))
private theorem exists_9 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*9)) : (∃ a b c d : ℕ, 9 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 9 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨0, 0, 0, 3, by norm_num, 0, by norm_num⟩
private theorem exists_10 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*10)) : (∃ a b c d : ℕ, 10 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 10 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨0, 3, 1, 0, by norm_num, 2, by norm_num⟩
private theorem exists_11 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*11)) : (∃ a b c d : ℕ, 11 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 11 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨0, 1, 1, 3, by norm_num, 0, by norm_num⟩
private theorem exists_12 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*12)) : (∃ a b c d : ℕ, 12 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 12 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact absurd (by decide) (hp 2 (by decide))
private theorem exists_13 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*13)) : (∃ a b c d : ℕ, 13 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 13 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨0, 2, 0, 3, by norm_num, 2, by norm_num⟩
private theorem exists_14 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*14)) : (∃ a b c d : ℕ, 14 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 14 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨0, 3, 1, 2, by norm_num, 2, by norm_num⟩
private theorem exists_15 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*15)) : (∃ a b c d : ℕ, 15 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 15 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inr ⟨0, 1, 2, 2, by norm_num, 2, by norm_num⟩
private theorem exists_16 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*16)) : (∃ a b c d : ℕ, 16 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 16 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact absurd (by decide) (hp 2 (by decide))
private theorem exists_17 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*17)) : (∃ a b c d : ℕ, 17 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 17 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨0, 2, 2, 3, by norm_num, 0, by norm_num⟩
private theorem exists_18 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*18)) : (∃ a b c d : ℕ, 18 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 18 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨0, 3, 3, 0, by norm_num, 0, by norm_num⟩
private theorem exists_19 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*19)) : (∃ a b c d : ℕ, 19 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 19 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨0, 3, 1, 3, by norm_num, 2, by norm_num⟩
private theorem exists_20 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*20)) : (∃ a b c d : ℕ, 20 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 20 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact absurd (by decide) (hp 2 (by decide))
private theorem exists_21 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*21)) : (∃ a b c d : ℕ, 21 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 21 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨0, 4, 2, 1, by norm_num, 2, by norm_num⟩
private theorem exists_22 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*22)) : (∃ a b c d : ℕ, 22 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 22 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨0, 3, 3, 2, by norm_num, 0, by norm_num⟩
private theorem exists_23 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*23)) : (∃ a b c d : ℕ, 23 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 23 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨1, 3, 3, 2, by norm_num, 6, by norm_num⟩
private theorem exists_24 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*24)) : (∃ a b c d : ℕ, 24 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 24 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact absurd (by decide) (hp 2 (by decide))
private theorem exists_25 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*25)) : (∃ a b c d : ℕ, 25 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 25 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨0, 0, 0, 5, by norm_num, 0, by norm_num⟩
private theorem exists_26 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*26)) : (∃ a b c d : ℕ, 26 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 26 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨0, 3, 1, 4, by norm_num, 2, by norm_num⟩
private theorem exists_27 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*27)) : (∃ a b c d : ℕ, 27 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 27 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨0, 1, 1, 5, by norm_num, 0, by norm_num⟩
private theorem exists_28 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*28)) : (∃ a b c d : ℕ, 28 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 28 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact absurd (by decide) (hp 2 (by decide))
private theorem exists_29 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*29)) : (∃ a b c d : ℕ, 29 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 29 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨0, 2, 0, 5, by norm_num, 2, by norm_num⟩
private theorem exists_30 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*30)) : (∃ a b c d : ℕ, 30 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 30 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨2, 1, 5, 0, by norm_num, 16, by norm_num⟩
private theorem exists_31 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*31)) : (∃ a b c d : ℕ, 31 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 31 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨1, 1, 5, 2, by norm_num, 2, by norm_num⟩
private theorem exists_32 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*32)) : (∃ a b c d : ℕ, 32 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 32 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact absurd (by decide) (hp 2 (by decide))
private theorem exists_33 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*33)) : (∃ a b c d : ℕ, 33 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 33 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨0, 4, 4, 1, by norm_num, 0, by norm_num⟩
private theorem exists_34 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*34)) : (∃ a b c d : ℕ, 34 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 34 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨0, 5, 3, 0, by norm_num, 2, by norm_num⟩
private theorem exists_35 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*35)) : (∃ a b c d : ℕ, 35 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 35 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨0, 3, 1, 5, by norm_num, 2, by norm_num⟩
private theorem exists_36 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*36)) : (∃ a b c d : ℕ, 36 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 36 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact absurd (by decide) (hp 2 (by decide))
private theorem exists_37 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*37)) : (∃ a b c d : ℕ, 37 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 37 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨1, 0, 0, 6, by norm_num, 6, by norm_num⟩
private theorem exists_38 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*38)) : (∃ a b c d : ℕ, 38 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 38 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨0, 1, 1, 6, by norm_num, 0, by norm_num⟩
private theorem exists_39 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*39)) : (∃ a b c d : ℕ, 39 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 39 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨1, 1, 1, 6, by norm_num, 6, by norm_num⟩
private theorem exists_40 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*40)) : (∃ a b c d : ℕ, 40 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 40 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact absurd (by decide) (hp 2 (by decide))
private theorem exists_41 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*41)) : (∃ a b c d : ℕ, 41 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 41 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨0, 4, 4, 3, by norm_num, 0, by norm_num⟩
private theorem exists_42 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*42)) : (∃ a b c d : ℕ, 42 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 42 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨1, 0, 4, 5, by norm_num, 2, by norm_num⟩
private theorem exists_43 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*43)) : (∃ a b c d : ℕ, 43 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 43 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨0, 5, 3, 3, by norm_num, 2, by norm_num⟩
private theorem exists_44 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*44)) : (∃ a b c d : ℕ, 44 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 44 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact absurd (by decide) (hp 2 (by decide))
private theorem exists_45 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*45)) : (∃ a b c d : ℕ, 45 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 45 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨0, 4, 2, 5, by norm_num, 2, by norm_num⟩
private theorem exists_46 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*46)) : (∃ a b c d : ℕ, 46 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 46 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨0, 3, 1, 6, by norm_num, 2, by norm_num⟩
private theorem exists_47 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*47)) : (∃ a b c d : ℕ, 47 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 47 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inr ⟨1, 3, 4, 3, by norm_num, 11, by norm_num⟩
private theorem exists_48 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*48)) : (∃ a b c d : ℕ, 48 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 48 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact absurd (by decide) (hp 2 (by decide))
private theorem exists_49 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*49)) : (∃ a b c d : ℕ, 49 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 49 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨0, 0, 0, 7, by norm_num, 0, by norm_num⟩
private theorem exists_50 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*50)) : (∃ a b c d : ℕ, 50 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 50 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨0, 5, 5, 0, by norm_num, 0, by norm_num⟩
private theorem exists_51 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*51)) : (∃ a b c d : ℕ, 51 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 51 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨0, 1, 1, 7, by norm_num, 0, by norm_num⟩
private theorem exists_52 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*52)) : (∃ a b c d : ℕ, 52 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 52 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact absurd (by decide) (hp 2 (by decide))
private theorem exists_53 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*53)) : (∃ a b c d : ℕ, 53 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 53 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨0, 2, 0, 7, by norm_num, 2, by norm_num⟩
private theorem exists_54 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*54)) : (∃ a b c d : ℕ, 54 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 54 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨0, 5, 5, 2, by norm_num, 0, by norm_num⟩
private theorem exists_55 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*55)) : (∃ a b c d : ℕ, 55 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 55 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨1, 7, 1, 2, by norm_num, 12, by norm_num⟩
private theorem exists_56 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*56)) : (∃ a b c d : ℕ, 56 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 56 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact absurd (by decide) (hp 2 (by decide))
private theorem exists_57 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*57)) : (∃ a b c d : ℕ, 57 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 57 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨0, 2, 2, 7, by norm_num, 0, by norm_num⟩
private theorem exists_58 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*58)) : (∃ a b c d : ℕ, 58 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 58 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨1, 2, 2, 7, by norm_num, 6, by norm_num⟩
private theorem exists_59 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*59)) : (∃ a b c d : ℕ, 59 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 59 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨0, 3, 1, 7, by norm_num, 2, by norm_num⟩
private theorem exists_60 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*60)) : (∃ a b c d : ℕ, 60 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 60 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact absurd (by decide) (hp 2 (by decide))
private theorem exists_61 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*61)) : (∃ a b c d : ℕ, 61 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 61 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨0, 6, 4, 3, by norm_num, 2, by norm_num⟩
private theorem exists_62 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*62)) : (∃ a b c d : ℕ, 62 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 62 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨1, 6, 0, 5, by norm_num, 12, by norm_num⟩
private theorem exists_63 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*63)) : (∃ a b c d : ℕ, 63 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 63 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨1, 1, 5, 6, by norm_num, 2, by norm_num⟩
private theorem exists_64 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*64)) : (∃ a b c d : ℕ, 64 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 64 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact absurd (by decide) (hp 2 (by decide))
private theorem exists_65 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*65)) : (∃ a b c d : ℕ, 65 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 65 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨0, 8, 0, 1, by norm_num, 16, by norm_num⟩
private theorem exists_66 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*66)) : (∃ a b c d : ℕ, 66 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 66 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨0, 1, 1, 8, by norm_num, 0, by norm_num⟩
private theorem exists_67 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*67)) : (∃ a b c d : ℕ, 67 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 67 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨0, 3, 3, 7, by norm_num, 0, by norm_num⟩
private theorem exists_68 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*68)) : (∃ a b c d : ℕ, 68 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 68 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact absurd (by decide) (hp 2 (by decide))
private theorem exists_69 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*69)) : (∃ a b c d : ℕ, 69 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 69 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨0, 4, 2, 7, by norm_num, 2, by norm_num⟩
private theorem exists_70 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*70)) : (∃ a b c d : ℕ, 70 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 70 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨0, 5, 3, 6, by norm_num, 2, by norm_num⟩
private theorem exists_71 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*71)) : (∃ a b c d : ℕ, 71 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 71 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨2, 3, 7, 3, by norm_num, 16, by norm_num⟩
private theorem exists_72 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*72)) : (∃ a b c d : ℕ, 72 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 72 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact absurd (by decide) (hp 2 (by decide))
private theorem exists_73 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*73)) : (∃ a b c d : ℕ, 73 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 73 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨0, 8, 0, 3, by norm_num, 16, by norm_num⟩
private theorem exists_74 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*74)) : (∃ a b c d : ℕ, 74 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 74 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨0, 7, 5, 0, by norm_num, 2, by norm_num⟩
private theorem exists_75 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*75)) : (∃ a b c d : ℕ, 75 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 75 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨0, 7, 5, 1, by norm_num, 2, by norm_num⟩
private theorem exists_76 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*76)) : (∃ a b c d : ℕ, 76 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 76 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact absurd (by decide) (hp 2 (by decide))
private theorem exists_77 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*77)) : (∃ a b c d : ℕ, 77 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 77 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨0, 6, 4, 5, by norm_num, 2, by norm_num⟩
private theorem exists_78 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*78)) : (∃ a b c d : ℕ, 78 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 78 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨0, 7, 5, 2, by norm_num, 2, by norm_num⟩
private theorem exists_79 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*79)) : (∃ a b c d : ℕ, 79 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 79 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨2, 1, 5, 7, by norm_num, 16, by norm_num⟩
private theorem exists_80 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*80)) : (∃ a b c d : ℕ, 80 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 80 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact absurd (by decide) (hp 2 (by decide))
private theorem exists_81 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*81)) : (∃ a b c d : ℕ, 81 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 81 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact absurd (by decide) (hp 3 (by decide))
private theorem exists_82 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*82)) : (∃ a b c d : ℕ, 82 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 82 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨0, 9, 1, 0, by norm_num, 16, by norm_num⟩
private theorem exists_83 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*83)) : (∃ a b c d : ℕ, 83 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 83 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨0, 1, 1, 9, by norm_num, 0, by norm_num⟩
private theorem exists_84 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*84)) : (∃ a b c d : ℕ, 84 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 84 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact absurd (by decide) (hp 2 (by decide))
private theorem exists_85 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*85)) : (∃ a b c d : ℕ, 85 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 85 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨0, 2, 0, 9, by norm_num, 2, by norm_num⟩
private theorem exists_86 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*86)) : (∃ a b c d : ℕ, 86 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 86 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨0, 9, 1, 2, by norm_num, 16, by norm_num⟩
private theorem exists_87 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*87)) : (∃ a b c d : ℕ, 87 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 87 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨1, 7, 1, 6, by norm_num, 12, by norm_num⟩
private theorem exists_88 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*88)) : (∃ a b c d : ℕ, 88 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 88 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact absurd (by decide) (hp 2 (by decide))
private theorem exists_89 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*89)) : (∃ a b c d : ℕ, 89 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 89 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨0, 8, 0, 5, by norm_num, 16, by norm_num⟩
private theorem exists_90 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*90)) : (∃ a b c d : ℕ, 90 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 90 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨0, 7, 5, 4, by norm_num, 2, by norm_num⟩
private theorem exists_91 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*91)) : (∃ a b c d : ℕ, 91 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 91 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨0, 9, 1, 3, by norm_num, 16, by norm_num⟩
private theorem exists_92 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*92)) : (∃ a b c d : ℕ, 92 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 92 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact absurd (by decide) (hp 2 (by decide))
private theorem exists_93 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*93)) : (∃ a b c d : ℕ, 93 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 93 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨2, 2, 6, 7, by norm_num, 16, by norm_num⟩
private theorem exists_94 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*94)) : (∃ a b c d : ℕ, 94 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 94 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨1, 8, 2, 5, by norm_num, 12, by norm_num⟩
private theorem exists_95 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*95)) : (∃ a b c d : ℕ, 95 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 95 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨1, 9, 3, 2, by norm_num, 12, by norm_num⟩
private theorem exists_96 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*96)) : (∃ a b c d : ℕ, 96 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 96 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact absurd (by decide) (hp 2 (by decide))
private theorem exists_97 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*97)) : (∃ a b c d : ℕ, 97 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 97 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨0, 6, 6, 5, by norm_num, 0, by norm_num⟩
private theorem exists_98 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*98)) : (∃ a b c d : ℕ, 98 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 98 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨0, 7, 7, 0, by norm_num, 0, by norm_num⟩
private theorem exists_99 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*99)) : (∃ a b c d : ℕ, 99 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 99 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨0, 7, 7, 1, by norm_num, 0, by norm_num⟩
private theorem exists_100 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*100)) : (∃ a b c d : ℕ, 100 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 100 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact absurd (by decide) (hp 2 (by decide))
private theorem exists_101 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*101)) : (∃ a b c d : ℕ, 101 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 101 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨0, 8, 6, 1, by norm_num, 2, by norm_num⟩
private theorem exists_102 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*102)) : (∃ a b c d : ℕ, 102 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 102 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨0, 1, 1, 10, by norm_num, 0, by norm_num⟩
private theorem exists_103 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*103)) : (∃ a b c d : ℕ, 103 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 103 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨1, 1, 1, 10, by norm_num, 6, by norm_num⟩
private theorem exists_104 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*104)) : (∃ a b c d : ℕ, 104 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 104 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact absurd (by decide) (hp 2 (by decide))
private theorem exists_105 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*105)) : (∃ a b c d : ℕ, 105 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 105 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨0, 10, 2, 1, by norm_num, 16, by norm_num⟩
private theorem exists_106 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*106)) : (∃ a b c d : ℕ, 106 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 106 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨1, 4, 8, 5, by norm_num, 2, by norm_num⟩
private theorem exists_107 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*107)) : (∃ a b c d : ℕ, 107 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 107 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨0, 9, 1, 5, by norm_num, 16, by norm_num⟩
private theorem exists_108 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*108)) : (∃ a b c d : ℕ, 108 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 108 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact absurd (by decide) (hp 2 (by decide))
private theorem exists_109 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*109)) : (∃ a b c d : ℕ, 109 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 109 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨0, 8, 6, 3, by norm_num, 2, by norm_num⟩
private theorem exists_110 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*110)) : (∃ a b c d : ℕ, 110 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 110 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨0, 3, 1, 10, by norm_num, 2, by norm_num⟩
private theorem exists_111 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*111)) : (∃ a b c d : ℕ, 111 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 111 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨1, 5, 9, 2, by norm_num, 2, by norm_num⟩
private theorem exists_112 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*112)) : (∃ a b c d : ℕ, 112 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 112 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact absurd (by decide) (hp 2 (by decide))
private theorem exists_113 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*113)) : (∃ a b c d : ℕ, 113 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 113 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨0, 8, 0, 7, by norm_num, 16, by norm_num⟩
private theorem exists_114 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*114)) : (∃ a b c d : ℕ, 114 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 114 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨0, 7, 7, 4, by norm_num, 0, by norm_num⟩
private theorem exists_115 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*115)) : (∃ a b c d : ℕ, 115 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 115 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨0, 5, 3, 9, by norm_num, 2, by norm_num⟩
private theorem exists_116 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*116)) : (∃ a b c d : ℕ, 116 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 116 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact absurd (by decide) (hp 2 (by decide))
private theorem exists_117 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*117)) : (∃ a b c d : ℕ, 117 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 117 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨1, 0, 4, 10, by norm_num, 2, by norm_num⟩
private theorem exists_118 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*118)) : (∃ a b c d : ℕ, 118 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 118 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨0, 9, 1, 6, by norm_num, 16, by norm_num⟩
private theorem exists_119 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*119)) : (∃ a b c d : ℕ, 119 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 119 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨1, 3, 3, 10, by norm_num, 6, by norm_num⟩
private theorem exists_120 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*120)) : (∃ a b c d : ℕ, 120 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 120 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact absurd (by decide) (hp 2 (by decide))
private theorem exists_121 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*121)) : (∃ a b c d : ℕ, 121 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 121 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨0, 0, 0, 11, by norm_num, 0, by norm_num⟩
private theorem exists_122 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*122)) : (∃ a b c d : ℕ, 122 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 122 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨1, 0, 0, 11, by norm_num, 6, by norm_num⟩
private theorem exists_123 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*123)) : (∃ a b c d : ℕ, 123 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 123 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨0, 1, 1, 11, by norm_num, 0, by norm_num⟩
private theorem exists_124 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*124)) : (∃ a b c d : ℕ, 124 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 124 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact absurd (by decide) (hp 2 (by decide))
private theorem exists_125 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*125)) : (∃ a b c d : ℕ, 125 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 125 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨0, 2, 0, 11, by norm_num, 2, by norm_num⟩
private theorem exists_126 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*126)) : (∃ a b c d : ℕ, 126 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 126 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨1, 10, 4, 3, by norm_num, 12, by norm_num⟩
private theorem exists_127 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*127)) : (∃ a b c d : ℕ, 127 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 127 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨1, 1, 5, 10, by norm_num, 2, by norm_num⟩
private theorem exists_128 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*128)) : (∃ a b c d : ℕ, 128 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 128 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact absurd (by decide) (hp 2 (by decide))
private theorem exists_129 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*129)) : (∃ a b c d : ℕ, 129 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 129 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨0, 8, 8, 1, by norm_num, 0, by norm_num⟩
private theorem exists_130 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*130)) : (∃ a b c d : ℕ, 130 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 130 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨0, 11, 3, 0, by norm_num, 16, by norm_num⟩
private theorem exists_131 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*131)) : (∃ a b c d : ℕ, 131 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 131 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨0, 11, 3, 1, by norm_num, 16, by norm_num⟩
private theorem exists_132 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*132)) : (∃ a b c d : ℕ, 132 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 132 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact absurd (by decide) (hp 2 (by decide))
private theorem exists_133 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*133)) : (∃ a b c d : ℕ, 133 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 133 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨0, 6, 4, 9, by norm_num, 2, by norm_num⟩
private theorem exists_134 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*134)) : (∃ a b c d : ℕ, 134 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 134 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨0, 11, 3, 2, by norm_num, 16, by norm_num⟩
private theorem exists_135 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*135)) : (∃ a b c d : ℕ, 135 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 135 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨1, 7, 7, 6, by norm_num, 6, by norm_num⟩
private theorem exists_136 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*136)) : (∃ a b c d : ℕ, 136 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 136 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact absurd (by decide) (hp 2 (by decide))
private theorem exists_137 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*137)) : (∃ a b c d : ℕ, 137 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 137 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨0, 8, 8, 3, by norm_num, 0, by norm_num⟩
private theorem exists_138 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*138)) : (∃ a b c d : ℕ, 138 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 138 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨0, 7, 5, 8, by norm_num, 2, by norm_num⟩
private theorem exists_139 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*139)) : (∃ a b c d : ℕ, 139 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 139 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨0, 3, 3, 11, by norm_num, 0, by norm_num⟩
private theorem exists_140 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*140)) : (∃ a b c d : ℕ, 140 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 140 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact absurd (by decide) (hp 2 (by decide))
private theorem exists_141 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*141)) : (∃ a b c d : ℕ, 141 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 141 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨0, 4, 2, 11, by norm_num, 2, by norm_num⟩
private theorem exists_142 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*142)) : (∃ a b c d : ℕ, 142 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 142 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨1, 10, 4, 5, by norm_num, 12, by norm_num⟩
private theorem exists_143 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*143)) : (∃ a b c d : ℕ, 143 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 143 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨1, 5, 9, 6, by norm_num, 2, by norm_num⟩
private theorem exists_144 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*144)) : (∃ a b c d : ℕ, 144 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 144 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact absurd (by decide) (hp 2 (by decide))
private theorem exists_145 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*145)) : (∃ a b c d : ℕ, 145 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 145 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨0, 8, 0, 9, by norm_num, 16, by norm_num⟩
private theorem exists_146 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*146)) : (∃ a b c d : ℕ, 146 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 146 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨0, 1, 1, 12, by norm_num, 0, by norm_num⟩
private theorem exists_147 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*147)) : (∃ a b c d : ℕ, 147 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 147 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨0, 7, 7, 7, by norm_num, 0, by norm_num⟩
private theorem exists_148 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*148)) : (∃ a b c d : ℕ, 148 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 148 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact absurd (by decide) (hp 2 (by decide))
private theorem exists_149 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*149)) : (∃ a b c d : ℕ, 149 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 149 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨0, 8, 6, 7, by norm_num, 2, by norm_num⟩
private theorem exists_150 (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*150)) : (∃ a b c d : ℕ, 150 = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, 150 = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) :=
  by exact Or.inl ⟨0, 5, 5, 10, by norm_num, 0, by norm_num⟩
private theorem exists_block_1_20 (n : ℕ) (hlo : 1 ≤ n) (hhi : n ≤ 20) (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*n)) :
    (∃ a b c d : ℕ, n = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, n = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) := by
  interval_cases n
  · exact exists_1 hp
  · exact exists_2 hp
  · exact exists_3 hp
  · exact exists_4 hp
  · exact exists_5 hp
  · exact exists_6 hp
  · exact exists_7 hp
  · exact exists_8 hp
  · exact exists_9 hp
  · exact exists_10 hp
  · exact exists_11 hp
  · exact exists_12 hp
  · exact exists_13 hp
  · exact exists_14 hp
  · exact exists_15 hp
  · exact exists_16 hp
  · exact exists_17 hp
  · exact exists_18 hp
  · exact exists_19 hp
  · exact exists_20 hp
private theorem exists_block_21_40 (n : ℕ) (hlo : 21 ≤ n) (hhi : n ≤ 40) (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*n)) :
    (∃ a b c d : ℕ, n = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, n = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) := by
  interval_cases n
  · exact exists_21 hp
  · exact exists_22 hp
  · exact exists_23 hp
  · exact exists_24 hp
  · exact exists_25 hp
  · exact exists_26 hp
  · exact exists_27 hp
  · exact exists_28 hp
  · exact exists_29 hp
  · exact exists_30 hp
  · exact exists_31 hp
  · exact exists_32 hp
  · exact exists_33 hp
  · exact exists_34 hp
  · exact exists_35 hp
  · exact exists_36 hp
  · exact exists_37 hp
  · exact exists_38 hp
  · exact exists_39 hp
  · exact exists_40 hp
private theorem exists_block_41_60 (n : ℕ) (hlo : 41 ≤ n) (hhi : n ≤ 60) (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*n)) :
    (∃ a b c d : ℕ, n = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, n = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) := by
  interval_cases n
  · exact exists_41 hp
  · exact exists_42 hp
  · exact exists_43 hp
  · exact exists_44 hp
  · exact exists_45 hp
  · exact exists_46 hp
  · exact exists_47 hp
  · exact exists_48 hp
  · exact exists_49 hp
  · exact exists_50 hp
  · exact exists_51 hp
  · exact exists_52 hp
  · exact exists_53 hp
  · exact exists_54 hp
  · exact exists_55 hp
  · exact exists_56 hp
  · exact exists_57 hp
  · exact exists_58 hp
  · exact exists_59 hp
  · exact exists_60 hp
private theorem exists_block_61_80 (n : ℕ) (hlo : 61 ≤ n) (hhi : n ≤ 80) (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*n)) :
    (∃ a b c d : ℕ, n = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, n = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) := by
  interval_cases n
  · exact exists_61 hp
  · exact exists_62 hp
  · exact exists_63 hp
  · exact exists_64 hp
  · exact exists_65 hp
  · exact exists_66 hp
  · exact exists_67 hp
  · exact exists_68 hp
  · exact exists_69 hp
  · exact exists_70 hp
  · exact exists_71 hp
  · exact exists_72 hp
  · exact exists_73 hp
  · exact exists_74 hp
  · exact exists_75 hp
  · exact exists_76 hp
  · exact exists_77 hp
  · exact exists_78 hp
  · exact exists_79 hp
  · exact exists_80 hp
private theorem exists_block_81_100 (n : ℕ) (hlo : 81 ≤ n) (hhi : n ≤ 100) (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*n)) :
    (∃ a b c d : ℕ, n = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, n = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) := by
  interval_cases n
  · exact exists_81 hp
  · exact exists_82 hp
  · exact exists_83 hp
  · exact exists_84 hp
  · exact exists_85 hp
  · exact exists_86 hp
  · exact exists_87 hp
  · exact exists_88 hp
  · exact exists_89 hp
  · exact exists_90 hp
  · exact exists_91 hp
  · exact exists_92 hp
  · exact exists_93 hp
  · exact exists_94 hp
  · exact exists_95 hp
  · exact exists_96 hp
  · exact exists_97 hp
  · exact exists_98 hp
  · exact exists_99 hp
  · exact exists_100 hp
private theorem exists_block_101_120 (n : ℕ) (hlo : 101 ≤ n) (hhi : n ≤ 120) (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*n)) :
    (∃ a b c d : ℕ, n = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, n = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) := by
  interval_cases n
  · exact exists_101 hp
  · exact exists_102 hp
  · exact exists_103 hp
  · exact exists_104 hp
  · exact exists_105 hp
  · exact exists_106 hp
  · exact exists_107 hp
  · exact exists_108 hp
  · exact exists_109 hp
  · exact exists_110 hp
  · exact exists_111 hp
  · exact exists_112 hp
  · exact exists_113 hp
  · exact exists_114 hp
  · exact exists_115 hp
  · exact exists_116 hp
  · exact exists_117 hp
  · exact exists_118 hp
  · exact exists_119 hp
  · exact exists_120 hp
private theorem exists_block_121_140 (n : ℕ) (hlo : 121 ≤ n) (hhi : n ≤ 140) (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*n)) :
    (∃ a b c d : ℕ, n = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, n = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) := by
  interval_cases n
  · exact exists_121 hp
  · exact exists_122 hp
  · exact exists_123 hp
  · exact exists_124 hp
  · exact exists_125 hp
  · exact exists_126 hp
  · exact exists_127 hp
  · exact exists_128 hp
  · exact exists_129 hp
  · exact exists_130 hp
  · exact exists_131 hp
  · exact exists_132 hp
  · exact exists_133 hp
  · exact exists_134 hp
  · exact exists_135 hp
  · exact exists_136 hp
  · exact exists_137 hp
  · exact exists_138 hp
  · exact exists_139 hp
  · exact exists_140 hp
private theorem exists_block_141_150 (n : ℕ) (hlo : 141 ≤ n) (hhi : n ≤ 150) (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*n)) :
    (∃ a b c d : ℕ, n = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, n = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) := by
  interval_cases n
  · exact exists_141 hp
  · exact exists_142 hp
  · exact exists_143 hp
  · exact exists_144 hp
  · exact exists_145 hp
  · exact exists_146 hp
  · exact exists_147 hp
  · exact exists_148 hp
  · exact exists_149 hp
  · exact exists_150 hp

private theorem exists_of_range (n : ℕ) (hn : 0 < n) (hN : n ≤ 150) (hp : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*n)) :
    (∃ a b c d : ℕ, n = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, n = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) := by
  rcases Nat.lt_or_ge n 21 with h21 | h21
  · exact exists_block_1_20 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h21) hp
  rcases Nat.lt_or_ge n 41 with h41 | h41
  · exact exists_block_21_40 n h21 (Nat.lt_succ_iff.mp h41) hp
  rcases Nat.lt_or_ge n 61 with h61 | h61
  · exact exists_block_41_60 n h41 (Nat.lt_succ_iff.mp h61) hp
  rcases Nat.lt_or_ge n 81 with h81 | h81
  · exact exists_block_61_80 n h61 (Nat.lt_succ_iff.mp h81) hp
  rcases Nat.lt_or_ge n 101 with h101 | h101
  · exact exists_block_81_100 n h81 (Nat.lt_succ_iff.mp h101) hp
  rcases Nat.lt_or_ge n 121 with h121 | h121
  · exact exists_block_101_120 n h101 (Nat.lt_succ_iff.mp h121) hp
  rcases Nat.lt_or_ge n 141 with h141 | h141
  · exact exists_block_121_140 n h121 (Nat.lt_succ_iff.mp h141) hp
  exact exists_block_141_150 n h141 hN hp

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 150 → (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*n) → (∃ a b c d : ℕ, n = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, n = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2)

def H2 : Prop :=
  ∀ n : ℕ, 150 < n → (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*n) → (∃ a b c d : ℕ, n = a^2 + b^2 + c^2 + d^2 ∧ ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, n = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧ ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2)

theorem H1_holds : H1 := by
  intro n hn hN hp
  exact exists_of_range n hn hN hp

theorem main : H1 → H2 → OMA.R_oeis_a282863_R2.H2 := by
  intro h1 h2 n hn hp
  rcases Nat.lt_or_ge 150 n with h | h
  · exact h2 n h hp
  · exact h1 n hn h hp

end OMA.R_oeis_a282863_R2_H2_R1
