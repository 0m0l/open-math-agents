import OMAReductions.R_oeis_a282863_R2
import Mathlib

/-
  Every n with 0 < n ≤ 150 satisfying the side conditions of claim H1 of oeis-a282863.R2 satisfies it, by explicit witnesses.
  The leftover is every such n > 150.
-/

namespace OMA.R_oeis_a282863_R2_H1_R1

private theorem exists_1 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 1)) (hp2 : ¬ 4 ∣ 1) : ∃ x y z w : ℕ, 1 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨0, 0, 0, 1, by norm_num, 0, by norm_num⟩
private theorem exists_2 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 2)) (hp2 : ¬ 4 ∣ 2) : ∃ x y z w : ℕ, 2 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨0, 1, 1, 0, by norm_num, 0, by norm_num⟩
private theorem exists_3 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 3)) (hp2 : ¬ 4 ∣ 3) : ∃ x y z w : ℕ, 3 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨0, 1, 1, 1, by norm_num, 0, by norm_num⟩
private theorem exists_4 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4)) (hp2 : ¬ 4 ∣ 4) : ∃ x y z w : ℕ, 4 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact absurd (by decide) hp2
private theorem exists_5 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 5)) (hp2 : ¬ 4 ∣ 5) : ∃ x y z w : ℕ, 5 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨1, 0, 2, 0, by norm_num, 4, by norm_num⟩
private theorem exists_6 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 6)) (hp2 : ¬ 4 ∣ 6) : ∃ x y z w : ℕ, 6 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨0, 1, 1, 2, by norm_num, 0, by norm_num⟩
private theorem exists_7 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 7)) (hp2 : ¬ 4 ∣ 7) : ∃ x y z w : ℕ, 7 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨2, 1, 1, 1, by norm_num, 12, by norm_num⟩
private theorem exists_8 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 8)) (hp2 : ¬ 4 ∣ 8) : ∃ x y z w : ℕ, 8 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact absurd (by decide) hp2
private theorem exists_9 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 9)) (hp2 : ¬ 4 ∣ 9) : ∃ x y z w : ℕ, 9 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨0, 0, 0, 3, by norm_num, 0, by norm_num⟩
private theorem exists_10 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 10)) (hp2 : ¬ 4 ∣ 10) : ∃ x y z w : ℕ, 10 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨2, 1, 1, 2, by norm_num, 12, by norm_num⟩
private theorem exists_11 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 11)) (hp2 : ¬ 4 ∣ 11) : ∃ x y z w : ℕ, 11 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨0, 1, 1, 3, by norm_num, 0, by norm_num⟩
private theorem exists_12 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 12)) (hp2 : ¬ 4 ∣ 12) : ∃ x y z w : ℕ, 12 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact absurd (by decide) hp2
private theorem exists_13 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 13)) (hp2 : ¬ 4 ∣ 13) : ∃ x y z w : ℕ, 13 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨2, 0, 0, 3, by norm_num, 12, by norm_num⟩
private theorem exists_14 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 14)) (hp2 : ¬ 4 ∣ 14) : ∃ x y z w : ℕ, 14 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨1, 0, 2, 3, by norm_num, 4, by norm_num⟩
private theorem exists_15 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 15)) (hp2 : ¬ 4 ∣ 15) : ∃ x y z w : ℕ, 15 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨1, 1, 3, 2, by norm_num, 4, by norm_num⟩
private theorem exists_16 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 16)) (hp2 : ¬ 4 ∣ 16) : ∃ x y z w : ℕ, 16 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact absurd (by decide) (hp1 2 (by decide))
private theorem exists_17 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 17)) (hp2 : ¬ 4 ∣ 17) : ∃ x y z w : ℕ, 17 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨0, 4, 0, 1, by norm_num, 4, by norm_num⟩
private theorem exists_18 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 18)) (hp2 : ¬ 4 ∣ 18) : ∃ x y z w : ℕ, 18 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨0, 3, 3, 0, by norm_num, 0, by norm_num⟩
private theorem exists_19 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 19)) (hp2 : ¬ 4 ∣ 19) : ∃ x y z w : ℕ, 19 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨0, 3, 3, 1, by norm_num, 0, by norm_num⟩
private theorem exists_20 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 20)) (hp2 : ¬ 4 ∣ 20) : ∃ x y z w : ℕ, 20 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact absurd (by decide) hp2
private theorem exists_21 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 21)) (hp2 : ¬ 4 ∣ 21) : ∃ x y z w : ℕ, 21 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨1, 0, 2, 4, by norm_num, 4, by norm_num⟩
private theorem exists_22 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 22)) (hp2 : ¬ 4 ∣ 22) : ∃ x y z w : ℕ, 22 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨0, 3, 3, 2, by norm_num, 0, by norm_num⟩
private theorem exists_23 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 23)) (hp2 : ¬ 4 ∣ 23) : ∃ x y z w : ℕ, 23 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨2, 3, 3, 1, by norm_num, 12, by norm_num⟩
private theorem exists_24 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 24)) (hp2 : ¬ 4 ∣ 24) : ∃ x y z w : ℕ, 24 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact absurd (by decide) hp2
private theorem exists_25 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 25)) (hp2 : ¬ 4 ∣ 25) : ∃ x y z w : ℕ, 25 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨0, 0, 0, 5, by norm_num, 0, by norm_num⟩
private theorem exists_26 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 26)) (hp2 : ¬ 4 ∣ 26) : ∃ x y z w : ℕ, 26 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨0, 5, 1, 0, by norm_num, 4, by norm_num⟩
private theorem exists_27 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 27)) (hp2 : ¬ 4 ∣ 27) : ∃ x y z w : ℕ, 27 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨0, 1, 1, 5, by norm_num, 0, by norm_num⟩
private theorem exists_28 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 28)) (hp2 : ¬ 4 ∣ 28) : ∃ x y z w : ℕ, 28 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact absurd (by decide) hp2
private theorem exists_29 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 29)) (hp2 : ¬ 4 ∣ 29) : ∃ x y z w : ℕ, 29 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨2, 0, 0, 5, by norm_num, 12, by norm_num⟩
private theorem exists_30 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 30)) (hp2 : ¬ 4 ∣ 30) : ∃ x y z w : ℕ, 30 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨0, 5, 1, 2, by norm_num, 4, by norm_num⟩
private theorem exists_31 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 31)) (hp2 : ¬ 4 ∣ 31) : ∃ x y z w : ℕ, 31 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨2, 1, 1, 5, by norm_num, 12, by norm_num⟩
private theorem exists_32 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 32)) (hp2 : ¬ 4 ∣ 32) : ∃ x y z w : ℕ, 32 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact absurd (by decide) (hp1 2 (by decide))
private theorem exists_33 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 33)) (hp2 : ¬ 4 ∣ 33) : ∃ x y z w : ℕ, 33 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨0, 4, 4, 1, by norm_num, 0, by norm_num⟩
private theorem exists_34 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 34)) (hp2 : ¬ 4 ∣ 34) : ∃ x y z w : ℕ, 34 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨0, 3, 3, 4, by norm_num, 0, by norm_num⟩
private theorem exists_35 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 35)) (hp2 : ¬ 4 ∣ 35) : ∃ x y z w : ℕ, 35 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨0, 5, 1, 3, by norm_num, 4, by norm_num⟩
private theorem exists_36 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 36)) (hp2 : ¬ 4 ∣ 36) : ∃ x y z w : ℕ, 36 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact absurd (by decide) hp2
private theorem exists_37 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 37)) (hp2 : ¬ 4 ∣ 37) : ∃ x y z w : ℕ, 37 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨1, 2, 4, 4, by norm_num, 4, by norm_num⟩
private theorem exists_38 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 38)) (hp2 : ¬ 4 ∣ 38) : ∃ x y z w : ℕ, 38 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨0, 1, 1, 6, by norm_num, 0, by norm_num⟩
private theorem exists_39 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 39)) (hp2 : ¬ 4 ∣ 39) : ∃ x y z w : ℕ, 39 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨1, 3, 5, 2, by norm_num, 4, by norm_num⟩
private theorem exists_40 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 40)) (hp2 : ¬ 4 ∣ 40) : ∃ x y z w : ℕ, 40 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact absurd (by decide) hp2
private theorem exists_41 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 41)) (hp2 : ¬ 4 ∣ 41) : ∃ x y z w : ℕ, 41 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨0, 4, 0, 5, by norm_num, 4, by norm_num⟩
private theorem exists_42 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 42)) (hp2 : ¬ 4 ∣ 42) : ∃ x y z w : ℕ, 42 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨0, 5, 1, 4, by norm_num, 4, by norm_num⟩
private theorem exists_43 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 43)) (hp2 : ¬ 4 ∣ 43) : ∃ x y z w : ℕ, 43 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨0, 3, 3, 5, by norm_num, 0, by norm_num⟩
private theorem exists_44 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 44)) (hp2 : ¬ 4 ∣ 44) : ∃ x y z w : ℕ, 44 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact absurd (by decide) hp2
private theorem exists_45 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 45)) (hp2 : ¬ 4 ∣ 45) : ∃ x y z w : ℕ, 45 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨2, 4, 4, 3, by norm_num, 12, by norm_num⟩
private theorem exists_46 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 46)) (hp2 : ¬ 4 ∣ 46) : ∃ x y z w : ℕ, 46 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨1, 2, 4, 5, by norm_num, 4, by norm_num⟩
private theorem exists_47 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 47)) (hp2 : ¬ 4 ∣ 47) : ∃ x y z w : ℕ, 47 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨1, 1, 3, 6, by norm_num, 4, by norm_num⟩
private theorem exists_48 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 48)) (hp2 : ¬ 4 ∣ 48) : ∃ x y z w : ℕ, 48 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact absurd (by decide) (hp1 2 (by decide))
private theorem exists_49 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 49)) (hp2 : ¬ 4 ∣ 49) : ∃ x y z w : ℕ, 49 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨0, 0, 0, 7, by norm_num, 0, by norm_num⟩
private theorem exists_50 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 50)) (hp2 : ¬ 4 ∣ 50) : ∃ x y z w : ℕ, 50 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨0, 5, 5, 0, by norm_num, 0, by norm_num⟩
private theorem exists_51 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 51)) (hp2 : ¬ 4 ∣ 51) : ∃ x y z w : ℕ, 51 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨0, 1, 1, 7, by norm_num, 0, by norm_num⟩
private theorem exists_52 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 52)) (hp2 : ¬ 4 ∣ 52) : ∃ x y z w : ℕ, 52 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact absurd (by decide) hp2
private theorem exists_53 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 53)) (hp2 : ¬ 4 ∣ 53) : ∃ x y z w : ℕ, 53 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨1, 4, 6, 0, by norm_num, 4, by norm_num⟩
private theorem exists_54 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 54)) (hp2 : ¬ 4 ∣ 54) : ∃ x y z w : ℕ, 54 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨0, 5, 5, 2, by norm_num, 0, by norm_num⟩
private theorem exists_55 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 55)) (hp2 : ¬ 4 ∣ 55) : ∃ x y z w : ℕ, 55 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨2, 1, 1, 7, by norm_num, 12, by norm_num⟩
private theorem exists_56 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 56)) (hp2 : ¬ 4 ∣ 56) : ∃ x y z w : ℕ, 56 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact absurd (by decide) hp2
private theorem exists_57 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 57)) (hp2 : ¬ 4 ∣ 57) : ∃ x y z w : ℕ, 57 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨0, 2, 2, 7, by norm_num, 0, by norm_num⟩
private theorem exists_58 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 58)) (hp2 : ¬ 4 ∣ 58) : ∃ x y z w : ℕ, 58 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨0, 7, 3, 0, by norm_num, 4, by norm_num⟩
private theorem exists_59 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 59)) (hp2 : ¬ 4 ∣ 59) : ∃ x y z w : ℕ, 59 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨0, 7, 3, 1, by norm_num, 4, by norm_num⟩
private theorem exists_60 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 60)) (hp2 : ¬ 4 ∣ 60) : ∃ x y z w : ℕ, 60 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact absurd (by decide) hp2
private theorem exists_61 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 61)) (hp2 : ¬ 4 ∣ 61) : ∃ x y z w : ℕ, 61 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨2, 2, 2, 7, by norm_num, 12, by norm_num⟩
private theorem exists_62 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 62)) (hp2 : ¬ 4 ∣ 62) : ∃ x y z w : ℕ, 62 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨0, 5, 1, 6, by norm_num, 4, by norm_num⟩
private theorem exists_63 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 63)) (hp2 : ¬ 4 ∣ 63) : ∃ x y z w : ℕ, 63 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨2, 5, 5, 3, by norm_num, 12, by norm_num⟩
private theorem exists_64 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 64)) (hp2 : ¬ 4 ∣ 64) : ∃ x y z w : ℕ, 64 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact absurd (by decide) (hp1 2 (by decide))
private theorem exists_65 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 65)) (hp2 : ¬ 4 ∣ 65) : ∃ x y z w : ℕ, 65 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨0, 4, 0, 7, by norm_num, 4, by norm_num⟩
private theorem exists_66 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 66)) (hp2 : ¬ 4 ∣ 66) : ∃ x y z w : ℕ, 66 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨0, 1, 1, 8, by norm_num, 0, by norm_num⟩
private theorem exists_67 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 67)) (hp2 : ¬ 4 ∣ 67) : ∃ x y z w : ℕ, 67 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨0, 7, 3, 3, by norm_num, 4, by norm_num⟩
private theorem exists_68 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 68)) (hp2 : ¬ 4 ∣ 68) : ∃ x y z w : ℕ, 68 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact absurd (by decide) hp2
private theorem exists_69 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 69)) (hp2 : ¬ 4 ∣ 69) : ∃ x y z w : ℕ, 69 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨1, 0, 2, 8, by norm_num, 4, by norm_num⟩
private theorem exists_70 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 70)) (hp2 : ¬ 4 ∣ 70) : ∃ x y z w : ℕ, 70 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨1, 2, 4, 7, by norm_num, 4, by norm_num⟩
private theorem exists_71 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 71)) (hp2 : ¬ 4 ∣ 71) : ∃ x y z w : ℕ, 71 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨1, 3, 5, 6, by norm_num, 4, by norm_num⟩
private theorem exists_72 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 72)) (hp2 : ¬ 4 ∣ 72) : ∃ x y z w : ℕ, 72 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact absurd (by decide) hp2
private theorem exists_73 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 73)) (hp2 : ¬ 4 ∣ 73) : ∃ x y z w : ℕ, 73 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨0, 6, 6, 1, by norm_num, 0, by norm_num⟩
private theorem exists_74 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 74)) (hp2 : ¬ 4 ∣ 74) : ∃ x y z w : ℕ, 74 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨0, 7, 3, 4, by norm_num, 4, by norm_num⟩
private theorem exists_75 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 75)) (hp2 : ¬ 4 ∣ 75) : ∃ x y z w : ℕ, 75 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨0, 5, 1, 7, by norm_num, 4, by norm_num⟩
private theorem exists_76 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 76)) (hp2 : ¬ 4 ∣ 76) : ∃ x y z w : ℕ, 76 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact absurd (by decide) hp2
private theorem exists_77 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 77)) (hp2 : ¬ 4 ∣ 77) : ∃ x y z w : ℕ, 77 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨2, 0, 8, 3, by norm_num, 4, by norm_num⟩
private theorem exists_78 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 78)) (hp2 : ¬ 4 ∣ 78) : ∃ x y z w : ℕ, 78 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨1, 4, 6, 5, by norm_num, 4, by norm_num⟩
private theorem exists_79 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 79)) (hp2 : ¬ 4 ∣ 79) : ∃ x y z w : ℕ, 79 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨1, 5, 7, 2, by norm_num, 4, by norm_num⟩
private theorem exists_80 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 80)) (hp2 : ¬ 4 ∣ 80) : ∃ x y z w : ℕ, 80 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact absurd (by decide) (hp1 2 (by decide))
private theorem exists_81 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 81)) (hp2 : ¬ 4 ∣ 81) : ∃ x y z w : ℕ, 81 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact absurd (by decide) (hp1 3 (by decide))
private theorem exists_82 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 82)) (hp2 : ¬ 4 ∣ 82) : ∃ x y z w : ℕ, 82 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨0, 3, 3, 8, by norm_num, 0, by norm_num⟩
private theorem exists_83 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 83)) (hp2 : ¬ 4 ∣ 83) : ∃ x y z w : ℕ, 83 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨0, 1, 1, 9, by norm_num, 0, by norm_num⟩
private theorem exists_84 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 84)) (hp2 : ¬ 4 ∣ 84) : ∃ x y z w : ℕ, 84 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact absurd (by decide) hp2
private theorem exists_85 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 85)) (hp2 : ¬ 4 ∣ 85) : ∃ x y z w : ℕ, 85 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨1, 2, 4, 8, by norm_num, 4, by norm_num⟩
private theorem exists_86 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 86)) (hp2 : ¬ 4 ∣ 86) : ∃ x y z w : ℕ, 86 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨0, 5, 5, 6, by norm_num, 0, by norm_num⟩
private theorem exists_87 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 87)) (hp2 : ¬ 4 ∣ 87) : ∃ x y z w : ℕ, 87 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨2, 1, 9, 1, by norm_num, 4, by norm_num⟩
private theorem exists_88 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 88)) (hp2 : ¬ 4 ∣ 88) : ∃ x y z w : ℕ, 88 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact absurd (by decide) hp2
private theorem exists_89 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 89)) (hp2 : ¬ 4 ∣ 89) : ∃ x y z w : ℕ, 89 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨0, 2, 2, 9, by norm_num, 0, by norm_num⟩
private theorem exists_90 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 90)) (hp2 : ¬ 4 ∣ 90) : ∃ x y z w : ℕ, 90 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨0, 5, 1, 8, by norm_num, 4, by norm_num⟩
private theorem exists_91 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 91)) (hp2 : ¬ 4 ∣ 91) : ∃ x y z w : ℕ, 91 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨1, 5, 7, 4, by norm_num, 4, by norm_num⟩
private theorem exists_92 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 92)) (hp2 : ¬ 4 ∣ 92) : ∃ x y z w : ℕ, 92 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact absurd (by decide) hp2
private theorem exists_93 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 93)) (hp2 : ¬ 4 ∣ 93) : ∃ x y z w : ℕ, 93 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨2, 0, 8, 5, by norm_num, 4, by norm_num⟩
private theorem exists_94 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 94)) (hp2 : ¬ 4 ∣ 94) : ∃ x y z w : ℕ, 94 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨0, 7, 3, 6, by norm_num, 4, by norm_num⟩
private theorem exists_95 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 95)) (hp2 : ¬ 4 ∣ 95) : ∃ x y z w : ℕ, 95 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨2, 1, 9, 3, by norm_num, 4, by norm_num⟩
private theorem exists_96 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 96)) (hp2 : ¬ 4 ∣ 96) : ∃ x y z w : ℕ, 96 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact absurd (by decide) (hp1 2 (by decide))
private theorem exists_97 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 97)) (hp2 : ¬ 4 ∣ 97) : ∃ x y z w : ℕ, 97 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨0, 4, 0, 9, by norm_num, 4, by norm_num⟩
private theorem exists_98 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 98)) (hp2 : ¬ 4 ∣ 98) : ∃ x y z w : ℕ, 98 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨0, 7, 7, 0, by norm_num, 0, by norm_num⟩
private theorem exists_99 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 99)) (hp2 : ¬ 4 ∣ 99) : ∃ x y z w : ℕ, 99 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨0, 7, 7, 1, by norm_num, 0, by norm_num⟩
private theorem exists_100 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 100)) (hp2 : ¬ 4 ∣ 100) : ∃ x y z w : ℕ, 100 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact absurd (by decide) hp2
private theorem exists_101 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 101)) (hp2 : ¬ 4 ∣ 101) : ∃ x y z w : ℕ, 101 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨1, 6, 8, 0, by norm_num, 4, by norm_num⟩
private theorem exists_102 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 102)) (hp2 : ¬ 4 ∣ 102) : ∃ x y z w : ℕ, 102 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨0, 1, 1, 10, by norm_num, 0, by norm_num⟩
private theorem exists_103 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 103)) (hp2 : ¬ 4 ∣ 103) : ∃ x y z w : ℕ, 103 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨2, 7, 7, 1, by norm_num, 12, by norm_num⟩
private theorem exists_104 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 104)) (hp2 : ¬ 4 ∣ 104) : ∃ x y z w : ℕ, 104 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact absurd (by decide) hp2
private theorem exists_105 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 105)) (hp2 : ¬ 4 ∣ 105) : ∃ x y z w : ℕ, 105 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨0, 8, 4, 5, by norm_num, 4, by norm_num⟩
private theorem exists_106 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 106)) (hp2 : ¬ 4 ∣ 106) : ∃ x y z w : ℕ, 106 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨0, 9, 5, 0, by norm_num, 4, by norm_num⟩
private theorem exists_107 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 107)) (hp2 : ¬ 4 ∣ 107) : ∃ x y z w : ℕ, 107 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨0, 9, 5, 1, by norm_num, 4, by norm_num⟩
private theorem exists_108 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 108)) (hp2 : ¬ 4 ∣ 108) : ∃ x y z w : ℕ, 108 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact absurd (by decide) hp2
private theorem exists_109 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 109)) (hp2 : ¬ 4 ∣ 109) : ∃ x y z w : ℕ, 109 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨2, 2, 10, 1, by norm_num, 4, by norm_num⟩
private theorem exists_110 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 110)) (hp2 : ¬ 4 ∣ 110) : ∃ x y z w : ℕ, 110 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨0, 9, 5, 2, by norm_num, 4, by norm_num⟩
private theorem exists_111 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 111)) (hp2 : ¬ 4 ∣ 111) : ∃ x y z w : ℕ, 111 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨1, 1, 3, 10, by norm_num, 4, by norm_num⟩
private theorem exists_112 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 112)) (hp2 : ¬ 4 ∣ 112) : ∃ x y z w : ℕ, 112 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact absurd (by decide) (hp1 2 (by decide))
private theorem exists_113 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 113)) (hp2 : ¬ 4 ∣ 113) : ∃ x y z w : ℕ, 113 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨0, 4, 4, 9, by norm_num, 0, by norm_num⟩
private theorem exists_114 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 114)) (hp2 : ¬ 4 ∣ 114) : ∃ x y z w : ℕ, 114 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨0, 7, 7, 4, by norm_num, 0, by norm_num⟩
private theorem exists_115 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 115)) (hp2 : ¬ 4 ∣ 115) : ∃ x y z w : ℕ, 115 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨0, 9, 5, 3, by norm_num, 4, by norm_num⟩
private theorem exists_116 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 116)) (hp2 : ¬ 4 ∣ 116) : ∃ x y z w : ℕ, 116 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact absurd (by decide) hp2
private theorem exists_117 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 117)) (hp2 : ¬ 4 ∣ 117) : ∃ x y z w : ℕ, 117 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨1, 4, 6, 8, by norm_num, 4, by norm_num⟩
private theorem exists_118 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 118)) (hp2 : ¬ 4 ∣ 118) : ∃ x y z w : ℕ, 118 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨0, 3, 3, 10, by norm_num, 0, by norm_num⟩
private theorem exists_119 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 119)) (hp2 : ¬ 4 ∣ 119) : ∃ x y z w : ℕ, 119 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨3, 1, 3, 10, by norm_num, 22, by norm_num⟩
private theorem exists_120 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 120)) (hp2 : ¬ 4 ∣ 120) : ∃ x y z w : ℕ, 120 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact absurd (by decide) hp2
private theorem exists_121 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 121)) (hp2 : ¬ 4 ∣ 121) : ∃ x y z w : ℕ, 121 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨0, 0, 0, 11, by norm_num, 0, by norm_num⟩
private theorem exists_122 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 122)) (hp2 : ¬ 4 ∣ 122) : ∃ x y z w : ℕ, 122 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨0, 7, 3, 8, by norm_num, 4, by norm_num⟩
private theorem exists_123 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 123)) (hp2 : ¬ 4 ∣ 123) : ∃ x y z w : ℕ, 123 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨0, 1, 1, 11, by norm_num, 0, by norm_num⟩
private theorem exists_124 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 124)) (hp2 : ¬ 4 ∣ 124) : ∃ x y z w : ℕ, 124 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact absurd (by decide) hp2
private theorem exists_125 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 125)) (hp2 : ¬ 4 ∣ 125) : ∃ x y z w : ℕ, 125 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨2, 0, 0, 11, by norm_num, 12, by norm_num⟩
private theorem exists_126 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 126)) (hp2 : ¬ 4 ∣ 126) : ∃ x y z w : ℕ, 126 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨0, 5, 1, 10, by norm_num, 4, by norm_num⟩
private theorem exists_127 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 127)) (hp2 : ¬ 4 ∣ 127) : ∃ x y z w : ℕ, 127 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨2, 1, 1, 11, by norm_num, 12, by norm_num⟩
private theorem exists_128 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 128)) (hp2 : ¬ 4 ∣ 128) : ∃ x y z w : ℕ, 128 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact absurd (by decide) (hp1 2 (by decide))
private theorem exists_129 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 129)) (hp2 : ¬ 4 ∣ 129) : ∃ x y z w : ℕ, 129 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨0, 8, 8, 1, by norm_num, 0, by norm_num⟩
private theorem exists_130 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 130)) (hp2 : ¬ 4 ∣ 130) : ∃ x y z w : ℕ, 130 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨8, 1, 1, 8, by norm_num, 96, by norm_num⟩
private theorem exists_131 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 131)) (hp2 : ¬ 4 ∣ 131) : ∃ x y z w : ℕ, 131 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨0, 9, 5, 5, by norm_num, 4, by norm_num⟩
private theorem exists_132 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 132)) (hp2 : ¬ 4 ∣ 132) : ∃ x y z w : ℕ, 132 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact absurd (by decide) hp2
private theorem exists_133 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 133)) (hp2 : ¬ 4 ∣ 133) : ∃ x y z w : ℕ, 133 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨2, 8, 8, 1, by norm_num, 12, by norm_num⟩
private theorem exists_134 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 134)) (hp2 : ¬ 4 ∣ 134) : ∃ x y z w : ℕ, 134 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨0, 7, 7, 6, by norm_num, 0, by norm_num⟩
private theorem exists_135 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 135)) (hp2 : ¬ 4 ∣ 135) : ∃ x y z w : ℕ, 135 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨1, 7, 9, 2, by norm_num, 4, by norm_num⟩
private theorem exists_136 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 136)) (hp2 : ¬ 4 ∣ 136) : ∃ x y z w : ℕ, 136 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact absurd (by decide) hp2
private theorem exists_137 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 137)) (hp2 : ¬ 4 ∣ 137) : ∃ x y z w : ℕ, 137 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨0, 4, 0, 11, by norm_num, 4, by norm_num⟩
private theorem exists_138 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 138)) (hp2 : ¬ 4 ∣ 138) : ∃ x y z w : ℕ, 138 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨2, 3, 11, 2, by norm_num, 4, by norm_num⟩
private theorem exists_139 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 139)) (hp2 : ¬ 4 ∣ 139) : ∃ x y z w : ℕ, 139 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨0, 3, 3, 11, by norm_num, 0, by norm_num⟩
private theorem exists_140 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 140)) (hp2 : ¬ 4 ∣ 140) : ∃ x y z w : ℕ, 140 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact absurd (by decide) hp2
private theorem exists_141 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 141)) (hp2 : ¬ 4 ∣ 141) : ∃ x y z w : ℕ, 141 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨2, 8, 8, 3, by norm_num, 12, by norm_num⟩
private theorem exists_142 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 142)) (hp2 : ¬ 4 ∣ 142) : ∃ x y z w : ℕ, 142 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨0, 9, 5, 6, by norm_num, 4, by norm_num⟩
private theorem exists_143 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 143)) (hp2 : ¬ 4 ∣ 143) : ∃ x y z w : ℕ, 143 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨2, 3, 11, 3, by norm_num, 4, by norm_num⟩
private theorem exists_144 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 144)) (hp2 : ¬ 4 ∣ 144) : ∃ x y z w : ℕ, 144 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact absurd (by decide) (hp1 2 (by decide))
private theorem exists_145 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 145)) (hp2 : ¬ 4 ∣ 145) : ∃ x y z w : ℕ, 145 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨0, 10, 6, 3, by norm_num, 4, by norm_num⟩
private theorem exists_146 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 146)) (hp2 : ¬ 4 ∣ 146) : ∃ x y z w : ℕ, 146 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨0, 1, 1, 12, by norm_num, 0, by norm_num⟩
private theorem exists_147 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 147)) (hp2 : ¬ 4 ∣ 147) : ∃ x y z w : ℕ, 147 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨0, 5, 1, 11, by norm_num, 4, by norm_num⟩
private theorem exists_148 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 148)) (hp2 : ¬ 4 ∣ 148) : ∃ x y z w : ℕ, 148 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact absurd (by decide) hp2
private theorem exists_149 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 149)) (hp2 : ¬ 4 ∣ 149) : ∃ x y z w : ℕ, 149 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨1, 0, 2, 12, by norm_num, 4, by norm_num⟩
private theorem exists_150 (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 150)) (hp2 : ¬ 4 ∣ 150) : ∃ x y z w : ℕ, 150 = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 :=
  by exact ⟨0, 5, 5, 10, by norm_num, 0, by norm_num⟩
private theorem exists_block_1_20 (n : ℕ) (hlo : 1 ≤ n) (hhi : n ≤ 20) (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ n)) (hp2 : ¬ 4 ∣ n) :
    ∃ x y z w : ℕ, n = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 := by
  interval_cases n
  · exact exists_1 hp1 hp2
  · exact exists_2 hp1 hp2
  · exact exists_3 hp1 hp2
  · exact exists_4 hp1 hp2
  · exact exists_5 hp1 hp2
  · exact exists_6 hp1 hp2
  · exact exists_7 hp1 hp2
  · exact exists_8 hp1 hp2
  · exact exists_9 hp1 hp2
  · exact exists_10 hp1 hp2
  · exact exists_11 hp1 hp2
  · exact exists_12 hp1 hp2
  · exact exists_13 hp1 hp2
  · exact exists_14 hp1 hp2
  · exact exists_15 hp1 hp2
  · exact exists_16 hp1 hp2
  · exact exists_17 hp1 hp2
  · exact exists_18 hp1 hp2
  · exact exists_19 hp1 hp2
  · exact exists_20 hp1 hp2
private theorem exists_block_21_40 (n : ℕ) (hlo : 21 ≤ n) (hhi : n ≤ 40) (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ n)) (hp2 : ¬ 4 ∣ n) :
    ∃ x y z w : ℕ, n = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 := by
  interval_cases n
  · exact exists_21 hp1 hp2
  · exact exists_22 hp1 hp2
  · exact exists_23 hp1 hp2
  · exact exists_24 hp1 hp2
  · exact exists_25 hp1 hp2
  · exact exists_26 hp1 hp2
  · exact exists_27 hp1 hp2
  · exact exists_28 hp1 hp2
  · exact exists_29 hp1 hp2
  · exact exists_30 hp1 hp2
  · exact exists_31 hp1 hp2
  · exact exists_32 hp1 hp2
  · exact exists_33 hp1 hp2
  · exact exists_34 hp1 hp2
  · exact exists_35 hp1 hp2
  · exact exists_36 hp1 hp2
  · exact exists_37 hp1 hp2
  · exact exists_38 hp1 hp2
  · exact exists_39 hp1 hp2
  · exact exists_40 hp1 hp2
private theorem exists_block_41_60 (n : ℕ) (hlo : 41 ≤ n) (hhi : n ≤ 60) (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ n)) (hp2 : ¬ 4 ∣ n) :
    ∃ x y z w : ℕ, n = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 := by
  interval_cases n
  · exact exists_41 hp1 hp2
  · exact exists_42 hp1 hp2
  · exact exists_43 hp1 hp2
  · exact exists_44 hp1 hp2
  · exact exists_45 hp1 hp2
  · exact exists_46 hp1 hp2
  · exact exists_47 hp1 hp2
  · exact exists_48 hp1 hp2
  · exact exists_49 hp1 hp2
  · exact exists_50 hp1 hp2
  · exact exists_51 hp1 hp2
  · exact exists_52 hp1 hp2
  · exact exists_53 hp1 hp2
  · exact exists_54 hp1 hp2
  · exact exists_55 hp1 hp2
  · exact exists_56 hp1 hp2
  · exact exists_57 hp1 hp2
  · exact exists_58 hp1 hp2
  · exact exists_59 hp1 hp2
  · exact exists_60 hp1 hp2
private theorem exists_block_61_80 (n : ℕ) (hlo : 61 ≤ n) (hhi : n ≤ 80) (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ n)) (hp2 : ¬ 4 ∣ n) :
    ∃ x y z w : ℕ, n = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 := by
  interval_cases n
  · exact exists_61 hp1 hp2
  · exact exists_62 hp1 hp2
  · exact exists_63 hp1 hp2
  · exact exists_64 hp1 hp2
  · exact exists_65 hp1 hp2
  · exact exists_66 hp1 hp2
  · exact exists_67 hp1 hp2
  · exact exists_68 hp1 hp2
  · exact exists_69 hp1 hp2
  · exact exists_70 hp1 hp2
  · exact exists_71 hp1 hp2
  · exact exists_72 hp1 hp2
  · exact exists_73 hp1 hp2
  · exact exists_74 hp1 hp2
  · exact exists_75 hp1 hp2
  · exact exists_76 hp1 hp2
  · exact exists_77 hp1 hp2
  · exact exists_78 hp1 hp2
  · exact exists_79 hp1 hp2
  · exact exists_80 hp1 hp2
private theorem exists_block_81_100 (n : ℕ) (hlo : 81 ≤ n) (hhi : n ≤ 100) (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ n)) (hp2 : ¬ 4 ∣ n) :
    ∃ x y z w : ℕ, n = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 := by
  interval_cases n
  · exact exists_81 hp1 hp2
  · exact exists_82 hp1 hp2
  · exact exists_83 hp1 hp2
  · exact exists_84 hp1 hp2
  · exact exists_85 hp1 hp2
  · exact exists_86 hp1 hp2
  · exact exists_87 hp1 hp2
  · exact exists_88 hp1 hp2
  · exact exists_89 hp1 hp2
  · exact exists_90 hp1 hp2
  · exact exists_91 hp1 hp2
  · exact exists_92 hp1 hp2
  · exact exists_93 hp1 hp2
  · exact exists_94 hp1 hp2
  · exact exists_95 hp1 hp2
  · exact exists_96 hp1 hp2
  · exact exists_97 hp1 hp2
  · exact exists_98 hp1 hp2
  · exact exists_99 hp1 hp2
  · exact exists_100 hp1 hp2
private theorem exists_block_101_120 (n : ℕ) (hlo : 101 ≤ n) (hhi : n ≤ 120) (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ n)) (hp2 : ¬ 4 ∣ n) :
    ∃ x y z w : ℕ, n = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 := by
  interval_cases n
  · exact exists_101 hp1 hp2
  · exact exists_102 hp1 hp2
  · exact exists_103 hp1 hp2
  · exact exists_104 hp1 hp2
  · exact exists_105 hp1 hp2
  · exact exists_106 hp1 hp2
  · exact exists_107 hp1 hp2
  · exact exists_108 hp1 hp2
  · exact exists_109 hp1 hp2
  · exact exists_110 hp1 hp2
  · exact exists_111 hp1 hp2
  · exact exists_112 hp1 hp2
  · exact exists_113 hp1 hp2
  · exact exists_114 hp1 hp2
  · exact exists_115 hp1 hp2
  · exact exists_116 hp1 hp2
  · exact exists_117 hp1 hp2
  · exact exists_118 hp1 hp2
  · exact exists_119 hp1 hp2
  · exact exists_120 hp1 hp2
private theorem exists_block_121_140 (n : ℕ) (hlo : 121 ≤ n) (hhi : n ≤ 140) (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ n)) (hp2 : ¬ 4 ∣ n) :
    ∃ x y z w : ℕ, n = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 := by
  interval_cases n
  · exact exists_121 hp1 hp2
  · exact exists_122 hp1 hp2
  · exact exists_123 hp1 hp2
  · exact exists_124 hp1 hp2
  · exact exists_125 hp1 hp2
  · exact exists_126 hp1 hp2
  · exact exists_127 hp1 hp2
  · exact exists_128 hp1 hp2
  · exact exists_129 hp1 hp2
  · exact exists_130 hp1 hp2
  · exact exists_131 hp1 hp2
  · exact exists_132 hp1 hp2
  · exact exists_133 hp1 hp2
  · exact exists_134 hp1 hp2
  · exact exists_135 hp1 hp2
  · exact exists_136 hp1 hp2
  · exact exists_137 hp1 hp2
  · exact exists_138 hp1 hp2
  · exact exists_139 hp1 hp2
  · exact exists_140 hp1 hp2
private theorem exists_block_141_150 (n : ℕ) (hlo : 141 ≤ n) (hhi : n ≤ 150) (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ n)) (hp2 : ¬ 4 ∣ n) :
    ∃ x y z w : ℕ, n = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 := by
  interval_cases n
  · exact exists_141 hp1 hp2
  · exact exists_142 hp1 hp2
  · exact exists_143 hp1 hp2
  · exact exists_144 hp1 hp2
  · exact exists_145 hp1 hp2
  · exact exists_146 hp1 hp2
  · exact exists_147 hp1 hp2
  · exact exists_148 hp1 hp2
  · exact exists_149 hp1 hp2
  · exact exists_150 hp1 hp2

private theorem exists_of_range (n : ℕ) (hn : 0 < n) (hN : n ≤ 150) (hp1 : (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ n)) (hp2 : ¬ 4 ∣ n) :
    ∃ x y z w : ℕ, n = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2 := by
  rcases Nat.lt_or_ge n 21 with h21 | h21
  · exact exists_block_1_20 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h21) hp1 hp2
  rcases Nat.lt_or_ge n 41 with h41 | h41
  · exact exists_block_21_40 n h21 (Nat.lt_succ_iff.mp h41) hp1 hp2
  rcases Nat.lt_or_ge n 61 with h61 | h61
  · exact exists_block_41_60 n h41 (Nat.lt_succ_iff.mp h61) hp1 hp2
  rcases Nat.lt_or_ge n 81 with h81 | h81
  · exact exists_block_61_80 n h61 (Nat.lt_succ_iff.mp h81) hp1 hp2
  rcases Nat.lt_or_ge n 101 with h101 | h101
  · exact exists_block_81_100 n h81 (Nat.lt_succ_iff.mp h101) hp1 hp2
  rcases Nat.lt_or_ge n 121 with h121 | h121
  · exact exists_block_101_120 n h101 (Nat.lt_succ_iff.mp h121) hp1 hp2
  rcases Nat.lt_or_ge n 141 with h141 | h141
  · exact exists_block_121_140 n h121 (Nat.lt_succ_iff.mp h141) hp1 hp2
  exact exists_block_141_150 n h141 hN hp1 hp2

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 150 → (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ n) → ¬ 4 ∣ n → ∃ x y z w : ℕ, n = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2

def H2 : Prop :=
  ∀ n : ℕ, 150 < n → (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ n) → ¬ 4 ∣ n → ∃ x y z w : ℕ, n = x^2 + y^2 + z^2 + w^2 ∧ ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2

theorem H1_holds : H1 := by
  intro n hn hN hp1 hp2
  exact exists_of_range n hn hN hp1 hp2

theorem main : H1 → H2 → OMA.R_oeis_a282863_R2.H1 := by
  intro h1 h2 n hn hp1 hp2
  rcases Nat.lt_or_ge 150 n with h | h
  · exact h2 n h hp1 hp2
  · exact h1 n hn h hp1 hp2

end OMA.R_oeis_a282863_R2_H1_R1
