import OMAReductions.R_OeisA229969_conjecture_3b_R2
import Mathlib

/-
  Every n with 2 < n ≤ 160 satisfies the leftover claim H2 of OeisA229969.conjecture_3b.R2, by explicit witnesses.
  The leftover is every n > 160.
-/

namespace OMA.R_OeisA229969_conjecture_3b_R2_H2_R1

private theorem exists_3 (h3 : ¬ 3 ∣ 3) (hp : ¬ (2 * 3 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by decide) h3
private theorem exists_4 (h3 : ¬ 3 ∣ 4) (hp : ¬ (2 * 4 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 4 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by norm_num) hp
private theorem exists_5 (h3 : ¬ 3 ∣ 5) (hp : ¬ (2 * 5 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 5 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by norm_num) hp
private theorem exists_6 (h3 : ¬ 3 ∣ 6) (hp : ¬ (2 * 6 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 6 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by decide) h3
private theorem exists_7 (h3 : ¬ 3 ∣ 7) (hp : ¬ (2 * 7 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 7 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by norm_num) hp
private theorem exists_8 (h3 : ¬ 3 ∣ 8) (hp : ¬ (2 * 8 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 8 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by norm_num) hp
private theorem exists_9 (h3 : ¬ 3 ∣ 9) (hp : ¬ (2 * 9 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 9 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by decide) h3
private theorem exists_10 (h3 : ¬ 3 ∣ 10) (hp : ¬ (2 * 10 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 10 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by norm_num) hp
private theorem exists_11 (h3 : ¬ 3 ∣ 11) (hp : ¬ (2 * 11 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 11 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by norm_num) hp
private theorem exists_12 (h3 : ¬ 3 ∣ 12) (hp : ¬ (2 * 12 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 12 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by decide) h3
private theorem exists_13 (h3 : ¬ 3 ∣ 13) (hp : ¬ (2 * 13 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 13 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by norm_num) hp
private theorem exists_14 (h3 : ¬ 3 ∣ 14) (hp : ¬ (2 * 14 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 14 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  ⟨2, 3, 9, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15 (h3 : ¬ 3 ∣ 15) (hp : ¬ (2 * 15 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 15 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by decide) h3
private theorem exists_16 (h3 : ¬ 3 ∣ 16) (hp : ¬ (2 * 16 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 16 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by norm_num) hp
private theorem exists_17 (h3 : ¬ 3 ∣ 17) (hp : ¬ (2 * 17 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 17 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by norm_num) hp
private theorem exists_18 (h3 : ¬ 3 ∣ 18) (hp : ¬ (2 * 18 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 18 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by decide) h3
private theorem exists_19 (h3 : ¬ 3 ∣ 19) (hp : ¬ (2 * 19 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 19 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  ⟨1, 9, 9, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20 (h3 : ¬ 3 ∣ 20) (hp : ¬ (2 * 20 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by norm_num) hp
private theorem exists_21 (h3 : ¬ 3 ∣ 21) (hp : ¬ (2 * 21 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 21 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by decide) h3
private theorem exists_22 (h3 : ¬ 3 ∣ 22) (hp : ¬ (2 * 22 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 22 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by norm_num) hp
private theorem exists_23 (h3 : ¬ 3 ∣ 23) (hp : ¬ (2 * 23 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 23 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by norm_num) hp
private theorem exists_24 (h3 : ¬ 3 ∣ 24) (hp : ¬ (2 * 24 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 24 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by decide) h3
private theorem exists_25 (h3 : ¬ 3 ∣ 25) (hp : ¬ (2 * 25 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 25 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by norm_num) hp
private theorem exists_26 (h3 : ¬ 3 ∣ 26) (hp : ¬ (2 * 26 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 26 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  ⟨2, 6, 18, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_27 (h3 : ¬ 3 ∣ 27) (hp : ¬ (2 * 27 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 27 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by decide) h3
private theorem exists_28 (h3 : ¬ 3 ∣ 28) (hp : ¬ (2 * 28 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 28 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by norm_num) hp
private theorem exists_29 (h3 : ¬ 3 ∣ 29) (hp : ¬ (2 * 29 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 29 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  ⟨3, 5, 21, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_30 (h3 : ¬ 3 ∣ 30) (hp : ¬ (2 * 30 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 30 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by decide) h3
private theorem exists_31 (h3 : ¬ 3 ∣ 31) (hp : ¬ (2 * 31 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 31 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by norm_num) hp
private theorem exists_32 (h3 : ¬ 3 ∣ 32) (hp : ¬ (2 * 32 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 32 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by norm_num) hp
private theorem exists_33 (h3 : ¬ 3 ∣ 33) (hp : ¬ (2 * 33 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 33 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by decide) h3
private theorem exists_34 (h3 : ¬ 3 ∣ 34) (hp : ¬ (2 * 34 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 34 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  ⟨1, 3, 30, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_35 (h3 : ¬ 3 ∣ 35) (hp : ¬ (2 * 35 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 35 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by norm_num) hp
private theorem exists_36 (h3 : ¬ 3 ∣ 36) (hp : ¬ (2 * 36 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 36 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by decide) h3
private theorem exists_37 (h3 : ¬ 3 ∣ 37) (hp : ¬ (2 * 37 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 37 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by norm_num) hp
private theorem exists_38 (h3 : ¬ 3 ∣ 38) (hp : ¬ (2 * 38 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 38 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by norm_num) hp
private theorem exists_39 (h3 : ¬ 3 ∣ 39) (hp : ¬ (2 * 39 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 39 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by decide) h3
private theorem exists_40 (h3 : ¬ 3 ∣ 40) (hp : ¬ (2 * 40 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 40 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  ⟨1, 6, 33, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_41 (h3 : ¬ 3 ∣ 41) (hp : ¬ (2 * 41 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 41 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by norm_num) hp
private theorem exists_42 (h3 : ¬ 3 ∣ 42) (hp : ¬ (2 * 42 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 42 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by decide) h3
private theorem exists_43 (h3 : ¬ 3 ∣ 43) (hp : ¬ (2 * 43 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 43 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by norm_num) hp
private theorem exists_44 (h3 : ¬ 3 ∣ 44) (hp : ¬ (2 * 44 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 44 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  ⟨3, 15, 26, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_45 (h3 : ¬ 3 ∣ 45) (hp : ¬ (2 * 45 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 45 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by decide) h3
private theorem exists_46 (h3 : ¬ 3 ∣ 46) (hp : ¬ (2 * 46 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 46 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by norm_num) hp
private theorem exists_47 (h3 : ¬ 3 ∣ 47) (hp : ¬ (2 * 47 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 47 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  ⟨2, 6, 39, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48 (h3 : ¬ 3 ∣ 48) (hp : ¬ (2 * 48 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 48 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by decide) h3
private theorem exists_49 (h3 : ¬ 3 ∣ 49) (hp : ¬ (2 * 49 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 49 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  ⟨1, 15, 33, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50 (h3 : ¬ 3 ∣ 50) (hp : ¬ (2 * 50 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 50 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by norm_num) hp
private theorem exists_51 (h3 : ¬ 3 ∣ 51) (hp : ¬ (2 * 51 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 51 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by decide) h3
private theorem exists_52 (h3 : ¬ 3 ∣ 52) (hp : ¬ (2 * 52 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 52 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by norm_num) hp
private theorem exists_53 (h3 : ¬ 3 ∣ 53) (hp : ¬ (2 * 53 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 53 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by norm_num) hp
private theorem exists_54 (h3 : ¬ 3 ∣ 54) (hp : ¬ (2 * 54 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 54 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by decide) h3
private theorem exists_55 (h3 : ¬ 3 ∣ 55) (hp : ¬ (2 * 55 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 55 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by norm_num) hp
private theorem exists_56 (h3 : ¬ 3 ∣ 56) (hp : ¬ (2 * 56 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 56 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by norm_num) hp
private theorem exists_57 (h3 : ¬ 3 ∣ 57) (hp : ¬ (2 * 57 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 57 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by decide) h3
private theorem exists_58 (h3 : ¬ 3 ∣ 58) (hp : ¬ (2 * 58 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 58 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by norm_num) hp
private theorem exists_59 (h3 : ¬ 3 ∣ 59) (hp : ¬ (2 * 59 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 59 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  ⟨3, 5, 51, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_60 (h3 : ¬ 3 ∣ 60) (hp : ¬ (2 * 60 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 60 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by decide) h3
private theorem exists_61 (h3 : ¬ 3 ∣ 61) (hp : ¬ (2 * 61 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 61 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  ⟨1, 9, 51, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_62 (h3 : ¬ 3 ∣ 62) (hp : ¬ (2 * 62 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 62 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  ⟨2, 6, 54, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_63 (h3 : ¬ 3 ∣ 63) (hp : ¬ (2 * 63 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 63 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by decide) h3
private theorem exists_64 (h3 : ¬ 3 ∣ 64) (hp : ¬ (2 * 64 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 64 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  ⟨2, 14, 48, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65 (h3 : ¬ 3 ∣ 65) (hp : ¬ (2 * 65 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 65 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by norm_num) hp
private theorem exists_66 (h3 : ¬ 3 ∣ 66) (hp : ¬ (2 * 66 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 66 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by decide) h3
private theorem exists_67 (h3 : ¬ 3 ∣ 67) (hp : ¬ (2 * 67 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 67 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by norm_num) hp
private theorem exists_68 (h3 : ¬ 3 ∣ 68) (hp : ¬ (2 * 68 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 68 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  ⟨2, 3, 63, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_69 (h3 : ¬ 3 ∣ 69) (hp : ¬ (2 * 69 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 69 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by decide) h3
private theorem exists_70 (h3 : ¬ 3 ∣ 70) (hp : ¬ (2 * 70 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 70 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by norm_num) hp
private theorem exists_71 (h3 : ¬ 3 ∣ 71) (hp : ¬ (2 * 71 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 71 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by norm_num) hp
private theorem exists_72 (h3 : ¬ 3 ∣ 72) (hp : ¬ (2 * 72 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 72 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by decide) h3
private theorem exists_73 (h3 : ¬ 3 ∣ 73) (hp : ¬ (2 * 73 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 73 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  ⟨1, 21, 51, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_74 (h3 : ¬ 3 ∣ 74) (hp : ¬ (2 * 74 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 74 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  ⟨2, 3, 69, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_75 (h3 : ¬ 3 ∣ 75) (hp : ¬ (2 * 75 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 75 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by decide) h3
private theorem exists_76 (h3 : ¬ 3 ∣ 76) (hp : ¬ (2 * 76 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 76 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by norm_num) hp
private theorem exists_77 (h3 : ¬ 3 ∣ 77) (hp : ¬ (2 * 77 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 77 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by norm_num) hp
private theorem exists_78 (h3 : ¬ 3 ∣ 78) (hp : ¬ (2 * 78 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 78 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by decide) h3
private theorem exists_79 (h3 : ¬ 3 ∣ 79) (hp : ¬ (2 * 79 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 79 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  ⟨2, 2, 75, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80 (h3 : ¬ 3 ∣ 80) (hp : ¬ (2 * 80 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 80 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by norm_num) hp
private theorem exists_81 (h3 : ¬ 3 ∣ 81) (hp : ¬ (2 * 81 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 81 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by decide) h3
private theorem exists_82 (h3 : ¬ 3 ∣ 82) (hp : ¬ (2 * 82 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 82 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  ⟨1, 18, 63, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_83 (h3 : ¬ 3 ∣ 83) (hp : ¬ (2 * 83 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 83 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by norm_num) hp
private theorem exists_84 (h3 : ¬ 3 ∣ 84) (hp : ¬ (2 * 84 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 84 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by decide) h3
private theorem exists_85 (h3 : ¬ 3 ∣ 85) (hp : ¬ (2 * 85 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 85 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by norm_num) hp
private theorem exists_86 (h3 : ¬ 3 ∣ 86) (hp : ¬ (2 * 86 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 86 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  ⟨2, 6, 78, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_87 (h3 : ¬ 3 ∣ 87) (hp : ¬ (2 * 87 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 87 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by decide) h3
private theorem exists_88 (h3 : ¬ 3 ∣ 88) (hp : ¬ (2 * 88 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 88 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by norm_num) hp
private theorem exists_89 (h3 : ¬ 3 ∣ 89) (hp : ¬ (2 * 89 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 89 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  ⟨2, 18, 69, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_90 (h3 : ¬ 3 ∣ 90) (hp : ¬ (2 * 90 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 90 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by decide) h3
private theorem exists_91 (h3 : ¬ 3 ∣ 91) (hp : ¬ (2 * 91 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 91 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by norm_num) hp
private theorem exists_92 (h3 : ¬ 3 ∣ 92) (hp : ¬ (2 * 92 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 92 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by norm_num) hp
private theorem exists_93 (h3 : ¬ 3 ∣ 93) (hp : ¬ (2 * 93 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 93 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by decide) h3
private theorem exists_94 (h3 : ¬ 3 ∣ 94) (hp : ¬ (2 * 94 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 94 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  ⟨1, 3, 90, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_95 (h3 : ¬ 3 ∣ 95) (hp : ¬ (2 * 95 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 95 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  ⟨2, 30, 63, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_96 (h3 : ¬ 3 ∣ 96) (hp : ¬ (2 * 96 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 96 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by decide) h3
private theorem exists_97 (h3 : ¬ 3 ∣ 97) (hp : ¬ (2 * 97 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 97 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by norm_num) hp
private theorem exists_98 (h3 : ¬ 3 ∣ 98) (hp : ¬ (2 * 98 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 98 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by norm_num) hp
private theorem exists_99 (h3 : ¬ 3 ∣ 99) (hp : ¬ (2 * 99 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 99 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by decide) h3
private theorem exists_100 (h3 : ¬ 3 ∣ 100) (hp : ¬ (2 * 100 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 100 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by norm_num) hp
private theorem exists_101 (h3 : ¬ 3 ∣ 101) (hp : ¬ (2 * 101 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 101 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by norm_num) hp
private theorem exists_102 (h3 : ¬ 3 ∣ 102) (hp : ¬ (2 * 102 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 102 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by decide) h3
private theorem exists_103 (h3 : ¬ 3 ∣ 103) (hp : ¬ (2 * 103 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 103 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  ⟨1, 6, 96, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_104 (h3 : ¬ 3 ∣ 104) (hp : ¬ (2 * 104 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 104 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  ⟨2, 33, 69, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_105 (h3 : ¬ 3 ∣ 105) (hp : ¬ (2 * 105 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 105 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by decide) h3
private theorem exists_106 (h3 : ¬ 3 ∣ 106) (hp : ¬ (2 * 106 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 106 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  ⟨1, 36, 69, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_107 (h3 : ¬ 3 ∣ 107) (hp : ¬ (2 * 107 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 107 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by norm_num) hp
private theorem exists_108 (h3 : ¬ 3 ∣ 108) (hp : ¬ (2 * 108 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 108 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by decide) h3
private theorem exists_109 (h3 : ¬ 3 ∣ 109) (hp : ¬ (2 * 109 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 109 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  ⟨1, 3, 105, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_110 (h3 : ¬ 3 ∣ 110) (hp : ¬ (2 * 110 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 110 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  ⟨2, 18, 90, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_111 (h3 : ¬ 3 ∣ 111) (hp : ¬ (2 * 111 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 111 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by decide) h3
private theorem exists_112 (h3 : ¬ 3 ∣ 112) (hp : ¬ (2 * 112 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 112 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  ⟨1, 30, 81, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_113 (h3 : ¬ 3 ∣ 113) (hp : ¬ (2 * 113 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 113 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by norm_num) hp
private theorem exists_114 (h3 : ¬ 3 ∣ 114) (hp : ¬ (2 * 114 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 114 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by decide) h3
private theorem exists_115 (h3 : ¬ 3 ∣ 115) (hp : ¬ (2 * 115 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 115 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by norm_num) hp
private theorem exists_116 (h3 : ¬ 3 ∣ 116) (hp : ¬ (2 * 116 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 116 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by norm_num) hp
private theorem exists_117 (h3 : ¬ 3 ∣ 117) (hp : ¬ (2 * 117 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 117 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by decide) h3
private theorem exists_118 (h3 : ¬ 3 ∣ 118) (hp : ¬ (2 * 118 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 118 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by norm_num) hp
private theorem exists_119 (h3 : ¬ 3 ∣ 119) (hp : ¬ (2 * 119 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 119 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  ⟨2, 18, 99, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_120 (h3 : ¬ 3 ∣ 120) (hp : ¬ (2 * 120 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 120 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by decide) h3
private theorem exists_121 (h3 : ¬ 3 ∣ 121) (hp : ¬ (2 * 121 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 121 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by norm_num) hp
private theorem exists_122 (h3 : ¬ 3 ∣ 122) (hp : ¬ (2 * 122 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 122 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by norm_num) hp
private theorem exists_123 (h3 : ¬ 3 ∣ 123) (hp : ¬ (2 * 123 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 123 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by decide) h3
private theorem exists_124 (h3 : ¬ 3 ∣ 124) (hp : ¬ (2 * 124 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 124 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  ⟨1, 9, 114, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_125 (h3 : ¬ 3 ∣ 125) (hp : ¬ (2 * 125 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 125 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  ⟨2, 18, 105, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_126 (h3 : ¬ 3 ∣ 126) (hp : ¬ (2 * 126 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 126 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by decide) h3
private theorem exists_127 (h3 : ¬ 3 ∣ 127) (hp : ¬ (2 * 127 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 127 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by norm_num) hp
private theorem exists_128 (h3 : ¬ 3 ∣ 128) (hp : ¬ (2 * 128 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 128 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  ⟨2, 15, 111, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_129 (h3 : ¬ 3 ∣ 129) (hp : ¬ (2 * 129 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 129 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by decide) h3
private theorem exists_130 (h3 : ¬ 3 ∣ 130) (hp : ¬ (2 * 130 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 130 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by norm_num) hp
private theorem exists_131 (h3 : ¬ 3 ∣ 131) (hp : ¬ (2 * 131 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 131 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  ⟨2, 15, 114, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_132 (h3 : ¬ 3 ∣ 132) (hp : ¬ (2 * 132 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 132 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by decide) h3
private theorem exists_133 (h3 : ¬ 3 ∣ 133) (hp : ¬ (2 * 133 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 133 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by norm_num) hp
private theorem exists_134 (h3 : ¬ 3 ∣ 134) (hp : ¬ (2 * 134 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 134 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  ⟨2, 18, 114, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_135 (h3 : ¬ 3 ∣ 135) (hp : ¬ (2 * 135 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 135 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by decide) h3
private theorem exists_136 (h3 : ¬ 3 ∣ 136) (hp : ¬ (2 * 136 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 136 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by norm_num) hp
private theorem exists_137 (h3 : ¬ 3 ∣ 137) (hp : ¬ (2 * 137 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 137 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by norm_num) hp
private theorem exists_138 (h3 : ¬ 3 ∣ 138) (hp : ¬ (2 * 138 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 138 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by decide) h3
private theorem exists_139 (h3 : ¬ 3 ∣ 139) (hp : ¬ (2 * 139 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 139 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  ⟨1, 3, 135, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_140 (h3 : ¬ 3 ∣ 140) (hp : ¬ (2 * 140 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 140 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by norm_num) hp
private theorem exists_141 (h3 : ¬ 3 ∣ 141) (hp : ¬ (2 * 141 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 141 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by decide) h3
private theorem exists_142 (h3 : ¬ 3 ∣ 142) (hp : ¬ (2 * 142 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 142 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by norm_num) hp
private theorem exists_143 (h3 : ¬ 3 ∣ 143) (hp : ¬ (2 * 143 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 143 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by norm_num) hp
private theorem exists_144 (h3 : ¬ 3 ∣ 144) (hp : ¬ (2 * 144 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 144 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by decide) h3
private theorem exists_145 (h3 : ¬ 3 ∣ 145) (hp : ¬ (2 * 145 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 145 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  ⟨1, 6, 138, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_146 (h3 : ¬ 3 ∣ 146) (hp : ¬ (2 * 146 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 146 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  ⟨2, 3, 141, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_147 (h3 : ¬ 3 ∣ 147) (hp : ¬ (2 * 147 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 147 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by decide) h3
private theorem exists_148 (h3 : ¬ 3 ∣ 148) (hp : ¬ (2 * 148 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 148 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by norm_num) hp
private theorem exists_149 (h3 : ¬ 3 ∣ 149) (hp : ¬ (2 * 149 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 149 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  ⟨2, 9, 138, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_150 (h3 : ¬ 3 ∣ 150) (hp : ¬ (2 * 150 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 150 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by decide) h3
private theorem exists_151 (h3 : ¬ 3 ∣ 151) (hp : ¬ (2 * 151 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 151 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  ⟨1, 9, 141, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_152 (h3 : ¬ 3 ∣ 152) (hp : ¬ (2 * 152 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 152 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  ⟨2, 9, 141, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_153 (h3 : ¬ 3 ∣ 153) (hp : ¬ (2 * 153 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 153 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by decide) h3
private theorem exists_154 (h3 : ¬ 3 ∣ 154) (hp : ¬ (2 * 154 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 154 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  ⟨1, 18, 135, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_155 (h3 : ¬ 3 ∣ 155) (hp : ¬ (2 * 155 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 155 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by norm_num) hp
private theorem exists_156 (h3 : ¬ 3 ∣ 156) (hp : ¬ (2 * 156 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 156 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by decide) h3
private theorem exists_157 (h3 : ¬ 3 ∣ 157) (hp : ¬ (2 * 157 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 157 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by norm_num) hp
private theorem exists_158 (h3 : ¬ 3 ∣ 158) (hp : ¬ (2 * 158 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 158 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by norm_num) hp
private theorem exists_159 (h3 : ¬ 3 ∣ 159) (hp : ¬ (2 * 159 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 159 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by decide) h3
private theorem exists_160 (h3 : ¬ 3 ∣ 160) (hp : ¬ (2 * 160 - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 160 ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime :=
  absurd (by norm_num) hp
private theorem exists_block_3_22 (n : ℕ) (hlo : 3 ≤ n) (hhi : n ≤ 22) (h3 : ¬ 3 ∣ n) (hp : ¬ (2 * n - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime := by
  interval_cases n
  · exact exists_3 h3 hp
  · exact exists_4 h3 hp
  · exact exists_5 h3 hp
  · exact exists_6 h3 hp
  · exact exists_7 h3 hp
  · exact exists_8 h3 hp
  · exact exists_9 h3 hp
  · exact exists_10 h3 hp
  · exact exists_11 h3 hp
  · exact exists_12 h3 hp
  · exact exists_13 h3 hp
  · exact exists_14 h3 hp
  · exact exists_15 h3 hp
  · exact exists_16 h3 hp
  · exact exists_17 h3 hp
  · exact exists_18 h3 hp
  · exact exists_19 h3 hp
  · exact exists_20 h3 hp
  · exact exists_21 h3 hp
  · exact exists_22 h3 hp
private theorem exists_block_23_42 (n : ℕ) (hlo : 23 ≤ n) (hhi : n ≤ 42) (h3 : ¬ 3 ∣ n) (hp : ¬ (2 * n - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime := by
  interval_cases n
  · exact exists_23 h3 hp
  · exact exists_24 h3 hp
  · exact exists_25 h3 hp
  · exact exists_26 h3 hp
  · exact exists_27 h3 hp
  · exact exists_28 h3 hp
  · exact exists_29 h3 hp
  · exact exists_30 h3 hp
  · exact exists_31 h3 hp
  · exact exists_32 h3 hp
  · exact exists_33 h3 hp
  · exact exists_34 h3 hp
  · exact exists_35 h3 hp
  · exact exists_36 h3 hp
  · exact exists_37 h3 hp
  · exact exists_38 h3 hp
  · exact exists_39 h3 hp
  · exact exists_40 h3 hp
  · exact exists_41 h3 hp
  · exact exists_42 h3 hp
private theorem exists_block_43_62 (n : ℕ) (hlo : 43 ≤ n) (hhi : n ≤ 62) (h3 : ¬ 3 ∣ n) (hp : ¬ (2 * n - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime := by
  interval_cases n
  · exact exists_43 h3 hp
  · exact exists_44 h3 hp
  · exact exists_45 h3 hp
  · exact exists_46 h3 hp
  · exact exists_47 h3 hp
  · exact exists_48 h3 hp
  · exact exists_49 h3 hp
  · exact exists_50 h3 hp
  · exact exists_51 h3 hp
  · exact exists_52 h3 hp
  · exact exists_53 h3 hp
  · exact exists_54 h3 hp
  · exact exists_55 h3 hp
  · exact exists_56 h3 hp
  · exact exists_57 h3 hp
  · exact exists_58 h3 hp
  · exact exists_59 h3 hp
  · exact exists_60 h3 hp
  · exact exists_61 h3 hp
  · exact exists_62 h3 hp
private theorem exists_block_63_82 (n : ℕ) (hlo : 63 ≤ n) (hhi : n ≤ 82) (h3 : ¬ 3 ∣ n) (hp : ¬ (2 * n - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime := by
  interval_cases n
  · exact exists_63 h3 hp
  · exact exists_64 h3 hp
  · exact exists_65 h3 hp
  · exact exists_66 h3 hp
  · exact exists_67 h3 hp
  · exact exists_68 h3 hp
  · exact exists_69 h3 hp
  · exact exists_70 h3 hp
  · exact exists_71 h3 hp
  · exact exists_72 h3 hp
  · exact exists_73 h3 hp
  · exact exists_74 h3 hp
  · exact exists_75 h3 hp
  · exact exists_76 h3 hp
  · exact exists_77 h3 hp
  · exact exists_78 h3 hp
  · exact exists_79 h3 hp
  · exact exists_80 h3 hp
  · exact exists_81 h3 hp
  · exact exists_82 h3 hp
private theorem exists_block_83_102 (n : ℕ) (hlo : 83 ≤ n) (hhi : n ≤ 102) (h3 : ¬ 3 ∣ n) (hp : ¬ (2 * n - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime := by
  interval_cases n
  · exact exists_83 h3 hp
  · exact exists_84 h3 hp
  · exact exists_85 h3 hp
  · exact exists_86 h3 hp
  · exact exists_87 h3 hp
  · exact exists_88 h3 hp
  · exact exists_89 h3 hp
  · exact exists_90 h3 hp
  · exact exists_91 h3 hp
  · exact exists_92 h3 hp
  · exact exists_93 h3 hp
  · exact exists_94 h3 hp
  · exact exists_95 h3 hp
  · exact exists_96 h3 hp
  · exact exists_97 h3 hp
  · exact exists_98 h3 hp
  · exact exists_99 h3 hp
  · exact exists_100 h3 hp
  · exact exists_101 h3 hp
  · exact exists_102 h3 hp
private theorem exists_block_103_122 (n : ℕ) (hlo : 103 ≤ n) (hhi : n ≤ 122) (h3 : ¬ 3 ∣ n) (hp : ¬ (2 * n - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime := by
  interval_cases n
  · exact exists_103 h3 hp
  · exact exists_104 h3 hp
  · exact exists_105 h3 hp
  · exact exists_106 h3 hp
  · exact exists_107 h3 hp
  · exact exists_108 h3 hp
  · exact exists_109 h3 hp
  · exact exists_110 h3 hp
  · exact exists_111 h3 hp
  · exact exists_112 h3 hp
  · exact exists_113 h3 hp
  · exact exists_114 h3 hp
  · exact exists_115 h3 hp
  · exact exists_116 h3 hp
  · exact exists_117 h3 hp
  · exact exists_118 h3 hp
  · exact exists_119 h3 hp
  · exact exists_120 h3 hp
  · exact exists_121 h3 hp
  · exact exists_122 h3 hp
private theorem exists_block_123_142 (n : ℕ) (hlo : 123 ≤ n) (hhi : n ≤ 142) (h3 : ¬ 3 ∣ n) (hp : ¬ (2 * n - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime := by
  interval_cases n
  · exact exists_123 h3 hp
  · exact exists_124 h3 hp
  · exact exists_125 h3 hp
  · exact exists_126 h3 hp
  · exact exists_127 h3 hp
  · exact exists_128 h3 hp
  · exact exists_129 h3 hp
  · exact exists_130 h3 hp
  · exact exists_131 h3 hp
  · exact exists_132 h3 hp
  · exact exists_133 h3 hp
  · exact exists_134 h3 hp
  · exact exists_135 h3 hp
  · exact exists_136 h3 hp
  · exact exists_137 h3 hp
  · exact exists_138 h3 hp
  · exact exists_139 h3 hp
  · exact exists_140 h3 hp
  · exact exists_141 h3 hp
  · exact exists_142 h3 hp
private theorem exists_block_143_160 (n : ℕ) (hlo : 143 ≤ n) (hhi : n ≤ 160) (h3 : ¬ 3 ∣ n) (hp : ¬ (2 * n - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime := by
  interval_cases n
  · exact exists_143 h3 hp
  · exact exists_144 h3 hp
  · exact exists_145 h3 hp
  · exact exists_146 h3 hp
  · exact exists_147 h3 hp
  · exact exists_148 h3 hp
  · exact exists_149 h3 hp
  · exact exists_150 h3 hp
  · exact exists_151 h3 hp
  · exact exists_152 h3 hp
  · exact exists_153 h3 hp
  · exact exists_154 h3 hp
  · exact exists_155 h3 hp
  · exact exists_156 h3 hp
  · exact exists_157 h3 hp
  · exact exists_158 h3 hp
  · exact exists_159 h3 hp
  · exact exists_160 h3 hp

private theorem exists_of_range (n : ℕ) (hn : 2 < n) (hN : n ≤ 160) (h3 : ¬ 3 ∣ n) (hp : ¬ (2 * n - 3).Prime) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime := by
  rcases Nat.lt_or_ge n 23 with h23 | h23
  · exact exists_block_3_22 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h23) h3 hp
  rcases Nat.lt_or_ge n 43 with h43 | h43
  · exact exists_block_23_42 n h23 (Nat.lt_succ_iff.mp h43) h3 hp
  rcases Nat.lt_or_ge n 63 with h63 | h63
  · exact exists_block_43_62 n h43 (Nat.lt_succ_iff.mp h63) h3 hp
  rcases Nat.lt_or_ge n 83 with h83 | h83
  · exact exists_block_63_82 n h63 (Nat.lt_succ_iff.mp h83) h3 hp
  rcases Nat.lt_or_ge n 103 with h103 | h103
  · exact exists_block_83_102 n h83 (Nat.lt_succ_iff.mp h103) h3 hp
  rcases Nat.lt_or_ge n 123 with h123 | h123
  · exact exists_block_103_122 n h103 (Nat.lt_succ_iff.mp h123) h3 hp
  rcases Nat.lt_or_ge n 143 with h143 | h143
  · exact exists_block_123_142 n h123 (Nat.lt_succ_iff.mp h143) h3 hp
  exact exists_block_143_160 n h143 hN h3 hp

def H1 : Prop :=
  ∀ n : ℕ, 2 < n → n ≤ 160 → ¬ 3 ∣ n → ¬ (2 * n - 3).Prime →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 160 < n → ¬ 3 ∣ n → ¬ (2 * n - 3).Prime →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime

theorem H1_holds : H1 := by
  intro n hn hN h3 hp
  exact exists_of_range n hn hN h3 hp

theorem main : H1 → H2 → OMA.R_OeisA229969_conjecture_3b_R2.H2 := by
  intro h1 h2 n hn h3 hp
  rcases Nat.lt_or_ge 160 n with h | h
  · exact h2 n h h3 hp
  · exact h1 n hn h h3 hp

end OMA.R_OeisA229969_conjecture_3b_R2_H2_R1
