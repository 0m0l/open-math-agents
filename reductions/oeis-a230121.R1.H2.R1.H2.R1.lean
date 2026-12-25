import OMAReductions.R_oeis_a230121_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a230121.R1.H2.R1 at n = 180 (cases in [18, 180]). -/

namespace OMA.R_oeis_a230121_R1_H2_R1_H2_R1

private theorem exists_18 (hm : 18 % 10 = 7) (h2 : 18 % 11 ≠ 2) (h9 : 18 % 11 ≠ 9) (h10 : 18 % 11 ≠ 10) (h13 : 18 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 18))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 18 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_19 (hm : 19 % 10 = 7) (h2 : 19 % 11 ≠ 2) (h9 : 19 % 11 ≠ 9) (h10 : 19 % 11 ≠ 10) (h13 : 19 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 19))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 19 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_20 (hm : 20 % 10 = 7) (h2 : 20 % 11 ≠ 2) (h9 : 20 % 11 ≠ 9) (h10 : 20 % 11 ≠ 10) (h13 : 20 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 20))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 20 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_21 (hm : 21 % 10 = 7) (h2 : 21 % 11 ≠ 2) (h9 : 21 % 11 ≠ 9) (h10 : 21 % 11 ≠ 10) (h13 : 21 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 21))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 21 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_22 (hm : 22 % 10 = 7) (h2 : 22 % 11 ≠ 2) (h9 : 22 % 11 ≠ 9) (h10 : 22 % 11 ≠ 10) (h13 : 22 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 22))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 22 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_23 (hm : 23 % 10 = 7) (h2 : 23 % 11 ≠ 2) (h9 : 23 % 11 ≠ 9) (h10 : 23 % 11 ≠ 10) (h13 : 23 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 23))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 23 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_24 (hm : 24 % 10 = 7) (h2 : 24 % 11 ≠ 2) (h9 : 24 % 11 ≠ 9) (h10 : 24 % 11 ≠ 10) (h13 : 24 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 24))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 24 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_25 (hm : 25 % 10 = 7) (h2 : 25 % 11 ≠ 2) (h9 : 25 % 11 ≠ 9) (h10 : 25 % 11 ≠ 10) (h13 : 25 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 25))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 25 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_26 (hm : 26 % 10 = 7) (h2 : 26 % 11 ≠ 2) (h9 : 26 % 11 ≠ 9) (h10 : 26 % 11 ≠ 10) (h13 : 26 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 26))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 26 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_27 (hm : 27 % 10 = 7) (h2 : 27 % 11 ≠ 2) (h9 : 27 % 11 ≠ 9) (h10 : 27 % 11 ≠ 10) (h13 : 27 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 27))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 27 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  ⟨3, 9, 15, 18, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_28 (hm : 28 % 10 = 7) (h2 : 28 % 11 ≠ 2) (h9 : 28 % 11 ≠ 9) (h10 : 28 % 11 ≠ 10) (h13 : 28 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 28))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 28 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_29 (hm : 29 % 10 = 7) (h2 : 29 % 11 ≠ 2) (h9 : 29 % 11 ≠ 9) (h10 : 29 % 11 ≠ 10) (h13 : 29 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 29))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 29 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_30 (hm : 30 % 10 = 7) (h2 : 30 % 11 ≠ 2) (h9 : 30 % 11 ≠ 9) (h10 : 30 % 11 ≠ 10) (h13 : 30 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 30))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 30 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_31 (hm : 31 % 10 = 7) (h2 : 31 % 11 ≠ 2) (h9 : 31 % 11 ≠ 9) (h10 : 31 % 11 ≠ 10) (h13 : 31 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 31))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 31 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_32 (hm : 32 % 10 = 7) (h2 : 32 % 11 ≠ 2) (h9 : 32 % 11 ≠ 9) (h10 : 32 % 11 ≠ 10) (h13 : 32 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 32))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 32 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_33 (hm : 33 % 10 = 7) (h2 : 33 % 11 ≠ 2) (h9 : 33 % 11 ≠ 9) (h10 : 33 % 11 ≠ 10) (h13 : 33 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 33))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 33 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_34 (hm : 34 % 10 = 7) (h2 : 34 % 11 ≠ 2) (h9 : 34 % 11 ≠ 9) (h10 : 34 % 11 ≠ 10) (h13 : 34 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 34))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 34 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_35 (hm : 35 % 10 = 7) (h2 : 35 % 11 ≠ 2) (h9 : 35 % 11 ≠ 9) (h10 : 35 % 11 ≠ 10) (h13 : 35 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 35))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 35 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_36 (hm : 36 % 10 = 7) (h2 : 36 % 11 ≠ 2) (h9 : 36 % 11 ≠ 9) (h10 : 36 % 11 ≠ 10) (h13 : 36 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 36))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 36 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_37 (hm : 37 % 10 = 7) (h2 : 37 % 11 ≠ 2) (h9 : 37 % 11 ≠ 9) (h10 : 37 % 11 ≠ 10) (h13 : 37 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 37))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 37 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  ⟨5, 8, 24, 26, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_38 (hm : 38 % 10 = 7) (h2 : 38 % 11 ≠ 2) (h9 : 38 % 11 ≠ 9) (h10 : 38 % 11 ≠ 10) (h13 : 38 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 38))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 38 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_39 (hm : 39 % 10 = 7) (h2 : 39 % 11 ≠ 2) (h9 : 39 % 11 ≠ 9) (h10 : 39 % 11 ≠ 10) (h13 : 39 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 39))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 39 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_40 (hm : 40 % 10 = 7) (h2 : 40 % 11 ≠ 2) (h9 : 40 % 11 ≠ 9) (h10 : 40 % 11 ≠ 10) (h13 : 40 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 40))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 40 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_41 (hm : 41 % 10 = 7) (h2 : 41 % 11 ≠ 2) (h9 : 41 % 11 ≠ 9) (h10 : 41 % 11 ≠ 10) (h13 : 41 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 41))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 41 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_42 (hm : 42 % 10 = 7) (h2 : 42 % 11 ≠ 2) (h9 : 42 % 11 ≠ 9) (h10 : 42 % 11 ≠ 10) (h13 : 42 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 42))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 42 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_43 (hm : 43 % 10 = 7) (h2 : 43 % 11 ≠ 2) (h9 : 43 % 11 ≠ 9) (h10 : 43 % 11 ≠ 10) (h13 : 43 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 43))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 43 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_44 (hm : 44 % 10 = 7) (h2 : 44 % 11 ≠ 2) (h9 : 44 % 11 ≠ 9) (h10 : 44 % 11 ≠ 10) (h13 : 44 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 44))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 44 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_45 (hm : 45 % 10 = 7) (h2 : 45 % 11 ≠ 2) (h9 : 45 % 11 ≠ 9) (h10 : 45 % 11 ≠ 10) (h13 : 45 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 45))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 45 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_46 (hm : 46 % 10 = 7) (h2 : 46 % 11 ≠ 2) (h9 : 46 % 11 ≠ 9) (h10 : 46 % 11 ≠ 10) (h13 : 46 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 46))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 46 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_47 (hm : 47 % 10 = 7) (h2 : 47 % 11 ≠ 2) (h9 : 47 % 11 ≠ 9) (h10 : 47 % 11 ≠ 10) (h13 : 47 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 47))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 47 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  ⟨3, 15, 29, 33, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_48 (hm : 48 % 10 = 7) (h2 : 48 % 11 ≠ 2) (h9 : 48 % 11 ≠ 9) (h10 : 48 % 11 ≠ 10) (h13 : 48 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 48))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 48 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_49 (hm : 49 % 10 = 7) (h2 : 49 % 11 ≠ 2) (h9 : 49 % 11 ≠ 9) (h10 : 49 % 11 ≠ 10) (h13 : 49 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 49))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 49 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_50 (hm : 50 % 10 = 7) (h2 : 50 % 11 ≠ 2) (h9 : 50 % 11 ≠ 9) (h10 : 50 % 11 ≠ 10) (h13 : 50 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 50))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 50 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_51 (hm : 51 % 10 = 7) (h2 : 51 % 11 ≠ 2) (h9 : 51 % 11 ≠ 9) (h10 : 51 % 11 ≠ 10) (h13 : 51 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 51))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 51 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_52 (hm : 52 % 10 = 7) (h2 : 52 % 11 ≠ 2) (h9 : 52 % 11 ≠ 9) (h10 : 52 % 11 ≠ 10) (h13 : 52 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 52))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 52 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_53 (hm : 53 % 10 = 7) (h2 : 53 % 11 ≠ 2) (h9 : 53 % 11 ≠ 9) (h10 : 53 % 11 ≠ 10) (h13 : 53 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 53))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 53 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_54 (hm : 54 % 10 = 7) (h2 : 54 % 11 ≠ 2) (h9 : 54 % 11 ≠ 9) (h10 : 54 % 11 ≠ 10) (h13 : 54 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 54))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 54 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_55 (hm : 55 % 10 = 7) (h2 : 55 % 11 ≠ 2) (h9 : 55 % 11 ≠ 9) (h10 : 55 % 11 ≠ 10) (h13 : 55 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 55))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 55 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_56 (hm : 56 % 10 = 7) (h2 : 56 % 11 ≠ 2) (h9 : 56 % 11 ≠ 9) (h10 : 56 % 11 ≠ 10) (h13 : 56 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 56))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 56 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_57 (hm : 57 % 10 = 7) (h2 : 57 % 11 ≠ 2) (h9 : 57 % 11 ≠ 9) (h10 : 57 % 11 ≠ 10) (h13 : 57 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 57))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 57 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd (by decide) h2
private theorem exists_58 (hm : 58 % 10 = 7) (h2 : 58 % 11 ≠ 2) (h9 : 58 % 11 ≠ 9) (h10 : 58 % 11 ≠ 10) (h13 : 58 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 58))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 58 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_59 (hm : 59 % 10 = 7) (h2 : 59 % 11 ≠ 2) (h9 : 59 % 11 ≠ 9) (h10 : 59 % 11 ≠ 10) (h13 : 59 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 59))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 59 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_60 (hm : 60 % 10 = 7) (h2 : 60 % 11 ≠ 2) (h9 : 60 % 11 ≠ 9) (h10 : 60 % 11 ≠ 10) (h13 : 60 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 60))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 60 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_61 (hm : 61 % 10 = 7) (h2 : 61 % 11 ≠ 2) (h9 : 61 % 11 ≠ 9) (h10 : 61 % 11 ≠ 10) (h13 : 61 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 61))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 61 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_62 (hm : 62 % 10 = 7) (h2 : 62 % 11 ≠ 2) (h9 : 62 % 11 ≠ 9) (h10 : 62 % 11 ≠ 10) (h13 : 62 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 62))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 62 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_63 (hm : 63 % 10 = 7) (h2 : 63 % 11 ≠ 2) (h9 : 63 % 11 ≠ 9) (h10 : 63 % 11 ≠ 10) (h13 : 63 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 63))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 63 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_64 (hm : 64 % 10 = 7) (h2 : 64 % 11 ≠ 2) (h9 : 64 % 11 ≠ 9) (h10 : 64 % 11 ≠ 10) (h13 : 64 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 64))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 64 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_65 (hm : 65 % 10 = 7) (h2 : 65 % 11 ≠ 2) (h9 : 65 % 11 ≠ 9) (h10 : 65 % 11 ≠ 10) (h13 : 65 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 65))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 65 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_66 (hm : 66 % 10 = 7) (h2 : 66 % 11 ≠ 2) (h9 : 66 % 11 ≠ 9) (h10 : 66 % 11 ≠ 10) (h13 : 66 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 66))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 66 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_67 (hm : 67 % 10 = 7) (h2 : 67 % 11 ≠ 2) (h9 : 67 % 11 ≠ 9) (h10 : 67 % 11 ≠ 10) (h13 : 67 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 67))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 67 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd (by decide) h13
private theorem exists_68 (hm : 68 % 10 = 7) (h2 : 68 % 11 ≠ 2) (h9 : 68 % 11 ≠ 9) (h10 : 68 % 11 ≠ 10) (h13 : 68 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 68))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 68 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_69 (hm : 69 % 10 = 7) (h2 : 69 % 11 ≠ 2) (h9 : 69 % 11 ≠ 9) (h10 : 69 % 11 ≠ 10) (h13 : 69 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 69))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 69 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_70 (hm : 70 % 10 = 7) (h2 : 70 % 11 ≠ 2) (h9 : 70 % 11 ≠ 9) (h10 : 70 % 11 ≠ 10) (h13 : 70 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 70))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 70 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_71 (hm : 71 % 10 = 7) (h2 : 71 % 11 ≠ 2) (h9 : 71 % 11 ≠ 9) (h10 : 71 % 11 ≠ 10) (h13 : 71 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 71))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 71 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_72 (hm : 72 % 10 = 7) (h2 : 72 % 11 ≠ 2) (h9 : 72 % 11 ≠ 9) (h10 : 72 % 11 ≠ 10) (h13 : 72 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 72))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 72 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_73 (hm : 73 % 10 = 7) (h2 : 73 % 11 ≠ 2) (h9 : 73 % 11 ≠ 9) (h10 : 73 % 11 ≠ 10) (h13 : 73 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 73))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 73 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_74 (hm : 74 % 10 = 7) (h2 : 74 % 11 ≠ 2) (h9 : 74 % 11 ≠ 9) (h10 : 74 % 11 ≠ 10) (h13 : 74 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 74))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 74 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_75 (hm : 75 % 10 = 7) (h2 : 75 % 11 ≠ 2) (h9 : 75 % 11 ≠ 9) (h10 : 75 % 11 ≠ 10) (h13 : 75 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 75))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 75 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_76 (hm : 76 % 10 = 7) (h2 : 76 % 11 ≠ 2) (h9 : 76 % 11 ≠ 9) (h10 : 76 % 11 ≠ 10) (h13 : 76 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 76))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 76 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_77 (hm : 77 % 10 = 7) (h2 : 77 % 11 ≠ 2) (h9 : 77 % 11 ≠ 9) (h10 : 77 % 11 ≠ 10) (h13 : 77 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 77))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 77 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  ⟨2, 15, 60, 62, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_78 (hm : 78 % 10 = 7) (h2 : 78 % 11 ≠ 2) (h9 : 78 % 11 ≠ 9) (h10 : 78 % 11 ≠ 10) (h13 : 78 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 78))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 78 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_79 (hm : 79 % 10 = 7) (h2 : 79 % 11 ≠ 2) (h9 : 79 % 11 ≠ 9) (h10 : 79 % 11 ≠ 10) (h13 : 79 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 79))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 79 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_80 (hm : 80 % 10 = 7) (h2 : 80 % 11 ≠ 2) (h9 : 80 % 11 ≠ 9) (h10 : 80 % 11 ≠ 10) (h13 : 80 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 80))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 80 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_81 (hm : 81 % 10 = 7) (h2 : 81 % 11 ≠ 2) (h9 : 81 % 11 ≠ 9) (h10 : 81 % 11 ≠ 10) (h13 : 81 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 81))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 81 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_82 (hm : 82 % 10 = 7) (h2 : 82 % 11 ≠ 2) (h9 : 82 % 11 ≠ 9) (h10 : 82 % 11 ≠ 10) (h13 : 82 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 82))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 82 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_83 (hm : 83 % 10 = 7) (h2 : 83 % 11 ≠ 2) (h9 : 83 % 11 ≠ 9) (h10 : 83 % 11 ≠ 10) (h13 : 83 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 83))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 83 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_84 (hm : 84 % 10 = 7) (h2 : 84 % 11 ≠ 2) (h9 : 84 % 11 ≠ 9) (h10 : 84 % 11 ≠ 10) (h13 : 84 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 84))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 84 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_85 (hm : 85 % 10 = 7) (h2 : 85 % 11 ≠ 2) (h9 : 85 % 11 ≠ 9) (h10 : 85 % 11 ≠ 10) (h13 : 85 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 85))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 85 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_86 (hm : 86 % 10 = 7) (h2 : 86 % 11 ≠ 2) (h9 : 86 % 11 ≠ 9) (h10 : 86 % 11 ≠ 10) (h13 : 86 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 86))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 86 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_87 (hm : 87 % 10 = 7) (h2 : 87 % 11 ≠ 2) (h9 : 87 % 11 ≠ 9) (h10 : 87 % 11 ≠ 10) (h13 : 87 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 87))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 87 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd (by decide) h10
private theorem exists_88 (hm : 88 % 10 = 7) (h2 : 88 % 11 ≠ 2) (h9 : 88 % 11 ≠ 9) (h10 : 88 % 11 ≠ 10) (h13 : 88 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 88))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 88 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_89 (hm : 89 % 10 = 7) (h2 : 89 % 11 ≠ 2) (h9 : 89 % 11 ≠ 9) (h10 : 89 % 11 ≠ 10) (h13 : 89 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 89))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 89 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_90 (hm : 90 % 10 = 7) (h2 : 90 % 11 ≠ 2) (h9 : 90 % 11 ≠ 9) (h10 : 90 % 11 ≠ 10) (h13 : 90 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 90))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 90 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_91 (hm : 91 % 10 = 7) (h2 : 91 % 11 ≠ 2) (h9 : 91 % 11 ≠ 9) (h10 : 91 % 11 ≠ 10) (h13 : 91 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 91))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 91 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_92 (hm : 92 % 10 = 7) (h2 : 92 % 11 ≠ 2) (h9 : 92 % 11 ≠ 9) (h10 : 92 % 11 ≠ 10) (h13 : 92 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 92))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 92 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_93 (hm : 93 % 10 = 7) (h2 : 93 % 11 ≠ 2) (h9 : 93 % 11 ≠ 9) (h10 : 93 % 11 ≠ 10) (h13 : 93 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 93))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 93 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_94 (hm : 94 % 10 = 7) (h2 : 94 % 11 ≠ 2) (h9 : 94 % 11 ≠ 9) (h10 : 94 % 11 ≠ 10) (h13 : 94 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 94))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 94 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_95 (hm : 95 % 10 = 7) (h2 : 95 % 11 ≠ 2) (h9 : 95 % 11 ≠ 9) (h10 : 95 % 11 ≠ 10) (h13 : 95 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 95))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 95 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_96 (hm : 96 % 10 = 7) (h2 : 96 % 11 ≠ 2) (h9 : 96 % 11 ≠ 9) (h10 : 96 % 11 ≠ 10) (h13 : 96 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 96))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 96 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_97 (hm : 97 % 10 = 7) (h2 : 97 % 11 ≠ 2) (h9 : 97 % 11 ≠ 9) (h10 : 97 % 11 ≠ 10) (h13 : 97 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 97))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 97 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd (by decide) h9
private theorem exists_98 (hm : 98 % 10 = 7) (h2 : 98 % 11 ≠ 2) (h9 : 98 % 11 ≠ 9) (h10 : 98 % 11 ≠ 10) (h13 : 98 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 98))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 98 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_99 (hm : 99 % 10 = 7) (h2 : 99 % 11 ≠ 2) (h9 : 99 % 11 ≠ 9) (h10 : 99 % 11 ≠ 10) (h13 : 99 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 99))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 99 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_100 (hm : 100 % 10 = 7) (h2 : 100 % 11 ≠ 2) (h9 : 100 % 11 ≠ 9) (h10 : 100 % 11 ≠ 10) (h13 : 100 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 100))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 100 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_101 (hm : 101 % 10 = 7) (h2 : 101 % 11 ≠ 2) (h9 : 101 % 11 ≠ 9) (h10 : 101 % 11 ≠ 10) (h13 : 101 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 101))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 101 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_102 (hm : 102 % 10 = 7) (h2 : 102 % 11 ≠ 2) (h9 : 102 % 11 ≠ 9) (h10 : 102 % 11 ≠ 10) (h13 : 102 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 102))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 102 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_103 (hm : 103 % 10 = 7) (h2 : 103 % 11 ≠ 2) (h9 : 103 % 11 ≠ 9) (h10 : 103 % 11 ≠ 10) (h13 : 103 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 103))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 103 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_104 (hm : 104 % 10 = 7) (h2 : 104 % 11 ≠ 2) (h9 : 104 % 11 ≠ 9) (h10 : 104 % 11 ≠ 10) (h13 : 104 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 104))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 104 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_105 (hm : 105 % 10 = 7) (h2 : 105 % 11 ≠ 2) (h9 : 105 % 11 ≠ 9) (h10 : 105 % 11 ≠ 10) (h13 : 105 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 105))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 105 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_106 (hm : 106 % 10 = 7) (h2 : 106 % 11 ≠ 2) (h9 : 106 % 11 ≠ 9) (h10 : 106 % 11 ≠ 10) (h13 : 106 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 106))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 106 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_107 (hm : 107 % 10 = 7) (h2 : 107 % 11 ≠ 2) (h9 : 107 % 11 ≠ 9) (h10 : 107 % 11 ≠ 10) (h13 : 107 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 107))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 107 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  ⟨6, 48, 53, 72, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_108 (hm : 108 % 10 = 7) (h2 : 108 % 11 ≠ 2) (h9 : 108 % 11 ≠ 9) (h10 : 108 % 11 ≠ 10) (h13 : 108 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 108))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 108 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_109 (hm : 109 % 10 = 7) (h2 : 109 % 11 ≠ 2) (h9 : 109 % 11 ≠ 9) (h10 : 109 % 11 ≠ 10) (h13 : 109 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 109))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 109 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_110 (hm : 110 % 10 = 7) (h2 : 110 % 11 ≠ 2) (h9 : 110 % 11 ≠ 9) (h10 : 110 % 11 ≠ 10) (h13 : 110 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 110))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 110 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_111 (hm : 111 % 10 = 7) (h2 : 111 % 11 ≠ 2) (h9 : 111 % 11 ≠ 9) (h10 : 111 % 11 ≠ 10) (h13 : 111 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 111))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 111 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_112 (hm : 112 % 10 = 7) (h2 : 112 % 11 ≠ 2) (h9 : 112 % 11 ≠ 9) (h10 : 112 % 11 ≠ 10) (h13 : 112 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 112))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 112 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_113 (hm : 113 % 10 = 7) (h2 : 113 % 11 ≠ 2) (h9 : 113 % 11 ≠ 9) (h10 : 113 % 11 ≠ 10) (h13 : 113 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 113))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 113 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_114 (hm : 114 % 10 = 7) (h2 : 114 % 11 ≠ 2) (h9 : 114 % 11 ≠ 9) (h10 : 114 % 11 ≠ 10) (h13 : 114 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 114))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 114 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_115 (hm : 115 % 10 = 7) (h2 : 115 % 11 ≠ 2) (h9 : 115 % 11 ≠ 9) (h10 : 115 % 11 ≠ 10) (h13 : 115 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 115))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 115 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_116 (hm : 116 % 10 = 7) (h2 : 116 % 11 ≠ 2) (h9 : 116 % 11 ≠ 9) (h10 : 116 % 11 ≠ 10) (h13 : 116 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 116))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 116 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_117 (hm : 117 % 10 = 7) (h2 : 117 % 11 ≠ 2) (h9 : 117 % 11 ≠ 9) (h10 : 117 % 11 ≠ 10) (h13 : 117 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 117))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 117 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd (show (1 ^ 2 + 5 * 1 + 7) ∣ 117 by norm_num) (hd 1 (by norm_num))
private theorem exists_118 (hm : 118 % 10 = 7) (h2 : 118 % 11 ≠ 2) (h9 : 118 % 11 ≠ 9) (h10 : 118 % 11 ≠ 10) (h13 : 118 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 118))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 118 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_119 (hm : 119 % 10 = 7) (h2 : 119 % 11 ≠ 2) (h9 : 119 % 11 ≠ 9) (h10 : 119 % 11 ≠ 10) (h13 : 119 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 119))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 119 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_120 (hm : 120 % 10 = 7) (h2 : 120 % 11 ≠ 2) (h9 : 120 % 11 ≠ 9) (h10 : 120 % 11 ≠ 10) (h13 : 120 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 120))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 120 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_121 (hm : 121 % 10 = 7) (h2 : 121 % 11 ≠ 2) (h9 : 121 % 11 ≠ 9) (h10 : 121 % 11 ≠ 10) (h13 : 121 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 121))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 121 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_122 (hm : 122 % 10 = 7) (h2 : 122 % 11 ≠ 2) (h9 : 122 % 11 ≠ 9) (h10 : 122 % 11 ≠ 10) (h13 : 122 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 122))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 122 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_123 (hm : 123 % 10 = 7) (h2 : 123 % 11 ≠ 2) (h9 : 123 % 11 ≠ 9) (h10 : 123 % 11 ≠ 10) (h13 : 123 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 123))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 123 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_124 (hm : 124 % 10 = 7) (h2 : 124 % 11 ≠ 2) (h9 : 124 % 11 ≠ 9) (h10 : 124 % 11 ≠ 10) (h13 : 124 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 124))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 124 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_125 (hm : 125 % 10 = 7) (h2 : 125 % 11 ≠ 2) (h9 : 125 % 11 ≠ 9) (h10 : 125 % 11 ≠ 10) (h13 : 125 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 125))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 125 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_126 (hm : 126 % 10 = 7) (h2 : 126 % 11 ≠ 2) (h9 : 126 % 11 ≠ 9) (h10 : 126 % 11 ≠ 10) (h13 : 126 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 126))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 126 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_127 (hm : 127 % 10 = 7) (h2 : 127 % 11 ≠ 2) (h9 : 127 % 11 ≠ 9) (h10 : 127 % 11 ≠ 10) (h13 : 127 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 127))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 127 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  ⟨2, 20, 105, 107, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_128 (hm : 128 % 10 = 7) (h2 : 128 % 11 ≠ 2) (h9 : 128 % 11 ≠ 9) (h10 : 128 % 11 ≠ 10) (h13 : 128 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 128))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 128 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_129 (hm : 129 % 10 = 7) (h2 : 129 % 11 ≠ 2) (h9 : 129 % 11 ≠ 9) (h10 : 129 % 11 ≠ 10) (h13 : 129 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 129))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 129 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_130 (hm : 130 % 10 = 7) (h2 : 130 % 11 ≠ 2) (h9 : 130 % 11 ≠ 9) (h10 : 130 % 11 ≠ 10) (h13 : 130 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 130))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 130 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_131 (hm : 131 % 10 = 7) (h2 : 131 % 11 ≠ 2) (h9 : 131 % 11 ≠ 9) (h10 : 131 % 11 ≠ 10) (h13 : 131 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 131))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 131 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_132 (hm : 132 % 10 = 7) (h2 : 132 % 11 ≠ 2) (h9 : 132 % 11 ≠ 9) (h10 : 132 % 11 ≠ 10) (h13 : 132 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 132))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 132 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_133 (hm : 133 % 10 = 7) (h2 : 133 % 11 ≠ 2) (h9 : 133 % 11 ≠ 9) (h10 : 133 % 11 ≠ 10) (h13 : 133 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 133))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 133 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_134 (hm : 134 % 10 = 7) (h2 : 134 % 11 ≠ 2) (h9 : 134 % 11 ≠ 9) (h10 : 134 % 11 ≠ 10) (h13 : 134 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 134))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 134 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_135 (hm : 135 % 10 = 7) (h2 : 135 % 11 ≠ 2) (h9 : 135 % 11 ≠ 9) (h10 : 135 % 11 ≠ 10) (h13 : 135 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 135))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 135 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_136 (hm : 136 % 10 = 7) (h2 : 136 % 11 ≠ 2) (h9 : 136 % 11 ≠ 9) (h10 : 136 % 11 ≠ 10) (h13 : 136 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 136))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 136 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_137 (hm : 137 % 10 = 7) (h2 : 137 % 11 ≠ 2) (h9 : 137 % 11 ≠ 9) (h10 : 137 % 11 ≠ 10) (h13 : 137 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 137))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 137 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  ⟨3, 50, 84, 98, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_138 (hm : 138 % 10 = 7) (h2 : 138 % 11 ≠ 2) (h9 : 138 % 11 ≠ 9) (h10 : 138 % 11 ≠ 10) (h13 : 138 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 138))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 138 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_139 (hm : 139 % 10 = 7) (h2 : 139 % 11 ≠ 2) (h9 : 139 % 11 ≠ 9) (h10 : 139 % 11 ≠ 10) (h13 : 139 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 139))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 139 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_140 (hm : 140 % 10 = 7) (h2 : 140 % 11 ≠ 2) (h9 : 140 % 11 ≠ 9) (h10 : 140 % 11 ≠ 10) (h13 : 140 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 140))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 140 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_141 (hm : 141 % 10 = 7) (h2 : 141 % 11 ≠ 2) (h9 : 141 % 11 ≠ 9) (h10 : 141 % 11 ≠ 10) (h13 : 141 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 141))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 141 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_142 (hm : 142 % 10 = 7) (h2 : 142 % 11 ≠ 2) (h9 : 142 % 11 ≠ 9) (h10 : 142 % 11 ≠ 10) (h13 : 142 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 142))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 142 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_143 (hm : 143 % 10 = 7) (h2 : 143 % 11 ≠ 2) (h9 : 143 % 11 ≠ 9) (h10 : 143 % 11 ≠ 10) (h13 : 143 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 143))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 143 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_144 (hm : 144 % 10 = 7) (h2 : 144 % 11 ≠ 2) (h9 : 144 % 11 ≠ 9) (h10 : 144 % 11 ≠ 10) (h13 : 144 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 144))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 144 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_145 (hm : 145 % 10 = 7) (h2 : 145 % 11 ≠ 2) (h9 : 145 % 11 ≠ 9) (h10 : 145 % 11 ≠ 10) (h13 : 145 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 145))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 145 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_146 (hm : 146 % 10 = 7) (h2 : 146 % 11 ≠ 2) (h9 : 146 % 11 ≠ 9) (h10 : 146 % 11 ≠ 10) (h13 : 146 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 146))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 146 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_147 (hm : 147 % 10 = 7) (h2 : 147 % 11 ≠ 2) (h9 : 147 % 11 ≠ 9) (h10 : 147 % 11 ≠ 10) (h13 : 147 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 147))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 147 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd (show (2 ^ 2 + 5 * 2 + 7) ∣ 147 by norm_num) (hd 2 (by norm_num))
private theorem exists_148 (hm : 148 % 10 = 7) (h2 : 148 % 11 ≠ 2) (h9 : 148 % 11 ≠ 9) (h10 : 148 % 11 ≠ 10) (h13 : 148 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 148))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 148 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_149 (hm : 149 % 10 = 7) (h2 : 149 % 11 ≠ 2) (h9 : 149 % 11 ≠ 9) (h10 : 149 % 11 ≠ 10) (h13 : 149 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 149))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 149 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_150 (hm : 150 % 10 = 7) (h2 : 150 % 11 ≠ 2) (h9 : 150 % 11 ≠ 9) (h10 : 150 % 11 ≠ 10) (h13 : 150 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 150))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 150 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_151 (hm : 151 % 10 = 7) (h2 : 151 % 11 ≠ 2) (h9 : 151 % 11 ≠ 9) (h10 : 151 % 11 ≠ 10) (h13 : 151 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 151))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 151 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_152 (hm : 152 % 10 = 7) (h2 : 152 % 11 ≠ 2) (h9 : 152 % 11 ≠ 9) (h10 : 152 % 11 ≠ 10) (h13 : 152 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 152))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 152 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_153 (hm : 153 % 10 = 7) (h2 : 153 % 11 ≠ 2) (h9 : 153 % 11 ≠ 9) (h10 : 153 % 11 ≠ 10) (h13 : 153 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 153))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 153 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_154 (hm : 154 % 10 = 7) (h2 : 154 % 11 ≠ 2) (h9 : 154 % 11 ≠ 9) (h10 : 154 % 11 ≠ 10) (h13 : 154 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 154))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 154 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_155 (hm : 155 % 10 = 7) (h2 : 155 % 11 ≠ 2) (h9 : 155 % 11 ≠ 9) (h10 : 155 % 11 ≠ 10) (h13 : 155 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 155))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 155 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_156 (hm : 156 % 10 = 7) (h2 : 156 % 11 ≠ 2) (h9 : 156 % 11 ≠ 9) (h10 : 156 % 11 ≠ 10) (h13 : 156 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 156))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 156 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_157 (hm : 157 % 10 = 7) (h2 : 157 % 11 ≠ 2) (h9 : 157 % 11 ≠ 9) (h10 : 157 % 11 ≠ 10) (h13 : 157 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 157))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 157 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd (show (10 ^ 2 + 5 * 10 + 7) ∣ 157 by norm_num) (hd 10 (by norm_num))
private theorem exists_158 (hm : 158 % 10 = 7) (h2 : 158 % 11 ≠ 2) (h9 : 158 % 11 ≠ 9) (h10 : 158 % 11 ≠ 10) (h13 : 158 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 158))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 158 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_159 (hm : 159 % 10 = 7) (h2 : 159 % 11 ≠ 2) (h9 : 159 % 11 ≠ 9) (h10 : 159 % 11 ≠ 10) (h13 : 159 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 159))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 159 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_160 (hm : 160 % 10 = 7) (h2 : 160 % 11 ≠ 2) (h9 : 160 % 11 ≠ 9) (h10 : 160 % 11 ≠ 10) (h13 : 160 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 160))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 160 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_161 (hm : 161 % 10 = 7) (h2 : 161 % 11 ≠ 2) (h9 : 161 % 11 ≠ 9) (h10 : 161 % 11 ≠ 10) (h13 : 161 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 161))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 161 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_162 (hm : 162 % 10 = 7) (h2 : 162 % 11 ≠ 2) (h9 : 162 % 11 ≠ 9) (h10 : 162 % 11 ≠ 10) (h13 : 162 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 162))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 162 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_163 (hm : 163 % 10 = 7) (h2 : 163 % 11 ≠ 2) (h9 : 163 % 11 ≠ 9) (h10 : 163 % 11 ≠ 10) (h13 : 163 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 163))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 163 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_164 (hm : 164 % 10 = 7) (h2 : 164 % 11 ≠ 2) (h9 : 164 % 11 ≠ 9) (h10 : 164 % 11 ≠ 10) (h13 : 164 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 164))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 164 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_165 (hm : 165 % 10 = 7) (h2 : 165 % 11 ≠ 2) (h9 : 165 % 11 ≠ 9) (h10 : 165 % 11 ≠ 10) (h13 : 165 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 165))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 165 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_166 (hm : 166 % 10 = 7) (h2 : 166 % 11 ≠ 2) (h9 : 166 % 11 ≠ 9) (h10 : 166 % 11 ≠ 10) (h13 : 166 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 166))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 166 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_167 (hm : 167 % 10 = 7) (h2 : 167 % 11 ≠ 2) (h9 : 167 % 11 ≠ 9) (h10 : 167 % 11 ≠ 10) (h13 : 167 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 167))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 167 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd (by decide) h2
private theorem exists_168 (hm : 168 % 10 = 7) (h2 : 168 % 11 ≠ 2) (h9 : 168 % 11 ≠ 9) (h10 : 168 % 11 ≠ 10) (h13 : 168 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 168))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 168 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_169 (hm : 169 % 10 = 7) (h2 : 169 % 11 ≠ 2) (h9 : 169 % 11 ≠ 9) (h10 : 169 % 11 ≠ 10) (h13 : 169 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 169))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 169 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_170 (hm : 170 % 10 = 7) (h2 : 170 % 11 ≠ 2) (h9 : 170 % 11 ≠ 9) (h10 : 170 % 11 ≠ 10) (h13 : 170 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 170))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 170 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_171 (hm : 171 % 10 = 7) (h2 : 171 % 11 ≠ 2) (h9 : 171 % 11 ≠ 9) (h10 : 171 % 11 ≠ 10) (h13 : 171 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 171))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 171 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_172 (hm : 172 % 10 = 7) (h2 : 172 % 11 ≠ 2) (h9 : 172 % 11 ≠ 9) (h10 : 172 % 11 ≠ 10) (h13 : 172 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 172))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 172 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_173 (hm : 173 % 10 = 7) (h2 : 173 % 11 ≠ 2) (h9 : 173 % 11 ≠ 9) (h10 : 173 % 11 ≠ 10) (h13 : 173 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 173))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 173 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_174 (hm : 174 % 10 = 7) (h2 : 174 % 11 ≠ 2) (h9 : 174 % 11 ≠ 9) (h10 : 174 % 11 ≠ 10) (h13 : 174 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 174))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 174 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_175 (hm : 175 % 10 = 7) (h2 : 175 % 11 ≠ 2) (h9 : 175 % 11 ≠ 9) (h10 : 175 % 11 ≠ 10) (h13 : 175 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 175))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 175 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_176 (hm : 176 % 10 = 7) (h2 : 176 % 11 ≠ 2) (h9 : 176 % 11 ≠ 9) (h10 : 176 % 11 ≠ 10) (h13 : 176 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 176))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 176 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_177 (hm : 177 % 10 = 7) (h2 : 177 % 11 ≠ 2) (h9 : 177 % 11 ≠ 9) (h10 : 177 % 11 ≠ 10) (h13 : 177 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 177))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 177 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  ⟨3, 29, 145, 148, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_178 (hm : 178 % 10 = 7) (h2 : 178 % 11 ≠ 2) (h9 : 178 % 11 ≠ 9) (h10 : 178 % 11 ≠ 10) (h13 : 178 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 178))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 178 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_179 (hm : 179 % 10 = 7) (h2 : 179 % 11 ≠ 2) (h9 : 179 % 11 ≠ 9) (h10 : 179 % 11 ≠ 10) (h13 : 179 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 179))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 179 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_180 (hm : 180 % 10 = 7) (h2 : 180 % 11 ≠ 2) (h9 : 180 % 11 ≠ 9) (h10 : 180 % 11 ≠ 10) (h13 : 180 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 180))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 180 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)

private theorem block_18_42 (n : ℕ) (hlo : 18 ≤ n) (hhi : n ≤ 42) (h0 : n % 10 = 7) (h1 : n % 11 ≠ 2) (h2 : n % 11 ≠ 9) (h3 : n % 11 ≠ 10) (h4 : n % 13 ≠ 2) (h5 : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ n))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 := by
  interval_cases n
  · exact exists_18 h0 h1 h2 h3 h4 h5
  · exact exists_19 h0 h1 h2 h3 h4 h5
  · exact exists_20 h0 h1 h2 h3 h4 h5
  · exact exists_21 h0 h1 h2 h3 h4 h5
  · exact exists_22 h0 h1 h2 h3 h4 h5
  · exact exists_23 h0 h1 h2 h3 h4 h5
  · exact exists_24 h0 h1 h2 h3 h4 h5
  · exact exists_25 h0 h1 h2 h3 h4 h5
  · exact exists_26 h0 h1 h2 h3 h4 h5
  · exact exists_27 h0 h1 h2 h3 h4 h5
  · exact exists_28 h0 h1 h2 h3 h4 h5
  · exact exists_29 h0 h1 h2 h3 h4 h5
  · exact exists_30 h0 h1 h2 h3 h4 h5
  · exact exists_31 h0 h1 h2 h3 h4 h5
  · exact exists_32 h0 h1 h2 h3 h4 h5
  · exact exists_33 h0 h1 h2 h3 h4 h5
  · exact exists_34 h0 h1 h2 h3 h4 h5
  · exact exists_35 h0 h1 h2 h3 h4 h5
  · exact exists_36 h0 h1 h2 h3 h4 h5
  · exact exists_37 h0 h1 h2 h3 h4 h5
  · exact exists_38 h0 h1 h2 h3 h4 h5
  · exact exists_39 h0 h1 h2 h3 h4 h5
  · exact exists_40 h0 h1 h2 h3 h4 h5
  · exact exists_41 h0 h1 h2 h3 h4 h5
  · exact exists_42 h0 h1 h2 h3 h4 h5
private theorem block_43_67 (n : ℕ) (hlo : 43 ≤ n) (hhi : n ≤ 67) (h0 : n % 10 = 7) (h1 : n % 11 ≠ 2) (h2 : n % 11 ≠ 9) (h3 : n % 11 ≠ 10) (h4 : n % 13 ≠ 2) (h5 : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ n))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 := by
  interval_cases n
  · exact exists_43 h0 h1 h2 h3 h4 h5
  · exact exists_44 h0 h1 h2 h3 h4 h5
  · exact exists_45 h0 h1 h2 h3 h4 h5
  · exact exists_46 h0 h1 h2 h3 h4 h5
  · exact exists_47 h0 h1 h2 h3 h4 h5
  · exact exists_48 h0 h1 h2 h3 h4 h5
  · exact exists_49 h0 h1 h2 h3 h4 h5
  · exact exists_50 h0 h1 h2 h3 h4 h5
  · exact exists_51 h0 h1 h2 h3 h4 h5
  · exact exists_52 h0 h1 h2 h3 h4 h5
  · exact exists_53 h0 h1 h2 h3 h4 h5
  · exact exists_54 h0 h1 h2 h3 h4 h5
  · exact exists_55 h0 h1 h2 h3 h4 h5
  · exact exists_56 h0 h1 h2 h3 h4 h5
  · exact exists_57 h0 h1 h2 h3 h4 h5
  · exact exists_58 h0 h1 h2 h3 h4 h5
  · exact exists_59 h0 h1 h2 h3 h4 h5
  · exact exists_60 h0 h1 h2 h3 h4 h5
  · exact exists_61 h0 h1 h2 h3 h4 h5
  · exact exists_62 h0 h1 h2 h3 h4 h5
  · exact exists_63 h0 h1 h2 h3 h4 h5
  · exact exists_64 h0 h1 h2 h3 h4 h5
  · exact exists_65 h0 h1 h2 h3 h4 h5
  · exact exists_66 h0 h1 h2 h3 h4 h5
  · exact exists_67 h0 h1 h2 h3 h4 h5
private theorem block_68_92 (n : ℕ) (hlo : 68 ≤ n) (hhi : n ≤ 92) (h0 : n % 10 = 7) (h1 : n % 11 ≠ 2) (h2 : n % 11 ≠ 9) (h3 : n % 11 ≠ 10) (h4 : n % 13 ≠ 2) (h5 : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ n))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 := by
  interval_cases n
  · exact exists_68 h0 h1 h2 h3 h4 h5
  · exact exists_69 h0 h1 h2 h3 h4 h5
  · exact exists_70 h0 h1 h2 h3 h4 h5
  · exact exists_71 h0 h1 h2 h3 h4 h5
  · exact exists_72 h0 h1 h2 h3 h4 h5
  · exact exists_73 h0 h1 h2 h3 h4 h5
  · exact exists_74 h0 h1 h2 h3 h4 h5
  · exact exists_75 h0 h1 h2 h3 h4 h5
  · exact exists_76 h0 h1 h2 h3 h4 h5
  · exact exists_77 h0 h1 h2 h3 h4 h5
  · exact exists_78 h0 h1 h2 h3 h4 h5
  · exact exists_79 h0 h1 h2 h3 h4 h5
  · exact exists_80 h0 h1 h2 h3 h4 h5
  · exact exists_81 h0 h1 h2 h3 h4 h5
  · exact exists_82 h0 h1 h2 h3 h4 h5
  · exact exists_83 h0 h1 h2 h3 h4 h5
  · exact exists_84 h0 h1 h2 h3 h4 h5
  · exact exists_85 h0 h1 h2 h3 h4 h5
  · exact exists_86 h0 h1 h2 h3 h4 h5
  · exact exists_87 h0 h1 h2 h3 h4 h5
  · exact exists_88 h0 h1 h2 h3 h4 h5
  · exact exists_89 h0 h1 h2 h3 h4 h5
  · exact exists_90 h0 h1 h2 h3 h4 h5
  · exact exists_91 h0 h1 h2 h3 h4 h5
  · exact exists_92 h0 h1 h2 h3 h4 h5
private theorem block_93_117 (n : ℕ) (hlo : 93 ≤ n) (hhi : n ≤ 117) (h0 : n % 10 = 7) (h1 : n % 11 ≠ 2) (h2 : n % 11 ≠ 9) (h3 : n % 11 ≠ 10) (h4 : n % 13 ≠ 2) (h5 : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ n))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 := by
  interval_cases n
  · exact exists_93 h0 h1 h2 h3 h4 h5
  · exact exists_94 h0 h1 h2 h3 h4 h5
  · exact exists_95 h0 h1 h2 h3 h4 h5
  · exact exists_96 h0 h1 h2 h3 h4 h5
  · exact exists_97 h0 h1 h2 h3 h4 h5
  · exact exists_98 h0 h1 h2 h3 h4 h5
  · exact exists_99 h0 h1 h2 h3 h4 h5
  · exact exists_100 h0 h1 h2 h3 h4 h5
  · exact exists_101 h0 h1 h2 h3 h4 h5
  · exact exists_102 h0 h1 h2 h3 h4 h5
  · exact exists_103 h0 h1 h2 h3 h4 h5
  · exact exists_104 h0 h1 h2 h3 h4 h5
  · exact exists_105 h0 h1 h2 h3 h4 h5
  · exact exists_106 h0 h1 h2 h3 h4 h5
  · exact exists_107 h0 h1 h2 h3 h4 h5
  · exact exists_108 h0 h1 h2 h3 h4 h5
  · exact exists_109 h0 h1 h2 h3 h4 h5
  · exact exists_110 h0 h1 h2 h3 h4 h5
  · exact exists_111 h0 h1 h2 h3 h4 h5
  · exact exists_112 h0 h1 h2 h3 h4 h5
  · exact exists_113 h0 h1 h2 h3 h4 h5
  · exact exists_114 h0 h1 h2 h3 h4 h5
  · exact exists_115 h0 h1 h2 h3 h4 h5
  · exact exists_116 h0 h1 h2 h3 h4 h5
  · exact exists_117 h0 h1 h2 h3 h4 h5
private theorem block_118_142 (n : ℕ) (hlo : 118 ≤ n) (hhi : n ≤ 142) (h0 : n % 10 = 7) (h1 : n % 11 ≠ 2) (h2 : n % 11 ≠ 9) (h3 : n % 11 ≠ 10) (h4 : n % 13 ≠ 2) (h5 : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ n))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 := by
  interval_cases n
  · exact exists_118 h0 h1 h2 h3 h4 h5
  · exact exists_119 h0 h1 h2 h3 h4 h5
  · exact exists_120 h0 h1 h2 h3 h4 h5
  · exact exists_121 h0 h1 h2 h3 h4 h5
  · exact exists_122 h0 h1 h2 h3 h4 h5
  · exact exists_123 h0 h1 h2 h3 h4 h5
  · exact exists_124 h0 h1 h2 h3 h4 h5
  · exact exists_125 h0 h1 h2 h3 h4 h5
  · exact exists_126 h0 h1 h2 h3 h4 h5
  · exact exists_127 h0 h1 h2 h3 h4 h5
  · exact exists_128 h0 h1 h2 h3 h4 h5
  · exact exists_129 h0 h1 h2 h3 h4 h5
  · exact exists_130 h0 h1 h2 h3 h4 h5
  · exact exists_131 h0 h1 h2 h3 h4 h5
  · exact exists_132 h0 h1 h2 h3 h4 h5
  · exact exists_133 h0 h1 h2 h3 h4 h5
  · exact exists_134 h0 h1 h2 h3 h4 h5
  · exact exists_135 h0 h1 h2 h3 h4 h5
  · exact exists_136 h0 h1 h2 h3 h4 h5
  · exact exists_137 h0 h1 h2 h3 h4 h5
  · exact exists_138 h0 h1 h2 h3 h4 h5
  · exact exists_139 h0 h1 h2 h3 h4 h5
  · exact exists_140 h0 h1 h2 h3 h4 h5
  · exact exists_141 h0 h1 h2 h3 h4 h5
  · exact exists_142 h0 h1 h2 h3 h4 h5
private theorem block_143_167 (n : ℕ) (hlo : 143 ≤ n) (hhi : n ≤ 167) (h0 : n % 10 = 7) (h1 : n % 11 ≠ 2) (h2 : n % 11 ≠ 9) (h3 : n % 11 ≠ 10) (h4 : n % 13 ≠ 2) (h5 : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ n))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 := by
  interval_cases n
  · exact exists_143 h0 h1 h2 h3 h4 h5
  · exact exists_144 h0 h1 h2 h3 h4 h5
  · exact exists_145 h0 h1 h2 h3 h4 h5
  · exact exists_146 h0 h1 h2 h3 h4 h5
  · exact exists_147 h0 h1 h2 h3 h4 h5
  · exact exists_148 h0 h1 h2 h3 h4 h5
  · exact exists_149 h0 h1 h2 h3 h4 h5
  · exact exists_150 h0 h1 h2 h3 h4 h5
  · exact exists_151 h0 h1 h2 h3 h4 h5
  · exact exists_152 h0 h1 h2 h3 h4 h5
  · exact exists_153 h0 h1 h2 h3 h4 h5
  · exact exists_154 h0 h1 h2 h3 h4 h5
  · exact exists_155 h0 h1 h2 h3 h4 h5
  · exact exists_156 h0 h1 h2 h3 h4 h5
  · exact exists_157 h0 h1 h2 h3 h4 h5
  · exact exists_158 h0 h1 h2 h3 h4 h5
  · exact exists_159 h0 h1 h2 h3 h4 h5
  · exact exists_160 h0 h1 h2 h3 h4 h5
  · exact exists_161 h0 h1 h2 h3 h4 h5
  · exact exists_162 h0 h1 h2 h3 h4 h5
  · exact exists_163 h0 h1 h2 h3 h4 h5
  · exact exists_164 h0 h1 h2 h3 h4 h5
  · exact exists_165 h0 h1 h2 h3 h4 h5
  · exact exists_166 h0 h1 h2 h3 h4 h5
  · exact exists_167 h0 h1 h2 h3 h4 h5
private theorem block_168_180 (n : ℕ) (hlo : 168 ≤ n) (hhi : n ≤ 180) (h0 : n % 10 = 7) (h1 : n % 11 ≠ 2) (h2 : n % 11 ≠ 9) (h3 : n % 11 ≠ 10) (h4 : n % 13 ≠ 2) (h5 : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ n))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 := by
  interval_cases n
  · exact exists_168 h0 h1 h2 h3 h4 h5
  · exact exists_169 h0 h1 h2 h3 h4 h5
  · exact exists_170 h0 h1 h2 h3 h4 h5
  · exact exists_171 h0 h1 h2 h3 h4 h5
  · exact exists_172 h0 h1 h2 h3 h4 h5
  · exact exists_173 h0 h1 h2 h3 h4 h5
  · exact exists_174 h0 h1 h2 h3 h4 h5
  · exact exists_175 h0 h1 h2 h3 h4 h5
  · exact exists_176 h0 h1 h2 h3 h4 h5
  · exact exists_177 h0 h1 h2 h3 h4 h5
  · exact exists_178 h0 h1 h2 h3 h4 h5
  · exact exists_179 h0 h1 h2 h3 h4 h5
  · exact exists_180 h0 h1 h2 h3 h4 h5

private theorem of_range (n : ℕ) (hlo : 18 ≤ n) (hN : n ≤ 180) (h0 : n % 10 = 7) (h1 : n % 11 ≠ 2) (h2 : n % 11 ≠ 9) (h3 : n % 11 ≠ 10) (h4 : n % 13 ≠ 2) (h5 : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ n))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 := by
  rcases Nat.lt_or_ge n 43 with h43 | h43
  · exact block_18_42 n hlo (Nat.lt_succ_iff.mp h43) h0 h1 h2 h3 h4 h5
  rcases Nat.lt_or_ge n 68 with h68 | h68
  · exact block_43_67 n h43 (Nat.lt_succ_iff.mp h68) h0 h1 h2 h3 h4 h5
  rcases Nat.lt_or_ge n 93 with h93 | h93
  · exact block_68_92 n h68 (Nat.lt_succ_iff.mp h93) h0 h1 h2 h3 h4 h5
  rcases Nat.lt_or_ge n 118 with h118 | h118
  · exact block_93_117 n h93 (Nat.lt_succ_iff.mp h118) h0 h1 h2 h3 h4 h5
  rcases Nat.lt_or_ge n 143 with h143 | h143
  · exact block_118_142 n h118 (Nat.lt_succ_iff.mp h143) h0 h1 h2 h3 h4 h5
  rcases Nat.lt_or_ge n 168 with h168 | h168
  · exact block_143_167 n h143 (Nat.lt_succ_iff.mp h168) h0 h1 h2 h3 h4 h5
  exact block_168_180 n h168 hN h0 h1 h2 h3 h4 h5

def H1 : Prop := ∀ n : ℕ, 17 < n → n ≤ 180 → n % 10 = 7 → n % 11 ≠ 2 → n % 11 ≠ 9 → n % 11 ≠ 10 → n % 13 ≠ 2 → (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ n)) → ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2

def H2 : Prop := ∀ n : ℕ, 180 < n → n % 10 = 7 → n % 11 ≠ 2 → n % 11 ≠ 9 → n % 11 ≠ 10 → n % 13 ≠ 2 → (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ n)) → ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1 h2 h3 h4 h5
  have hl : 18 ≤ n := by omega
  exact of_range n hl hhi h0 h1 h2 h3 h4 h5

theorem main : H1 → H2 → OMA.R_oeis_a230121_R1_H2_R1.H2 := by
  intro h1 h2 n a0 hlo a1 a2 a3 a4 a5
  by_cases hle : n ≤ 180
  · exact h1 n hlo hle a0 a1 a2 a3 a4 a5
  · exact h2 n (by omega) a0 a1 a2 a3 a4 a5

end OMA.R_oeis_a230121_R1_H2_R1_H2_R1
