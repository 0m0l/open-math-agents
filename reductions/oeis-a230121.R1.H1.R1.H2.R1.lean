import OMAReductions.R_oeis_a230121_R1_H1_R1
import Mathlib

/-! Threshold split for H2 of oeis-a230121.R1.H1.R1 at n = 160 (cases in [6, 160]). -/

namespace OMA.R_oeis_a230121_R1_H1_R1_H2_R1

private theorem exists_6 (hm : 6 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 6))) (h9 : 6 % 11 ≠ 9) (h10 : 6 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 6 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_7 (hm : 7 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 7))) (h9 : 7 % 11 ≠ 9) (h10 : 7 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 7 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_8 (hm : 8 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 8))) (h9 : 8 % 11 ≠ 9) (h10 : 8 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 8 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_9 (hm : 9 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 9))) (h9 : 9 % 11 ≠ 9) (h10 : 9 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 9 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_10 (hm : 10 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 10))) (h9 : 10 % 11 ≠ 9) (h10 : 10 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 10 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_11 (hm : 11 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 11))) (h9 : 11 % 11 ≠ 9) (h10 : 11 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 11 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_12 (hm : 12 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 12))) (h9 : 12 % 11 ≠ 9) (h10 : 12 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 12 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_13 (hm : 13 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 13))) (h9 : 13 % 11 ≠ 9) (h10 : 13 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 13 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_14 (hm : 14 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 14))) (h9 : 14 % 11 ≠ 9) (h10 : 14 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 14 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_15 (hm : 15 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 15))) (h9 : 15 % 11 ≠ 9) (h10 : 15 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 15 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  ⟨1, 4, 10, 11, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_16 (hm : 16 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 16))) (h9 : 16 % 11 ≠ 9) (h10 : 16 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 16 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_17 (hm : 17 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 17))) (h9 : 17 % 11 ≠ 9) (h10 : 17 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 17 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_18 (hm : 18 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 18))) (h9 : 18 % 11 ≠ 9) (h10 : 18 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 18 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_19 (hm : 19 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 19))) (h9 : 19 % 11 ≠ 9) (h10 : 19 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 19 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_20 (hm : 20 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 20))) (h9 : 20 % 11 ≠ 9) (h10 : 20 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 20 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_21 (hm : 21 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 21))) (h9 : 21 % 11 ≠ 9) (h10 : 21 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 21 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_22 (hm : 22 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 22))) (h9 : 22 % 11 ≠ 9) (h10 : 22 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 22 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_23 (hm : 23 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 23))) (h9 : 23 % 11 ≠ 9) (h10 : 23 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 23 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_24 (hm : 24 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 24))) (h9 : 24 % 11 ≠ 9) (h10 : 24 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 24 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_25 (hm : 25 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 25))) (h9 : 25 % 11 ≠ 9) (h10 : 25 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 25 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  ⟨2, 9, 14, 17, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_26 (hm : 26 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 26))) (h9 : 26 % 11 ≠ 9) (h10 : 26 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 26 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_27 (hm : 27 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 27))) (h9 : 27 % 11 ≠ 9) (h10 : 27 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 27 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_28 (hm : 28 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 28))) (h9 : 28 % 11 ≠ 9) (h10 : 28 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 28 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_29 (hm : 29 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 29))) (h9 : 29 % 11 ≠ 9) (h10 : 29 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 29 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_30 (hm : 30 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 30))) (h9 : 30 % 11 ≠ 9) (h10 : 30 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 30 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_31 (hm : 31 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 31))) (h9 : 31 % 11 ≠ 9) (h10 : 31 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 31 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_32 (hm : 32 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 32))) (h9 : 32 % 11 ≠ 9) (h10 : 32 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 32 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_33 (hm : 33 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 33))) (h9 : 33 % 11 ≠ 9) (h10 : 33 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 33 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_34 (hm : 34 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 34))) (h9 : 34 % 11 ≠ 9) (h10 : 34 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 34 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_35 (hm : 35 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 35))) (h9 : 35 % 11 ≠ 9) (h10 : 35 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 35 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  ⟨3, 6, 26, 27, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_36 (hm : 36 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 36))) (h9 : 36 % 11 ≠ 9) (h10 : 36 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 36 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_37 (hm : 37 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 37))) (h9 : 37 % 11 ≠ 9) (h10 : 37 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 37 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_38 (hm : 38 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 38))) (h9 : 38 % 11 ≠ 9) (h10 : 38 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 38 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_39 (hm : 39 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 39))) (h9 : 39 % 11 ≠ 9) (h10 : 39 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 39 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_40 (hm : 40 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 40))) (h9 : 40 % 11 ≠ 9) (h10 : 40 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 40 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_41 (hm : 41 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 41))) (h9 : 41 % 11 ≠ 9) (h10 : 41 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 41 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_42 (hm : 42 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 42))) (h9 : 42 % 11 ≠ 9) (h10 : 42 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 42 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_43 (hm : 43 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 43))) (h9 : 43 % 11 ≠ 9) (h10 : 43 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 43 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_44 (hm : 44 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 44))) (h9 : 44 % 11 ≠ 9) (h10 : 44 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 44 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_45 (hm : 45 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 45))) (h9 : 45 % 11 ≠ 9) (h10 : 45 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 45 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  ⟨1, 8, 36, 37, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_46 (hm : 46 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 46))) (h9 : 46 % 11 ≠ 9) (h10 : 46 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 46 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_47 (hm : 47 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 47))) (h9 : 47 % 11 ≠ 9) (h10 : 47 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 47 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_48 (hm : 48 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 48))) (h9 : 48 % 11 ≠ 9) (h10 : 48 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 48 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_49 (hm : 49 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 49))) (h9 : 49 % 11 ≠ 9) (h10 : 49 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 49 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_50 (hm : 50 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 50))) (h9 : 50 % 11 ≠ 9) (h10 : 50 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 50 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_51 (hm : 51 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 51))) (h9 : 51 % 11 ≠ 9) (h10 : 51 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 51 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_52 (hm : 52 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 52))) (h9 : 52 % 11 ≠ 9) (h10 : 52 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 52 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_53 (hm : 53 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 53))) (h9 : 53 % 11 ≠ 9) (h10 : 53 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 53 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_54 (hm : 54 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 54))) (h9 : 54 % 11 ≠ 9) (h10 : 54 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 54 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_55 (hm : 55 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 55))) (h9 : 55 % 11 ≠ 9) (h10 : 55 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 55 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  ⟨1, 9, 45, 46, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_56 (hm : 56 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 56))) (h9 : 56 % 11 ≠ 9) (h10 : 56 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 56 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_57 (hm : 57 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 57))) (h9 : 57 % 11 ≠ 9) (h10 : 57 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 57 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_58 (hm : 58 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 58))) (h9 : 58 % 11 ≠ 9) (h10 : 58 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 58 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_59 (hm : 59 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 59))) (h9 : 59 % 11 ≠ 9) (h10 : 59 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 59 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_60 (hm : 60 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 60))) (h9 : 60 % 11 ≠ 9) (h10 : 60 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 60 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_61 (hm : 61 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 61))) (h9 : 61 % 11 ≠ 9) (h10 : 61 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 61 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_62 (hm : 62 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 62))) (h9 : 62 % 11 ≠ 9) (h10 : 62 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 62 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_63 (hm : 63 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 63))) (h9 : 63 % 11 ≠ 9) (h10 : 63 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 63 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_64 (hm : 64 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 64))) (h9 : 64 % 11 ≠ 9) (h10 : 64 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 64 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_65 (hm : 65 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 65))) (h9 : 65 % 11 ≠ 9) (h10 : 65 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 65 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd (by decide) h10
private theorem exists_66 (hm : 66 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 66))) (h9 : 66 % 11 ≠ 9) (h10 : 66 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 66 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_67 (hm : 67 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 67))) (h9 : 67 % 11 ≠ 9) (h10 : 67 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 67 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_68 (hm : 68 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 68))) (h9 : 68 % 11 ≠ 9) (h10 : 68 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 68 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_69 (hm : 69 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 69))) (h9 : 69 % 11 ≠ 9) (h10 : 69 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 69 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_70 (hm : 70 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 70))) (h9 : 70 % 11 ≠ 9) (h10 : 70 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 70 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_71 (hm : 71 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 71))) (h9 : 71 % 11 ≠ 9) (h10 : 71 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 71 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_72 (hm : 72 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 72))) (h9 : 72 % 11 ≠ 9) (h10 : 72 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 72 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_73 (hm : 73 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 73))) (h9 : 73 % 11 ≠ 9) (h10 : 73 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 73 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_74 (hm : 74 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 74))) (h9 : 74 % 11 ≠ 9) (h10 : 74 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 74 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_75 (hm : 75 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 75))) (h9 : 75 % 11 ≠ 9) (h10 : 75 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 75 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd (by decide) h9
private theorem exists_76 (hm : 76 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 76))) (h9 : 76 % 11 ≠ 9) (h10 : 76 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 76 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_77 (hm : 77 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 77))) (h9 : 77 % 11 ≠ 9) (h10 : 77 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 77 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_78 (hm : 78 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 78))) (h9 : 78 % 11 ≠ 9) (h10 : 78 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 78 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_79 (hm : 79 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 79))) (h9 : 79 % 11 ≠ 9) (h10 : 79 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 79 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_80 (hm : 80 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 80))) (h9 : 80 % 11 ≠ 9) (h10 : 80 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 80 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_81 (hm : 81 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 81))) (h9 : 81 % 11 ≠ 9) (h10 : 81 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 81 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_82 (hm : 82 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 82))) (h9 : 82 % 11 ≠ 9) (h10 : 82 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 82 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_83 (hm : 83 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 83))) (h9 : 83 % 11 ≠ 9) (h10 : 83 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 83 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_84 (hm : 84 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 84))) (h9 : 84 % 11 ≠ 9) (h10 : 84 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 84 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_85 (hm : 85 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 85))) (h9 : 85 % 11 ≠ 9) (h10 : 85 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 85 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  ⟨3, 11, 71, 72, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_86 (hm : 86 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 86))) (h9 : 86 % 11 ≠ 9) (h10 : 86 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 86 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_87 (hm : 87 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 87))) (h9 : 87 % 11 ≠ 9) (h10 : 87 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 87 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_88 (hm : 88 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 88))) (h9 : 88 % 11 ≠ 9) (h10 : 88 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 88 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_89 (hm : 89 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 89))) (h9 : 89 % 11 ≠ 9) (h10 : 89 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 89 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_90 (hm : 90 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 90))) (h9 : 90 % 11 ≠ 9) (h10 : 90 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 90 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_91 (hm : 91 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 91))) (h9 : 91 % 11 ≠ 9) (h10 : 91 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 91 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_92 (hm : 92 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 92))) (h9 : 92 % 11 ≠ 9) (h10 : 92 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 92 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_93 (hm : 93 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 93))) (h9 : 93 % 11 ≠ 9) (h10 : 93 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 93 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_94 (hm : 94 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 94))) (h9 : 94 % 11 ≠ 9) (h10 : 94 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 94 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_95 (hm : 95 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 95))) (h9 : 95 % 11 ≠ 9) (h10 : 95 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 95 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  ⟨5, 16, 74, 76, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_96 (hm : 96 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 96))) (h9 : 96 % 11 ≠ 9) (h10 : 96 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 96 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_97 (hm : 97 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 97))) (h9 : 97 % 11 ≠ 9) (h10 : 97 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 97 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_98 (hm : 98 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 98))) (h9 : 98 % 11 ≠ 9) (h10 : 98 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 98 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_99 (hm : 99 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 99))) (h9 : 99 % 11 ≠ 9) (h10 : 99 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 99 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_100 (hm : 100 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 100))) (h9 : 100 % 11 ≠ 9) (h10 : 100 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 100 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_101 (hm : 101 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 101))) (h9 : 101 % 11 ≠ 9) (h10 : 101 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 101 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_102 (hm : 102 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 102))) (h9 : 102 % 11 ≠ 9) (h10 : 102 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 102 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_103 (hm : 103 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 103))) (h9 : 103 % 11 ≠ 9) (h10 : 103 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 103 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_104 (hm : 104 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 104))) (h9 : 104 % 11 ≠ 9) (h10 : 104 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 104 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_105 (hm : 105 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 105))) (h9 : 105 % 11 ≠ 9) (h10 : 105 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 105 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd (show (2 ^ 2 + 5 * 2 + 7) ∣ 105 by norm_num) (hd 2 (by norm_num))
private theorem exists_106 (hm : 106 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 106))) (h9 : 106 % 11 ≠ 9) (h10 : 106 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 106 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_107 (hm : 107 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 107))) (h9 : 107 % 11 ≠ 9) (h10 : 107 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 107 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_108 (hm : 108 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 108))) (h9 : 108 % 11 ≠ 9) (h10 : 108 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 108 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_109 (hm : 109 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 109))) (h9 : 109 % 11 ≠ 9) (h10 : 109 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 109 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_110 (hm : 110 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 110))) (h9 : 110 % 11 ≠ 9) (h10 : 110 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 110 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_111 (hm : 111 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 111))) (h9 : 111 % 11 ≠ 9) (h10 : 111 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 111 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_112 (hm : 112 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 112))) (h9 : 112 % 11 ≠ 9) (h10 : 112 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 112 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_113 (hm : 113 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 113))) (h9 : 113 % 11 ≠ 9) (h10 : 113 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 113 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_114 (hm : 114 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 114))) (h9 : 114 % 11 ≠ 9) (h10 : 114 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 114 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_115 (hm : 115 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 115))) (h9 : 115 % 11 ≠ 9) (h10 : 115 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 115 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  ⟨6, 25, 84, 88, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_116 (hm : 116 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 116))) (h9 : 116 % 11 ≠ 9) (h10 : 116 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 116 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_117 (hm : 117 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 117))) (h9 : 117 % 11 ≠ 9) (h10 : 117 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 117 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_118 (hm : 118 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 118))) (h9 : 118 % 11 ≠ 9) (h10 : 118 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 118 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_119 (hm : 119 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 119))) (h9 : 119 % 11 ≠ 9) (h10 : 119 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 119 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_120 (hm : 120 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 120))) (h9 : 120 % 11 ≠ 9) (h10 : 120 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 120 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_121 (hm : 121 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 121))) (h9 : 121 % 11 ≠ 9) (h10 : 121 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 121 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_122 (hm : 122 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 122))) (h9 : 122 % 11 ≠ 9) (h10 : 122 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 122 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_123 (hm : 123 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 123))) (h9 : 123 % 11 ≠ 9) (h10 : 123 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 123 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_124 (hm : 124 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 124))) (h9 : 124 % 11 ≠ 9) (h10 : 124 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 124 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_125 (hm : 125 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 125))) (h9 : 125 % 11 ≠ 9) (h10 : 125 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 125 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  ⟨1, 20, 104, 106, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_126 (hm : 126 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 126))) (h9 : 126 % 11 ≠ 9) (h10 : 126 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 126 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_127 (hm : 127 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 127))) (h9 : 127 % 11 ≠ 9) (h10 : 127 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 127 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_128 (hm : 128 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 128))) (h9 : 128 % 11 ≠ 9) (h10 : 128 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 128 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_129 (hm : 129 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 129))) (h9 : 129 % 11 ≠ 9) (h10 : 129 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 129 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_130 (hm : 130 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 130))) (h9 : 130 % 11 ≠ 9) (h10 : 130 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 130 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_131 (hm : 131 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 131))) (h9 : 131 % 11 ≠ 9) (h10 : 131 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 131 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_132 (hm : 132 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 132))) (h9 : 132 % 11 ≠ 9) (h10 : 132 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 132 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_133 (hm : 133 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 133))) (h9 : 133 % 11 ≠ 9) (h10 : 133 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 133 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_134 (hm : 134 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 134))) (h9 : 134 % 11 ≠ 9) (h10 : 134 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 134 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_135 (hm : 135 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 135))) (h9 : 135 % 11 ≠ 9) (h10 : 135 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 135 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  ⟨1, 53, 81, 97, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_136 (hm : 136 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 136))) (h9 : 136 % 11 ≠ 9) (h10 : 136 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 136 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_137 (hm : 137 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 137))) (h9 : 137 % 11 ≠ 9) (h10 : 137 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 137 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_138 (hm : 138 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 138))) (h9 : 138 % 11 ≠ 9) (h10 : 138 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 138 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_139 (hm : 139 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 139))) (h9 : 139 % 11 ≠ 9) (h10 : 139 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 139 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_140 (hm : 140 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 140))) (h9 : 140 % 11 ≠ 9) (h10 : 140 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 140 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_141 (hm : 141 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 141))) (h9 : 141 % 11 ≠ 9) (h10 : 141 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 141 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_142 (hm : 142 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 142))) (h9 : 142 % 11 ≠ 9) (h10 : 142 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 142 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_143 (hm : 143 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 143))) (h9 : 143 % 11 ≠ 9) (h10 : 143 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 143 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_144 (hm : 144 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 144))) (h9 : 144 % 11 ≠ 9) (h10 : 144 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 144 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_145 (hm : 145 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 145))) (h9 : 145 % 11 ≠ 9) (h10 : 145 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 145 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  ⟨1, 30, 114, 118, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_146 (hm : 146 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 146))) (h9 : 146 % 11 ≠ 9) (h10 : 146 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 146 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_147 (hm : 147 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 147))) (h9 : 147 % 11 ≠ 9) (h10 : 147 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 147 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_148 (hm : 148 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 148))) (h9 : 148 % 11 ≠ 9) (h10 : 148 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 148 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_149 (hm : 149 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 149))) (h9 : 149 % 11 ≠ 9) (h10 : 149 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 149 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_150 (hm : 150 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 150))) (h9 : 150 % 11 ≠ 9) (h10 : 150 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 150 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_151 (hm : 151 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 151))) (h9 : 151 % 11 ≠ 9) (h10 : 151 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 151 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_152 (hm : 152 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 152))) (h9 : 152 % 11 ≠ 9) (h10 : 152 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 152 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_153 (hm : 153 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 153))) (h9 : 153 % 11 ≠ 9) (h10 : 153 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 153 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_154 (hm : 154 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 154))) (h9 : 154 % 11 ≠ 9) (h10 : 154 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 154 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_155 (hm : 155 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 155))) (h9 : 155 % 11 ≠ 9) (h10 : 155 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 155 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd (show (3 ^ 2 + 5 * 3 + 7) ∣ 155 by norm_num) (hd 3 (by norm_num))
private theorem exists_156 (hm : 156 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 156))) (h9 : 156 % 11 ≠ 9) (h10 : 156 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 156 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_157 (hm : 157 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 157))) (h9 : 157 % 11 ≠ 9) (h10 : 157 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 157 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_158 (hm : 158 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 158))) (h9 : 158 % 11 ≠ 9) (h10 : 158 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 158 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_159 (hm : 159 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 159))) (h9 : 159 % 11 ≠ 9) (h10 : 159 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 159 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_160 (hm : 160 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 160))) (h9 : 160 % 11 ≠ 9) (h10 : 160 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 160 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)

private theorem block_6_30 (n : ℕ) (hlo : 6 ≤ n) (hhi : n ≤ 30) (h0 : n % 10 = 5) (h1 : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ n))) (h2 : n % 11 ≠ 9) (h3 : n % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 := by
  interval_cases n
  · exact exists_6 h0 h1 h2 h3
  · exact exists_7 h0 h1 h2 h3
  · exact exists_8 h0 h1 h2 h3
  · exact exists_9 h0 h1 h2 h3
  · exact exists_10 h0 h1 h2 h3
  · exact exists_11 h0 h1 h2 h3
  · exact exists_12 h0 h1 h2 h3
  · exact exists_13 h0 h1 h2 h3
  · exact exists_14 h0 h1 h2 h3
  · exact exists_15 h0 h1 h2 h3
  · exact exists_16 h0 h1 h2 h3
  · exact exists_17 h0 h1 h2 h3
  · exact exists_18 h0 h1 h2 h3
  · exact exists_19 h0 h1 h2 h3
  · exact exists_20 h0 h1 h2 h3
  · exact exists_21 h0 h1 h2 h3
  · exact exists_22 h0 h1 h2 h3
  · exact exists_23 h0 h1 h2 h3
  · exact exists_24 h0 h1 h2 h3
  · exact exists_25 h0 h1 h2 h3
  · exact exists_26 h0 h1 h2 h3
  · exact exists_27 h0 h1 h2 h3
  · exact exists_28 h0 h1 h2 h3
  · exact exists_29 h0 h1 h2 h3
  · exact exists_30 h0 h1 h2 h3
private theorem block_31_55 (n : ℕ) (hlo : 31 ≤ n) (hhi : n ≤ 55) (h0 : n % 10 = 5) (h1 : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ n))) (h2 : n % 11 ≠ 9) (h3 : n % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 := by
  interval_cases n
  · exact exists_31 h0 h1 h2 h3
  · exact exists_32 h0 h1 h2 h3
  · exact exists_33 h0 h1 h2 h3
  · exact exists_34 h0 h1 h2 h3
  · exact exists_35 h0 h1 h2 h3
  · exact exists_36 h0 h1 h2 h3
  · exact exists_37 h0 h1 h2 h3
  · exact exists_38 h0 h1 h2 h3
  · exact exists_39 h0 h1 h2 h3
  · exact exists_40 h0 h1 h2 h3
  · exact exists_41 h0 h1 h2 h3
  · exact exists_42 h0 h1 h2 h3
  · exact exists_43 h0 h1 h2 h3
  · exact exists_44 h0 h1 h2 h3
  · exact exists_45 h0 h1 h2 h3
  · exact exists_46 h0 h1 h2 h3
  · exact exists_47 h0 h1 h2 h3
  · exact exists_48 h0 h1 h2 h3
  · exact exists_49 h0 h1 h2 h3
  · exact exists_50 h0 h1 h2 h3
  · exact exists_51 h0 h1 h2 h3
  · exact exists_52 h0 h1 h2 h3
  · exact exists_53 h0 h1 h2 h3
  · exact exists_54 h0 h1 h2 h3
  · exact exists_55 h0 h1 h2 h3
private theorem block_56_80 (n : ℕ) (hlo : 56 ≤ n) (hhi : n ≤ 80) (h0 : n % 10 = 5) (h1 : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ n))) (h2 : n % 11 ≠ 9) (h3 : n % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 := by
  interval_cases n
  · exact exists_56 h0 h1 h2 h3
  · exact exists_57 h0 h1 h2 h3
  · exact exists_58 h0 h1 h2 h3
  · exact exists_59 h0 h1 h2 h3
  · exact exists_60 h0 h1 h2 h3
  · exact exists_61 h0 h1 h2 h3
  · exact exists_62 h0 h1 h2 h3
  · exact exists_63 h0 h1 h2 h3
  · exact exists_64 h0 h1 h2 h3
  · exact exists_65 h0 h1 h2 h3
  · exact exists_66 h0 h1 h2 h3
  · exact exists_67 h0 h1 h2 h3
  · exact exists_68 h0 h1 h2 h3
  · exact exists_69 h0 h1 h2 h3
  · exact exists_70 h0 h1 h2 h3
  · exact exists_71 h0 h1 h2 h3
  · exact exists_72 h0 h1 h2 h3
  · exact exists_73 h0 h1 h2 h3
  · exact exists_74 h0 h1 h2 h3
  · exact exists_75 h0 h1 h2 h3
  · exact exists_76 h0 h1 h2 h3
  · exact exists_77 h0 h1 h2 h3
  · exact exists_78 h0 h1 h2 h3
  · exact exists_79 h0 h1 h2 h3
  · exact exists_80 h0 h1 h2 h3
private theorem block_81_105 (n : ℕ) (hlo : 81 ≤ n) (hhi : n ≤ 105) (h0 : n % 10 = 5) (h1 : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ n))) (h2 : n % 11 ≠ 9) (h3 : n % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 := by
  interval_cases n
  · exact exists_81 h0 h1 h2 h3
  · exact exists_82 h0 h1 h2 h3
  · exact exists_83 h0 h1 h2 h3
  · exact exists_84 h0 h1 h2 h3
  · exact exists_85 h0 h1 h2 h3
  · exact exists_86 h0 h1 h2 h3
  · exact exists_87 h0 h1 h2 h3
  · exact exists_88 h0 h1 h2 h3
  · exact exists_89 h0 h1 h2 h3
  · exact exists_90 h0 h1 h2 h3
  · exact exists_91 h0 h1 h2 h3
  · exact exists_92 h0 h1 h2 h3
  · exact exists_93 h0 h1 h2 h3
  · exact exists_94 h0 h1 h2 h3
  · exact exists_95 h0 h1 h2 h3
  · exact exists_96 h0 h1 h2 h3
  · exact exists_97 h0 h1 h2 h3
  · exact exists_98 h0 h1 h2 h3
  · exact exists_99 h0 h1 h2 h3
  · exact exists_100 h0 h1 h2 h3
  · exact exists_101 h0 h1 h2 h3
  · exact exists_102 h0 h1 h2 h3
  · exact exists_103 h0 h1 h2 h3
  · exact exists_104 h0 h1 h2 h3
  · exact exists_105 h0 h1 h2 h3
private theorem block_106_130 (n : ℕ) (hlo : 106 ≤ n) (hhi : n ≤ 130) (h0 : n % 10 = 5) (h1 : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ n))) (h2 : n % 11 ≠ 9) (h3 : n % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 := by
  interval_cases n
  · exact exists_106 h0 h1 h2 h3
  · exact exists_107 h0 h1 h2 h3
  · exact exists_108 h0 h1 h2 h3
  · exact exists_109 h0 h1 h2 h3
  · exact exists_110 h0 h1 h2 h3
  · exact exists_111 h0 h1 h2 h3
  · exact exists_112 h0 h1 h2 h3
  · exact exists_113 h0 h1 h2 h3
  · exact exists_114 h0 h1 h2 h3
  · exact exists_115 h0 h1 h2 h3
  · exact exists_116 h0 h1 h2 h3
  · exact exists_117 h0 h1 h2 h3
  · exact exists_118 h0 h1 h2 h3
  · exact exists_119 h0 h1 h2 h3
  · exact exists_120 h0 h1 h2 h3
  · exact exists_121 h0 h1 h2 h3
  · exact exists_122 h0 h1 h2 h3
  · exact exists_123 h0 h1 h2 h3
  · exact exists_124 h0 h1 h2 h3
  · exact exists_125 h0 h1 h2 h3
  · exact exists_126 h0 h1 h2 h3
  · exact exists_127 h0 h1 h2 h3
  · exact exists_128 h0 h1 h2 h3
  · exact exists_129 h0 h1 h2 h3
  · exact exists_130 h0 h1 h2 h3
private theorem block_131_155 (n : ℕ) (hlo : 131 ≤ n) (hhi : n ≤ 155) (h0 : n % 10 = 5) (h1 : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ n))) (h2 : n % 11 ≠ 9) (h3 : n % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 := by
  interval_cases n
  · exact exists_131 h0 h1 h2 h3
  · exact exists_132 h0 h1 h2 h3
  · exact exists_133 h0 h1 h2 h3
  · exact exists_134 h0 h1 h2 h3
  · exact exists_135 h0 h1 h2 h3
  · exact exists_136 h0 h1 h2 h3
  · exact exists_137 h0 h1 h2 h3
  · exact exists_138 h0 h1 h2 h3
  · exact exists_139 h0 h1 h2 h3
  · exact exists_140 h0 h1 h2 h3
  · exact exists_141 h0 h1 h2 h3
  · exact exists_142 h0 h1 h2 h3
  · exact exists_143 h0 h1 h2 h3
  · exact exists_144 h0 h1 h2 h3
  · exact exists_145 h0 h1 h2 h3
  · exact exists_146 h0 h1 h2 h3
  · exact exists_147 h0 h1 h2 h3
  · exact exists_148 h0 h1 h2 h3
  · exact exists_149 h0 h1 h2 h3
  · exact exists_150 h0 h1 h2 h3
  · exact exists_151 h0 h1 h2 h3
  · exact exists_152 h0 h1 h2 h3
  · exact exists_153 h0 h1 h2 h3
  · exact exists_154 h0 h1 h2 h3
  · exact exists_155 h0 h1 h2 h3
private theorem block_156_160 (n : ℕ) (hlo : 156 ≤ n) (hhi : n ≤ 160) (h0 : n % 10 = 5) (h1 : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ n))) (h2 : n % 11 ≠ 9) (h3 : n % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 := by
  interval_cases n
  · exact exists_156 h0 h1 h2 h3
  · exact exists_157 h0 h1 h2 h3
  · exact exists_158 h0 h1 h2 h3
  · exact exists_159 h0 h1 h2 h3
  · exact exists_160 h0 h1 h2 h3

private theorem of_range (n : ℕ) (hlo : 6 ≤ n) (hN : n ≤ 160) (h0 : n % 10 = 5) (h1 : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ n))) (h2 : n % 11 ≠ 9) (h3 : n % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 := by
  rcases Nat.lt_or_ge n 31 with h31 | h31
  · exact block_6_30 n hlo (Nat.lt_succ_iff.mp h31) h0 h1 h2 h3
  rcases Nat.lt_or_ge n 56 with h56 | h56
  · exact block_31_55 n h31 (Nat.lt_succ_iff.mp h56) h0 h1 h2 h3
  rcases Nat.lt_or_ge n 81 with h81 | h81
  · exact block_56_80 n h56 (Nat.lt_succ_iff.mp h81) h0 h1 h2 h3
  rcases Nat.lt_or_ge n 106 with h106 | h106
  · exact block_81_105 n h81 (Nat.lt_succ_iff.mp h106) h0 h1 h2 h3
  rcases Nat.lt_or_ge n 131 with h131 | h131
  · exact block_106_130 n h106 (Nat.lt_succ_iff.mp h131) h0 h1 h2 h3
  rcases Nat.lt_or_ge n 156 with h156 | h156
  · exact block_131_155 n h131 (Nat.lt_succ_iff.mp h156) h0 h1 h2 h3
  exact block_156_160 n h156 hN h0 h1 h2 h3

def H1 : Prop := ∀ n : ℕ, 5 < n → n ≤ 160 → n % 10 = 5 → (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ n)) → n % 11 ≠ 9 → n % 11 ≠ 10 → ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2

def H2 : Prop := ∀ n : ℕ, 160 < n → n % 10 = 5 → (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ n)) → n % 11 ≠ 9 → n % 11 ≠ 10 → ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1 h2 h3
  have hl : 6 ≤ n := by omega
  exact of_range n hl hhi h0 h1 h2 h3

theorem main : H1 → H2 → OMA.R_oeis_a230121_R1_H1_R1.H2 := by
  intro h1 h2 n a0 hlo a1 a2 a3
  by_cases hle : n ≤ 160
  · exact h1 n hlo hle a0 a1 a2 a3
  · exact h2 n (by omega) a0 a1 a2 a3

end OMA.R_oeis_a230121_R1_H1_R1_H2_R1
