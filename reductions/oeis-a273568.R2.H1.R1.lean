import OMAReductions.R_oeis_a273568_R2
import Mathlib

/-
  Explicit witnesses for n ≤ 100 of H1 of oeis-a273568.R2; cases excluded by the divisibility hypotheses are discharged by contradiction.
  The leftover is the same statement for n > 100.
-/

namespace OMA.R_oeis_a273568_R2_H1_R1

private theorem exists_0 (h8 : ¬ 8 ∣ 0) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (0 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  absurd h8 (by decide)
private theorem exists_1 (h8 : ¬ 8 ∣ 1) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (1 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  ⟨0, 0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
private theorem exists_2 (h8 : ¬ 8 ∣ 2) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (2 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  ⟨1, 1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
private theorem exists_3 (h8 : ¬ 8 ∣ 3) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (3 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  ⟨(-1 : ℤ), 1, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
private theorem exists_4 (h8 : ¬ 8 ∣ 4) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (4 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  ⟨2, 0, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
private theorem exists_5 (h8 : ¬ 8 ∣ 5) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (5 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  ⟨(-2 : ℤ), 0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
private theorem exists_6 (h8 : ¬ 8 ∣ 6) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (6 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  ⟨2, 0, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
private theorem exists_7 (h8 : ¬ 8 ∣ 7) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (7 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  ⟨1, 1, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
private theorem exists_8 (h8 : ¬ 8 ∣ 8) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (8 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  absurd h8 (by decide)
private theorem exists_9 (h8 : ¬ 8 ∣ 9) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (9 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  ⟨2, 0, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
private theorem exists_10 (h8 : ¬ 8 ∣ 10) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (10 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  ⟨0, 0, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
private theorem exists_11 (h8 : ¬ 8 ∣ 11) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (11 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  ⟨3, 1, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
private theorem exists_12 (h8 : ¬ 8 ∣ 12) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (12 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  ⟨3, 1, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
private theorem exists_13 (h8 : ¬ 8 ∣ 13) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (13 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  ⟨(-2 : ℤ), 2, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
private theorem exists_14 (h8 : ¬ 8 ∣ 14) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (14 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  ⟨(-2 : ℤ), 0, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
private theorem exists_15 (h8 : ¬ 8 ∣ 15) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (15 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  ⟨1, 1, 3, 2, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
private theorem exists_16 (h8 : ¬ 8 ∣ 16) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (16 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  absurd h8 (by decide)
private theorem exists_17 (h8 : ¬ 8 ∣ 17) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (17 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  ⟨4, 0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
private theorem exists_18 (h8 : ¬ 8 ∣ 18) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (18 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  ⟨4, 0, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
private theorem exists_19 (h8 : ¬ 8 ∣ 19) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (19 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  ⟨3, 3, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
private theorem exists_20 (h8 : ¬ 8 ∣ 20) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (20 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  ⟨(-4 : ℤ), 0, 2, 0, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
private theorem exists_21 (h8 : ¬ 8 ∣ 21) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (21 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  ⟨(-2 : ℤ), 0, 4, 1, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
private theorem exists_22 (h8 : ¬ 8 ∣ 22) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (22 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  ⟨1, 1, 4, 2, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
private theorem exists_23 (h8 : ¬ 8 ∣ 23) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (23 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  ⟨3, 1, 3, 2, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
private theorem exists_24 (h8 : ¬ 8 ∣ 24) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (24 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  absurd h8 (by decide)
private theorem exists_25 (h8 : ¬ 8 ∣ 25) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (25 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  ⟨(-4 : ℤ), 0, 3, 0, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
private theorem exists_26 (h8 : ¬ 8 ∣ 26) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (26 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  ⟨3, 3, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
private theorem exists_27 (h8 : ¬ 8 ∣ 27) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (27 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  ⟨5, 1, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
private theorem exists_28 (h8 : ¬ 8 ∣ 28) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (28 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  ⟨4, 2, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
private theorem exists_29 (h8 : ¬ 8 ∣ 29) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (29 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  ⟨4, 0, 3, 2, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
private theorem exists_30 (h8 : ¬ 8 ∣ 30) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (30 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  ⟨(-5 : ℤ), 1, 2, 0, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
private theorem exists_31 (h8 : ¬ 8 ∣ 31) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (31 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  ⟨5, 1, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
private theorem exists_32 (h8 : ¬ 8 ∣ 32) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (32 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  absurd h8 (by decide)
private theorem exists_33 (h8 : ¬ 8 ∣ 33) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (33 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  ⟨(-4 : ℤ), 0, 4, 1, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
private theorem exists_34 (h8 : ¬ 8 ∣ 34) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (34 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  ⟨5, 1, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
private theorem exists_35 (h8 : ¬ 8 ∣ 35) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (35 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  ⟨(-5 : ℤ), 1, 3, 0, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
private theorem exists_36 (h8 : ¬ 8 ∣ 36) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (36 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  ⟨1, 1, 5, 3, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
private theorem exists_37 (h8 : ¬ 8 ∣ 37) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (37 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  ⟨6, 0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
private theorem exists_38 (h8 : ¬ 8 ∣ 38) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (38 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  ⟨2, 0, 5, 3, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
private theorem exists_39 (h8 : ¬ 8 ∣ 39) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (39 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  ⟨(-3 : ℤ), 1, 5, 2, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
private theorem exists_40 (h8 : ¬ 8 ∣ 40) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (40 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  absurd h8 (by decide)
private theorem exists_41 (h8 : ¬ 8 ∣ 41) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (41 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  ⟨6, 0, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
private theorem exists_42 (h8 : ¬ 8 ∣ 42) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (42 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  ⟨(-4 : ℤ), 0, 5, 1, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
private theorem exists_43 (h8 : ¬ 8 ∣ 43) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (43 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  ⟨(-5 : ℤ), 1, 4, 1, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
private theorem exists_44 (h8 : ¬ 8 ∣ 44) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (44 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  ⟨6, 0, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
private theorem exists_45 (h8 : ¬ 8 ∣ 45) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (45 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  ⟨(-6 : ℤ), 0, 3, 0, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
private theorem exists_46 (h8 : ¬ 8 ∣ 46) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (46 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  ⟨3, 1, 6, 0, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
private theorem exists_47 (h8 : ¬ 8 ∣ 47) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (47 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  ⟨1, 1, 6, 3, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
private theorem exists_48 (h8 : ¬ 8 ∣ 48) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (48 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  absurd h8 (by decide)
private theorem exists_49 (h8 : ¬ 8 ∣ 49) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (49 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  ⟨2, 0, 6, 3, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
private theorem exists_50 (h8 : ¬ 8 ∣ 50) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (50 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  ⟨4, 0, 5, 3, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
private theorem exists_51 (h8 : ¬ 8 ∣ 51) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (51 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  ⟨5, 1, 4, 3, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
private theorem exists_52 (h8 : ¬ 8 ∣ 52) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (52 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  ⟨(-6 : ℤ), 0, 4, 0, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
private theorem exists_53 (h8 : ¬ 8 ∣ 53) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (53 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  ⟨2, 0, 7, 0, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
private theorem exists_54 (h8 : ¬ 8 ∣ 54) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (54 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  ⟨6, 0, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
private theorem exists_55 (h8 : ¬ 8 ∣ 55) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (55 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  ⟨7, 1, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
private theorem exists_56 (h8 : ¬ 8 ∣ 56) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (56 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  absurd h8 (by decide)
private theorem exists_57 (h8 : ¬ 8 ∣ 57) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (57 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  ⟨(-6 : ℤ), 2, 4, 1, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
private theorem exists_58 (h8 : ¬ 8 ∣ 58) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (58 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  ⟨0, 0, 7, 3, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
private theorem exists_59 (h8 : ¬ 8 ∣ 59) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (59 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  ⟨(-7 : ℤ), 1, 3, 0, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
private theorem exists_60 (h8 : ¬ 8 ∣ 60) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (60 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  ⟨(-1 : ℤ), 1, 7, 3, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
private theorem exists_61 (h8 : ¬ 8 ∣ 61) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (61 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  ⟨6, 0, 4, 3, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
private theorem exists_62 (h8 : ¬ 8 ∣ 62) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (62 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  ⟨(-6 : ℤ), 0, 5, 1, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
private theorem exists_63 (h8 : ¬ 8 ∣ 63) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (63 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  ⟨7, 1, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
private theorem exists_64 (h8 : ¬ 8 ∣ 64) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (64 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  absurd h8 (by decide)
private theorem exists_65 (h8 : ¬ 8 ∣ 65) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (65 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  ⟨6, 4, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
private theorem exists_66 (h8 : ¬ 8 ∣ 66) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (66 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  ⟨(-7 : ℤ), 1, 4, 0, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
private theorem exists_67 (h8 : ¬ 8 ∣ 67) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (67 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  ⟨5, 1, 5, 4, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
private theorem exists_68 (h8 : ¬ 8 ∣ 68) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (68 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  ⟨8, 0, 0, 2, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
private theorem exists_69 (h8 : ¬ 8 ∣ 69) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (69 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  ⟨8, 0, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
private theorem exists_70 (h8 : ¬ 8 ∣ 70) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (70 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  ⟨4, 2, 7, 1, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
private theorem exists_71 (h8 : ¬ 8 ∣ 71) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (71 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  ⟨7, 3, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
private theorem exists_72 (h8 : ¬ 8 ∣ 72) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (72 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  absurd h8 (by decide)
private theorem exists_73 (h8 : ¬ 8 ∣ 73) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (73 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  ⟨(-6 : ℤ), 0, 6, 1, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
private theorem exists_74 (h8 : ¬ 8 ∣ 74) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (74 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  ⟨(-5 : ℤ), 3, 6, 2, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
private theorem exists_75 (h8 : ¬ 8 ∣ 75) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (75 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  ⟨3, 1, 7, 4, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
private theorem exists_76 (h8 : ¬ 8 ∣ 76) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (76 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  ⟨(-7 : ℤ), 1, 5, 1, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
private theorem exists_77 (h8 : ¬ 8 ∣ 77) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (77 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  ⟨8, 0, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
private theorem exists_78 (h8 : ¬ 8 ∣ 78) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (78 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  ⟨5, 1, 6, 4, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
private theorem exists_79 (h8 : ¬ 8 ∣ 79) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (79 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  ⟨(-5 : ℤ), 1, 7, 2, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
private theorem exists_80 (h8 : ¬ 8 ∣ 80) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (80 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  absurd h8 (by decide)
private theorem exists_81 (h8 : ¬ 8 ∣ 81) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (81 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  ⟨4, 0, 7, 4, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
private theorem exists_82 (h8 : ¬ 8 ∣ 82) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (82 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  ⟨8, 0, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
private theorem exists_83 (h8 : ¬ 8 ∣ 83) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (83 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  ⟨(-3 : ℤ), 1, 8, 3, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
private theorem exists_84 (h8 : ¬ 8 ∣ 84) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (84 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  ⟨2, 0, 8, 4, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
private theorem exists_85 (h8 : ¬ 8 ∣ 85) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (85 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  ⟨(-2 : ℤ), 0, 9, 0, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
private theorem exists_86 (h8 : ¬ 8 ∣ 86) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (86 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  ⟨6, 0, 7, 1, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
private theorem exists_87 (h8 : ¬ 8 ∣ 87) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (87 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  ⟨(-7 : ℤ), 1, 6, 1, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
private theorem exists_88 (h8 : ¬ 8 ∣ 88) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (88 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  absurd h8 (by decide)
private theorem exists_89 (h8 : ¬ 8 ∣ 89) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (89 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  ⟨(-8 : ℤ), 0, 5, 0, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
private theorem exists_90 (h8 : ¬ 8 ∣ 90) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (90 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  ⟨7, 3, 4, 4, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
private theorem exists_91 (h8 : ¬ 8 ∣ 91) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (91 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  ⟨9, 1, 3, 0, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
private theorem exists_92 (h8 : ¬ 8 ∣ 92) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (92 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  ⟨9, 1, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
private theorem exists_93 (h8 : ¬ 8 ∣ 93) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (93 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  ⟨8, 2, 3, 4, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
private theorem exists_94 (h8 : ¬ 8 ∣ 94) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (94 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  ⟨8, 2, 5, 1, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
private theorem exists_95 (h8 : ¬ 8 ∣ 95) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (95 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  ⟨9, 1, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
private theorem exists_96 (h8 : ¬ 8 ∣ 96) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (96 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  absurd h8 (by decide)
private theorem exists_97 (h8 : ¬ 8 ∣ 97) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (97 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  ⟨0, 0, 9, 4, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
private theorem exists_98 (h8 : ¬ 8 ∣ 98) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (98 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  ⟨(-9 : ℤ), 1, 4, 0, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
private theorem exists_99 (h8 : ¬ 8 ∣ 99) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (99 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  ⟨(-5 : ℤ), 1, 8, 3, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
private theorem exists_100 (h8 : ¬ 8 ∣ 100) : ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (100 : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 :=
  ⟨5, 1, 7, 5, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
private theorem exists_block_0_19 (n : ℕ) (hlo : 0 ≤ n) (hhi : n ≤ 19) (h8 : ¬ 8 ∣ n) :
    ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 := by
  interval_cases n
  · exact exists_0 h8
  · exact exists_1 h8
  · exact exists_2 h8
  · exact exists_3 h8
  · exact exists_4 h8
  · exact exists_5 h8
  · exact exists_6 h8
  · exact exists_7 h8
  · exact exists_8 h8
  · exact exists_9 h8
  · exact exists_10 h8
  · exact exists_11 h8
  · exact exists_12 h8
  · exact exists_13 h8
  · exact exists_14 h8
  · exact exists_15 h8
  · exact exists_16 h8
  · exact exists_17 h8
  · exact exists_18 h8
  · exact exists_19 h8
private theorem exists_block_20_39 (n : ℕ) (hlo : 20 ≤ n) (hhi : n ≤ 39) (h8 : ¬ 8 ∣ n) :
    ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 := by
  interval_cases n
  · exact exists_20 h8
  · exact exists_21 h8
  · exact exists_22 h8
  · exact exists_23 h8
  · exact exists_24 h8
  · exact exists_25 h8
  · exact exists_26 h8
  · exact exists_27 h8
  · exact exists_28 h8
  · exact exists_29 h8
  · exact exists_30 h8
  · exact exists_31 h8
  · exact exists_32 h8
  · exact exists_33 h8
  · exact exists_34 h8
  · exact exists_35 h8
  · exact exists_36 h8
  · exact exists_37 h8
  · exact exists_38 h8
  · exact exists_39 h8
private theorem exists_block_40_59 (n : ℕ) (hlo : 40 ≤ n) (hhi : n ≤ 59) (h8 : ¬ 8 ∣ n) :
    ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 := by
  interval_cases n
  · exact exists_40 h8
  · exact exists_41 h8
  · exact exists_42 h8
  · exact exists_43 h8
  · exact exists_44 h8
  · exact exists_45 h8
  · exact exists_46 h8
  · exact exists_47 h8
  · exact exists_48 h8
  · exact exists_49 h8
  · exact exists_50 h8
  · exact exists_51 h8
  · exact exists_52 h8
  · exact exists_53 h8
  · exact exists_54 h8
  · exact exists_55 h8
  · exact exists_56 h8
  · exact exists_57 h8
  · exact exists_58 h8
  · exact exists_59 h8
private theorem exists_block_60_79 (n : ℕ) (hlo : 60 ≤ n) (hhi : n ≤ 79) (h8 : ¬ 8 ∣ n) :
    ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 := by
  interval_cases n
  · exact exists_60 h8
  · exact exists_61 h8
  · exact exists_62 h8
  · exact exists_63 h8
  · exact exists_64 h8
  · exact exists_65 h8
  · exact exists_66 h8
  · exact exists_67 h8
  · exact exists_68 h8
  · exact exists_69 h8
  · exact exists_70 h8
  · exact exists_71 h8
  · exact exists_72 h8
  · exact exists_73 h8
  · exact exists_74 h8
  · exact exists_75 h8
  · exact exists_76 h8
  · exact exists_77 h8
  · exact exists_78 h8
  · exact exists_79 h8
private theorem exists_block_80_99 (n : ℕ) (hlo : 80 ≤ n) (hhi : n ≤ 99) (h8 : ¬ 8 ∣ n) :
    ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 := by
  interval_cases n
  · exact exists_80 h8
  · exact exists_81 h8
  · exact exists_82 h8
  · exact exists_83 h8
  · exact exists_84 h8
  · exact exists_85 h8
  · exact exists_86 h8
  · exact exists_87 h8
  · exact exists_88 h8
  · exact exists_89 h8
  · exact exists_90 h8
  · exact exists_91 h8
  · exact exists_92 h8
  · exact exists_93 h8
  · exact exists_94 h8
  · exact exists_95 h8
  · exact exists_96 h8
  · exact exists_97 h8
  · exact exists_98 h8
  · exact exists_99 h8
private theorem exists_block_100_100 (n : ℕ) (hlo : 100 ≤ n) (hhi : n ≤ 100) (h8 : ¬ 8 ∣ n) :
    ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 := by
  interval_cases n
  · exact exists_100 h8

private theorem exists_of_range (n : ℕ) (hlo : 0 ≤ n) (hN : n ≤ 100) (h8 : ¬ 8 ∣ n) :
    ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3 := by
  rcases Nat.lt_or_ge n 20 with h20 | h20
  · exact exists_block_0_19 n hlo (Nat.lt_succ_iff.mp h20) h8
  rcases Nat.lt_or_ge n 40 with h40 | h40
  · exact exists_block_20_39 n h20 (Nat.lt_succ_iff.mp h40) h8
  rcases Nat.lt_or_ge n 60 with h60 | h60
  · exact exists_block_40_59 n h40 (Nat.lt_succ_iff.mp h60) h8
  rcases Nat.lt_or_ge n 80 with h80 | h80
  · exact exists_block_60_79 n h60 (Nat.lt_succ_iff.mp h80) h8
  rcases Nat.lt_or_ge n 100 with h100 | h100
  · exact exists_block_80_99 n h80 (Nat.lt_succ_iff.mp h100) h8
  exact exists_block_100_100 n h100 hN h8

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 100 → ¬ 8 ∣ n → ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3

def H2 : Prop :=
  ∀ n : ℕ, 100 < n → ¬ 8 ∣ n → ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3

theorem H1_holds : H1 := by
  intro n hN h8
  exact exists_of_range n (Nat.zero_le n) hN h8

theorem main : H1 → H2 → OMA.R_oeis_a273568_R2.H1 := by
  intro h1 h2 n h8
  rcases Nat.lt_or_ge 100 n with h | h
  · exact h2 n h h8
  · exact h1 n h h8

end OMA.R_oeis_a273568_R2_H1_R1
