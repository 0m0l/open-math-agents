import OMAReductions.R_oeis_a266364_R1
import Mathlib

/-
  Explicit witnesses for n ≤ 150 of H1 of oeis-a266364.R1; excluded cases are contradictory.
  The leftover is the same statement for n > 150.
-/

namespace OMA.R_oeis_a266364_R1_H1_R1

private theorem exists_0 (hpos : 0 < 0) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 0)) (h69984 : 0 % 69984 ≠ 0) (h64 : 0 % 64 ≠ 0) (h22a : 0 % 22 ≠ 1) (h22b : 0 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (0:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd hpos (by decide)
private theorem exists_1 (hpos : 0 < 1) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1)) (h69984 : 1 % 69984 ≠ 0) (h64 : 1 % 64 ≠ 0) (h22a : 1 % 22 ≠ 1) (h22b : 1 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (1:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h22a
private theorem exists_2 (hpos : 0 < 2) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 2)) (h69984 : 2 % 69984 ≠ 0) (h64 : 2 % 64 ≠ 0) (h22a : 2 % 22 ≠ 1) (h22b : 2 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (2:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨707, 35, 26, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3 (hpos : 0 < 3) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 3)) (h69984 : 3 % 69984 ≠ 0) (h64 : 3 % 64 ≠ 0) (h22a : 3 % 22 ≠ 1) (h22b : 3 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (3:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨5, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4 (hpos : 0 < 4) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 4)) (h69984 : 4 % 69984 ≠ 0) (h64 : 4 % 64 ≠ 0) (h22a : 4 % 22 ≠ 1) (h22b : 4 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨170, 7, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5 (hpos : 0 < 5) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 5)) (h69984 : 5 % 69984 ≠ 0) (h64 : 5 % 64 ≠ 0) (h22a : 5 % 22 ≠ 1) (h22b : 5 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (5:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨2, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6 (hpos : 0 < 6) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 6)) (h69984 : 6 % 69984 ≠ 0) (h64 : 6 % 64 ≠ 0) (h22a : 6 % 22 ≠ 1) (h22b : 6 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (6:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨362, 9, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_7 (hpos : 0 < 7) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 7)) (h69984 : 7 % 69984 ≠ 0) (h64 : 7 % 64 ≠ 0) (h22a : 7 % 22 ≠ 1) (h22b : 7 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (7:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨6, 3, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8 (hpos : 0 < 8) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 8)) (h69984 : 8 % 69984 ≠ 0) (h64 : 8 % 64 ≠ 0) (h22a : 8 % 22 ≠ 1) (h22b : 8 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (8:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨3, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9 (hpos : 0 < 9) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 9)) (h69984 : 9 % 69984 ≠ 0) (h64 : 9 % 64 ≠ 0) (h22a : 9 % 22 ≠ 1) (h22b : 9 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (9:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨1227, 17, 35, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10 (hpos : 0 < 10) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 10)) (h69984 : 10 % 69984 ≠ 0) (h64 : 10 % 64 ≠ 0) (h22a : 10 % 22 ≠ 1) (h22b : 10 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (10:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨14, 5, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_11 (hpos : 0 < 11) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 11)) (h69984 : 11 % 69984 ≠ 0) (h64 : 11 % 64 ≠ 0) (h22a : 11 % 22 ≠ 1) (h22b : 11 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (11:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨61, 11, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_12 (hpos : 0 < 12) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 12)) (h69984 : 12 % 69984 ≠ 0) (h64 : 12 % 64 ≠ 0) (h22a : 12 % 22 ≠ 1) (h22b : 12 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (12:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨4, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_13 (hpos : 0 < 13) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 13)) (h69984 : 13 % 69984 ≠ 0) (h64 : 13 % 64 ≠ 0) (h22a : 13 % 22 ≠ 1) (h22b : 13 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (13:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨2, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_14 (hpos : 0 < 14) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 14)) (h69984 : 14 % 69984 ≠ 0) (h64 : 14 % 64 ≠ 0) (h22a : 14 % 22 ≠ 1) (h22b : 14 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (14:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨70, 17, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15 (hpos : 0 < 15) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 15)) (h69984 : 15 % 69984 ≠ 0) (h64 : 15 % 64 ≠ 0) (h22a : 15 % 22 ≠ 1) (h22b : 15 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (15:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨3, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16 (hpos : 0 < 16) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 16)) (h69984 : 16 % 69984 ≠ 0) (h64 : 16 % 64 ≠ 0) (h22a : 16 % 22 ≠ 1) (h22b : 16 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (16:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨1, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17 (hpos : 0 < 17) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 17)) (h69984 : 17 % 69984 ≠ 0) (h64 : 17 % 64 ≠ 0) (h22a : 17 % 22 ≠ 1) (h22b : 17 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (17:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨24, 8, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18 (hpos : 0 < 18) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 18)) (h69984 : 18 % 69984 ≠ 0) (h64 : 18 % 64 ≠ 0) (h22a : 18 % 22 ≠ 1) (h22b : 18 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (18:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨8, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_19 (hpos : 0 < 19) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 19)) (h69984 : 19 % 69984 ≠ 0) (h64 : 19 % 64 ≠ 0) (h22a : 19 % 22 ≠ 1) (h22b : 19 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (19:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h22b
private theorem exists_20 (hpos : 0 < 20) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 20)) (h69984 : 20 % 69984 ≠ 0) (h64 : 20 % 64 ≠ 0) (h22a : 20 % 22 ≠ 1) (h22b : 20 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (20:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨2, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_21 (hpos : 0 < 21) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 21)) (h69984 : 21 % 69984 ≠ 0) (h64 : 21 % 64 ≠ 0) (h22a : 21 % 22 ≠ 1) (h22b : 21 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (21:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨27, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22 (hpos : 0 < 22) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 22)) (h69984 : 22 % 69984 ≠ 0) (h64 : 22 % 64 ≠ 0) (h22a : 22 % 22 ≠ 1) (h22b : 22 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (22:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨364, 13, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_23 (hpos : 0 < 23) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 23)) (h69984 : 23 % 69984 ≠ 0) (h64 : 23 % 64 ≠ 0) (h22a : 23 % 22 ≠ 1) (h22b : 23 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (23:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h22a
private theorem exists_24 (hpos : 0 < 24) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 24)) (h69984 : 24 % 69984 ≠ 0) (h64 : 24 % 64 ≠ 0) (h22a : 24 % 22 ≠ 1) (h22b : 24 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (24:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨2, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_25 (hpos : 0 < 25) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 25)) (h69984 : 25 % 69984 ≠ 0) (h64 : 25 % 64 ≠ 0) (h22a : 25 % 22 ≠ 1) (h22b : 25 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (25:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨8, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_26 (hpos : 0 < 26) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 26)) (h69984 : 26 % 69984 ≠ 0) (h64 : 26 % 64 ≠ 0) (h22a : 26 % 22 ≠ 1) (h22b : 26 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (26:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨10, 5, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_27 (hpos : 0 < 27) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 27)) (h69984 : 27 % 69984 ≠ 0) (h64 : 27 % 64 ≠ 0) (h22a : 27 % 22 ≠ 1) (h22b : 27 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (27:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨1, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_28 (hpos : 0 < 28) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 28)) (h69984 : 28 % 69984 ≠ 0) (h64 : 28 % 64 ≠ 0) (h22a : 28 % 22 ≠ 1) (h22b : 28 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (28:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨454, 52, 16, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_29 (hpos : 0 < 29) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 29)) (h69984 : 29 % 69984 ≠ 0) (h64 : 29 % 64 ≠ 0) (h22a : 29 % 22 ≠ 1) (h22b : 29 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (29:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨6, 4, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_30 (hpos : 0 < 30) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 30)) (h69984 : 30 % 69984 ≠ 0) (h64 : 30 % 64 ≠ 0) (h22a : 30 % 22 ≠ 1) (h22b : 30 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (30:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨1112, 37, 33, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_31 (hpos : 0 < 31) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 31)) (h69984 : 31 % 69984 ≠ 0) (h64 : 31 % 64 ≠ 0) (h22a : 31 % 22 ≠ 1) (h22b : 31 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (31:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨7, 4, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_32 (hpos : 0 < 32) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 32)) (h69984 : 32 % 69984 ≠ 0) (h64 : 32 % 64 ≠ 0) (h22a : 32 % 22 ≠ 1) (h22b : 32 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (32:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨15, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_33 (hpos : 0 < 33) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 33)) (h69984 : 33 % 69984 ≠ 0) (h64 : 33 % 64 ≠ 0) (h22a : 33 % 22 ≠ 1) (h22b : 33 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (33:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨7, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_34 (hpos : 0 < 34) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 34)) (h69984 : 34 % 69984 ≠ 0) (h64 : 34 % 64 ≠ 0) (h22a : 34 % 22 ≠ 1) (h22b : 34 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (34:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨3, 3, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_35 (hpos : 0 < 35) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 35)) (h69984 : 35 % 69984 ≠ 0) (h64 : 35 % 64 ≠ 0) (h22a : 35 % 22 ≠ 1) (h22b : 35 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (35:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨18, 7, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_36 (hpos : 0 < 36) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 36)) (h69984 : 36 % 69984 ≠ 0) (h64 : 36 % 64 ≠ 0) (h22a : 36 % 22 ≠ 1) (h22b : 36 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (36:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨14, 6, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_37 (hpos : 0 < 37) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 37)) (h69984 : 37 % 69984 ≠ 0) (h64 : 37 % 64 ≠ 0) (h22a : 37 % 22 ≠ 1) (h22b : 37 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (37:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨13, 5, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_38 (hpos : 0 < 38) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 38)) (h69984 : 38 % 69984 ≠ 0) (h64 : 38 % 64 ≠ 0) (h22a : 38 % 22 ≠ 1) (h22b : 38 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (38:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨1362, 121, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_39 (hpos : 0 < 39) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 39)) (h69984 : 39 % 69984 ≠ 0) (h64 : 39 % 64 ≠ 0) (h22a : 39 % 22 ≠ 1) (h22b : 39 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (39:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨15, 2, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40 (hpos : 0 < 40) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 40)) (h69984 : 40 % 69984 ≠ 0) (h64 : 40 % 64 ≠ 0) (h22a : 40 % 22 ≠ 1) (h22b : 40 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (40:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨7, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_41 (hpos : 0 < 41) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 41)) (h69984 : 41 % 69984 ≠ 0) (h64 : 41 % 64 ≠ 0) (h22a : 41 % 22 ≠ 1) (h22b : 41 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (41:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h22b
private theorem exists_42 (hpos : 0 < 42) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 42)) (h69984 : 42 % 69984 ≠ 0) (h64 : 42 % 64 ≠ 0) (h22a : 42 % 22 ≠ 1) (h22b : 42 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (42:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨1, 3, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_43 (hpos : 0 < 43) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 43)) (h69984 : 43 % 69984 ≠ 0) (h64 : 43 % 64 ≠ 0) (h22a : 43 % 22 ≠ 1) (h22b : 43 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (43:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨37, 11, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_44 (hpos : 0 < 44) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 44)) (h69984 : 44 % 69984 ≠ 0) (h64 : 44 % 64 ≠ 0) (h22a : 44 % 22 ≠ 1) (h22b : 44 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (44:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨8, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_45 (hpos : 0 < 45) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 45)) (h69984 : 45 % 69984 ≠ 0) (h64 : 45 % 64 ≠ 0) (h22a : 45 % 22 ≠ 1) (h22b : 45 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (45:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h22a
private theorem exists_46 (hpos : 0 < 46) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 46)) (h69984 : 46 % 69984 ≠ 0) (h64 : 46 % 64 ≠ 0) (h22a : 46 % 22 ≠ 1) (h22b : 46 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (46:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨6, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_47 (hpos : 0 < 47) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 47)) (h69984 : 47 % 69984 ≠ 0) (h64 : 47 % 64 ≠ 0) (h22a : 47 % 22 ≠ 1) (h22b : 47 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (47:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨68, 15, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48 (hpos : 0 < 48) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 48)) (h69984 : 48 % 69984 ≠ 0) (h64 : 48 % 64 ≠ 0) (h22a : 48 % 22 ≠ 1) (h22b : 48 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (48:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨13, 6, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_49 (hpos : 0 < 49) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 49)) (h69984 : 49 % 69984 ≠ 0) (h64 : 49 % 64 ≠ 0) (h22a : 49 % 22 ≠ 1) (h22b : 49 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (49:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨4, 4, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50 (hpos : 0 < 50) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 50)) (h69984 : 50 % 69984 ≠ 0) (h64 : 50 % 64 ≠ 0) (h22a : 50 % 22 ≠ 1) (h22b : 50 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (50:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨24, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_51 (hpos : 0 < 51) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 51)) (h69984 : 51 % 69984 ≠ 0) (h64 : 51 % 64 ≠ 0) (h22a : 51 % 22 ≠ 1) (h22b : 51 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (51:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨36, 11, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_52 (hpos : 0 < 52) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 52)) (h69984 : 52 % 69984 ≠ 0) (h64 : 52 % 64 ≠ 0) (h22a : 52 % 22 ≠ 1) (h22b : 52 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (52:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨37, 5, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_53 (hpos : 0 < 53) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 53)) (h69984 : 53 % 69984 ≠ 0) (h64 : 53 % 64 ≠ 0) (h22a : 53 % 22 ≠ 1) (h22b : 53 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (53:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨6, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_54 (hpos : 0 < 54) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 54)) (h69984 : 54 % 69984 ≠ 0) (h64 : 54 % 64 ≠ 0) (h22a : 54 % 22 ≠ 1) (h22b : 54 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (54:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨145, 7, 12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_55 (hpos : 0 < 55) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 55)) (h69984 : 55 % 69984 ≠ 0) (h64 : 55 % 64 ≠ 0) (h22a : 55 % 22 ≠ 1) (h22b : 55 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (55:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨5, 4, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_56 (hpos : 0 < 56) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 56)) (h69984 : 56 % 69984 ≠ 0) (h64 : 56 % 64 ≠ 0) (h22a : 56 % 22 ≠ 1) (h22b : 56 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (56:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨3, 4, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_57 (hpos : 0 < 57) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 57)) (h69984 : 57 % 69984 ≠ 0) (h64 : 57 % 64 ≠ 0) (h22a : 57 % 22 ≠ 1) (h22b : 57 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (57:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨5, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_58 (hpos : 0 < 58) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 58)) (h69984 : 58 % 69984 ≠ 0) (h64 : 58 % 64 ≠ 0) (h22a : 58 % 22 ≠ 1) (h22b : 58 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (58:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨15, 3, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_59 (hpos : 0 < 59) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 59)) (h69984 : 59 % 69984 ≠ 0) (h64 : 59 % 64 ≠ 0) (h22a : 59 % 22 ≠ 1) (h22b : 59 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (59:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨7, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_60 (hpos : 0 < 60) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 60)) (h69984 : 60 % 69984 ≠ 0) (h64 : 60 % 64 ≠ 0) (h22a : 60 % 22 ≠ 1) (h22b : 60 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (60:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨9, 5, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_61 (hpos : 0 < 61) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 61)) (h69984 : 61 % 69984 ≠ 0) (h64 : 61 % 64 ≠ 0) (h22a : 61 % 22 ≠ 1) (h22b : 61 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (61:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨14, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_62 (hpos : 0 < 62) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 62)) (h69984 : 62 % 69984 ≠ 0) (h64 : 62 % 64 ≠ 0) (h22a : 62 % 22 ≠ 1) (h22b : 62 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (62:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨8, 5, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_63 (hpos : 0 < 63) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 63)) (h69984 : 63 % 69984 ≠ 0) (h64 : 63 % 64 ≠ 0) (h22a : 63 % 22 ≠ 1) (h22b : 63 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (63:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h22b
private theorem exists_64 (hpos : 0 < 64) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 64)) (h69984 : 64 % 69984 ≠ 0) (h64 : 64 % 64 ≠ 0) (h22a : 64 % 22 ≠ 1) (h22b : 64 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (64:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h64
private theorem exists_65 (hpos : 0 < 65) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 65)) (h69984 : 65 % 69984 ≠ 0) (h64 : 65 % 64 ≠ 0) (h22a : 65 % 22 ≠ 1) (h22b : 65 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (65:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨85, 9, 9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_66 (hpos : 0 < 66) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 66)) (h69984 : 66 % 69984 ≠ 0) (h64 : 66 % 64 ≠ 0) (h22a : 66 % 22 ≠ 1) (h22b : 66 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (66:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨4, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_67 (hpos : 0 < 67) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 67)) (h69984 : 67 % 69984 ≠ 0) (h64 : 67 % 64 ≠ 0) (h22a : 67 % 22 ≠ 1) (h22b : 67 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (67:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h22a
private theorem exists_68 (hpos : 0 < 68) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 68)) (h69984 : 68 % 69984 ≠ 0) (h64 : 68 % 64 ≠ 0) (h22a : 68 % 22 ≠ 1) (h22b : 68 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (68:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨14, 2, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_69 (hpos : 0 < 69) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 69)) (h69984 : 69 % 69984 ≠ 0) (h64 : 69 % 64 ≠ 0) (h22a : 69 % 22 ≠ 1) (h22b : 69 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (69:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨26, 9, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_70 (hpos : 0 < 70) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 70)) (h69984 : 70 % 69984 ≠ 0) (h64 : 70 % 64 ≠ 0) (h22a : 70 % 22 ≠ 1) (h22b : 70 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (70:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨17, 7, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_71 (hpos : 0 < 71) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 71)) (h69984 : 71 % 69984 ≠ 0) (h64 : 71 % 64 ≠ 0) (h22a : 71 % 22 ≠ 1) (h22b : 71 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (71:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨3, 4, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_72 (hpos : 0 < 72) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 72)) (h69984 : 72 % 69984 ≠ 0) (h64 : 72 % 64 ≠ 0) (h22a : 72 % 22 ≠ 1) (h22b : 72 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (72:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨35, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_73 (hpos : 0 < 73) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 73)) (h69984 : 73 % 69984 ≠ 0) (h64 : 73 % 64 ≠ 0) (h22a : 73 % 22 ≠ 1) (h22b : 73 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (73:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨3, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_74 (hpos : 0 < 74) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 74)) (h69984 : 74 % 69984 ≠ 0) (h64 : 74 % 64 ≠ 0) (h22a : 74 % 22 ≠ 1) (h22b : 74 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (74:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨26, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_75 (hpos : 0 < 75) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 75)) (h69984 : 75 % 69984 ≠ 0) (h64 : 75 % 64 ≠ 0) (h22a : 75 % 22 ≠ 1) (h22b : 75 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (75:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨86, 15, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_76 (hpos : 0 < 76) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 76)) (h69984 : 76 % 69984 ≠ 0) (h64 : 76 % 64 ≠ 0) (h22a : 76 % 22 ≠ 1) (h22b : 76 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (76:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨24, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_77 (hpos : 0 < 77) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 77)) (h69984 : 77 % 69984 ≠ 0) (h64 : 77 % 64 ≠ 0) (h22a : 77 % 22 ≠ 1) (h22b : 77 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (77:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨7, 5, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_78 (hpos : 0 < 78) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 78)) (h69984 : 78 % 69984 ≠ 0) (h64 : 78 % 64 ≠ 0) (h22a : 78 % 22 ≠ 1) (h22b : 78 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (78:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨2, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_79 (hpos : 0 < 79) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 79)) (h69984 : 79 % 69984 ≠ 0) (h64 : 79 % 64 ≠ 0) (h22a : 79 % 22 ≠ 1) (h22b : 79 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (79:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨35, 2, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80 (hpos : 0 < 80) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 80)) (h69984 : 80 % 69984 ≠ 0) (h64 : 80 % 64 ≠ 0) (h22a : 80 % 22 ≠ 1) (h22b : 80 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (80:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨3, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_81 (hpos : 0 < 81) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 81)) (h69984 : 81 % 69984 ≠ 0) (h64 : 81 % 64 ≠ 0) (h22a : 81 % 22 ≠ 1) (h22b : 81 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (81:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨1, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_82 (hpos : 0 < 82) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 82)) (h69984 : 82 % 69984 ≠ 0) (h64 : 82 % 64 ≠ 0) (h22a : 82 % 22 ≠ 1) (h22b : 82 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (82:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨46, 13, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_83 (hpos : 0 < 83) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 83)) (h69984 : 83 % 69984 ≠ 0) (h64 : 83 % 64 ≠ 0) (h22a : 83 % 22 ≠ 1) (h22b : 83 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (83:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨5, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_84 (hpos : 0 < 84) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 84)) (h69984 : 84 % 69984 ≠ 0) (h64 : 84 % 64 ≠ 0) (h22a : 84 % 22 ≠ 1) (h22b : 84 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (84:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨54, 14, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_85 (hpos : 0 < 85) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 85)) (h69984 : 85 % 69984 ≠ 0) (h64 : 85 % 64 ≠ 0) (h22a : 85 % 22 ≠ 1) (h22b : 85 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (85:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h22b
private theorem exists_86 (hpos : 0 < 86) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 86)) (h69984 : 86 % 69984 ≠ 0) (h64 : 86 % 64 ≠ 0) (h22a : 86 % 22 ≠ 1) (h22b : 86 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (86:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨155, 15, 12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_87 (hpos : 0 < 87) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 87)) (h69984 : 87 % 69984 ≠ 0) (h64 : 87 % 64 ≠ 0) (h22a : 87 % 22 ≠ 1) (h22b : 87 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (87:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨14, 3, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_88 (hpos : 0 < 88) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 88)) (h69984 : 88 % 69984 ≠ 0) (h64 : 88 % 64 ≠ 0) (h22a : 88 % 22 ≠ 1) (h22b : 88 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (88:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨13, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_89 (hpos : 0 < 89) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 89)) (h69984 : 89 % 69984 ≠ 0) (h64 : 89 % 64 ≠ 0) (h22a : 89 % 22 ≠ 1) (h22b : 89 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (89:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h22a
private theorem exists_90 (hpos : 0 < 90) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 90)) (h69984 : 90 % 69984 ≠ 0) (h64 : 90 % 64 ≠ 0) (h22a : 90 % 22 ≠ 1) (h22b : 90 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (90:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨6, 5, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_91 (hpos : 0 < 91) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 91)) (h69984 : 91 % 69984 ≠ 0) (h64 : 91 % 64 ≠ 0) (h22a : 91 % 22 ≠ 1) (h22b : 91 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (91:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨1535, 35, 39, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_92 (hpos : 0 < 92) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 92)) (h69984 : 92 % 69984 ≠ 0) (h64 : 92 % 64 ≠ 0) (h22a : 92 % 22 ≠ 1) (h22b : 92 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (92:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨4, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_93 (hpos : 0 < 93) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 93)) (h69984 : 93 % 69984 ≠ 0) (h64 : 93 % 64 ≠ 0) (h22a : 93 % 22 ≠ 1) (h22b : 93 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (93:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨190, 33, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_94 (hpos : 0 < 94) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 94)) (h69984 : 94 % 69984 ≠ 0) (h64 : 94 % 64 ≠ 0) (h22a : 94 % 22 ≠ 1) (h22b : 94 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (94:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨70, 17, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_95 (hpos : 0 < 95) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 95)) (h69984 : 95 % 69984 ≠ 0) (h64 : 95 % 64 ≠ 0) (h22a : 95 % 22 ≠ 1) (h22b : 95 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (95:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨13, 2, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_96 (hpos : 0 < 96) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 96)) (h69984 : 96 % 69984 ≠ 0) (h64 : 96 % 64 ≠ 0) (h22a : 96 % 22 ≠ 1) (h22b : 96 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (96:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨7, 4, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_97 (hpos : 0 < 97) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 97)) (h69984 : 97 % 69984 ≠ 0) (h64 : 97 % 64 ≠ 0) (h22a : 97 % 22 ≠ 1) (h22b : 97 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (97:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨23, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_98 (hpos : 0 < 98) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 98)) (h69984 : 98 % 69984 ≠ 0) (h64 : 98 % 64 ≠ 0) (h22a : 98 % 22 ≠ 1) (h22b : 98 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (98:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨48, 1, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_99 (hpos : 0 < 99) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 99)) (h69984 : 99 % 69984 ≠ 0) (h64 : 99 % 64 ≠ 0) (h22a : 99 % 22 ≠ 1) (h22b : 99 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (99:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨3, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100 (hpos : 0 < 100) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 100)) (h69984 : 100 % 69984 ≠ 0) (h64 : 100 % 64 ≠ 0) (h22a : 100 % 22 ≠ 1) (h22b : 100 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (100:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨18, 7, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_101 (hpos : 0 < 101) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 101)) (h69984 : 101 % 69984 ≠ 0) (h64 : 101 % 64 ≠ 0) (h22a : 101 % 22 ≠ 1) (h22b : 101 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (101:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨5, 5, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_102 (hpos : 0 < 102) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 102)) (h69984 : 102 % 69984 ≠ 0) (h64 : 102 % 64 ≠ 0) (h22a : 102 % 22 ≠ 1) (h22b : 102 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (102:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨111, 23, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_103 (hpos : 0 < 103) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 103)) (h69984 : 103 % 69984 ≠ 0) (h64 : 103 % 64 ≠ 0) (h22a : 103 % 22 ≠ 1) (h22b : 103 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (103:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨16, 7, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_104 (hpos : 0 < 104) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 104)) (h69984 : 104 % 69984 ≠ 0) (h64 : 104 % 64 ≠ 0) (h22a : 104 % 22 ≠ 1) (h22b : 104 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (104:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨23, 2, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_105 (hpos : 0 < 105) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 105)) (h69984 : 105 % 69984 ≠ 0) (h64 : 105 % 64 ≠ 0) (h22a : 105 % 22 ≠ 1) (h22b : 105 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (105:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨48, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_106 (hpos : 0 < 106) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 106)) (h69984 : 106 % 69984 ≠ 0) (h64 : 106 % 64 ≠ 0) (h22a : 106 % 22 ≠ 1) (h22b : 106 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (106:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨10, 5, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_107 (hpos : 0 < 107) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 107)) (h69984 : 107 % 69984 ≠ 0) (h64 : 107 % 64 ≠ 0) (h22a : 107 % 22 ≠ 1) (h22b : 107 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (107:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h22b
private theorem exists_108 (hpos : 0 < 108) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 108)) (h69984 : 108 % 69984 ≠ 0) (h64 : 108 % 64 ≠ 0) (h22a : 108 % 22 ≠ 1) (h22b : 108 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (108:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨102, 8, 10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_109 (hpos : 0 < 109) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 109)) (h69984 : 109 % 69984 ≠ 0) (h64 : 109 % 64 ≠ 0) (h22a : 109 % 22 ≠ 1) (h22b : 109 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (109:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨6, 4, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_110 (hpos : 0 < 110) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 110)) (h69984 : 110 % 69984 ≠ 0) (h64 : 110 % 64 ≠ 0) (h22a : 110 % 22 ≠ 1) (h22b : 110 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (110:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨4, 5, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_111 (hpos : 0 < 111) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 111)) (h69984 : 111 % 69984 ≠ 0) (h64 : 111 % 64 ≠ 0) (h22a : 111 % 22 ≠ 1) (h22b : 111 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (111:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h22a
private theorem exists_112 (hpos : 0 < 112) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 112)) (h69984 : 112 % 69984 ≠ 0) (h64 : 112 % 64 ≠ 0) (h22a : 112 % 22 ≠ 1) (h22b : 112 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (112:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨27, 6, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_113 (hpos : 0 < 113) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 113)) (h69984 : 113 % 69984 ≠ 0) (h64 : 113 % 64 ≠ 0) (h22a : 113 % 22 ≠ 1) (h22b : 113 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (113:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨12, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_114 (hpos : 0 < 114) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 114)) (h69984 : 114 % 69984 ≠ 0) (h64 : 114 % 64 ≠ 0) (h22a : 114 % 22 ≠ 1) (h22b : 114 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (114:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨13, 3, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_115 (hpos : 0 < 115) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 115)) (h69984 : 115 % 69984 ≠ 0) (h64 : 115 % 64 ≠ 0) (h22a : 115 % 22 ≠ 1) (h22b : 115 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (115:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨22, 7, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_116 (hpos : 0 < 116) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 116)) (h69984 : 116 % 69984 ≠ 0) (h64 : 116 % 64 ≠ 0) (h22a : 116 % 22 ≠ 1) (h22b : 116 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (116:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨5, 5, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_117 (hpos : 0 < 117) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 117)) (h69984 : 117 % 69984 ≠ 0) (h64 : 117 % 64 ≠ 0) (h22a : 117 % 22 ≠ 1) (h22b : 117 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (117:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨3, 5, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_118 (hpos : 0 < 118) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 118)) (h69984 : 118 % 69984 ≠ 0) (h64 : 118 % 64 ≠ 0) (h22a : 118 % 22 ≠ 1) (h22b : 118 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (118:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨39, 7, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_119 (hpos : 0 < 119) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 119)) (h69984 : 119 % 69984 ≠ 0) (h64 : 119 % 64 ≠ 0) (h22a : 119 % 22 ≠ 1) (h22b : 119 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (119:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨15, 7, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_120 (hpos : 0 < 120) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 120)) (h69984 : 120 % 69984 ≠ 0) (h64 : 120 % 64 ≠ 0) (h22a : 120 % 22 ≠ 1) (h22b : 120 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (120:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨12, 2, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_121 (hpos : 0 < 121) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 121)) (h69984 : 121 % 69984 ≠ 0) (h64 : 121 % 64 ≠ 0) (h22a : 121 % 22 ≠ 1) (h22b : 121 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (121:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨52, 14, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_122 (hpos : 0 < 122) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 122)) (h69984 : 122 % 69984 ≠ 0) (h64 : 122 % 64 ≠ 0) (h22a : 122 % 22 ≠ 1) (h22b : 122 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (122:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨2, 5, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_123 (hpos : 0 < 123) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 123)) (h69984 : 123 % 69984 ≠ 0) (h64 : 123 % 64 ≠ 0) (h22a : 123 % 22 ≠ 1) (h22b : 123 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (123:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨23, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_124 (hpos : 0 < 124) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 124)) (h69984 : 124 % 69984 ≠ 0) (h64 : 124 % 64 ≠ 0) (h22a : 124 % 22 ≠ 1) (h22b : 124 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (124:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨48, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_125 (hpos : 0 < 125) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 125)) (h69984 : 125 % 69984 ≠ 0) (h64 : 125 % 64 ≠ 0) (h22a : 125 % 22 ≠ 1) (h22b : 125 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (125:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨1, 5, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_126 (hpos : 0 < 126) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 126)) (h69984 : 126 % 69984 ≠ 0) (h64 : 126 % 64 ≠ 0) (h22a : 126 % 22 ≠ 1) (h22b : 126 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (126:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨96, 21, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_127 (hpos : 0 < 127) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 127)) (h69984 : 127 % 69984 ≠ 0) (h64 : 127 % 64 ≠ 0) (h22a : 127 % 22 ≠ 1) (h22b : 127 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (127:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨29, 7, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_128 (hpos : 0 < 128) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 128)) (h69984 : 128 % 69984 ≠ 0) (h64 : 128 % 64 ≠ 0) (h22a : 128 % 22 ≠ 1) (h22b : 128 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (128:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h64
private theorem exists_129 (hpos : 0 < 129) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 129)) (h69984 : 129 % 69984 ≠ 0) (h64 : 129 % 64 ≠ 0) (h22a : 129 % 22 ≠ 1) (h22b : 129 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (129:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h22b
private theorem exists_130 (hpos : 0 < 130) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 130)) (h69984 : 130 % 69984 ≠ 0) (h64 : 130 % 64 ≠ 0) (h22a : 130 % 22 ≠ 1) (h22b : 130 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (130:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨3365, 19, 58, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_131 (hpos : 0 < 131) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 131)) (h69984 : 131 % 69984 ≠ 0) (h64 : 131 % 64 ≠ 0) (h22a : 131 % 22 ≠ 1) (h22b : 131 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (131:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨1683, 19, 41, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_132 (hpos : 0 < 132) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 132)) (h69984 : 132 % 69984 ≠ 0) (h64 : 132 % 64 ≠ 0) (h22a : 132 % 22 ≠ 1) (h22b : 132 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (132:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨3, 5, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_133 (hpos : 0 < 133) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 133)) (h69984 : 133 % 69984 ≠ 0) (h64 : 133 % 64 ≠ 0) (h22a : 133 % 22 ≠ 1) (h22b : 133 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (133:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h22a
private theorem exists_134 (hpos : 0 < 134) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 134)) (h69984 : 134 % 69984 ≠ 0) (h64 : 134 % 64 ≠ 0) (h22a : 134 % 22 ≠ 1) (h22b : 134 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (134:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨15, 7, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_135 (hpos : 0 < 135) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 135)) (h69984 : 135 % 69984 ≠ 0) (h64 : 135 % 64 ≠ 0) (h22a : 135 % 22 ≠ 1) (h22b : 135 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (135:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨63, 2, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_136 (hpos : 0 < 136) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 136)) (h69984 : 136 % 69984 ≠ 0) (h64 : 136 % 64 ≠ 0) (h22a : 136 % 22 ≠ 1) (h22b : 136 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (136:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨11, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_137 (hpos : 0 < 137) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 137)) (h69984 : 137 % 69984 ≠ 0) (h64 : 137 % 64 ≠ 0) (h22a : 137 % 22 ≠ 1) (h22b : 137 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (137:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨2, 5, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_138 (hpos : 0 < 138) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 138)) (h69984 : 138 % 69984 ≠ 0) (h64 : 138 % 64 ≠ 0) (h22a : 138 % 22 ≠ 1) (h22b : 138 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (138:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨312, 41, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_139 (hpos : 0 < 139) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 139)) (h69984 : 139 % 69984 ≠ 0) (h64 : 139 % 64 ≠ 0) (h22a : 139 % 22 ≠ 1) (h22b : 139 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (139:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨12, 3, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_140 (hpos : 0 < 140) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 140)) (h69984 : 140 % 69984 ≠ 0) (h64 : 140 % 64 ≠ 0) (h22a : 140 % 22 ≠ 1) (h22b : 140 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (140:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨1, 5, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_141 (hpos : 0 < 141) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 141)) (h69984 : 141 % 69984 ≠ 0) (h64 : 141 % 64 ≠ 0) (h22a : 141 % 22 ≠ 1) (h22b : 141 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (141:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨34, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_142 (hpos : 0 < 142) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 142)) (h69984 : 142 % 69984 ≠ 0) (h64 : 142 % 64 ≠ 0) (h22a : 142 % 22 ≠ 1) (h22b : 142 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (142:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨22, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_143 (hpos : 0 < 143) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 143)) (h69984 : 143 % 69984 ≠ 0) (h64 : 143 % 64 ≠ 0) (h22a : 143 % 22 ≠ 1) (h22b : 143 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (143:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨11, 2, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_144 (hpos : 0 < 144) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 144)) (h69984 : 144 % 69984 ≠ 0) (h64 : 144 % 64 ≠ 0) (h22a : 144 % 22 ≠ 1) (h22b : 144 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (144:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨1, 4, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_145 (hpos : 0 < 145) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 145)) (h69984 : 145 % 69984 ≠ 0) (h64 : 145 % 64 ≠ 0) (h22a : 145 % 22 ≠ 1) (h22b : 145 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (145:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨304, 40, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_146 (hpos : 0 < 146) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 146)) (h69984 : 146 % 69984 ≠ 0) (h64 : 146 % 64 ≠ 0) (h22a : 146 % 22 ≠ 1) (h22b : 146 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (146:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨199, 11, 14, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_147 (hpos : 0 < 147) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 147)) (h69984 : 147 % 69984 ≠ 0) (h64 : 147 % 64 ≠ 0) (h22a : 147 % 22 ≠ 1) (h22b : 147 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (147:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨267, 35, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_148 (hpos : 0 < 148) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 148)) (h69984 : 148 % 69984 ≠ 0) (h64 : 148 % 64 ≠ 0) (h22a : 148 % 22 ≠ 1) (h22b : 148 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (148:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨34, 2, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_149 (hpos : 0 < 149) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 149)) (h69984 : 149 % 69984 ≠ 0) (h64 : 149 % 64 ≠ 0) (h22a : 149 % 22 ≠ 1) (h22b : 149 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (149:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨22, 2, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_150 (hpos : 0 < 150) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 150)) (h69984 : 150 % 69984 ≠ 0) (h64 : 150 % 64 ≠ 0) (h22a : 150 % 22 ≠ 1) (h22b : 150 % 22 ≠ 19) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (150:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨59, 15, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_0_19 (n : ℕ) (hlo : 0 ≤ n) (hhi : n ≤ 19) (hpos : 0 < n) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h69984 : n % 69984 ≠ 0) (h64 : n % 64 ≠ 0) (h22a : n % 22 ≠ 1) (h22b : n % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  interval_cases n
  · exact exists_1 hpos hd h69984 h64 h22a h22b
  · exact exists_2 hpos hd h69984 h64 h22a h22b
  · exact exists_3 hpos hd h69984 h64 h22a h22b
  · exact exists_4 hpos hd h69984 h64 h22a h22b
  · exact exists_5 hpos hd h69984 h64 h22a h22b
  · exact exists_6 hpos hd h69984 h64 h22a h22b
  · exact exists_7 hpos hd h69984 h64 h22a h22b
  · exact exists_8 hpos hd h69984 h64 h22a h22b
  · exact exists_9 hpos hd h69984 h64 h22a h22b
  · exact exists_10 hpos hd h69984 h64 h22a h22b
  · exact exists_11 hpos hd h69984 h64 h22a h22b
  · exact exists_12 hpos hd h69984 h64 h22a h22b
  · exact exists_13 hpos hd h69984 h64 h22a h22b
  · exact exists_14 hpos hd h69984 h64 h22a h22b
  · exact exists_15 hpos hd h69984 h64 h22a h22b
  · exact exists_16 hpos hd h69984 h64 h22a h22b
  · exact exists_17 hpos hd h69984 h64 h22a h22b
  · exact exists_18 hpos hd h69984 h64 h22a h22b
  · exact exists_19 hpos hd h69984 h64 h22a h22b
private theorem exists_block_20_39 (n : ℕ) (hlo : 20 ≤ n) (hhi : n ≤ 39) (hpos : 0 < n) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h69984 : n % 69984 ≠ 0) (h64 : n % 64 ≠ 0) (h22a : n % 22 ≠ 1) (h22b : n % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  interval_cases n
  · exact exists_20 hpos hd h69984 h64 h22a h22b
  · exact exists_21 hpos hd h69984 h64 h22a h22b
  · exact exists_22 hpos hd h69984 h64 h22a h22b
  · exact exists_23 hpos hd h69984 h64 h22a h22b
  · exact exists_24 hpos hd h69984 h64 h22a h22b
  · exact exists_25 hpos hd h69984 h64 h22a h22b
  · exact exists_26 hpos hd h69984 h64 h22a h22b
  · exact exists_27 hpos hd h69984 h64 h22a h22b
  · exact exists_28 hpos hd h69984 h64 h22a h22b
  · exact exists_29 hpos hd h69984 h64 h22a h22b
  · exact exists_30 hpos hd h69984 h64 h22a h22b
  · exact exists_31 hpos hd h69984 h64 h22a h22b
  · exact exists_32 hpos hd h69984 h64 h22a h22b
  · exact exists_33 hpos hd h69984 h64 h22a h22b
  · exact exists_34 hpos hd h69984 h64 h22a h22b
  · exact exists_35 hpos hd h69984 h64 h22a h22b
  · exact exists_36 hpos hd h69984 h64 h22a h22b
  · exact exists_37 hpos hd h69984 h64 h22a h22b
  · exact exists_38 hpos hd h69984 h64 h22a h22b
  · exact exists_39 hpos hd h69984 h64 h22a h22b
private theorem exists_block_40_59 (n : ℕ) (hlo : 40 ≤ n) (hhi : n ≤ 59) (hpos : 0 < n) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h69984 : n % 69984 ≠ 0) (h64 : n % 64 ≠ 0) (h22a : n % 22 ≠ 1) (h22b : n % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  interval_cases n
  · exact exists_40 hpos hd h69984 h64 h22a h22b
  · exact exists_41 hpos hd h69984 h64 h22a h22b
  · exact exists_42 hpos hd h69984 h64 h22a h22b
  · exact exists_43 hpos hd h69984 h64 h22a h22b
  · exact exists_44 hpos hd h69984 h64 h22a h22b
  · exact exists_45 hpos hd h69984 h64 h22a h22b
  · exact exists_46 hpos hd h69984 h64 h22a h22b
  · exact exists_47 hpos hd h69984 h64 h22a h22b
  · exact exists_48 hpos hd h69984 h64 h22a h22b
  · exact exists_49 hpos hd h69984 h64 h22a h22b
  · exact exists_50 hpos hd h69984 h64 h22a h22b
  · exact exists_51 hpos hd h69984 h64 h22a h22b
  · exact exists_52 hpos hd h69984 h64 h22a h22b
  · exact exists_53 hpos hd h69984 h64 h22a h22b
  · exact exists_54 hpos hd h69984 h64 h22a h22b
  · exact exists_55 hpos hd h69984 h64 h22a h22b
  · exact exists_56 hpos hd h69984 h64 h22a h22b
  · exact exists_57 hpos hd h69984 h64 h22a h22b
  · exact exists_58 hpos hd h69984 h64 h22a h22b
  · exact exists_59 hpos hd h69984 h64 h22a h22b
private theorem exists_block_60_79 (n : ℕ) (hlo : 60 ≤ n) (hhi : n ≤ 79) (hpos : 0 < n) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h69984 : n % 69984 ≠ 0) (h64 : n % 64 ≠ 0) (h22a : n % 22 ≠ 1) (h22b : n % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  interval_cases n
  · exact exists_60 hpos hd h69984 h64 h22a h22b
  · exact exists_61 hpos hd h69984 h64 h22a h22b
  · exact exists_62 hpos hd h69984 h64 h22a h22b
  · exact exists_63 hpos hd h69984 h64 h22a h22b
  · exact exists_64 hpos hd h69984 h64 h22a h22b
  · exact exists_65 hpos hd h69984 h64 h22a h22b
  · exact exists_66 hpos hd h69984 h64 h22a h22b
  · exact exists_67 hpos hd h69984 h64 h22a h22b
  · exact exists_68 hpos hd h69984 h64 h22a h22b
  · exact exists_69 hpos hd h69984 h64 h22a h22b
  · exact exists_70 hpos hd h69984 h64 h22a h22b
  · exact exists_71 hpos hd h69984 h64 h22a h22b
  · exact exists_72 hpos hd h69984 h64 h22a h22b
  · exact exists_73 hpos hd h69984 h64 h22a h22b
  · exact exists_74 hpos hd h69984 h64 h22a h22b
  · exact exists_75 hpos hd h69984 h64 h22a h22b
  · exact exists_76 hpos hd h69984 h64 h22a h22b
  · exact exists_77 hpos hd h69984 h64 h22a h22b
  · exact exists_78 hpos hd h69984 h64 h22a h22b
  · exact exists_79 hpos hd h69984 h64 h22a h22b
private theorem exists_block_80_99 (n : ℕ) (hlo : 80 ≤ n) (hhi : n ≤ 99) (hpos : 0 < n) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h69984 : n % 69984 ≠ 0) (h64 : n % 64 ≠ 0) (h22a : n % 22 ≠ 1) (h22b : n % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  interval_cases n
  · exact exists_80 hpos hd h69984 h64 h22a h22b
  · exact exists_81 hpos hd h69984 h64 h22a h22b
  · exact exists_82 hpos hd h69984 h64 h22a h22b
  · exact exists_83 hpos hd h69984 h64 h22a h22b
  · exact exists_84 hpos hd h69984 h64 h22a h22b
  · exact exists_85 hpos hd h69984 h64 h22a h22b
  · exact exists_86 hpos hd h69984 h64 h22a h22b
  · exact exists_87 hpos hd h69984 h64 h22a h22b
  · exact exists_88 hpos hd h69984 h64 h22a h22b
  · exact exists_89 hpos hd h69984 h64 h22a h22b
  · exact exists_90 hpos hd h69984 h64 h22a h22b
  · exact exists_91 hpos hd h69984 h64 h22a h22b
  · exact exists_92 hpos hd h69984 h64 h22a h22b
  · exact exists_93 hpos hd h69984 h64 h22a h22b
  · exact exists_94 hpos hd h69984 h64 h22a h22b
  · exact exists_95 hpos hd h69984 h64 h22a h22b
  · exact exists_96 hpos hd h69984 h64 h22a h22b
  · exact exists_97 hpos hd h69984 h64 h22a h22b
  · exact exists_98 hpos hd h69984 h64 h22a h22b
  · exact exists_99 hpos hd h69984 h64 h22a h22b
private theorem exists_block_100_119 (n : ℕ) (hlo : 100 ≤ n) (hhi : n ≤ 119) (hpos : 0 < n) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h69984 : n % 69984 ≠ 0) (h64 : n % 64 ≠ 0) (h22a : n % 22 ≠ 1) (h22b : n % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  interval_cases n
  · exact exists_100 hpos hd h69984 h64 h22a h22b
  · exact exists_101 hpos hd h69984 h64 h22a h22b
  · exact exists_102 hpos hd h69984 h64 h22a h22b
  · exact exists_103 hpos hd h69984 h64 h22a h22b
  · exact exists_104 hpos hd h69984 h64 h22a h22b
  · exact exists_105 hpos hd h69984 h64 h22a h22b
  · exact exists_106 hpos hd h69984 h64 h22a h22b
  · exact exists_107 hpos hd h69984 h64 h22a h22b
  · exact exists_108 hpos hd h69984 h64 h22a h22b
  · exact exists_109 hpos hd h69984 h64 h22a h22b
  · exact exists_110 hpos hd h69984 h64 h22a h22b
  · exact exists_111 hpos hd h69984 h64 h22a h22b
  · exact exists_112 hpos hd h69984 h64 h22a h22b
  · exact exists_113 hpos hd h69984 h64 h22a h22b
  · exact exists_114 hpos hd h69984 h64 h22a h22b
  · exact exists_115 hpos hd h69984 h64 h22a h22b
  · exact exists_116 hpos hd h69984 h64 h22a h22b
  · exact exists_117 hpos hd h69984 h64 h22a h22b
  · exact exists_118 hpos hd h69984 h64 h22a h22b
  · exact exists_119 hpos hd h69984 h64 h22a h22b
private theorem exists_block_120_139 (n : ℕ) (hlo : 120 ≤ n) (hhi : n ≤ 139) (hpos : 0 < n) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h69984 : n % 69984 ≠ 0) (h64 : n % 64 ≠ 0) (h22a : n % 22 ≠ 1) (h22b : n % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  interval_cases n
  · exact exists_120 hpos hd h69984 h64 h22a h22b
  · exact exists_121 hpos hd h69984 h64 h22a h22b
  · exact exists_122 hpos hd h69984 h64 h22a h22b
  · exact exists_123 hpos hd h69984 h64 h22a h22b
  · exact exists_124 hpos hd h69984 h64 h22a h22b
  · exact exists_125 hpos hd h69984 h64 h22a h22b
  · exact exists_126 hpos hd h69984 h64 h22a h22b
  · exact exists_127 hpos hd h69984 h64 h22a h22b
  · exact exists_128 hpos hd h69984 h64 h22a h22b
  · exact exists_129 hpos hd h69984 h64 h22a h22b
  · exact exists_130 hpos hd h69984 h64 h22a h22b
  · exact exists_131 hpos hd h69984 h64 h22a h22b
  · exact exists_132 hpos hd h69984 h64 h22a h22b
  · exact exists_133 hpos hd h69984 h64 h22a h22b
  · exact exists_134 hpos hd h69984 h64 h22a h22b
  · exact exists_135 hpos hd h69984 h64 h22a h22b
  · exact exists_136 hpos hd h69984 h64 h22a h22b
  · exact exists_137 hpos hd h69984 h64 h22a h22b
  · exact exists_138 hpos hd h69984 h64 h22a h22b
  · exact exists_139 hpos hd h69984 h64 h22a h22b
private theorem exists_block_140_150 (n : ℕ) (hlo : 140 ≤ n) (hhi : n ≤ 150) (hpos : 0 < n) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h69984 : n % 69984 ≠ 0) (h64 : n % 64 ≠ 0) (h22a : n % 22 ≠ 1) (h22b : n % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  interval_cases n
  · exact exists_140 hpos hd h69984 h64 h22a h22b
  · exact exists_141 hpos hd h69984 h64 h22a h22b
  · exact exists_142 hpos hd h69984 h64 h22a h22b
  · exact exists_143 hpos hd h69984 h64 h22a h22b
  · exact exists_144 hpos hd h69984 h64 h22a h22b
  · exact exists_145 hpos hd h69984 h64 h22a h22b
  · exact exists_146 hpos hd h69984 h64 h22a h22b
  · exact exists_147 hpos hd h69984 h64 h22a h22b
  · exact exists_148 hpos hd h69984 h64 h22a h22b
  · exact exists_149 hpos hd h69984 h64 h22a h22b
  · exact exists_150 hpos hd h69984 h64 h22a h22b

private theorem exists_of_range (n : ℕ) (hlo : 0 ≤ n) (hN : n ≤ 150) (hpos : 0 < n) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h69984 : n % 69984 ≠ 0) (h64 : n % 64 ≠ 0) (h22a : n % 22 ≠ 1) (h22b : n % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  rcases Nat.lt_or_ge n 20 with h20 | h20
  · exact exists_block_0_19 n hlo (Nat.lt_succ_iff.mp h20) hpos hd h69984 h64 h22a h22b
  rcases Nat.lt_or_ge n 40 with h40 | h40
  · exact exists_block_20_39 n h20 (Nat.lt_succ_iff.mp h40) hpos hd h69984 h64 h22a h22b
  rcases Nat.lt_or_ge n 60 with h60 | h60
  · exact exists_block_40_59 n h40 (Nat.lt_succ_iff.mp h60) hpos hd h69984 h64 h22a h22b
  rcases Nat.lt_or_ge n 80 with h80 | h80
  · exact exists_block_60_79 n h60 (Nat.lt_succ_iff.mp h80) hpos hd h69984 h64 h22a h22b
  rcases Nat.lt_or_ge n 100 with h100 | h100
  · exact exists_block_80_99 n h80 (Nat.lt_succ_iff.mp h100) hpos hd h69984 h64 h22a h22b
  rcases Nat.lt_or_ge n 120 with h120 | h120
  · exact exists_block_100_119 n h100 (Nat.lt_succ_iff.mp h120) hpos hd h69984 h64 h22a h22b
  rcases Nat.lt_or_ge n 140 with h140 | h140
  · exact exists_block_120_139 n h120 (Nat.lt_succ_iff.mp h140) hpos hd h69984 h64 h22a h22b
  exact exists_block_140_150 n h140 hN hpos hd h69984 h64 h22a h22b

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 150 → 0 < n → (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n) → n % 69984 ≠ 0 → n % 64 ≠ 0 → n % 22 ≠ 1 → n % 22 ≠ 19 → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4

def H2 : Prop :=
  ∀ n : ℕ, 150 < n → 0 < n → (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n) → n % 69984 ≠ 0 → n % 64 ≠ 0 → n % 22 ≠ 1 → n % 22 ≠ 19 → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4

theorem H1_holds : H1 := by
  intro n hN hpos hd h69984 h64 h22a h22b
  exact exists_of_range n (Nat.zero_le n) hN hpos hd h69984 h64 h22a h22b

theorem main : H1 → H2 → OMA.R_oeis_a266364_R1.H1 := by
  intro h1 h2 n hpos hd h69984 h64 h22a h22b
  rcases Nat.lt_or_ge 150 n with h | h
  · exact h2 n h hpos hd h69984 h64 h22a h22b
  · exact h1 n h hpos hd h69984 h64 h22a h22b

end OMA.R_oeis_a266364_R1_H1_R1
