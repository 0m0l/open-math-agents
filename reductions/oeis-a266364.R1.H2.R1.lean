import OMAReductions.R_oeis_a266364_R1
import Mathlib

/-
  Explicit witnesses for n ≤ 150 of H2 of oeis-a266364.R1; excluded cases are contradictory.
  The leftover is the same statement for n > 150.
-/

namespace OMA.R_oeis_a266364_R1_H2_R1

private theorem exists_0 (hpos : 0 < 0) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 0)) (h69984 : 0 % 69984 ≠ 0) (h8 : 0 % 8 ≠ 0) (h26 : 0 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(0:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd hpos (by decide)
private theorem exists_1 (hpos : 0 < 1) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 1)) (h69984 : 1 % 69984 ≠ 0) (h8 : 1 % 8 ≠ 0) (h26 : 1 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(1:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨5, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2 (hpos : 0 < 2) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 2)) (h69984 : 2 % 69984 ≠ 0) (h8 : 2 % 8 ≠ 0) (h26 : 2 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(2:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨2, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3 (hpos : 0 < 3) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 3)) (h69984 : 3 % 69984 ≠ 0) (h8 : 3 % 8 ≠ 0) (h26 : 3 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(3:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨12, 5, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4 (hpos : 0 < 4) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 4)) (h69984 : 4 % 69984 ≠ 0) (h8 : 4 % 8 ≠ 0) (h26 : 4 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(4:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨18, 4, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5 (hpos : 0 < 5) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 5)) (h69984 : 5 % 69984 ≠ 0) (h8 : 5 % 8 ≠ 0) (h26 : 5 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(5:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨17227, 667, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6 (hpos : 0 < 6) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 6)) (h69984 : 6 % 69984 ≠ 0) (h8 : 6 % 8 ≠ 0) (h26 : 6 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(6:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨7, 3, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_7 (hpos : 0 < 7) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 7)) (h69984 : 7 % 69984 ≠ 0) (h8 : 7 % 8 ≠ 0) (h26 : 7 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(7:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨3, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8 (hpos : 0 < 8) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 8)) (h69984 : 8 % 69984 ≠ 0) (h8 : 8 % 8 ≠ 0) (h26 : 8 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(8:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_9 (hpos : 0 < 9) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 9)) (h69984 : 9 % 69984 ≠ 0) (h8 : 9 % 8 ≠ 0) (h26 : 9 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(9:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨37, 4, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10 (hpos : 0 < 10) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 10)) (h69984 : 10 % 69984 ≠ 0) (h8 : 10 % 8 ≠ 0) (h26 : 10 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(10:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨174, 25, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_11 (hpos : 0 < 11) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 11)) (h69984 : 11 % 69984 ≠ 0) (h8 : 11 % 8 ≠ 0) (h26 : 11 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(11:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨10, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_12 (hpos : 0 < 12) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 12)) (h69984 : 12 % 69984 ≠ 0) (h8 : 12 % 8 ≠ 0) (h26 : 12 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(12:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨6, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_13 (hpos : 0 < 13) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 13)) (h69984 : 13 % 69984 ≠ 0) (h8 : 13 % 8 ≠ 0) (h26 : 13 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(13:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨11, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_14 (hpos : 0 < 14) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 14)) (h69984 : 14 % 69984 ≠ 0) (h8 : 14 % 8 ≠ 0) (h26 : 14 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(14:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨4, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15 (hpos : 0 < 15) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 15)) (h69984 : 15 % 69984 ≠ 0) (h8 : 15 % 8 ≠ 0) (h26 : 15 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(15:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨37, 9, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16 (hpos : 0 < 16) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 16)) (h69984 : 16 % 69984 ≠ 0) (h8 : 16 % 8 ≠ 0) (h26 : 16 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(16:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_17 (hpos : 0 < 17) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 17)) (h69984 : 17 % 69984 ≠ 0) (h8 : 17 % 8 ≠ 0) (h26 : 17 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(17:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨19, 7, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18 (hpos : 0 < 18) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 18)) (h69984 : 18 % 69984 ≠ 0) (h8 : 18 % 8 ≠ 0) (h26 : 18 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(18:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨10, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_19 (hpos : 0 < 19) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 19)) (h69984 : 19 % 69984 ≠ 0) (h8 : 19 % 8 ≠ 0) (h26 : 19 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(19:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨6, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20 (hpos : 0 < 20) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 20)) (h69984 : 20 % 69984 ≠ 0) (h8 : 20 % 8 ≠ 0) (h26 : 20 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(20:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨10, 4, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_21 (hpos : 0 < 21) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 21)) (h69984 : 21 % 69984 ≠ 0) (h8 : 21 % 8 ≠ 0) (h26 : 21 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(21:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h26
private theorem exists_22 (hpos : 0 < 22) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 22)) (h69984 : 22 % 69984 ≠ 0) (h8 : 22 % 8 ≠ 0) (h26 : 22 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(22:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨37, 11, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_23 (hpos : 0 < 23) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 23)) (h69984 : 23 % 69984 ≠ 0) (h8 : 23 % 8 ≠ 0) (h26 : 23 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(23:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨5, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_24 (hpos : 0 < 24) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 24)) (h69984 : 24 % 69984 ≠ 0) (h8 : 24 % 8 ≠ 0) (h26 : 24 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(24:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_25 (hpos : 0 < 25) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 25)) (h69984 : 25 % 69984 ≠ 0) (h8 : 25 % 8 ≠ 0) (h26 : 25 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(25:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨7, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_26 (hpos : 0 < 26) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 26)) (h69984 : 26 % 69984 ≠ 0) (h8 : 26 % 8 ≠ 0) (h26 : 26 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(26:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨25, 7, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_27 (hpos : 0 < 27) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 27)) (h69984 : 27 % 69984 ≠ 0) (h8 : 27 % 8 ≠ 0) (h26 : 27 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(27:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨6, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_28 (hpos : 0 < 28) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 28)) (h69984 : 28 % 69984 ≠ 0) (h8 : 28 % 8 ≠ 0) (h26 : 28 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(28:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨13, 5, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_29 (hpos : 0 < 29) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 29)) (h69984 : 29 % 69984 ≠ 0) (h8 : 29 % 8 ≠ 0) (h26 : 29 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(29:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨89, 11, 9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_30 (hpos : 0 < 30) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 30)) (h69984 : 30 % 69984 ≠ 0) (h8 : 30 % 8 ≠ 0) (h26 : 30 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(30:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨346, 45, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_31 (hpos : 0 < 31) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 31)) (h69984 : 31 % 69984 ≠ 0) (h8 : 31 % 8 ≠ 0) (h26 : 31 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(31:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨29, 9, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_32 (hpos : 0 < 32) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 32)) (h69984 : 32 % 69984 ≠ 0) (h8 : 32 % 8 ≠ 0) (h26 : 32 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(32:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_33 (hpos : 0 < 33) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 33)) (h69984 : 33 % 69984 ≠ 0) (h8 : 33 % 8 ≠ 0) (h26 : 33 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(33:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨335, 36, 16, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_34 (hpos : 0 < 34) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 34)) (h69984 : 34 % 69984 ≠ 0) (h8 : 34 % 8 ≠ 0) (h26 : 34 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(34:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨6, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_35 (hpos : 0 < 35) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 35)) (h69984 : 35 % 69984 ≠ 0) (h8 : 35 % 8 ≠ 0) (h26 : 35 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(35:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨10, 4, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_36 (hpos : 0 < 36) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 36)) (h69984 : 36 % 69984 ≠ 0) (h8 : 36 % 8 ≠ 0) (h26 : 36 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(36:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨8, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_37 (hpos : 0 < 37) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 37)) (h69984 : 37 % 69984 ≠ 0) (h8 : 37 % 8 ≠ 0) (h26 : 37 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(37:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨37, 11, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_38 (hpos : 0 < 38) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 38)) (h69984 : 38 % 69984 ≠ 0) (h8 : 38 % 8 ≠ 0) (h26 : 38 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(38:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨9, 3, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_39 (hpos : 0 < 39) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 39)) (h69984 : 39 % 69984 ≠ 0) (h8 : 39 % 8 ≠ 0) (h26 : 39 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(39:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨11, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40 (hpos : 0 < 40) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 40)) (h69984 : 40 % 69984 ≠ 0) (h8 : 40 % 8 ≠ 0) (h26 : 40 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(40:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_41 (hpos : 0 < 41) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 41)) (h69984 : 41 % 69984 ≠ 0) (h8 : 41 % 8 ≠ 0) (h26 : 41 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(41:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨18, 3, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_42 (hpos : 0 < 42) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 42)) (h69984 : 42 % 69984 ≠ 0) (h8 : 42 % 8 ≠ 0) (h26 : 42 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(42:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨41, 7, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_43 (hpos : 0 < 43) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 43)) (h69984 : 43 % 69984 ≠ 0) (h8 : 43 % 8 ≠ 0) (h26 : 43 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(43:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨26, 2, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_44 (hpos : 0 < 44) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 44)) (h69984 : 44 % 69984 ≠ 0) (h8 : 44 % 8 ≠ 0) (h26 : 44 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(44:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨66, 6, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_45 (hpos : 0 < 45) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 45)) (h69984 : 45 % 69984 ≠ 0) (h8 : 45 % 8 ≠ 0) (h26 : 45 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(45:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨292, 27, 16, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_46 (hpos : 0 < 46) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 46)) (h69984 : 46 % 69984 ≠ 0) (h8 : 46 % 8 ≠ 0) (h26 : 46 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(46:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨37, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_47 (hpos : 0 < 47) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 47)) (h69984 : 47 % 69984 ≠ 0) (h8 : 47 % 8 ≠ 0) (h26 : 47 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(47:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h26
private theorem exists_48 (hpos : 0 < 48) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 48)) (h69984 : 48 % 69984 ≠ 0) (h8 : 48 % 8 ≠ 0) (h26 : 48 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(48:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_49 (hpos : 0 < 49) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 49)) (h69984 : 49 % 69984 ≠ 0) (h8 : 49 % 8 ≠ 0) (h26 : 49 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(49:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨74, 11, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50 (hpos : 0 < 50) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 50)) (h69984 : 50 % 69984 ≠ 0) (h8 : 50 % 8 ≠ 0) (h26 : 50 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(50:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨26, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_51 (hpos : 0 < 51) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 51)) (h69984 : 51 % 69984 ≠ 0) (h8 : 51 % 8 ≠ 0) (h26 : 51 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(51:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨14, 4, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_52 (hpos : 0 < 52) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 52)) (h69984 : 52 % 69984 ≠ 0) (h8 : 52 % 8 ≠ 0) (h26 : 52 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(52:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨103, 21, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_53 (hpos : 0 < 53) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 53)) (h69984 : 53 % 69984 ≠ 0) (h8 : 53 % 8 ≠ 0) (h26 : 53 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(53:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨9, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_54 (hpos : 0 < 54) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 54)) (h69984 : 54 % 69984 ≠ 0) (h8 : 54 % 8 ≠ 0) (h26 : 54 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(54:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨28, 9, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_55 (hpos : 0 < 55) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 55)) (h69984 : 55 % 69984 ≠ 0) (h8 : 55 % 8 ≠ 0) (h26 : 55 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(55:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨8, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_56 (hpos : 0 < 56) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 56)) (h69984 : 56 % 69984 ≠ 0) (h8 : 56 % 8 ≠ 0) (h26 : 56 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(56:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_57 (hpos : 0 < 57) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 57)) (h69984 : 57 % 69984 ≠ 0) (h8 : 57 % 8 ≠ 0) (h26 : 57 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(57:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨9, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_58 (hpos : 0 < 58) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 58)) (h69984 : 58 % 69984 ≠ 0) (h8 : 58 % 8 ≠ 0) (h26 : 58 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(58:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨415, 23, 20, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_59 (hpos : 0 < 59) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 59)) (h69984 : 59 % 69984 ≠ 0) (h8 : 59 % 8 ≠ 0) (h26 : 59 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(59:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨30, 6, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_60 (hpos : 0 < 60) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 60)) (h69984 : 60 % 69984 ≠ 0) (h8 : 60 % 8 ≠ 0) (h26 : 60 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(60:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨18, 2, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_61 (hpos : 0 < 61) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 61)) (h69984 : 61 % 69984 ≠ 0) (h8 : 61 % 8 ≠ 0) (h26 : 61 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(61:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨13, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_62 (hpos : 0 < 62) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 62)) (h69984 : 62 % 69984 ≠ 0) (h8 : 62 % 8 ≠ 0) (h26 : 62 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(62:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨8, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_63 (hpos : 0 < 63) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 63)) (h69984 : 63 % 69984 ≠ 0) (h8 : 63 % 8 ≠ 0) (h26 : 63 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(63:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨24, 8, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_64 (hpos : 0 < 64) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 64)) (h69984 : 64 % 69984 ≠ 0) (h8 : 64 % 8 ≠ 0) (h26 : 64 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(64:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_65 (hpos : 0 < 65) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 65)) (h69984 : 65 % 69984 ≠ 0) (h8 : 65 % 8 ≠ 0) (h26 : 65 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(65:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨37, 2, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_66 (hpos : 0 < 66) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 66)) (h69984 : 66 % 69984 ≠ 0) (h8 : 66 % 8 ≠ 0) (h26 : 66 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(66:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨562, 33, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_67 (hpos : 0 < 67) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 67)) (h69984 : 67 % 69984 ≠ 0) (h8 : 67 % 8 ≠ 0) (h26 : 67 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(67:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨18, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_68 (hpos : 0 < 68) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 68)) (h69984 : 68 % 69984 ≠ 0) (h8 : 68 % 8 ≠ 0) (h26 : 68 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(68:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨146, 8, 12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_69 (hpos : 0 < 69) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 69)) (h69984 : 69 % 69984 ≠ 0) (h8 : 69 % 8 ≠ 0) (h26 : 69 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(69:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨45, 11, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_70 (hpos : 0 < 70) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 70)) (h69984 : 70 % 69984 ≠ 0) (h8 : 70 % 8 ≠ 0) (h26 : 70 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(70:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨14, 5, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_71 (hpos : 0 < 71) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 71)) (h69984 : 71 % 69984 ≠ 0) (h8 : 71 % 8 ≠ 0) (h26 : 71 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(71:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨200, 34, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_72 (hpos : 0 < 72) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 72)) (h69984 : 72 % 69984 ≠ 0) (h8 : 72 % 8 ≠ 0) (h26 : 72 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(72:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_73 (hpos : 0 < 73) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 73)) (h69984 : 73 % 69984 ≠ 0) (h8 : 73 % 8 ≠ 0) (h26 : 73 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(73:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h26
private theorem exists_74 (hpos : 0 < 74) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 74)) (h69984 : 74 % 69984 ≠ 0) (h8 : 74 % 8 ≠ 0) (h26 : 74 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(74:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨2398, 169, 31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_75 (hpos : 0 < 75) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 75)) (h69984 : 75 % 69984 ≠ 0) (h8 : 75 % 8 ≠ 0) (h26 : 75 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(75:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨51, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_76 (hpos : 0 < 76) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 76)) (h69984 : 76 % 69984 ≠ 0) (h8 : 76 % 8 ≠ 0) (h26 : 76 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(76:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨10, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_77 (hpos : 0 < 77) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 77)) (h69984 : 77 % 69984 ≠ 0) (h8 : 77 % 8 ≠ 0) (h26 : 77 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(77:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨27, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_78 (hpos : 0 < 78) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 78)) (h69984 : 78 % 69984 ≠ 0) (h8 : 78 % 8 ≠ 0) (h26 : 78 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(78:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨11, 3, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_79 (hpos : 0 < 79) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 79)) (h69984 : 79 % 69984 ≠ 0) (h8 : 79 % 8 ≠ 0) (h26 : 79 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(79:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨9, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80 (hpos : 0 < 80) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 80)) (h69984 : 80 % 69984 ≠ 0) (h8 : 80 % 8 ≠ 0) (h26 : 80 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(80:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_81 (hpos : 0 < 81) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 81)) (h69984 : 81 % 69984 ≠ 0) (h8 : 81 % 8 ≠ 0) (h26 : 81 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(81:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨116, 15, 10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_82 (hpos : 0 < 82) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 82)) (h69984 : 82 % 69984 ≠ 0) (h8 : 82 % 8 ≠ 0) (h26 : 82 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(82:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨21, 7, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_83 (hpos : 0 < 83) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 83)) (h69984 : 83 % 69984 ≠ 0) (h8 : 83 % 8 ≠ 0) (h26 : 83 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(83:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨10, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_84 (hpos : 0 < 84) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 84)) (h69984 : 84 % 69984 ≠ 0) (h8 : 84 % 8 ≠ 0) (h26 : 84 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(84:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨38, 4, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_85 (hpos : 0 < 85) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 85)) (h69984 : 85 % 69984 ≠ 0) (h8 : 85 % 8 ≠ 0) (h26 : 85 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(85:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨87, 19, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_86 (hpos : 0 < 86) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 86)) (h69984 : 86 % 69984 ≠ 0) (h8 : 86 % 8 ≠ 0) (h26 : 86 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(86:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨1159, 19, 34, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_87 (hpos : 0 < 87) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 87)) (h69984 : 87 % 69984 ≠ 0) (h8 : 87 % 8 ≠ 0) (h26 : 87 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(87:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨13, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_88 (hpos : 0 < 88) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 88)) (h69984 : 88 % 69984 ≠ 0) (h8 : 88 % 8 ≠ 0) (h26 : 88 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(88:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_89 (hpos : 0 < 89) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 89)) (h69984 : 89 % 69984 ≠ 0) (h8 : 89 % 8 ≠ 0) (h26 : 89 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(89:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨13, 4, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_90 (hpos : 0 < 90) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 90)) (h69984 : 90 % 69984 ≠ 0) (h8 : 90 % 8 ≠ 0) (h26 : 90 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(90:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨30, 9, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_91 (hpos : 0 < 91) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 91)) (h69984 : 91 % 69984 ≠ 0) (h8 : 91 % 8 ≠ 0) (h26 : 91 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(91:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨10, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_92 (hpos : 0 < 92) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 92)) (h69984 : 92 % 69984 ≠ 0) (h8 : 92 % 8 ≠ 0) (h26 : 92 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(92:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨18, 6, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_93 (hpos : 0 < 93) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 93)) (h69984 : 93 % 69984 ≠ 0) (h8 : 93 % 8 ≠ 0) (h26 : 93 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(93:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨11, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_94 (hpos : 0 < 94) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 94)) (h69984 : 94 % 69984 ≠ 0) (h8 : 94 % 8 ≠ 0) (h26 : 94 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(94:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨41, 11, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_95 (hpos : 0 < 95) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 95)) (h69984 : 95 % 69984 ≠ 0) (h8 : 95 % 8 ≠ 0) (h26 : 95 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(95:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨28, 4, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_96 (hpos : 0 < 96) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 96)) (h69984 : 96 % 69984 ≠ 0) (h8 : 96 % 8 ≠ 0) (h26 : 96 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(96:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_97 (hpos : 0 < 97) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 97)) (h69984 : 97 % 69984 ≠ 0) (h8 : 97 % 8 ≠ 0) (h26 : 97 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(97:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨11, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_98 (hpos : 0 < 98) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 98)) (h69984 : 98 % 69984 ≠ 0) (h8 : 98 % 8 ≠ 0) (h26 : 98 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(98:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨10, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_99 (hpos : 0 < 99) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 99)) (h69984 : 99 % 69984 ≠ 0) (h8 : 99 % 8 ≠ 0) (h26 : 99 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(99:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h26
private theorem exists_100 (hpos : 0 < 100) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 100)) (h69984 : 100 % 69984 ≠ 0) (h8 : 100 % 8 ≠ 0) (h26 : 100 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(100:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨39, 5, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_101 (hpos : 0 < 101) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 101)) (h69984 : 101 % 69984 ≠ 0) (h8 : 101 % 8 ≠ 0) (h26 : 101 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(101:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨12, 3, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_102 (hpos : 0 < 102) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 102)) (h69984 : 102 % 69984 ≠ 0) (h8 : 102 % 8 ≠ 0) (h26 : 102 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(102:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨65, 3, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_103 (hpos : 0 < 103) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 103)) (h69984 : 103 % 69984 ≠ 0) (h8 : 103 % 8 ≠ 0) (h26 : 103 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(103:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨27, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_104 (hpos : 0 < 104) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 104)) (h69984 : 104 % 69984 ≠ 0) (h8 : 104 % 8 ≠ 0) (h26 : 104 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(104:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_105 (hpos : 0 < 105) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 105)) (h69984 : 105 % 69984 ≠ 0) (h8 : 105 % 8 ≠ 0) (h26 : 105 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(105:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨23, 7, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_106 (hpos : 0 < 106) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 106)) (h69984 : 106 % 69984 ≠ 0) (h8 : 106 % 8 ≠ 0) (h26 : 106 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(106:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨86, 9, 9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_107 (hpos : 0 < 107) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 107)) (h69984 : 107 % 69984 ≠ 0) (h8 : 107 % 8 ≠ 0) (h26 : 107 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(107:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨14, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_108 (hpos : 0 < 108) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 108)) (h69984 : 108 % 69984 ≠ 0) (h8 : 108 % 8 ≠ 0) (h26 : 108 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(108:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨226, 7, 15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_109 (hpos : 0 < 109) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 109)) (h69984 : 109 % 69984 ≠ 0) (h8 : 109 % 8 ≠ 0) (h26 : 109 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(109:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨39, 11, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_110 (hpos : 0 < 110) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 110)) (h69984 : 110 % 69984 ≠ 0) (h8 : 110 % 8 ≠ 0) (h26 : 110 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(110:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨85, 19, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_111 (hpos : 0 < 111) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 111)) (h69984 : 111 % 69984 ≠ 0) (h8 : 111 % 8 ≠ 0) (h26 : 111 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(111:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨16, 4, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_112 (hpos : 0 < 112) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 112)) (h69984 : 112 % 69984 ≠ 0) (h8 : 112 % 8 ≠ 0) (h26 : 112 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(112:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_113 (hpos : 0 < 113) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 113)) (h69984 : 113 % 69984 ≠ 0) (h8 : 113 % 8 ≠ 0) (h26 : 113 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(113:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨37, 10, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_114 (hpos : 0 < 114) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 114)) (h69984 : 114 % 69984 ≠ 0) (h8 : 114 % 8 ≠ 0) (h26 : 114 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(114:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨14, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_115 (hpos : 0 < 115) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 115)) (h69984 : 115 % 69984 ≠ 0) (h8 : 115 % 8 ≠ 0) (h26 : 115 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(115:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨16, 5, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_116 (hpos : 0 < 116) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 116)) (h69984 : 116 % 69984 ≠ 0) (h8 : 116 % 8 ≠ 0) (h26 : 116 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(116:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨12, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_117 (hpos : 0 < 117) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 117)) (h69984 : 117 % 69984 ≠ 0) (h8 : 117 % 8 ≠ 0) (h26 : 117 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(117:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨15, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_118 (hpos : 0 < 118) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 118)) (h69984 : 118 % 69984 ≠ 0) (h8 : 118 % 8 ≠ 0) (h26 : 118 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(118:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨18, 5, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_119 (hpos : 0 < 119) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 119)) (h69984 : 119 % 69984 ≠ 0) (h8 : 119 % 8 ≠ 0) (h26 : 119 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(119:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨11, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_120 (hpos : 0 < 120) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 120)) (h69984 : 120 % 69984 ≠ 0) (h8 : 120 % 8 ≠ 0) (h26 : 120 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(120:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_121 (hpos : 0 < 121) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 121)) (h69984 : 121 % 69984 ≠ 0) (h8 : 121 % 8 ≠ 0) (h26 : 121 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(121:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨65, 2, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_122 (hpos : 0 < 122) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 122)) (h69984 : 122 % 69984 ≠ 0) (h8 : 122 % 8 ≠ 0) (h26 : 122 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(122:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨173, 31, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_123 (hpos : 0 < 123) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 123)) (h69984 : 123 % 69984 ≠ 0) (h8 : 123 % 8 ≠ 0) (h26 : 123 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(123:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨170, 6, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_124 (hpos : 0 < 124) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 124)) (h69984 : 124 % 69984 ≠ 0) (h8 : 124 % 8 ≠ 0) (h26 : 124 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(124:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨111, 13, 10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_125 (hpos : 0 < 125) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 125)) (h69984 : 125 % 69984 ≠ 0) (h8 : 125 % 8 ≠ 0) (h26 : 125 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(125:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h26
private theorem exists_126 (hpos : 0 < 126) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 126)) (h69984 : 126 % 69984 ≠ 0) (h8 : 126 % 8 ≠ 0) (h26 : 126 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(126:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨13, 3, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_127 (hpos : 0 < 127) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 127)) (h69984 : 127 % 69984 ≠ 0) (h8 : 127 % 8 ≠ 0) (h26 : 127 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(127:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨12, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_128 (hpos : 0 < 128) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 128)) (h69984 : 128 % 69984 ≠ 0) (h8 : 128 % 8 ≠ 0) (h26 : 128 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(128:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_129 (hpos : 0 < 129) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 129)) (h69984 : 129 % 69984 ≠ 0) (h8 : 129 % 8 ≠ 0) (h26 : 129 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(129:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨19, 6, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_130 (hpos : 0 < 130) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 130)) (h69984 : 130 % 69984 ≠ 0) (h8 : 130 % 8 ≠ 0) (h26 : 130 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(130:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨16, 5, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_131 (hpos : 0 < 131) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 131)) (h69984 : 131 % 69984 ≠ 0) (h8 : 131 % 8 ≠ 0) (h26 : 131 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(131:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨14, 4, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_132 (hpos : 0 < 132) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 132)) (h69984 : 132 % 69984 ≠ 0) (h8 : 132 % 8 ≠ 0) (h26 : 132 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(132:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨28, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_133 (hpos : 0 < 133) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 133)) (h69984 : 133 % 69984 ≠ 0) (h8 : 133 % 8 ≠ 0) (h26 : 133 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(133:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨208, 35, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_134 (hpos : 0 < 134) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 134)) (h69984 : 134 % 69984 ≠ 0) (h8 : 134 % 8 ≠ 0) (h26 : 134 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(134:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨149, 11, 12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_135 (hpos : 0 < 135) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 135)) (h69984 : 135 % 69984 ≠ 0) (h8 : 135 % 8 ≠ 0) (h26 : 135 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(135:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨12, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_136 (hpos : 0 < 136) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 136)) (h69984 : 136 % 69984 ≠ 0) (h8 : 136 % 8 ≠ 0) (h26 : 136 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(136:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_137 (hpos : 0 < 137) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 137)) (h69984 : 137 % 69984 ≠ 0) (h8 : 137 % 8 ≠ 0) (h26 : 137 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(137:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨101, 4, 10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_138 (hpos : 0 < 138) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 138)) (h69984 : 138 % 69984 ≠ 0) (h8 : 138 % 8 ≠ 0) (h26 : 138 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(138:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨111, 23, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_139 (hpos : 0 < 139) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 139)) (h69984 : 139 % 69984 ≠ 0) (h8 : 139 % 8 ≠ 0) (h26 : 139 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(139:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨42, 10, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_140 (hpos : 0 < 140) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 140)) (h69984 : 140 % 69984 ≠ 0) (h8 : 140 % 8 ≠ 0) (h26 : 140 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(140:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨38, 2, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_141 (hpos : 0 < 141) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 141)) (h69984 : 141 % 69984 ≠ 0) (h8 : 141 % 8 ≠ 0) (h26 : 141 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(141:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨13, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_142 (hpos : 0 < 142) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 142)) (h69984 : 142 % 69984 ≠ 0) (h8 : 142 % 8 ≠ 0) (h26 : 142 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(142:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨12, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_143 (hpos : 0 < 143) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 143)) (h69984 : 143 % 69984 ≠ 0) (h8 : 143 % 8 ≠ 0) (h26 : 143 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(143:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨15, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_144 (hpos : 0 < 144) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 144)) (h69984 : 144 % 69984 ≠ 0) (h8 : 144 % 8 ≠ 0) (h26 : 144 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(144:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_145 (hpos : 0 < 145) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 145)) (h69984 : 145 % 69984 ≠ 0) (h8 : 145 % 8 ≠ 0) (h26 : 145 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(145:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨13, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_146 (hpos : 0 < 146) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 146)) (h69984 : 146 % 69984 ≠ 0) (h8 : 146 % 8 ≠ 0) (h26 : 146 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(146:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨2800, 197, 21, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_147 (hpos : 0 < 147) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 147)) (h69984 : 147 % 69984 ≠ 0) (h8 : 147 % 8 ≠ 0) (h26 : 147 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(147:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨38, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_148 (hpos : 0 < 148) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 148)) (h69984 : 148 % 69984 ≠ 0) (h8 : 148 % 8 ≠ 0) (h26 : 148 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(148:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨16, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_149 (hpos : 0 < 149) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 149)) (h69984 : 149 % 69984 ≠ 0) (h8 : 149 % 8 ≠ 0) (h26 : 149 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(149:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨97, 19, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_150 (hpos : 0 < 150) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 150)) (h69984 : 150 % 69984 ≠ 0) (h8 : 150 % 8 ≠ 0) (h26 : 150 % 26 ≠ 21) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(150:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨30, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_0_19 (n : ℕ) (hlo : 0 ≤ n) (hhi : n ≤ 19) (hpos : 0 < n) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h69984 : n % 69984 ≠ 0) (h8 : n % 8 ≠ 0) (h26 : n % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  interval_cases n
  · exact exists_1 hpos hd h69984 h8 h26
  · exact exists_2 hpos hd h69984 h8 h26
  · exact exists_3 hpos hd h69984 h8 h26
  · exact exists_4 hpos hd h69984 h8 h26
  · exact exists_5 hpos hd h69984 h8 h26
  · exact exists_6 hpos hd h69984 h8 h26
  · exact exists_7 hpos hd h69984 h8 h26
  · exact exists_8 hpos hd h69984 h8 h26
  · exact exists_9 hpos hd h69984 h8 h26
  · exact exists_10 hpos hd h69984 h8 h26
  · exact exists_11 hpos hd h69984 h8 h26
  · exact exists_12 hpos hd h69984 h8 h26
  · exact exists_13 hpos hd h69984 h8 h26
  · exact exists_14 hpos hd h69984 h8 h26
  · exact exists_15 hpos hd h69984 h8 h26
  · exact exists_16 hpos hd h69984 h8 h26
  · exact exists_17 hpos hd h69984 h8 h26
  · exact exists_18 hpos hd h69984 h8 h26
  · exact exists_19 hpos hd h69984 h8 h26
private theorem exists_block_20_39 (n : ℕ) (hlo : 20 ≤ n) (hhi : n ≤ 39) (hpos : 0 < n) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h69984 : n % 69984 ≠ 0) (h8 : n % 8 ≠ 0) (h26 : n % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  interval_cases n
  · exact exists_20 hpos hd h69984 h8 h26
  · exact exists_21 hpos hd h69984 h8 h26
  · exact exists_22 hpos hd h69984 h8 h26
  · exact exists_23 hpos hd h69984 h8 h26
  · exact exists_24 hpos hd h69984 h8 h26
  · exact exists_25 hpos hd h69984 h8 h26
  · exact exists_26 hpos hd h69984 h8 h26
  · exact exists_27 hpos hd h69984 h8 h26
  · exact exists_28 hpos hd h69984 h8 h26
  · exact exists_29 hpos hd h69984 h8 h26
  · exact exists_30 hpos hd h69984 h8 h26
  · exact exists_31 hpos hd h69984 h8 h26
  · exact exists_32 hpos hd h69984 h8 h26
  · exact exists_33 hpos hd h69984 h8 h26
  · exact exists_34 hpos hd h69984 h8 h26
  · exact exists_35 hpos hd h69984 h8 h26
  · exact exists_36 hpos hd h69984 h8 h26
  · exact exists_37 hpos hd h69984 h8 h26
  · exact exists_38 hpos hd h69984 h8 h26
  · exact exists_39 hpos hd h69984 h8 h26
private theorem exists_block_40_59 (n : ℕ) (hlo : 40 ≤ n) (hhi : n ≤ 59) (hpos : 0 < n) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h69984 : n % 69984 ≠ 0) (h8 : n % 8 ≠ 0) (h26 : n % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  interval_cases n
  · exact exists_40 hpos hd h69984 h8 h26
  · exact exists_41 hpos hd h69984 h8 h26
  · exact exists_42 hpos hd h69984 h8 h26
  · exact exists_43 hpos hd h69984 h8 h26
  · exact exists_44 hpos hd h69984 h8 h26
  · exact exists_45 hpos hd h69984 h8 h26
  · exact exists_46 hpos hd h69984 h8 h26
  · exact exists_47 hpos hd h69984 h8 h26
  · exact exists_48 hpos hd h69984 h8 h26
  · exact exists_49 hpos hd h69984 h8 h26
  · exact exists_50 hpos hd h69984 h8 h26
  · exact exists_51 hpos hd h69984 h8 h26
  · exact exists_52 hpos hd h69984 h8 h26
  · exact exists_53 hpos hd h69984 h8 h26
  · exact exists_54 hpos hd h69984 h8 h26
  · exact exists_55 hpos hd h69984 h8 h26
  · exact exists_56 hpos hd h69984 h8 h26
  · exact exists_57 hpos hd h69984 h8 h26
  · exact exists_58 hpos hd h69984 h8 h26
  · exact exists_59 hpos hd h69984 h8 h26
private theorem exists_block_60_79 (n : ℕ) (hlo : 60 ≤ n) (hhi : n ≤ 79) (hpos : 0 < n) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h69984 : n % 69984 ≠ 0) (h8 : n % 8 ≠ 0) (h26 : n % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  interval_cases n
  · exact exists_60 hpos hd h69984 h8 h26
  · exact exists_61 hpos hd h69984 h8 h26
  · exact exists_62 hpos hd h69984 h8 h26
  · exact exists_63 hpos hd h69984 h8 h26
  · exact exists_64 hpos hd h69984 h8 h26
  · exact exists_65 hpos hd h69984 h8 h26
  · exact exists_66 hpos hd h69984 h8 h26
  · exact exists_67 hpos hd h69984 h8 h26
  · exact exists_68 hpos hd h69984 h8 h26
  · exact exists_69 hpos hd h69984 h8 h26
  · exact exists_70 hpos hd h69984 h8 h26
  · exact exists_71 hpos hd h69984 h8 h26
  · exact exists_72 hpos hd h69984 h8 h26
  · exact exists_73 hpos hd h69984 h8 h26
  · exact exists_74 hpos hd h69984 h8 h26
  · exact exists_75 hpos hd h69984 h8 h26
  · exact exists_76 hpos hd h69984 h8 h26
  · exact exists_77 hpos hd h69984 h8 h26
  · exact exists_78 hpos hd h69984 h8 h26
  · exact exists_79 hpos hd h69984 h8 h26
private theorem exists_block_80_99 (n : ℕ) (hlo : 80 ≤ n) (hhi : n ≤ 99) (hpos : 0 < n) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h69984 : n % 69984 ≠ 0) (h8 : n % 8 ≠ 0) (h26 : n % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  interval_cases n
  · exact exists_80 hpos hd h69984 h8 h26
  · exact exists_81 hpos hd h69984 h8 h26
  · exact exists_82 hpos hd h69984 h8 h26
  · exact exists_83 hpos hd h69984 h8 h26
  · exact exists_84 hpos hd h69984 h8 h26
  · exact exists_85 hpos hd h69984 h8 h26
  · exact exists_86 hpos hd h69984 h8 h26
  · exact exists_87 hpos hd h69984 h8 h26
  · exact exists_88 hpos hd h69984 h8 h26
  · exact exists_89 hpos hd h69984 h8 h26
  · exact exists_90 hpos hd h69984 h8 h26
  · exact exists_91 hpos hd h69984 h8 h26
  · exact exists_92 hpos hd h69984 h8 h26
  · exact exists_93 hpos hd h69984 h8 h26
  · exact exists_94 hpos hd h69984 h8 h26
  · exact exists_95 hpos hd h69984 h8 h26
  · exact exists_96 hpos hd h69984 h8 h26
  · exact exists_97 hpos hd h69984 h8 h26
  · exact exists_98 hpos hd h69984 h8 h26
  · exact exists_99 hpos hd h69984 h8 h26
private theorem exists_block_100_119 (n : ℕ) (hlo : 100 ≤ n) (hhi : n ≤ 119) (hpos : 0 < n) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h69984 : n % 69984 ≠ 0) (h8 : n % 8 ≠ 0) (h26 : n % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  interval_cases n
  · exact exists_100 hpos hd h69984 h8 h26
  · exact exists_101 hpos hd h69984 h8 h26
  · exact exists_102 hpos hd h69984 h8 h26
  · exact exists_103 hpos hd h69984 h8 h26
  · exact exists_104 hpos hd h69984 h8 h26
  · exact exists_105 hpos hd h69984 h8 h26
  · exact exists_106 hpos hd h69984 h8 h26
  · exact exists_107 hpos hd h69984 h8 h26
  · exact exists_108 hpos hd h69984 h8 h26
  · exact exists_109 hpos hd h69984 h8 h26
  · exact exists_110 hpos hd h69984 h8 h26
  · exact exists_111 hpos hd h69984 h8 h26
  · exact exists_112 hpos hd h69984 h8 h26
  · exact exists_113 hpos hd h69984 h8 h26
  · exact exists_114 hpos hd h69984 h8 h26
  · exact exists_115 hpos hd h69984 h8 h26
  · exact exists_116 hpos hd h69984 h8 h26
  · exact exists_117 hpos hd h69984 h8 h26
  · exact exists_118 hpos hd h69984 h8 h26
  · exact exists_119 hpos hd h69984 h8 h26
private theorem exists_block_120_139 (n : ℕ) (hlo : 120 ≤ n) (hhi : n ≤ 139) (hpos : 0 < n) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h69984 : n % 69984 ≠ 0) (h8 : n % 8 ≠ 0) (h26 : n % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  interval_cases n
  · exact exists_120 hpos hd h69984 h8 h26
  · exact exists_121 hpos hd h69984 h8 h26
  · exact exists_122 hpos hd h69984 h8 h26
  · exact exists_123 hpos hd h69984 h8 h26
  · exact exists_124 hpos hd h69984 h8 h26
  · exact exists_125 hpos hd h69984 h8 h26
  · exact exists_126 hpos hd h69984 h8 h26
  · exact exists_127 hpos hd h69984 h8 h26
  · exact exists_128 hpos hd h69984 h8 h26
  · exact exists_129 hpos hd h69984 h8 h26
  · exact exists_130 hpos hd h69984 h8 h26
  · exact exists_131 hpos hd h69984 h8 h26
  · exact exists_132 hpos hd h69984 h8 h26
  · exact exists_133 hpos hd h69984 h8 h26
  · exact exists_134 hpos hd h69984 h8 h26
  · exact exists_135 hpos hd h69984 h8 h26
  · exact exists_136 hpos hd h69984 h8 h26
  · exact exists_137 hpos hd h69984 h8 h26
  · exact exists_138 hpos hd h69984 h8 h26
  · exact exists_139 hpos hd h69984 h8 h26
private theorem exists_block_140_150 (n : ℕ) (hlo : 140 ≤ n) (hhi : n ≤ 150) (hpos : 0 < n) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h69984 : n % 69984 ≠ 0) (h8 : n % 8 ≠ 0) (h26 : n % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  interval_cases n
  · exact exists_140 hpos hd h69984 h8 h26
  · exact exists_141 hpos hd h69984 h8 h26
  · exact exists_142 hpos hd h69984 h8 h26
  · exact exists_143 hpos hd h69984 h8 h26
  · exact exists_144 hpos hd h69984 h8 h26
  · exact exists_145 hpos hd h69984 h8 h26
  · exact exists_146 hpos hd h69984 h8 h26
  · exact exists_147 hpos hd h69984 h8 h26
  · exact exists_148 hpos hd h69984 h8 h26
  · exact exists_149 hpos hd h69984 h8 h26
  · exact exists_150 hpos hd h69984 h8 h26

private theorem exists_of_range (n : ℕ) (hlo : 0 ≤ n) (hN : n ≤ 150) (hpos : 0 < n) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h69984 : n % 69984 ≠ 0) (h8 : n % 8 ≠ 0) (h26 : n % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  rcases Nat.lt_or_ge n 20 with h20 | h20
  · exact exists_block_0_19 n hlo (Nat.lt_succ_iff.mp h20) hpos hd h69984 h8 h26
  rcases Nat.lt_or_ge n 40 with h40 | h40
  · exact exists_block_20_39 n h20 (Nat.lt_succ_iff.mp h40) hpos hd h69984 h8 h26
  rcases Nat.lt_or_ge n 60 with h60 | h60
  · exact exists_block_40_59 n h40 (Nat.lt_succ_iff.mp h60) hpos hd h69984 h8 h26
  rcases Nat.lt_or_ge n 80 with h80 | h80
  · exact exists_block_60_79 n h60 (Nat.lt_succ_iff.mp h80) hpos hd h69984 h8 h26
  rcases Nat.lt_or_ge n 100 with h100 | h100
  · exact exists_block_80_99 n h80 (Nat.lt_succ_iff.mp h100) hpos hd h69984 h8 h26
  rcases Nat.lt_or_ge n 120 with h120 | h120
  · exact exists_block_100_119 n h100 (Nat.lt_succ_iff.mp h120) hpos hd h69984 h8 h26
  rcases Nat.lt_or_ge n 140 with h140 | h140
  · exact exists_block_120_139 n h120 (Nat.lt_succ_iff.mp h140) hpos hd h69984 h8 h26
  exact exists_block_140_150 n h140 hN hpos hd h69984 h8 h26

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 150 → 0 < n → (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n) → n % 69984 ≠ 0 → n % 8 ≠ 0 → n % 26 ≠ 21 → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4

def H2 : Prop :=
  ∀ n : ℕ, 150 < n → 0 < n → (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n) → n % 69984 ≠ 0 → n % 8 ≠ 0 → n % 26 ≠ 21 → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4

theorem H1_holds : H1 := by
  intro n hN hpos hd h69984 h8 h26
  exact exists_of_range n (Nat.zero_le n) hN hpos hd h69984 h8 h26

theorem main : H1 → H2 → OMA.R_oeis_a266364_R1.H2 := by
  intro h1 h2 n hpos hd h69984 h8 h26
  rcases Nat.lt_or_ge 150 n with h | h
  · exact h2 n h hpos hd h69984 h8 h26
  · exact h1 n h hpos hd h69984 h8 h26

end OMA.R_oeis_a266364_R1_H2_R1
