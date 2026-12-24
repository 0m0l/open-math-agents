import OMAReductions.R_oeis_a283170_R1
import Mathlib

/-
  Explicit witnesses for n ≤ 150 of H2 of oeis-a283170.R1; multiples of 16 are contradictory.
  The leftover is the same statement for n > 150.
-/

namespace OMA.R_oeis_a283170_R1_H2_R1

private theorem exists_0 (hc : ¬ (16 ∣ 0)) : ∃ a t b s : ℤ, 10 * (0 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  absurd hc (by decide)
private theorem exists_1 (hc : ¬ (16 ∣ 1)) : ∃ a t b s : ℤ, 10 * (1 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨0, 0, (-1 : ℤ), 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2 (hc : ¬ (16 ∣ 2)) : ∃ a t b s : ℤ, 10 * (2 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨0, 0, (-2 : ℤ), 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3 (hc : ¬ (16 ∣ 3)) : ∃ a t b s : ℤ, 10 * (3 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-1 : ℤ), 3, (-2 : ℤ), 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4 (hc : ¬ (16 ∣ 4)) : ∃ a t b s : ℤ, 10 * (4 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-2 : ℤ), 2, (-2 : ℤ), 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5 (hc : ¬ (16 ∣ 5)) : ∃ a t b s : ℤ, 10 * (5 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨0, 0, (-1 : ℤ), (-7 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6 (hc : ¬ (16 ∣ 6)) : ∃ a t b s : ℤ, 10 * (6 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-1 : ℤ), 3, (-1 : ℤ), (-7 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_7 (hc : ¬ (16 ∣ 7)) : ∃ a t b s : ℤ, 10 * (7 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-2 : ℤ), 2, (-1 : ℤ), (-7 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8 (hc : ¬ (16 ∣ 8)) : ∃ a t b s : ℤ, 10 * (8 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨0, 0, (-2 : ℤ), (-8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9 (hc : ¬ (16 ∣ 9)) : ∃ a t b s : ℤ, 10 * (9 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨0, 0, (-3 : ℤ), (-3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10 (hc : ¬ (16 ∣ 10)) : ∃ a t b s : ℤ, 10 * (10 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨0, 0, 0, (-10 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_11 (hc : ¬ (16 ∣ 11)) : ∃ a t b s : ℤ, 10 * (11 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-1 : ℤ), 3, 0, (-10 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_12 (hc : ¬ (16 ∣ 12)) : ∃ a t b s : ℤ, 10 * (12 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-2 : ℤ), 2, 0, (-10 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_13 (hc : ¬ (16 ∣ 13)) : ∃ a t b s : ℤ, 10 * (13 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨0, 0, (-3 : ℤ), 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_14 (hc : ¬ (16 ∣ 14)) : ∃ a t b s : ℤ, 10 * (14 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-1 : ℤ), 3, (-3 : ℤ), 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15 (hc : ¬ (16 ∣ 15)) : ∃ a t b s : ℤ, 10 * (15 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-2 : ℤ), 2, (-3 : ℤ), 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16 (hc : ¬ (16 ∣ 16)) : ∃ a t b s : ℤ, 10 * (16 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  absurd hc (by decide)
private theorem exists_17 (hc : ¬ (16 ∣ 17)) : ∃ a t b s : ℤ, 10 * (17 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-1 : ℤ), 3, (-2 : ℤ), 12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18 (hc : ¬ (16 ∣ 18)) : ∃ a t b s : ℤ, 10 * (18 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-2 : ℤ), 2, (-2 : ℤ), 12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_19 (hc : ¬ (16 ∣ 19)) : ∃ a t b s : ℤ, 10 * (19 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-3 : ℤ), 3, 0, (-10 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20 (hc : ¬ (16 ∣ 20)) : ∃ a t b s : ℤ, 10 * (20 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨0, 10, 0, (-10 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_21 (hc : ¬ (16 ∣ 21)) : ∃ a t b s : ℤ, 10 * (21 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-1 : ℤ), (-7 : ℤ), (-2 : ℤ), 12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22 (hc : ¬ (16 ∣ 22)) : ∃ a t b s : ℤ, 10 * (22 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-3 : ℤ), 3, (-3 : ℤ), 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_23 (hc : ¬ (16 ∣ 23)) : ∃ a t b s : ℤ, 10 * (23 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨0, 10, (-3 : ℤ), 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_24 (hc : ¬ (16 ∣ 24)) : ∃ a t b s : ℤ, 10 * (24 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-2 : ℤ), 8, (-2 : ℤ), 12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_25 (hc : ¬ (16 ∣ 25)) : ∃ a t b s : ℤ, 10 * (25 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨0, 0, (-3 : ℤ), (-13 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_26 (hc : ¬ (16 ∣ 26)) : ∃ a t b s : ℤ, 10 * (26 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨0, 0, (-4 : ℤ), (-2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_27 (hc : ¬ (16 ∣ 27)) : ∃ a t b s : ℤ, 10 * (27 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-1 : ℤ), 3, (-4 : ℤ), (-2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_28 (hc : ¬ (16 ∣ 28)) : ∃ a t b s : ℤ, 10 * (28 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-2 : ℤ), 2, (-4 : ℤ), (-2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_29 (hc : ¬ (16 ∣ 29)) : ∃ a t b s : ℤ, 10 * (29 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨0, 0, (-1 : ℤ), (-17 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_30 (hc : ¬ (16 ∣ 30)) : ∃ a t b s : ℤ, 10 * (30 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-1 : ℤ), 3, (-1 : ℤ), (-17 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_31 (hc : ¬ (16 ∣ 31)) : ∃ a t b s : ℤ, 10 * (31 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-2 : ℤ), 2, (-1 : ℤ), (-17 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_32 (hc : ¬ (16 ∣ 32)) : ∃ a t b s : ℤ, 10 * (32 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  absurd hc (by decide)
private theorem exists_33 (hc : ¬ (16 ∣ 33)) : ∃ a t b s : ℤ, 10 * (33 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-1 : ℤ), 3, (-4 : ℤ), 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_34 (hc : ¬ (16 ∣ 34)) : ∃ a t b s : ℤ, 10 * (34 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨0, 0, (-2 : ℤ), (-18 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_35 (hc : ¬ (16 ∣ 35)) : ∃ a t b s : ℤ, 10 * (35 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-1 : ℤ), 3, (-2 : ℤ), (-18 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_36 (hc : ¬ (16 ∣ 36)) : ∃ a t b s : ℤ, 10 * (36 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-2 : ℤ), 2, (-2 : ℤ), (-18 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_37 (hc : ¬ (16 ∣ 37)) : ∃ a t b s : ℤ, 10 * (37 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨0, 0, (-3 : ℤ), 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_38 (hc : ¬ (16 ∣ 38)) : ∃ a t b s : ℤ, 10 * (38 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-1 : ℤ), 3, (-3 : ℤ), 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_39 (hc : ¬ (16 ∣ 39)) : ∃ a t b s : ℤ, 10 * (39 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-2 : ℤ), 2, (-3 : ℤ), 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40 (hc : ¬ (16 ∣ 40)) : ∃ a t b s : ℤ, 10 * (40 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨0, 0, (-4 : ℤ), (-12 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_41 (hc : ¬ (16 ∣ 41)) : ∃ a t b s : ℤ, 10 * (41 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-1 : ℤ), 3, (-4 : ℤ), (-12 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_42 (hc : ¬ (16 ∣ 42)) : ∃ a t b s : ℤ, 10 * (42 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-2 : ℤ), 2, (-4 : ℤ), (-12 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_43 (hc : ¬ (16 ∣ 43)) : ∃ a t b s : ℤ, 10 * (43 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-3 : ℤ), 3, (-2 : ℤ), (-18 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_44 (hc : ¬ (16 ∣ 44)) : ∃ a t b s : ℤ, 10 * (44 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨0, 10, (-2 : ℤ), (-18 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_45 (hc : ¬ (16 ∣ 45)) : ∃ a t b s : ℤ, 10 * (45 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-1 : ℤ), (-7 : ℤ), (-4 : ℤ), (-12 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_46 (hc : ¬ (16 ∣ 46)) : ∃ a t b s : ℤ, 10 * (46 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-3 : ℤ), 3, (-3 : ℤ), 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_47 (hc : ¬ (16 ∣ 47)) : ∃ a t b s : ℤ, 10 * (47 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨0, 10, (-3 : ℤ), 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48 (hc : ¬ (16 ∣ 48)) : ∃ a t b s : ℤ, 10 * (48 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  absurd hc (by decide)
private theorem exists_49 (hc : ¬ (16 ∣ 49)) : ∃ a t b s : ℤ, 10 * (49 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-3 : ℤ), 3, (-4 : ℤ), (-12 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50 (hc : ¬ (16 ∣ 50)) : ∃ a t b s : ℤ, 10 * (50 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨0, 10, (-4 : ℤ), (-12 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_51 (hc : ¬ (16 ∣ 51)) : ∃ a t b s : ℤ, 10 * (51 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-1 : ℤ), (-13 : ℤ), (-2 : ℤ), (-18 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_52 (hc : ¬ (16 ∣ 52)) : ∃ a t b s : ℤ, 10 * (52 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-4 : ℤ), 2, (-4 : ℤ), (-2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_53 (hc : ¬ (16 ∣ 53)) : ∃ a t b s : ℤ, 10 * (53 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-3 : ℤ), (-7 : ℤ), (-4 : ℤ), (-12 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_54 (hc : ¬ (16 ∣ 54)) : ∃ a t b s : ℤ, 10 * (54 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-1 : ℤ), (-13 : ℤ), (-3 : ℤ), 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_55 (hc : ¬ (16 ∣ 55)) : ∃ a t b s : ℤ, 10 * (55 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-4 : ℤ), 2, (-1 : ℤ), (-17 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_56 (hc : ¬ (16 ∣ 56)) : ∃ a t b s : ℤ, 10 * (56 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-2 : ℤ), 12, (-4 : ℤ), (-12 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_57 (hc : ¬ (16 ∣ 57)) : ∃ a t b s : ℤ, 10 * (57 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-1 : ℤ), (-13 : ℤ), (-4 : ℤ), (-12 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_58 (hc : ¬ (16 ∣ 58)) : ∃ a t b s : ℤ, 10 * (58 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨0, 0, (-4 : ℤ), 18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_59 (hc : ¬ (16 ∣ 59)) : ∃ a t b s : ℤ, 10 * (59 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-1 : ℤ), 3, (-4 : ℤ), 18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_60 (hc : ¬ (16 ∣ 60)) : ∃ a t b s : ℤ, 10 * (60 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-2 : ℤ), 2, (-4 : ℤ), 18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_61 (hc : ¬ (16 ∣ 61)) : ∃ a t b s : ℤ, 10 * (61 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨0, 0, (-3 : ℤ), (-23 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_62 (hc : ¬ (16 ∣ 62)) : ∃ a t b s : ℤ, 10 * (62 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-1 : ℤ), 3, (-3 : ℤ), (-23 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_63 (hc : ¬ (16 ∣ 63)) : ∃ a t b s : ℤ, 10 * (63 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-2 : ℤ), 2, (-3 : ℤ), (-23 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_64 (hc : ¬ (16 ∣ 64)) : ∃ a t b s : ℤ, 10 * (64 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  absurd hc (by decide)
private theorem exists_65 (hc : ¬ (16 ∣ 65)) : ∃ a t b s : ℤ, 10 * (65 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨0, 0, (-5 : ℤ), (-5 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_66 (hc : ¬ (16 ∣ 66)) : ∃ a t b s : ℤ, 10 * (66 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-1 : ℤ), 3, (-5 : ℤ), (-5 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_67 (hc : ¬ (16 ∣ 67)) : ∃ a t b s : ℤ, 10 * (67 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-2 : ℤ), 2, (-5 : ℤ), (-5 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_68 (hc : ¬ (16 ∣ 68)) : ∃ a t b s : ℤ, 10 * (68 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨0, 10, (-4 : ℤ), 18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_69 (hc : ¬ (16 ∣ 69)) : ∃ a t b s : ℤ, 10 * (69 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-2 : ℤ), 8, (-3 : ℤ), (-23 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_70 (hc : ¬ (16 ∣ 70)) : ∃ a t b s : ℤ, 10 * (70 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-1 : ℤ), (-7 : ℤ), (-5 : ℤ), (-5 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_71 (hc : ¬ (16 ∣ 71)) : ∃ a t b s : ℤ, 10 * (71 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨0, 10, (-3 : ℤ), (-23 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_72 (hc : ¬ (16 ∣ 72)) : ∃ a t b s : ℤ, 10 * (72 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-4 : ℤ), 8, (-4 : ℤ), (-12 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_73 (hc : ¬ (16 ∣ 73)) : ∃ a t b s : ℤ, 10 * (73 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨0, 0, (-1 : ℤ), (-27 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_74 (hc : ¬ (16 ∣ 74)) : ∃ a t b s : ℤ, 10 * (74 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨0, 0, (-4 : ℤ), (-22 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_75 (hc : ¬ (16 ∣ 75)) : ∃ a t b s : ℤ, 10 * (75 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-1 : ℤ), 3, (-4 : ℤ), (-22 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_76 (hc : ¬ (16 ∣ 76)) : ∃ a t b s : ℤ, 10 * (76 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-2 : ℤ), 2, (-4 : ℤ), (-22 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_77 (hc : ¬ (16 ∣ 77)) : ∃ a t b s : ℤ, 10 * (77 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-2 : ℤ), 12, (-3 : ℤ), (-23 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_78 (hc : ¬ (16 ∣ 78)) : ∃ a t b s : ℤ, 10 * (78 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-1 : ℤ), (-7 : ℤ), (-1 : ℤ), (-27 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_79 (hc : ¬ (16 ∣ 79)) : ∃ a t b s : ℤ, 10 * (79 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-1 : ℤ), (-7 : ℤ), (-4 : ℤ), (-22 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80 (hc : ¬ (16 ∣ 80)) : ∃ a t b s : ℤ, 10 * (80 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  absurd hc (by decide)
private theorem exists_81 (hc : ¬ (16 ∣ 81)) : ∃ a t b s : ℤ, 10 * (81 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨0, 0, (-3 : ℤ), 27, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_82 (hc : ¬ (16 ∣ 82)) : ∃ a t b s : ℤ, 10 * (82 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-1 : ℤ), 3, (-3 : ℤ), 27, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_83 (hc : ¬ (16 ∣ 83)) : ∃ a t b s : ℤ, 10 * (83 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-2 : ℤ), 2, (-3 : ℤ), 27, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_84 (hc : ¬ (16 ∣ 84)) : ∃ a t b s : ℤ, 10 * (84 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨0, 10, (-4 : ℤ), (-22 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_85 (hc : ¬ (16 ∣ 85)) : ∃ a t b s : ℤ, 10 * (85 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨0, 0, (-5 : ℤ), (-15 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_86 (hc : ¬ (16 ∣ 86)) : ∃ a t b s : ℤ, 10 * (86 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-1 : ℤ), 3, (-5 : ℤ), (-15 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_87 (hc : ¬ (16 ∣ 87)) : ∃ a t b s : ℤ, 10 * (87 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-2 : ℤ), 2, (-5 : ℤ), (-15 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_88 (hc : ¬ (16 ∣ 88)) : ∃ a t b s : ℤ, 10 * (88 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-2 : ℤ), 8, (-2 : ℤ), (-28 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_89 (hc : ¬ (16 ∣ 89)) : ∃ a t b s : ℤ, 10 * (89 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-2 : ℤ), 8, (-3 : ℤ), 27, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_90 (hc : ¬ (16 ∣ 90)) : ∃ a t b s : ℤ, 10 * (90 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨0, 0, 0, (-30 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_91 (hc : ¬ (16 ∣ 91)) : ∃ a t b s : ℤ, 10 * (91 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-1 : ℤ), 3, 0, (-30 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_92 (hc : ¬ (16 ∣ 92)) : ∃ a t b s : ℤ, 10 * (92 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-2 : ℤ), 2, 0, (-30 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_93 (hc : ¬ (16 ∣ 93)) : ∃ a t b s : ℤ, 10 * (93 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-2 : ℤ), 8, (-5 : ℤ), (-15 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_94 (hc : ¬ (16 ∣ 94)) : ∃ a t b s : ℤ, 10 * (94 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-3 : ℤ), 3, (-5 : ℤ), (-15 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_95 (hc : ¬ (16 ∣ 95)) : ∃ a t b s : ℤ, 10 * (95 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-1 : ℤ), (-7 : ℤ), 0, (-30 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_96 (hc : ¬ (16 ∣ 96)) : ∃ a t b s : ℤ, 10 * (96 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  absurd hc (by decide)
private theorem exists_97 (hc : ¬ (16 ∣ 97)) : ∃ a t b s : ℤ, 10 * (97 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-2 : ℤ), 12, (-3 : ℤ), 27, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_98 (hc : ¬ (16 ∣ 98)) : ∃ a t b s : ℤ, 10 * (98 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-2 : ℤ), 8, 0, (-30 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_99 (hc : ¬ (16 ∣ 99)) : ∃ a t b s : ℤ, 10 * (99 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-3 : ℤ), 3, 0, (-30 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100 (hc : ¬ (16 ∣ 100)) : ∃ a t b s : ℤ, 10 * (100 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨0, 10, 0, (-30 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_101 (hc : ¬ (16 ∣ 101)) : ∃ a t b s : ℤ, 10 * (101 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-2 : ℤ), 12, (-5 : ℤ), (-15 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_102 (hc : ¬ (16 ∣ 102)) : ∃ a t b s : ℤ, 10 * (102 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-1 : ℤ), (-13 : ℤ), (-5 : ℤ), (-15 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_103 (hc : ¬ (16 ∣ 103)) : ∃ a t b s : ℤ, 10 * (103 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-3 : ℤ), (-7 : ℤ), 0, (-30 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_104 (hc : ¬ (16 ∣ 104)) : ∃ a t b s : ℤ, 10 * (104 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨0, 0, (-4 : ℤ), 28, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_105 (hc : ¬ (16 ∣ 105)) : ∃ a t b s : ℤ, 10 * (105 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-1 : ℤ), 3, (-4 : ℤ), 28, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_106 (hc : ¬ (16 ∣ 106)) : ∃ a t b s : ℤ, 10 * (106 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-2 : ℤ), 2, (-4 : ℤ), 28, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_107 (hc : ¬ (16 ∣ 107)) : ∃ a t b s : ℤ, 10 * (107 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-1 : ℤ), (-13 : ℤ), 0, (-30 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_108 (hc : ¬ (16 ∣ 108)) : ∃ a t b s : ℤ, 10 * (108 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-2 : ℤ), 18, (-4 : ℤ), (-22 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_109 (hc : ¬ (16 ∣ 109)) : ∃ a t b s : ℤ, 10 * (109 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-1 : ℤ), (-7 : ℤ), (-4 : ℤ), 28, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_110 (hc : ¬ (16 ∣ 110)) : ∃ a t b s : ℤ, 10 * (110 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-3 : ℤ), (-13 : ℤ), (-5 : ℤ), (-15 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_111 (hc : ¬ (16 ∣ 111)) : ∃ a t b s : ℤ, 10 * (111 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-4 : ℤ), 2, (-5 : ℤ), (-15 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_112 (hc : ¬ (16 ∣ 112)) : ∃ a t b s : ℤ, 10 * (112 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  absurd hc (by decide)
private theorem exists_113 (hc : ¬ (16 ∣ 113)) : ∃ a t b s : ℤ, 10 * (113 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-3 : ℤ), 3, (-4 : ℤ), 28, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_114 (hc : ¬ (16 ∣ 114)) : ∃ a t b s : ℤ, 10 * (114 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨0, 10, (-4 : ℤ), 28, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_115 (hc : ¬ (16 ∣ 115)) : ∃ a t b s : ℤ, 10 * (115 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-3 : ℤ), (-13 : ℤ), 0, (-30 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_116 (hc : ¬ (16 ∣ 116)) : ∃ a t b s : ℤ, 10 * (116 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-4 : ℤ), 2, 0, (-30 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_117 (hc : ¬ (16 ∣ 117)) : ∃ a t b s : ℤ, 10 * (117 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨0, 0, (-3 : ℤ), (-33 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_118 (hc : ¬ (16 ∣ 118)) : ∃ a t b s : ℤ, 10 * (118 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-1 : ℤ), 3, (-3 : ℤ), (-33 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_119 (hc : ¬ (16 ∣ 119)) : ∃ a t b s : ℤ, 10 * (119 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-2 : ℤ), 2, (-3 : ℤ), (-33 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_120 (hc : ¬ (16 ∣ 120)) : ∃ a t b s : ℤ, 10 * (120 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-2 : ℤ), 12, (-4 : ℤ), 28, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_121 (hc : ¬ (16 ∣ 121)) : ∃ a t b s : ℤ, 10 * (121 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-1 : ℤ), (-13 : ℤ), (-4 : ℤ), 28, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_122 (hc : ¬ (16 ∣ 122)) : ∃ a t b s : ℤ, 10 * (122 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-1 : ℤ), (-7 : ℤ), (-3 : ℤ), (-33 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_123 (hc : ¬ (16 ∣ 123)) : ∃ a t b s : ℤ, 10 * (123 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-2 : ℤ), (-22 : ℤ), (-1 : ℤ), (-27 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_124 (hc : ¬ (16 ∣ 124)) : ∃ a t b s : ℤ, 10 * (124 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-2 : ℤ), 18, 0, (-30 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_125 (hc : ¬ (16 ∣ 125)) : ∃ a t b s : ℤ, 10 * (125 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨0, 0, (-5 : ℤ), 25, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_126 (hc : ¬ (16 ∣ 126)) : ∃ a t b s : ℤ, 10 * (126 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-1 : ℤ), 3, (-5 : ℤ), 25, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_127 (hc : ¬ (16 ∣ 127)) : ∃ a t b s : ℤ, 10 * (127 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-2 : ℤ), 2, (-5 : ℤ), 25, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_128 (hc : ¬ (16 ∣ 128)) : ∃ a t b s : ℤ, 10 * (128 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  absurd hc (by decide)
private theorem exists_129 (hc : ¬ (16 ∣ 129)) : ∃ a t b s : ℤ, 10 * (129 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-1 : ℤ), 3, (-4 : ℤ), (-32 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_130 (hc : ¬ (16 ∣ 130)) : ∃ a t b s : ℤ, 10 * (130 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨0, 0, (-6 : ℤ), (-2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_131 (hc : ¬ (16 ∣ 131)) : ∃ a t b s : ℤ, 10 * (131 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-1 : ℤ), 3, (-6 : ℤ), (-2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_132 (hc : ¬ (16 ∣ 132)) : ∃ a t b s : ℤ, 10 * (132 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-2 : ℤ), 2, (-6 : ℤ), (-2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_133 (hc : ¬ (16 ∣ 133)) : ∃ a t b s : ℤ, 10 * (133 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-1 : ℤ), (-7 : ℤ), (-4 : ℤ), (-32 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_134 (hc : ¬ (16 ∣ 134)) : ∃ a t b s : ℤ, 10 * (134 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-3 : ℤ), 3, (-5 : ℤ), 25, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_135 (hc : ¬ (16 ∣ 135)) : ∃ a t b s : ℤ, 10 * (135 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-1 : ℤ), (-7 : ℤ), (-6 : ℤ), (-2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_136 (hc : ¬ (16 ∣ 136)) : ∃ a t b s : ℤ, 10 * (136 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨0, 0, (-6 : ℤ), 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_137 (hc : ¬ (16 ∣ 137)) : ∃ a t b s : ℤ, 10 * (137 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨0, 0, (-1 : ℤ), (-37 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_138 (hc : ¬ (16 ∣ 138)) : ∃ a t b s : ℤ, 10 * (138 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-1 : ℤ), 3, (-1 : ℤ), (-37 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_139 (hc : ¬ (16 ∣ 139)) : ∃ a t b s : ℤ, 10 * (139 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-2 : ℤ), 2, (-1 : ℤ), (-37 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_140 (hc : ¬ (16 ∣ 140)) : ∃ a t b s : ℤ, 10 * (140 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨0, 10, (-6 : ℤ), (-2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_141 (hc : ¬ (16 ∣ 141)) : ∃ a t b s : ℤ, 10 * (141 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-1 : ℤ), (-7 : ℤ), (-6 : ℤ), 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_142 (hc : ¬ (16 ∣ 142)) : ∃ a t b s : ℤ, 10 * (142 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-1 : ℤ), (-7 : ℤ), (-1 : ℤ), (-37 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_143 (hc : ¬ (16 ∣ 143)) : ∃ a t b s : ℤ, 10 * (143 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-3 : ℤ), (-7 : ℤ), (-6 : ℤ), (-2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_144 (hc : ¬ (16 ∣ 144)) : ∃ a t b s : ℤ, 10 * (144 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  absurd hc (by decide)
private theorem exists_145 (hc : ¬ (16 ∣ 145)) : ∃ a t b s : ℤ, 10 * (145 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-1 : ℤ), 3, (-6 : ℤ), (-12 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_146 (hc : ¬ (16 ∣ 146)) : ∃ a t b s : ℤ, 10 * (146 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨0, 0, (-2 : ℤ), (-38 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_147 (hc : ¬ (16 ∣ 147)) : ∃ a t b s : ℤ, 10 * (147 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-1 : ℤ), 3, (-2 : ℤ), (-38 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_148 (hc : ¬ (16 ∣ 148)) : ∃ a t b s : ℤ, 10 * (148 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-2 : ℤ), 2, (-2 : ℤ), (-38 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_149 (hc : ¬ (16 ∣ 149)) : ∃ a t b s : ℤ, 10 * (149 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-1 : ℤ), (-7 : ℤ), (-6 : ℤ), (-12 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_150 (hc : ¬ (16 ∣ 150)) : ∃ a t b s : ℤ, 10 * (150 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-3 : ℤ), (-7 : ℤ), (-1 : ℤ), (-37 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_0_19 (n : ℕ) (hlo : 0 ≤ n) (hhi : n ≤ 19) (hc : ¬ (16 ∣ n)) :
    ∃ a t b s : ℤ, 10 * (n : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 := by
  interval_cases n
  · exact exists_0 hc
  · exact exists_1 hc
  · exact exists_2 hc
  · exact exists_3 hc
  · exact exists_4 hc
  · exact exists_5 hc
  · exact exists_6 hc
  · exact exists_7 hc
  · exact exists_8 hc
  · exact exists_9 hc
  · exact exists_10 hc
  · exact exists_11 hc
  · exact exists_12 hc
  · exact exists_13 hc
  · exact exists_14 hc
  · exact exists_15 hc
  · exact exists_16 hc
  · exact exists_17 hc
  · exact exists_18 hc
  · exact exists_19 hc
private theorem exists_block_20_39 (n : ℕ) (hlo : 20 ≤ n) (hhi : n ≤ 39) (hc : ¬ (16 ∣ n)) :
    ∃ a t b s : ℤ, 10 * (n : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 := by
  interval_cases n
  · exact exists_20 hc
  · exact exists_21 hc
  · exact exists_22 hc
  · exact exists_23 hc
  · exact exists_24 hc
  · exact exists_25 hc
  · exact exists_26 hc
  · exact exists_27 hc
  · exact exists_28 hc
  · exact exists_29 hc
  · exact exists_30 hc
  · exact exists_31 hc
  · exact exists_32 hc
  · exact exists_33 hc
  · exact exists_34 hc
  · exact exists_35 hc
  · exact exists_36 hc
  · exact exists_37 hc
  · exact exists_38 hc
  · exact exists_39 hc
private theorem exists_block_40_59 (n : ℕ) (hlo : 40 ≤ n) (hhi : n ≤ 59) (hc : ¬ (16 ∣ n)) :
    ∃ a t b s : ℤ, 10 * (n : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 := by
  interval_cases n
  · exact exists_40 hc
  · exact exists_41 hc
  · exact exists_42 hc
  · exact exists_43 hc
  · exact exists_44 hc
  · exact exists_45 hc
  · exact exists_46 hc
  · exact exists_47 hc
  · exact exists_48 hc
  · exact exists_49 hc
  · exact exists_50 hc
  · exact exists_51 hc
  · exact exists_52 hc
  · exact exists_53 hc
  · exact exists_54 hc
  · exact exists_55 hc
  · exact exists_56 hc
  · exact exists_57 hc
  · exact exists_58 hc
  · exact exists_59 hc
private theorem exists_block_60_79 (n : ℕ) (hlo : 60 ≤ n) (hhi : n ≤ 79) (hc : ¬ (16 ∣ n)) :
    ∃ a t b s : ℤ, 10 * (n : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 := by
  interval_cases n
  · exact exists_60 hc
  · exact exists_61 hc
  · exact exists_62 hc
  · exact exists_63 hc
  · exact exists_64 hc
  · exact exists_65 hc
  · exact exists_66 hc
  · exact exists_67 hc
  · exact exists_68 hc
  · exact exists_69 hc
  · exact exists_70 hc
  · exact exists_71 hc
  · exact exists_72 hc
  · exact exists_73 hc
  · exact exists_74 hc
  · exact exists_75 hc
  · exact exists_76 hc
  · exact exists_77 hc
  · exact exists_78 hc
  · exact exists_79 hc
private theorem exists_block_80_99 (n : ℕ) (hlo : 80 ≤ n) (hhi : n ≤ 99) (hc : ¬ (16 ∣ n)) :
    ∃ a t b s : ℤ, 10 * (n : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 := by
  interval_cases n
  · exact exists_80 hc
  · exact exists_81 hc
  · exact exists_82 hc
  · exact exists_83 hc
  · exact exists_84 hc
  · exact exists_85 hc
  · exact exists_86 hc
  · exact exists_87 hc
  · exact exists_88 hc
  · exact exists_89 hc
  · exact exists_90 hc
  · exact exists_91 hc
  · exact exists_92 hc
  · exact exists_93 hc
  · exact exists_94 hc
  · exact exists_95 hc
  · exact exists_96 hc
  · exact exists_97 hc
  · exact exists_98 hc
  · exact exists_99 hc
private theorem exists_block_100_119 (n : ℕ) (hlo : 100 ≤ n) (hhi : n ≤ 119) (hc : ¬ (16 ∣ n)) :
    ∃ a t b s : ℤ, 10 * (n : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 := by
  interval_cases n
  · exact exists_100 hc
  · exact exists_101 hc
  · exact exists_102 hc
  · exact exists_103 hc
  · exact exists_104 hc
  · exact exists_105 hc
  · exact exists_106 hc
  · exact exists_107 hc
  · exact exists_108 hc
  · exact exists_109 hc
  · exact exists_110 hc
  · exact exists_111 hc
  · exact exists_112 hc
  · exact exists_113 hc
  · exact exists_114 hc
  · exact exists_115 hc
  · exact exists_116 hc
  · exact exists_117 hc
  · exact exists_118 hc
  · exact exists_119 hc
private theorem exists_block_120_139 (n : ℕ) (hlo : 120 ≤ n) (hhi : n ≤ 139) (hc : ¬ (16 ∣ n)) :
    ∃ a t b s : ℤ, 10 * (n : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 := by
  interval_cases n
  · exact exists_120 hc
  · exact exists_121 hc
  · exact exists_122 hc
  · exact exists_123 hc
  · exact exists_124 hc
  · exact exists_125 hc
  · exact exists_126 hc
  · exact exists_127 hc
  · exact exists_128 hc
  · exact exists_129 hc
  · exact exists_130 hc
  · exact exists_131 hc
  · exact exists_132 hc
  · exact exists_133 hc
  · exact exists_134 hc
  · exact exists_135 hc
  · exact exists_136 hc
  · exact exists_137 hc
  · exact exists_138 hc
  · exact exists_139 hc
private theorem exists_block_140_150 (n : ℕ) (hlo : 140 ≤ n) (hhi : n ≤ 150) (hc : ¬ (16 ∣ n)) :
    ∃ a t b s : ℤ, 10 * (n : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 := by
  interval_cases n
  · exact exists_140 hc
  · exact exists_141 hc
  · exact exists_142 hc
  · exact exists_143 hc
  · exact exists_144 hc
  · exact exists_145 hc
  · exact exists_146 hc
  · exact exists_147 hc
  · exact exists_148 hc
  · exact exists_149 hc
  · exact exists_150 hc

private theorem exists_of_range (n : ℕ) (hlo : 0 ≤ n) (hN : n ≤ 150) (hc : ¬ (16 ∣ n)) :
    ∃ a t b s : ℤ, 10 * (n : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 := by
  rcases Nat.lt_or_ge n 20 with h20 | h20
  · exact exists_block_0_19 n hlo (Nat.lt_succ_iff.mp h20) hc
  rcases Nat.lt_or_ge n 40 with h40 | h40
  · exact exists_block_20_39 n h20 (Nat.lt_succ_iff.mp h40) hc
  rcases Nat.lt_or_ge n 60 with h60 | h60
  · exact exists_block_40_59 n h40 (Nat.lt_succ_iff.mp h60) hc
  rcases Nat.lt_or_ge n 80 with h80 | h80
  · exact exists_block_60_79 n h60 (Nat.lt_succ_iff.mp h80) hc
  rcases Nat.lt_or_ge n 100 with h100 | h100
  · exact exists_block_80_99 n h80 (Nat.lt_succ_iff.mp h100) hc
  rcases Nat.lt_or_ge n 120 with h120 | h120
  · exact exists_block_100_119 n h100 (Nat.lt_succ_iff.mp h120) hc
  rcases Nat.lt_or_ge n 140 with h140 | h140
  · exact exists_block_120_139 n h120 (Nat.lt_succ_iff.mp h140) hc
  exact exists_block_140_150 n h140 hN hc

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 150 → ¬ (16 ∣ n) → ∃ a t b s : ℤ, 10 * (n : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2

def H2 : Prop :=
  ∀ n : ℕ, 150 < n → ¬ (16 ∣ n) → ∃ a t b s : ℤ, 10 * (n : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2

theorem H1_holds : H1 := by
  intro n hN hc
  exact exists_of_range n (Nat.zero_le n) hN hc

theorem main : H1 → H2 → OMA.R_oeis_a283170_R1.H2 := by
  intro h1 h2 n hc
  rcases Nat.lt_or_ge 150 n with h | h
  · exact h2 n h hc
  · exact h1 n h hc

end OMA.R_oeis_a283170_R1_H2_R1
