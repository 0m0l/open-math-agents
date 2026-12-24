import OMAReductions.R_oeis_a283170_R1
import Mathlib

/-
  Explicit witnesses for n ≤ 150 of H1 of oeis-a283170.R1; multiples of 16 are contradictory.
  The leftover is the same statement for n > 150.
-/

namespace OMA.R_oeis_a283170_R1_H1_R1

private theorem exists_0 (hc : ¬ (16 ∣ 0)) : ∃ a t b s : ℤ, 5 * (0 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  absurd hc (by decide)
private theorem exists_1 (hc : ¬ (16 ∣ 1)) : ∃ a t b s : ℤ, 5 * (1 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨0, 0, (-1 : ℤ), 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2 (hc : ¬ (16 ∣ 2)) : ∃ a t b s : ℤ, 5 * (2 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨0, 0, (-1 : ℤ), (-3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3 (hc : ¬ (16 ∣ 3)) : ∃ a t b s : ℤ, 5 * (3 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-1 : ℤ), 2, (-1 : ℤ), (-3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4 (hc : ¬ (16 ∣ 4)) : ∃ a t b s : ℤ, 5 * (4 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨0, 0, (-2 : ℤ), (-2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5 (hc : ¬ (16 ∣ 5)) : ∃ a t b s : ℤ, 5 * (5 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨0, 0, (-2 : ℤ), 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6 (hc : ¬ (16 ∣ 6)) : ∃ a t b s : ℤ, 5 * (6 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-1 : ℤ), 2, (-2 : ℤ), 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_7 (hc : ¬ (16 ∣ 7)) : ∃ a t b s : ℤ, 5 * (7 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-2 : ℤ), 3, (-1 : ℤ), (-3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8 (hc : ¬ (16 ∣ 8)) : ∃ a t b s : ℤ, 5 * (8 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-2 : ℤ), (-2 : ℤ), (-2 : ℤ), (-2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9 (hc : ¬ (16 ∣ 9)) : ∃ a t b s : ℤ, 5 * (9 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-2 : ℤ), (-2 : ℤ), (-2 : ℤ), 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10 (hc : ¬ (16 ∣ 10)) : ∃ a t b s : ℤ, 5 * (10 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-2 : ℤ), 3, (-2 : ℤ), 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_11 (hc : ¬ (16 ∣ 11)) : ∃ a t b s : ℤ, 5 * (11 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-1 : ℤ), 7, (-1 : ℤ), 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_12 (hc : ¬ (16 ∣ 12)) : ∃ a t b s : ℤ, 5 * (12 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-1 : ℤ), 7, (-1 : ℤ), (-3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_13 (hc : ¬ (16 ∣ 13)) : ∃ a t b s : ℤ, 5 * (13 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨0, 0, (-2 : ℤ), (-7 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_14 (hc : ¬ (16 ∣ 14)) : ∃ a t b s : ℤ, 5 * (14 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-1 : ℤ), 2, (-2 : ℤ), (-7 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15 (hc : ¬ (16 ∣ 15)) : ∃ a t b s : ℤ, 5 * (15 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-1 : ℤ), 7, (-2 : ℤ), 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16 (hc : ¬ (16 ∣ 16)) : ∃ a t b s : ℤ, 5 * (16 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  absurd hc (by decide)
private theorem exists_17 (hc : ¬ (16 ∣ 17)) : ∃ a t b s : ℤ, 5 * (17 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨0, 0, (-3 : ℤ), (-2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18 (hc : ¬ (16 ∣ 18)) : ∃ a t b s : ℤ, 5 * (18 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨0, 0, (-3 : ℤ), 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_19 (hc : ¬ (16 ∣ 19)) : ∃ a t b s : ℤ, 5 * (19 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-1 : ℤ), 2, (-3 : ℤ), 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20 (hc : ¬ (16 ∣ 20)) : ∃ a t b s : ℤ, 5 * (20 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨0, 0, 0, (-10 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_21 (hc : ¬ (16 ∣ 21)) : ∃ a t b s : ℤ, 5 * (21 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-1 : ℤ), 2, 0, (-10 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22 (hc : ¬ (16 ∣ 22)) : ∃ a t b s : ℤ, 5 * (22 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-2 : ℤ), (-2 : ℤ), (-3 : ℤ), 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_23 (hc : ¬ (16 ∣ 23)) : ∃ a t b s : ℤ, 5 * (23 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-2 : ℤ), 3, (-3 : ℤ), 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_24 (hc : ¬ (16 ∣ 24)) : ∃ a t b s : ℤ, 5 * (24 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-2 : ℤ), (-2 : ℤ), 0, (-10 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_25 (hc : ¬ (16 ∣ 25)) : ∃ a t b s : ℤ, 5 * (25 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-2 : ℤ), 3, 0, (-10 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_26 (hc : ¬ (16 ∣ 26)) : ∃ a t b s : ℤ, 5 * (26 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨0, 0, (-3 : ℤ), (-7 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_27 (hc : ¬ (16 ∣ 27)) : ∃ a t b s : ℤ, 5 * (27 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-1 : ℤ), 2, (-3 : ℤ), (-7 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_28 (hc : ¬ (16 ∣ 28)) : ∃ a t b s : ℤ, 5 * (28 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-1 : ℤ), 7, (-3 : ℤ), 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_29 (hc : ¬ (16 ∣ 29)) : ∃ a t b s : ℤ, 5 * (29 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨0, 0, (-3 : ℤ), 8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_30 (hc : ¬ (16 ∣ 30)) : ∃ a t b s : ℤ, 5 * (30 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-1 : ℤ), 2, (-3 : ℤ), 8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_31 (hc : ¬ (16 ∣ 31)) : ∃ a t b s : ℤ, 5 * (31 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-2 : ℤ), 3, (-3 : ℤ), (-7 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_32 (hc : ¬ (16 ∣ 32)) : ∃ a t b s : ℤ, 5 * (32 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  absurd hc (by decide)
private theorem exists_33 (hc : ¬ (16 ∣ 33)) : ∃ a t b s : ℤ, 5 * (33 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-1 : ℤ), 2, (-2 : ℤ), (-12 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_34 (hc : ¬ (16 ∣ 34)) : ∃ a t b s : ℤ, 5 * (34 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨0, 0, (-1 : ℤ), (-13 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_35 (hc : ¬ (16 ∣ 35)) : ∃ a t b s : ℤ, 5 * (35 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-1 : ℤ), 2, (-1 : ℤ), (-13 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_36 (hc : ¬ (16 ∣ 36)) : ∃ a t b s : ℤ, 5 * (36 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-2 : ℤ), (-2 : ℤ), (-2 : ℤ), (-12 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_37 (hc : ¬ (16 ∣ 37)) : ∃ a t b s : ℤ, 5 * (37 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-2 : ℤ), 3, (-2 : ℤ), (-12 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_38 (hc : ¬ (16 ∣ 38)) : ∃ a t b s : ℤ, 5 * (38 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-2 : ℤ), (-2 : ℤ), (-1 : ℤ), (-13 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_39 (hc : ¬ (16 ∣ 39)) : ∃ a t b s : ℤ, 5 * (39 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-2 : ℤ), 3, (-1 : ℤ), (-13 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40 (hc : ¬ (16 ∣ 40)) : ∃ a t b s : ℤ, 5 * (40 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨0, 10, 0, (-10 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_41 (hc : ¬ (16 ∣ 41)) : ∃ a t b s : ℤ, 5 * (41 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-2 : ℤ), 13, (-2 : ℤ), (-2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_42 (hc : ¬ (16 ∣ 42)) : ∃ a t b s : ℤ, 5 * (42 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-1 : ℤ), 7, (-2 : ℤ), (-12 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_43 (hc : ¬ (16 ∣ 43)) : ∃ a t b s : ℤ, 5 * (43 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-3 : ℤ), (-2 : ℤ), (-3 : ℤ), (-7 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_44 (hc : ¬ (16 ∣ 44)) : ∃ a t b s : ℤ, 5 * (44 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-1 : ℤ), 7, (-1 : ℤ), (-13 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_45 (hc : ¬ (16 ∣ 45)) : ∃ a t b s : ℤ, 5 * (45 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨0, 0, (-3 : ℤ), (-12 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_46 (hc : ¬ (16 ∣ 46)) : ∃ a t b s : ℤ, 5 * (46 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-1 : ℤ), 2, (-3 : ℤ), (-12 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_47 (hc : ¬ (16 ∣ 47)) : ∃ a t b s : ℤ, 5 * (47 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-3 : ℤ), 3, (-3 : ℤ), 8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48 (hc : ¬ (16 ∣ 48)) : ∃ a t b s : ℤ, 5 * (48 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  absurd hc (by decide)
private theorem exists_49 (hc : ¬ (16 ∣ 49)) : ∃ a t b s : ℤ, 5 * (49 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-2 : ℤ), (-2 : ℤ), (-3 : ℤ), (-12 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50 (hc : ¬ (16 ∣ 50)) : ∃ a t b s : ℤ, 5 * (50 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨0, 0, (-3 : ℤ), 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_51 (hc : ¬ (16 ∣ 51)) : ∃ a t b s : ℤ, 5 * (51 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-1 : ℤ), 2, (-3 : ℤ), 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_52 (hc : ¬ (16 ∣ 52)) : ∃ a t b s : ℤ, 5 * (52 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨0, 0, (-4 : ℤ), 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_53 (hc : ¬ (16 ∣ 53)) : ∃ a t b s : ℤ, 5 * (53 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨0, 0, (-4 : ℤ), (-3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_54 (hc : ¬ (16 ∣ 54)) : ∃ a t b s : ℤ, 5 * (54 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-1 : ℤ), 2, (-4 : ℤ), (-3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_55 (hc : ¬ (16 ∣ 55)) : ∃ a t b s : ℤ, 5 * (55 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-2 : ℤ), 3, (-3 : ℤ), 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_56 (hc : ¬ (16 ∣ 56)) : ∃ a t b s : ℤ, 5 * (56 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-2 : ℤ), (-2 : ℤ), (-4 : ℤ), 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_57 (hc : ¬ (16 ∣ 57)) : ∃ a t b s : ℤ, 5 * (57 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-2 : ℤ), (-2 : ℤ), (-4 : ℤ), (-3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_58 (hc : ¬ (16 ∣ 58)) : ∃ a t b s : ℤ, 5 * (58 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-2 : ℤ), 3, (-4 : ℤ), (-3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_59 (hc : ¬ (16 ∣ 59)) : ∃ a t b s : ℤ, 5 * (59 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-1 : ℤ), 17, (-1 : ℤ), 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_60 (hc : ¬ (16 ∣ 60)) : ∃ a t b s : ℤ, 5 * (60 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-1 : ℤ), 7, (-3 : ℤ), 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_61 (hc : ¬ (16 ∣ 61)) : ∃ a t b s : ℤ, 5 * (61 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨0, 0, (-4 : ℤ), 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_62 (hc : ¬ (16 ∣ 62)) : ∃ a t b s : ℤ, 5 * (62 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-1 : ℤ), 2, (-4 : ℤ), 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_63 (hc : ¬ (16 ∣ 63)) : ∃ a t b s : ℤ, 5 * (63 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-1 : ℤ), 7, (-4 : ℤ), (-3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_64 (hc : ¬ (16 ∣ 64)) : ∃ a t b s : ℤ, 5 * (64 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  absurd hc (by decide)
private theorem exists_65 (hc : ¬ (16 ∣ 65)) : ∃ a t b s : ℤ, 5 * (65 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨0, 0, (-1 : ℤ), (-18 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_66 (hc : ¬ (16 ∣ 66)) : ∃ a t b s : ℤ, 5 * (66 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-1 : ℤ), 2, (-1 : ℤ), (-18 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_67 (hc : ¬ (16 ∣ 67)) : ∃ a t b s : ℤ, 5 * (67 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-3 : ℤ), (-2 : ℤ), (-3 : ℤ), 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_68 (hc : ¬ (16 ∣ 68)) : ∃ a t b s : ℤ, 5 * (68 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-2 : ℤ), (-2 : ℤ), (-4 : ℤ), (-8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_69 (hc : ¬ (16 ∣ 69)) : ∃ a t b s : ℤ, 5 * (69 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-2 : ℤ), (-2 : ℤ), (-1 : ℤ), (-18 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_70 (hc : ¬ (16 ∣ 70)) : ∃ a t b s : ℤ, 5 * (70 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-2 : ℤ), 3, (-1 : ℤ), (-18 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_71 (hc : ¬ (16 ∣ 71)) : ∃ a t b s : ℤ, 5 * (71 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-1 : ℤ), 7, (-4 : ℤ), 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_72 (hc : ¬ (16 ∣ 72)) : ∃ a t b s : ℤ, 5 * (72 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨0, 10, (-4 : ℤ), 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_73 (hc : ¬ (16 ∣ 73)) : ∃ a t b s : ℤ, 5 * (73 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨0, 10, (-4 : ℤ), (-3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_74 (hc : ¬ (16 ∣ 74)) : ∃ a t b s : ℤ, 5 * (74 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨0, 0, (-3 : ℤ), (-17 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_75 (hc : ¬ (16 ∣ 75)) : ∃ a t b s : ℤ, 5 * (75 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-1 : ℤ), 2, (-3 : ℤ), (-17 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_76 (hc : ¬ (16 ∣ 76)) : ∃ a t b s : ℤ, 5 * (76 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-3 : ℤ), 13, (-3 : ℤ), (-7 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_77 (hc : ¬ (16 ∣ 77)) : ∃ a t b s : ℤ, 5 * (77 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-2 : ℤ), 8, (-4 : ℤ), 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_78 (hc : ¬ (16 ∣ 78)) : ∃ a t b s : ℤ, 5 * (78 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-2 : ℤ), (-2 : ℤ), (-3 : ℤ), (-17 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_79 (hc : ¬ (16 ∣ 79)) : ∃ a t b s : ℤ, 5 * (79 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-2 : ℤ), 3, (-3 : ℤ), (-17 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80 (hc : ¬ (16 ∣ 80)) : ∃ a t b s : ℤ, 5 * (80 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  absurd hc (by decide)
private theorem exists_81 (hc : ¬ (16 ∣ 81)) : ∃ a t b s : ℤ, 5 * (81 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨0, 0, (-3 : ℤ), 18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_82 (hc : ¬ (16 ∣ 82)) : ∃ a t b s : ℤ, 5 * (82 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-1 : ℤ), 2, (-3 : ℤ), 18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_83 (hc : ¬ (16 ∣ 83)) : ∃ a t b s : ℤ, 5 * (83 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-3 : ℤ), 3, (-1 : ℤ), (-18 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_84 (hc : ¬ (16 ∣ 84)) : ∃ a t b s : ℤ, 5 * (84 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-2 : ℤ), (-2 : ℤ), (-4 : ℤ), 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_85 (hc : ¬ (16 ∣ 85)) : ∃ a t b s : ℤ, 5 * (85 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨0, 0, (-4 : ℤ), (-13 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_86 (hc : ¬ (16 ∣ 86)) : ∃ a t b s : ℤ, 5 * (86 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-1 : ℤ), 2, (-4 : ℤ), (-13 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_87 (hc : ¬ (16 ∣ 87)) : ∃ a t b s : ℤ, 5 * (87 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-2 : ℤ), 13, (-3 : ℤ), 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_88 (hc : ¬ (16 ∣ 88)) : ∃ a t b s : ℤ, 5 * (88 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-2 : ℤ), 18, 0, (-10 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_89 (hc : ¬ (16 ∣ 89)) : ∃ a t b s : ℤ, 5 * (89 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-2 : ℤ), (-2 : ℤ), (-4 : ℤ), (-13 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_90 (hc : ¬ (16 ∣ 90)) : ∃ a t b s : ℤ, 5 * (90 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-2 : ℤ), 3, (-4 : ℤ), (-13 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_91 (hc : ¬ (16 ∣ 91)) : ∃ a t b s : ℤ, 5 * (91 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-1 : ℤ), 7, (-3 : ℤ), 18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_92 (hc : ¬ (16 ∣ 92)) : ∃ a t b s : ℤ, 5 * (92 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-3 : ℤ), 3, (-3 : ℤ), (-17 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_93 (hc : ¬ (16 ∣ 93)) : ∃ a t b s : ℤ, 5 * (93 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-3 : ℤ), 8, (-4 : ℤ), (-8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_94 (hc : ¬ (16 ∣ 94)) : ∃ a t b s : ℤ, 5 * (94 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨0, 10, (-3 : ℤ), (-17 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_95 (hc : ¬ (16 ∣ 95)) : ∃ a t b s : ℤ, 5 * (95 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-1 : ℤ), 7, (-4 : ℤ), (-13 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_96 (hc : ¬ (16 ∣ 96)) : ∃ a t b s : ℤ, 5 * (96 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  absurd hc (by decide)
private theorem exists_97 (hc : ¬ (16 ∣ 97)) : ∃ a t b s : ℤ, 5 * (97 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-2 : ℤ), 8, (-3 : ℤ), 18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_98 (hc : ¬ (16 ∣ 98)) : ∃ a t b s : ℤ, 5 * (98 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-3 : ℤ), (-2 : ℤ), (-3 : ℤ), 18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_99 (hc : ¬ (16 ∣ 99)) : ∃ a t b s : ℤ, 5 * (99 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-3 : ℤ), 3, (-3 : ℤ), 18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100 (hc : ¬ (16 ∣ 100)) : ∃ a t b s : ℤ, 5 * (100 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨0, 0, (-2 : ℤ), (-22 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_101 (hc : ¬ (16 ∣ 101)) : ∃ a t b s : ℤ, 5 * (101 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-1 : ℤ), 2, (-2 : ℤ), (-22 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_102 (hc : ¬ (16 ∣ 102)) : ∃ a t b s : ℤ, 5 * (102 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-3 : ℤ), (-2 : ℤ), (-4 : ℤ), (-13 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_103 (hc : ¬ (16 ∣ 103)) : ∃ a t b s : ℤ, 5 * (103 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-3 : ℤ), 3, (-4 : ℤ), (-13 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_104 (hc : ¬ (16 ∣ 104)) : ∃ a t b s : ℤ, 5 * (104 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-2 : ℤ), (-2 : ℤ), (-2 : ℤ), (-22 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_105 (hc : ¬ (16 ∣ 105)) : ∃ a t b s : ℤ, 5 * (105 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-2 : ℤ), 3, (-2 : ℤ), (-22 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_106 (hc : ¬ (16 ∣ 106)) : ∃ a t b s : ℤ, 5 * (106 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨0, 0, (-1 : ℤ), (-23 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_107 (hc : ¬ (16 ∣ 107)) : ∃ a t b s : ℤ, 5 * (107 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-1 : ℤ), 2, (-1 : ℤ), (-23 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_108 (hc : ¬ (16 ∣ 108)) : ∃ a t b s : ℤ, 5 * (108 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-1 : ℤ), 17, (-3 : ℤ), 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_109 (hc : ¬ (16 ∣ 109)) : ∃ a t b s : ℤ, 5 * (109 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨0, 0, (-4 : ℤ), 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_110 (hc : ¬ (16 ∣ 110)) : ∃ a t b s : ℤ, 5 * (110 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-1 : ℤ), 2, (-4 : ℤ), 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_111 (hc : ¬ (16 ∣ 111)) : ∃ a t b s : ℤ, 5 * (111 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-2 : ℤ), 3, (-1 : ℤ), (-23 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_112 (hc : ¬ (16 ∣ 112)) : ∃ a t b s : ℤ, 5 * (112 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  absurd hc (by decide)
private theorem exists_113 (hc : ¬ (16 ∣ 113)) : ∃ a t b s : ℤ, 5 * (113 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨0, 0, (-3 : ℤ), (-22 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_114 (hc : ¬ (16 ∣ 114)) : ∃ a t b s : ℤ, 5 * (114 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-1 : ℤ), 2, (-3 : ℤ), (-22 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_115 (hc : ¬ (16 ∣ 115)) : ∃ a t b s : ℤ, 5 * (115 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-3 : ℤ), 13, (-1 : ℤ), (-18 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_116 (hc : ¬ (16 ∣ 116)) : ∃ a t b s : ℤ, 5 * (116 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨0, 0, (-4 : ℤ), (-18 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_117 (hc : ¬ (16 ∣ 117)) : ∃ a t b s : ℤ, 5 * (117 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-1 : ℤ), 2, (-4 : ℤ), (-18 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_118 (hc : ¬ (16 ∣ 118)) : ∃ a t b s : ℤ, 5 * (118 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-2 : ℤ), 3, (-3 : ℤ), (-22 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_119 (hc : ¬ (16 ∣ 119)) : ∃ a t b s : ℤ, 5 * (119 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-1 : ℤ), 7, (-4 : ℤ), 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_120 (hc : ¬ (16 ∣ 120)) : ∃ a t b s : ℤ, 5 * (120 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-2 : ℤ), (-2 : ℤ), (-4 : ℤ), (-18 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_121 (hc : ¬ (16 ∣ 121)) : ∃ a t b s : ℤ, 5 * (121 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-2 : ℤ), 3, (-4 : ℤ), (-18 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_122 (hc : ¬ (16 ∣ 122)) : ∃ a t b s : ℤ, 5 * (122 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-2 : ℤ), 8, (-1 : ℤ), (-23 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_123 (hc : ¬ (16 ∣ 123)) : ∃ a t b s : ℤ, 5 * (123 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-1 : ℤ), 7, (-3 : ℤ), (-22 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_124 (hc : ¬ (16 ∣ 124)) : ∃ a t b s : ℤ, 5 * (124 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-3 : ℤ), 3, (-1 : ℤ), (-23 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_125 (hc : ¬ (16 ∣ 125)) : ∃ a t b s : ℤ, 5 * (125 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨0, 0, (-5 : ℤ), 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_126 (hc : ¬ (16 ∣ 126)) : ∃ a t b s : ℤ, 5 * (126 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-1 : ℤ), 2, (-5 : ℤ), 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_127 (hc : ¬ (16 ∣ 127)) : ∃ a t b s : ℤ, 5 * (127 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-3 : ℤ), 3, (-4 : ℤ), 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_128 (hc : ¬ (16 ∣ 128)) : ∃ a t b s : ℤ, 5 * (128 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  absurd hc (by decide)
private theorem exists_129 (hc : ¬ (16 ∣ 129)) : ∃ a t b s : ℤ, 5 * (129 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-2 : ℤ), (-2 : ℤ), (-5 : ℤ), 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_130 (hc : ¬ (16 ∣ 130)) : ∃ a t b s : ℤ, 5 * (130 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨0, 0, (-5 : ℤ), (-5 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_131 (hc : ¬ (16 ∣ 131)) : ∃ a t b s : ℤ, 5 * (131 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-1 : ℤ), 2, (-5 : ℤ), (-5 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_132 (hc : ¬ (16 ∣ 132)) : ∃ a t b s : ℤ, 5 * (132 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-2 : ℤ), 8, (-4 : ℤ), (-18 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_133 (hc : ¬ (16 ∣ 133)) : ∃ a t b s : ℤ, 5 * (133 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-3 : ℤ), (-2 : ℤ), (-4 : ℤ), (-18 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_134 (hc : ¬ (16 ∣ 134)) : ∃ a t b s : ℤ, 5 * (134 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-2 : ℤ), (-2 : ℤ), (-5 : ℤ), (-5 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_135 (hc : ¬ (16 ∣ 135)) : ∃ a t b s : ℤ, 5 * (135 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-2 : ℤ), 3, (-5 : ℤ), (-5 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_136 (hc : ¬ (16 ∣ 136)) : ∃ a t b s : ℤ, 5 * (136 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨0, 10, (-4 : ℤ), (-18 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_137 (hc : ¬ (16 ∣ 137)) : ∃ a t b s : ℤ, 5 * (137 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-2 : ℤ), 13, (-2 : ℤ), (-22 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_138 (hc : ¬ (16 ∣ 138)) : ∃ a t b s : ℤ, 5 * (138 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-3 : ℤ), 8, (-4 : ℤ), 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_139 (hc : ¬ (16 ∣ 139)) : ∃ a t b s : ℤ, 5 * (139 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-1 : ℤ), 17, (-3 : ℤ), 18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_140 (hc : ¬ (16 ∣ 140)) : ∃ a t b s : ℤ, 5 * (140 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-1 : ℤ), 7, (-5 : ℤ), (-5 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_141 (hc : ¬ (16 ∣ 141)) : ∃ a t b s : ℤ, 5 * (141 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-2 : ℤ), 8, (-5 : ℤ), 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_142 (hc : ¬ (16 ∣ 142)) : ∃ a t b s : ℤ, 5 * (142 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-3 : ℤ), (-2 : ℤ), (-5 : ℤ), 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_143 (hc : ¬ (16 ∣ 143)) : ∃ a t b s : ℤ, 5 * (143 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-3 : ℤ), 3, (-5 : ℤ), 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_144 (hc : ¬ (16 ∣ 144)) : ∃ a t b s : ℤ, 5 * (144 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  absurd hc (by decide)
private theorem exists_145 (hc : ¬ (16 ∣ 145)) : ∃ a t b s : ℤ, 5 * (145 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨0, 0, (-5 : ℤ), 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_146 (hc : ¬ (16 ∣ 146)) : ∃ a t b s : ℤ, 5 * (146 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-1 : ℤ), 2, (-5 : ℤ), 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_147 (hc : ¬ (16 ∣ 147)) : ∃ a t b s : ℤ, 5 * (147 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-3 : ℤ), (-2 : ℤ), (-5 : ℤ), (-5 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_148 (hc : ¬ (16 ∣ 148)) : ∃ a t b s : ℤ, 5 * (148 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨0, 0, (-4 : ℤ), 22, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_149 (hc : ¬ (16 ∣ 149)) : ∃ a t b s : ℤ, 5 * (149 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨0, 0, (-2 : ℤ), (-27 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_150 (hc : ¬ (16 ∣ 150)) : ∃ a t b s : ℤ, 5 * (150 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-1 : ℤ), 2, (-2 : ℤ), (-27 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_0_19 (n : ℕ) (hlo : 0 ≤ n) (hhi : n ≤ 19) (hc : ¬ (16 ∣ n)) :
    ∃ a t b s : ℤ, 5 * (n : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 := by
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
    ∃ a t b s : ℤ, 5 * (n : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 := by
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
    ∃ a t b s : ℤ, 5 * (n : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 := by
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
    ∃ a t b s : ℤ, 5 * (n : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 := by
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
    ∃ a t b s : ℤ, 5 * (n : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 := by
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
    ∃ a t b s : ℤ, 5 * (n : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 := by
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
    ∃ a t b s : ℤ, 5 * (n : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 := by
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
    ∃ a t b s : ℤ, 5 * (n : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 := by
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
    ∃ a t b s : ℤ, 5 * (n : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 := by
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
  ∀ n : ℕ, n ≤ 150 → ¬ (16 ∣ n) → ∃ a t b s : ℤ, 5 * (n : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2

def H2 : Prop :=
  ∀ n : ℕ, 150 < n → ¬ (16 ∣ n) → ∃ a t b s : ℤ, 5 * (n : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2

theorem H1_holds : H1 := by
  intro n hN hc
  exact exists_of_range n (Nat.zero_le n) hN hc

theorem main : H1 → H2 → OMA.R_oeis_a283170_R1.H1 := by
  intro h1 h2 n hc
  rcases Nat.lt_or_ge 150 n with h | h
  · exact h2 n h hc
  · exact h1 n h hc

end OMA.R_oeis_a283170_R1_H1_R1
