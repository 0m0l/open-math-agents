import OMAReductions.R_oeis_a268507_R1
import Mathlib

/-
  Every n with 0 < n ≤ 160 satisfies the leftover claim H2 of oeis-a268507.R1, by explicit witnesses.
  The leftover is every n > 160.
-/

namespace OMA.R_oeis_a268507_R1_H2_R1

private theorem exists_1 (hc : 1 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    1 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_2 (hc : 2 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    2 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_3 (hc : 3 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    3 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_4 (hc : 4 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    4 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_5 (hc : 5 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    5 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_6 (hc : 6 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    6 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_7 (hc : 7 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    7 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  ⟨1, 1, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨3, by norm_num⟩⟩
private theorem exists_8 (hc : 8 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    8 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_9 (hc : 9 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    9 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_10 (hc : 10 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    10 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_11 (hc : 11 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    11 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_12 (hc : 12 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    12 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_13 (hc : 13 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    13 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_14 (hc : 14 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    14 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_15 (hc : 15 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    15 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  ⟨1, 1, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨7, by norm_num⟩⟩
private theorem exists_16 (hc : 16 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    16 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_17 (hc : 17 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    17 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_18 (hc : 18 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    18 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_19 (hc : 19 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    19 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_20 (hc : 20 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    20 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_21 (hc : 21 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    21 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_22 (hc : 22 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    22 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_23 (hc : 23 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    23 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  ⟨3, 1, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨7, by norm_num⟩⟩
private theorem exists_24 (hc : 24 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    24 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_25 (hc : 25 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    25 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_26 (hc : 26 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    26 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_27 (hc : 27 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    27 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_28 (hc : 28 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    28 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_29 (hc : 29 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    29 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_30 (hc : 30 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    30 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_31 (hc : 31 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    31 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  ⟨5, 1, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨3, by norm_num⟩⟩
private theorem exists_32 (hc : 32 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    32 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_33 (hc : 33 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    33 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_34 (hc : 34 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    34 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_35 (hc : 35 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    35 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_36 (hc : 36 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    36 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_37 (hc : 37 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    37 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_38 (hc : 38 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    38 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_39 (hc : 39 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    39 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  ⟨5, 1, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨7, by norm_num⟩⟩
private theorem exists_40 (hc : 40 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    40 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_41 (hc : 41 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    41 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_42 (hc : 42 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    42 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_43 (hc : 43 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    43 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_44 (hc : 44 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    44 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_45 (hc : 45 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    45 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_46 (hc : 46 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    46 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_47 (hc : 47 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    47 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  ⟨3, 2, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨19, by norm_num⟩⟩
private theorem exists_48 (hc : 48 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    48 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_49 (hc : 49 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    49 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_50 (hc : 50 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    50 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_51 (hc : 51 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    51 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_52 (hc : 52 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    52 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_53 (hc : 53 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    53 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_54 (hc : 54 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    54 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_55 (hc : 55 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    55 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  ⟨7, 1, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨3, by norm_num⟩⟩
private theorem exists_56 (hc : 56 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    56 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_57 (hc : 57 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    57 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_58 (hc : 58 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    58 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_59 (hc : 59 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    59 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_60 (hc : 60 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    60 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_61 (hc : 61 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    61 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_62 (hc : 62 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    62 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_63 (hc : 63 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    63 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  ⟨1, 1, 5, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨31, by norm_num⟩⟩
private theorem exists_64 (hc : 64 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    64 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_65 (hc : 65 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    65 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_66 (hc : 66 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    66 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_67 (hc : 67 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    67 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_68 (hc : 68 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    68 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_69 (hc : 69 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    69 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_70 (hc : 70 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    70 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_71 (hc : 71 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    71 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  ⟨3, 1, 5, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨31, by norm_num⟩⟩
private theorem exists_72 (hc : 72 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    72 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_73 (hc : 73 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    73 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_74 (hc : 74 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    74 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_75 (hc : 75 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    75 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_76 (hc : 76 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    76 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_77 (hc : 77 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    77 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_78 (hc : 78 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    78 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_79 (hc : 79 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    79 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  ⟨5, 3, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨27, by norm_num⟩⟩
private theorem exists_80 (hc : 80 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    80 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_81 (hc : 81 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    81 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_82 (hc : 82 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    82 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_83 (hc : 83 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    83 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_84 (hc : 84 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    84 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_85 (hc : 85 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    85 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_86 (hc : 86 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    86 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_87 (hc : 87 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    87 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  ⟨1, 1, 6, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨43, by norm_num⟩⟩
private theorem exists_88 (hc : 88 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    88 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_89 (hc : 89 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    89 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_90 (hc : 90 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    90 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_91 (hc : 91 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    91 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_92 (hc : 92 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    92 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_93 (hc : 93 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    93 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_94 (hc : 94 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    94 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_95 (hc : 95 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    95 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  ⟨3, 1, 6, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨43, by norm_num⟩⟩
private theorem exists_96 (hc : 96 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    96 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_97 (hc : 97 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    97 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_98 (hc : 98 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    98 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_99 (hc : 99 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    99 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_100 (hc : 100 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    100 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_101 (hc : 101 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    101 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_102 (hc : 102 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    102 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_103 (hc : 103 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    103 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  ⟨3, 2, 3, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨33, by norm_num⟩⟩
private theorem exists_104 (hc : 104 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    104 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_105 (hc : 105 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    105 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_106 (hc : 106 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    106 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_107 (hc : 107 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    107 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_108 (hc : 108 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    108 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_109 (hc : 109 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    109 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_110 (hc : 110 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    110 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_111 (hc : 111 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    111 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  ⟨5, 1, 6, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨43, by norm_num⟩⟩
private theorem exists_112 (hc : 112 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    112 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_113 (hc : 113 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    113 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_114 (hc : 114 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    114 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_115 (hc : 115 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    115 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_116 (hc : 116 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    116 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_117 (hc : 117 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    117 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_118 (hc : 118 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    118 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_119 (hc : 119 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    119 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  ⟨5, 2, 3, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨33, by norm_num⟩⟩
private theorem exists_120 (hc : 120 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    120 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_121 (hc : 121 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    121 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_122 (hc : 122 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    122 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_123 (hc : 123 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    123 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_124 (hc : 124 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    124 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_125 (hc : 125 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    125 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_126 (hc : 126 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    126 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_127 (hc : 127 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    127 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  ⟨7, 2, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨39, by norm_num⟩⟩
private theorem exists_128 (hc : 128 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    128 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_129 (hc : 129 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    129 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_130 (hc : 130 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    130 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_131 (hc : 131 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    131 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_132 (hc : 132 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    132 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_133 (hc : 133 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    133 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_134 (hc : 134 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    134 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_135 (hc : 135 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    135 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  ⟨3, 3, 6, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨63, by norm_num⟩⟩
private theorem exists_136 (hc : 136 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    136 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_137 (hc : 137 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    137 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_138 (hc : 138 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    138 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_139 (hc : 139 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    139 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_140 (hc : 140 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    140 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_141 (hc : 141 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    141 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_142 (hc : 142 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    142 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_143 (hc : 143 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    143 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  ⟨3, 2, 7, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨67, by norm_num⟩⟩
private theorem exists_144 (hc : 144 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    144 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_145 (hc : 145 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    145 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_146 (hc : 146 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    146 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_147 (hc : 147 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    147 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_148 (hc : 148 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    148 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_149 (hc : 149 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    149 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_150 (hc : 150 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    150 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_151 (hc : 151 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    151 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  ⟨5, 3, 6, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨63, by norm_num⟩⟩
private theorem exists_152 (hc : 152 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    152 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_153 (hc : 153 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    153 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_154 (hc : 154 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    154 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_155 (hc : 155 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    155 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_156 (hc : 156 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    156 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_157 (hc : 157 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    157 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_158 (hc : 158 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    158 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_159 (hc : 159 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    159 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  ⟨5, 2, 7, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨67, by norm_num⟩⟩
private theorem exists_160 (hc : 160 % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    160 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) :=
  absurd hc (by decide)
private theorem exists_block_1_20 (n : ℕ) (hlo : 1 ≤ n) (hhi : n ≤ 20) (hc : n % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    n = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) := by
  interval_cases n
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
  · exact exists_20 hc
private theorem exists_block_21_40 (n : ℕ) (hlo : 21 ≤ n) (hhi : n ≤ 40) (hc : n % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    n = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) := by
  interval_cases n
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
  · exact exists_40 hc
private theorem exists_block_41_60 (n : ℕ) (hlo : 41 ≤ n) (hhi : n ≤ 60) (hc : n % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    n = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) := by
  interval_cases n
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
  · exact exists_60 hc
private theorem exists_block_61_80 (n : ℕ) (hlo : 61 ≤ n) (hhi : n ≤ 80) (hc : n % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    n = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) := by
  interval_cases n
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
  · exact exists_80 hc
private theorem exists_block_81_100 (n : ℕ) (hlo : 81 ≤ n) (hhi : n ≤ 100) (hc : n % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    n = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) := by
  interval_cases n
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
  · exact exists_100 hc
private theorem exists_block_101_120 (n : ℕ) (hlo : 101 ≤ n) (hhi : n ≤ 120) (hc : n % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    n = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) := by
  interval_cases n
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
  · exact exists_120 hc
private theorem exists_block_121_140 (n : ℕ) (hlo : 121 ≤ n) (hhi : n ≤ 140) (hc : n % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    n = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) := by
  interval_cases n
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
  · exact exists_140 hc
private theorem exists_block_141_160 (n : ℕ) (hlo : 141 ≤ n) (hhi : n ≤ 160) (hc : n % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    n = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) := by
  interval_cases n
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
  · exact exists_151 hc
  · exact exists_152 hc
  · exact exists_153 hc
  · exact exists_154 hc
  · exact exists_155 hc
  · exact exists_156 hc
  · exact exists_157 hc
  · exact exists_158 hc
  · exact exists_159 hc
  · exact exists_160 hc

private theorem exists_of_range (n : ℕ) (hn : 0 < n) (hN : n ≤ 160) (hc : n % 8 = 7) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    n = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) := by
  rcases Nat.lt_or_ge n 21 with h21 | h21
  · exact exists_block_1_20 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h21) hc
  rcases Nat.lt_or_ge n 41 with h41 | h41
  · exact exists_block_21_40 n h21 (Nat.lt_succ_iff.mp h41) hc
  rcases Nat.lt_or_ge n 61 with h61 | h61
  · exact exists_block_41_60 n h41 (Nat.lt_succ_iff.mp h61) hc
  rcases Nat.lt_or_ge n 81 with h81 | h81
  · exact exists_block_61_80 n h61 (Nat.lt_succ_iff.mp h81) hc
  rcases Nat.lt_or_ge n 101 with h101 | h101
  · exact exists_block_81_100 n h81 (Nat.lt_succ_iff.mp h101) hc
  rcases Nat.lt_or_ge n 121 with h121 | h121
  · exact exists_block_101_120 n h101 (Nat.lt_succ_iff.mp h121) hc
  rcases Nat.lt_or_ge n 141 with h141 | h141
  · exact exists_block_121_140 n h121 (Nat.lt_succ_iff.mp h141) hc
  exact exists_block_141_160 n h141 hN hc

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 160 → n % 8 = 7 →
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    n = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2)

def H2 : Prop :=
  ∀ n : ℕ, 160 < n → n % 8 = 7 →
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    n = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2)

theorem H1_holds : H1 := by
  intro n hn hN hc
  exact exists_of_range n hn hN hc

theorem main : H1 → H2 → OMA.R_oeis_a268507_R1.H2 := by
  intro h1 h2 n hc
  rcases Nat.lt_or_ge 160 n with h | h
  · exact h2 n h hc
  · have hpos : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0; exact absurd hc (by decide)
      · exact h0
    exact h1 n hpos h hc

end OMA.R_oeis_a268507_R1_H2_R1
