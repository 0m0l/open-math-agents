import OMAReductions.R_oeis_a282545_R1
import Mathlib

/-
  Explicit witnesses for n ≤ 150 and each of the four forms (a, b, c) of H2 of oeis-a282545.R1.
  The leftover is the same statement for n > 150.
-/

namespace OMA.R_oeis_a282545_R1_H2_R1

private theorem w_0_0 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 0 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 0, 0, 0, by norm_num, ⟨0, by norm_num⟩⟩
private theorem w_0_1 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 1 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 0, 0, 1, by norm_num, ⟨0, by norm_num⟩⟩
private theorem w_0_2 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 2 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 1, 0, 1, by norm_num, ⟨1, by norm_num⟩⟩
private theorem w_0_3 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 3 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 1, 1, 1, by norm_num, ⟨23, by norm_num⟩⟩
private theorem w_0_4 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 4 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 0, 0, 2, by norm_num, ⟨0, by norm_num⟩⟩
private theorem w_0_5 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 5 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 1, 0, 2, by norm_num, ⟨1, by norm_num⟩⟩
private theorem w_0_6 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 6 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 1, 1, 2, by norm_num, ⟨23, by norm_num⟩⟩
private theorem w_0_7 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 7 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨1, 1, 1, 2, by norm_num, ⟨23, by norm_num⟩⟩
private theorem w_0_8 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 8 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 2, 0, 2, by norm_num, ⟨2, by norm_num⟩⟩
private theorem w_0_9 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 9 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 0, 0, 3, by norm_num, ⟨0, by norm_num⟩⟩
private theorem w_0_10 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 10 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 1, 0, 3, by norm_num, ⟨1, by norm_num⟩⟩
private theorem w_0_11 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 11 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 1, 1, 3, by norm_num, ⟨23, by norm_num⟩⟩
private theorem w_0_12 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 12 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 2, 2, 2, by norm_num, ⟨46, by norm_num⟩⟩
private theorem w_0_13 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 13 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 2, 0, 3, by norm_num, ⟨2, by norm_num⟩⟩
private theorem w_0_14 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 14 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 1, 3, 2, by norm_num, ⟨43, by norm_num⟩⟩
private theorem w_0_15 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 15 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨1, 1, 3, 2, by norm_num, ⟨43, by norm_num⟩⟩
private theorem w_0_16 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 16 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 0, 0, 4, by norm_num, ⟨0, by norm_num⟩⟩
private theorem w_0_17 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 17 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 1, 0, 4, by norm_num, ⟨1, by norm_num⟩⟩
private theorem w_0_18 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 18 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 1, 1, 4, by norm_num, ⟨23, by norm_num⟩⟩
private theorem w_0_19 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 19 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 1, 3, 3, by norm_num, ⟨43, by norm_num⟩⟩
private theorem w_0_20 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 20 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 2, 0, 4, by norm_num, ⟨2, by norm_num⟩⟩
private theorem w_0_21 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 21 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨1, 2, 0, 4, by norm_num, ⟨2, by norm_num⟩⟩
private theorem w_0_22 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 22 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 3, 3, 2, by norm_num, ⟨69, by norm_num⟩⟩
private theorem w_0_23 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 23 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨1, 3, 3, 2, by norm_num, ⟨69, by norm_num⟩⟩
private theorem w_0_24 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 24 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 2, 2, 4, by norm_num, ⟨46, by norm_num⟩⟩
private theorem w_0_25 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 25 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 0, 0, 5, by norm_num, ⟨0, by norm_num⟩⟩
private theorem w_0_26 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 26 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 1, 0, 5, by norm_num, ⟨1, by norm_num⟩⟩
private theorem w_0_27 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 27 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 1, 1, 5, by norm_num, ⟨23, by norm_num⟩⟩
private theorem w_0_28 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 28 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨1, 1, 1, 5, by norm_num, ⟨23, by norm_num⟩⟩
private theorem w_0_29 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 29 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 2, 0, 5, by norm_num, ⟨2, by norm_num⟩⟩
private theorem w_0_30 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 30 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 5, 2, 1, by norm_num, ⟨71, by norm_num⟩⟩
private theorem w_0_31 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 31 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨1, 5, 2, 1, by norm_num, ⟨71, by norm_num⟩⟩
private theorem w_0_32 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 32 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 4, 0, 4, by norm_num, ⟨4, by norm_num⟩⟩
private theorem w_0_33 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 33 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 2, 2, 5, by norm_num, ⟨46, by norm_num⟩⟩
private theorem w_0_34 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 34 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 3, 0, 5, by norm_num, ⟨3, by norm_num⟩⟩
private theorem w_0_35 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 35 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 1, 3, 5, by norm_num, ⟨43, by norm_num⟩⟩
private theorem w_0_36 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 36 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 0, 0, 6, by norm_num, ⟨0, by norm_num⟩⟩
private theorem w_0_37 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 37 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 1, 0, 6, by norm_num, ⟨1, by norm_num⟩⟩
private theorem w_0_38 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 38 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 1, 1, 6, by norm_num, ⟨23, by norm_num⟩⟩
private theorem w_0_39 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 39 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨1, 1, 1, 6, by norm_num, ⟨23, by norm_num⟩⟩
private theorem w_0_40 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 40 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 2, 0, 6, by norm_num, ⟨2, by norm_num⟩⟩
private theorem w_0_41 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 41 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 1, 6, 2, by norm_num, ⟨67, by norm_num⟩⟩
private theorem w_0_42 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 42 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨1, 1, 6, 2, by norm_num, ⟨67, by norm_num⟩⟩
private theorem w_0_43 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 43 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 3, 3, 5, by norm_num, ⟨69, by norm_num⟩⟩
private theorem w_0_44 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 44 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 2, 2, 6, by norm_num, ⟨46, by norm_num⟩⟩
private theorem w_0_45 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 45 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 3, 0, 6, by norm_num, ⟨3, by norm_num⟩⟩
private theorem w_0_46 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 46 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 1, 3, 6, by norm_num, ⟨43, by norm_num⟩⟩
private theorem w_0_47 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 47 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨1, 1, 3, 6, by norm_num, ⟨43, by norm_num⟩⟩
private theorem w_0_48 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 48 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 4, 4, 4, by norm_num, ⟨92, by norm_num⟩⟩
private theorem w_0_49 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 49 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 0, 0, 7, by norm_num, ⟨0, by norm_num⟩⟩
private theorem w_0_50 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 50 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 1, 0, 7, by norm_num, ⟨1, by norm_num⟩⟩
private theorem w_0_51 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 51 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 1, 1, 7, by norm_num, ⟨23, by norm_num⟩⟩
private theorem w_0_52 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 52 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 4, 0, 6, by norm_num, ⟨4, by norm_num⟩⟩
private theorem w_0_53 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 53 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 1, 6, 4, by norm_num, ⟨67, by norm_num⟩⟩
private theorem w_0_54 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 54 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 3, 3, 6, by norm_num, ⟨69, by norm_num⟩⟩
private theorem w_0_55 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 55 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨1, 3, 3, 6, by norm_num, ⟨69, by norm_num⟩⟩
private theorem w_0_56 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 56 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 2, 6, 4, by norm_num, ⟨86, by norm_num⟩⟩
private theorem w_0_57 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 57 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 2, 2, 7, by norm_num, ⟨46, by norm_num⟩⟩
private theorem w_0_58 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 58 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 3, 0, 7, by norm_num, ⟨3, by norm_num⟩⟩
private theorem w_0_59 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 59 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 1, 3, 7, by norm_num, ⟨43, by norm_num⟩⟩
private theorem w_0_60 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 60 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨1, 1, 3, 7, by norm_num, ⟨43, by norm_num⟩⟩
private theorem w_0_61 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 61 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 5, 0, 6, by norm_num, ⟨5, by norm_num⟩⟩
private theorem w_0_62 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 62 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 1, 6, 5, by norm_num, ⟨67, by norm_num⟩⟩
private theorem w_0_63 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 63 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨1, 1, 6, 5, by norm_num, ⟨67, by norm_num⟩⟩
private theorem w_0_64 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 64 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 0, 0, 8, by norm_num, ⟨0, by norm_num⟩⟩
private theorem w_0_65 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 65 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 1, 0, 8, by norm_num, ⟨1, by norm_num⟩⟩
private theorem w_0_66 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 66 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 1, 1, 8, by norm_num, ⟨23, by norm_num⟩⟩
private theorem w_0_67 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 67 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 3, 3, 7, by norm_num, ⟨69, by norm_num⟩⟩
private theorem w_0_68 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 68 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 2, 0, 8, by norm_num, ⟨2, by norm_num⟩⟩
private theorem w_0_69 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 69 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨1, 2, 0, 8, by norm_num, ⟨2, by norm_num⟩⟩
private theorem w_0_70 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 70 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 5, 6, 3, by norm_num, ⟨127, by norm_num⟩⟩
private theorem w_0_71 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 71 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨1, 5, 6, 3, by norm_num, ⟨127, by norm_num⟩⟩
private theorem w_0_72 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 72 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 2, 2, 8, by norm_num, ⟨46, by norm_num⟩⟩
private theorem w_0_73 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 73 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 1, 6, 6, by norm_num, ⟨67, by norm_num⟩⟩
private theorem w_0_74 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 74 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 1, 3, 8, by norm_num, ⟨43, by norm_num⟩⟩
private theorem w_0_75 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 75 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 5, 5, 5, by norm_num, ⟨115, by norm_num⟩⟩
private theorem w_0_76 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 76 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 2, 6, 6, by norm_num, ⟨86, by norm_num⟩⟩
private theorem w_0_77 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 77 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 5, 6, 4, by norm_num, ⟨127, by norm_num⟩⟩
private theorem w_0_78 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 78 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 5, 2, 7, by norm_num, ⟨71, by norm_num⟩⟩
private theorem w_0_79 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 79 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨1, 5, 2, 7, by norm_num, ⟨71, by norm_num⟩⟩
private theorem w_0_80 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 80 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 4, 0, 8, by norm_num, ⟨4, by norm_num⟩⟩
private theorem w_0_81 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 81 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 0, 0, 9, by norm_num, ⟨0, by norm_num⟩⟩
private theorem w_0_82 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 82 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 1, 0, 9, by norm_num, ⟨1, by norm_num⟩⟩
private theorem w_0_83 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 83 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 1, 1, 9, by norm_num, ⟨23, by norm_num⟩⟩
private theorem w_0_84 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 84 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨1, 1, 1, 9, by norm_num, ⟨23, by norm_num⟩⟩
private theorem w_0_85 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 85 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 2, 0, 9, by norm_num, ⟨2, by norm_num⟩⟩
private theorem w_0_86 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 86 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 1, 6, 7, by norm_num, ⟨67, by norm_num⟩⟩
private theorem w_0_87 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 87 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨1, 1, 6, 7, by norm_num, ⟨67, by norm_num⟩⟩
private theorem w_0_88 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 88 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 6, 6, 4, by norm_num, ⟨138, by norm_num⟩⟩
private theorem w_0_89 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 89 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 2, 2, 9, by norm_num, ⟨46, by norm_num⟩⟩
private theorem w_0_90 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 90 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 3, 0, 9, by norm_num, ⟨3, by norm_num⟩⟩
private theorem w_0_91 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 91 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 1, 3, 9, by norm_num, ⟨43, by norm_num⟩⟩
private theorem w_0_92 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 92 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨1, 1, 3, 9, by norm_num, ⟨43, by norm_num⟩⟩
private theorem w_0_93 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 93 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 5, 2, 8, by norm_num, ⟨71, by norm_num⟩⟩
private theorem w_0_94 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 94 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 3, 9, 2, by norm_num, ⟨129, by norm_num⟩⟩
private theorem w_0_95 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 95 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨1, 3, 9, 2, by norm_num, ⟨129, by norm_num⟩⟩
private theorem w_0_96 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 96 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 4, 4, 8, by norm_num, ⟨92, by norm_num⟩⟩
private theorem w_0_97 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 97 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 4, 0, 9, by norm_num, ⟨4, by norm_num⟩⟩
private theorem w_0_98 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 98 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 1, 9, 4, by norm_num, ⟨89, by norm_num⟩⟩
private theorem w_0_99 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 99 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 3, 3, 9, by norm_num, ⟨69, by norm_num⟩⟩
private theorem w_0_100 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 100 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 0, 0, 10, by norm_num, ⟨0, by norm_num⟩⟩
private theorem w_0_101 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 101 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 1, 0, 10, by norm_num, ⟨1, by norm_num⟩⟩
private theorem w_0_102 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 102 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 1, 1, 10, by norm_num, ⟨23, by norm_num⟩⟩
private theorem w_0_103 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 103 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨1, 1, 1, 10, by norm_num, ⟨23, by norm_num⟩⟩
private theorem w_0_104 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 104 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 2, 0, 10, by norm_num, ⟨2, by norm_num⟩⟩
private theorem w_0_105 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 105 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 5, 8, 4, by norm_num, ⟨149, by norm_num⟩⟩
private theorem w_0_106 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 106 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 3, 9, 4, by norm_num, ⟨129, by norm_num⟩⟩
private theorem w_0_107 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 107 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 1, 9, 5, by norm_num, ⟨89, by norm_num⟩⟩
private theorem w_0_108 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 108 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 2, 2, 10, by norm_num, ⟨46, by norm_num⟩⟩
private theorem w_0_109 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 109 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 3, 0, 10, by norm_num, ⟨3, by norm_num⟩⟩
private theorem w_0_110 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 110 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 1, 3, 10, by norm_num, ⟨43, by norm_num⟩⟩
private theorem w_0_111 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 111 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨1, 1, 3, 10, by norm_num, ⟨43, by norm_num⟩⟩
private theorem w_0_112 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 112 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨2, 4, 4, 8, by norm_num, ⟨92, by norm_num⟩⟩
private theorem w_0_113 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 113 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 4, 4, 9, by norm_num, ⟨92, by norm_num⟩⟩
private theorem w_0_114 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 114 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 5, 5, 8, by norm_num, ⟨115, by norm_num⟩⟩
private theorem w_0_115 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 115 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 3, 9, 5, by norm_num, ⟨129, by norm_num⟩⟩
private theorem w_0_116 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 116 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 4, 0, 10, by norm_num, ⟨4, by norm_num⟩⟩
private theorem w_0_117 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 117 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 6, 0, 9, by norm_num, ⟨6, by norm_num⟩⟩
private theorem w_0_118 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 118 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 1, 6, 9, by norm_num, ⟨67, by norm_num⟩⟩
private theorem w_0_119 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 119 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨1, 1, 6, 9, by norm_num, ⟨67, by norm_num⟩⟩
private theorem w_0_120 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 120 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 10, 4, 2, by norm_num, ⟨142, by norm_num⟩⟩
private theorem w_0_121 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 121 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 0, 0, 11, by norm_num, ⟨0, by norm_num⟩⟩
private theorem w_0_122 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 122 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 1, 0, 11, by norm_num, ⟨1, by norm_num⟩⟩
private theorem w_0_123 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 123 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 1, 1, 11, by norm_num, ⟨23, by norm_num⟩⟩
private theorem w_0_124 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 124 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨1, 1, 1, 11, by norm_num, ⟨23, by norm_num⟩⟩
private theorem w_0_125 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 125 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 2, 0, 11, by norm_num, ⟨2, by norm_num⟩⟩
private theorem w_0_126 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 126 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 3, 9, 6, by norm_num, ⟨129, by norm_num⟩⟩
private theorem w_0_127 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 127 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨1, 3, 9, 6, by norm_num, ⟨129, by norm_num⟩⟩
private theorem w_0_128 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 128 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 8, 0, 8, by norm_num, ⟨8, by norm_num⟩⟩
private theorem w_0_129 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 129 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 2, 2, 11, by norm_num, ⟨46, by norm_num⟩⟩
private theorem w_0_130 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 130 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 3, 0, 11, by norm_num, ⟨3, by norm_num⟩⟩
private theorem w_0_131 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 131 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 1, 3, 11, by norm_num, ⟨43, by norm_num⟩⟩
private theorem w_0_132 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 132 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 4, 4, 10, by norm_num, ⟨92, by norm_num⟩⟩
private theorem w_0_133 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 133 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨1, 4, 4, 10, by norm_num, ⟨92, by norm_num⟩⟩
private theorem w_0_134 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 134 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 7, 7, 6, by norm_num, ⟨161, by norm_num⟩⟩
private theorem w_0_135 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 135 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨1, 7, 7, 6, by norm_num, ⟨161, by norm_num⟩⟩
private theorem w_0_136 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 136 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 6, 0, 10, by norm_num, ⟨6, by norm_num⟩⟩
private theorem w_0_137 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 137 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 1, 6, 10, by norm_num, ⟨67, by norm_num⟩⟩
private theorem w_0_138 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 138 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 5, 8, 7, by norm_num, ⟨149, by norm_num⟩⟩
private theorem w_0_139 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 139 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 3, 3, 11, by norm_num, ⟨69, by norm_num⟩⟩
private theorem w_0_140 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 140 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 2, 6, 10, by norm_num, ⟨86, by norm_num⟩⟩
private theorem w_0_141 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 141 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 10, 4, 5, by norm_num, ⟨142, by norm_num⟩⟩
private theorem w_0_142 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 142 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 5, 6, 9, by norm_num, ⟨127, by norm_num⟩⟩
private theorem w_0_143 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 143 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨1, 5, 6, 9, by norm_num, ⟨127, by norm_num⟩⟩
private theorem w_0_144 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 144 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 0, 0, 12, by norm_num, ⟨0, by norm_num⟩⟩
private theorem w_0_145 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 145 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 1, 0, 12, by norm_num, ⟨1, by norm_num⟩⟩
private theorem w_0_146 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 146 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 1, 1, 12, by norm_num, ⟨23, by norm_num⟩⟩
private theorem w_0_147 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 147 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 7, 7, 7, by norm_num, ⟨161, by norm_num⟩⟩
private theorem w_0_148 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 148 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 2, 0, 12, by norm_num, ⟨2, by norm_num⟩⟩
private theorem w_0_149 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 149 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 2, 12, 1, by norm_num, ⟨134, by norm_num⟩⟩
private theorem w_0_150 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 150 ∧ IsSquare (1 * y ^ 2 + 484 * y * z + 44 * z ^ 2) :=
  ⟨0, 5, 2, 11, by norm_num, ⟨71, by norm_num⟩⟩
private theorem w_1_0 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 0 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 0, 0, 0, by norm_num, ⟨0, by norm_num⟩⟩
private theorem w_1_1 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 1 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 0, 0, 1, by norm_num, ⟨0, by norm_num⟩⟩
private theorem w_1_2 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 2 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 0, 1, 1, by norm_num, ⟨3, by norm_num⟩⟩
private theorem w_1_3 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 3 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 1, 1, 1, by norm_num, ⟨26, by norm_num⟩⟩
private theorem w_1_4 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 4 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 0, 0, 2, by norm_num, ⟨0, by norm_num⟩⟩
private theorem w_1_5 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 5 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 0, 1, 2, by norm_num, ⟨3, by norm_num⟩⟩
private theorem w_1_6 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 6 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 1, 1, 2, by norm_num, ⟨26, by norm_num⟩⟩
private theorem w_1_7 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 7 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨1, 1, 1, 2, by norm_num, ⟨26, by norm_num⟩⟩
private theorem w_1_8 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 8 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 0, 2, 2, by norm_num, ⟨6, by norm_num⟩⟩
private theorem w_1_9 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 9 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 0, 0, 3, by norm_num, ⟨0, by norm_num⟩⟩
private theorem w_1_10 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 10 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 0, 1, 3, by norm_num, ⟨3, by norm_num⟩⟩
private theorem w_1_11 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 11 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 1, 1, 3, by norm_num, ⟨26, by norm_num⟩⟩
private theorem w_1_12 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 12 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 2, 2, 2, by norm_num, ⟨52, by norm_num⟩⟩
private theorem w_1_13 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 13 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 0, 2, 3, by norm_num, ⟨6, by norm_num⟩⟩
private theorem w_1_14 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 14 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 1, 2, 3, by norm_num, ⟨37, by norm_num⟩⟩
private theorem w_1_15 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 15 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨1, 1, 2, 3, by norm_num, ⟨37, by norm_num⟩⟩
private theorem w_1_16 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 16 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 0, 0, 4, by norm_num, ⟨0, by norm_num⟩⟩
private theorem w_1_17 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 17 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 0, 1, 4, by norm_num, ⟨3, by norm_num⟩⟩
private theorem w_1_18 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 18 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 0, 3, 3, by norm_num, ⟨9, by norm_num⟩⟩
private theorem w_1_19 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 19 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 3, 3, 1, by norm_num, ⟨78, by norm_num⟩⟩
private theorem w_1_20 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 20 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 0, 2, 4, by norm_num, ⟨6, by norm_num⟩⟩
private theorem w_1_21 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 21 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 1, 2, 4, by norm_num, ⟨37, by norm_num⟩⟩
private theorem w_1_22 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 22 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 3, 3, 2, by norm_num, ⟨78, by norm_num⟩⟩
private theorem w_1_23 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 23 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨1, 3, 3, 2, by norm_num, ⟨78, by norm_num⟩⟩
private theorem w_1_24 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 24 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 2, 2, 4, by norm_num, ⟨52, by norm_num⟩⟩
private theorem w_1_25 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 25 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 0, 0, 5, by norm_num, ⟨0, by norm_num⟩⟩
private theorem w_1_26 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 26 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 0, 1, 5, by norm_num, ⟨3, by norm_num⟩⟩
private theorem w_1_27 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 27 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 1, 1, 5, by norm_num, ⟨26, by norm_num⟩⟩
private theorem w_1_28 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 28 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨1, 1, 1, 5, by norm_num, ⟨26, by norm_num⟩⟩
private theorem w_1_29 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 29 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 0, 2, 5, by norm_num, ⟨6, by norm_num⟩⟩
private theorem w_1_30 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 30 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 1, 2, 5, by norm_num, ⟨37, by norm_num⟩⟩
private theorem w_1_31 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 31 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨1, 1, 2, 5, by norm_num, ⟨37, by norm_num⟩⟩
private theorem w_1_32 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 32 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 0, 4, 4, by norm_num, ⟨12, by norm_num⟩⟩
private theorem w_1_33 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 33 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 1, 4, 4, by norm_num, ⟨53, by norm_num⟩⟩
private theorem w_1_34 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 34 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 0, 3, 5, by norm_num, ⟨9, by norm_num⟩⟩
private theorem w_1_35 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 35 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 5, 1, 3, by norm_num, ⟨58, by norm_num⟩⟩
private theorem w_1_36 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 36 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 0, 0, 6, by norm_num, ⟨0, by norm_num⟩⟩
private theorem w_1_37 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 37 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 0, 1, 6, by norm_num, ⟨3, by norm_num⟩⟩
private theorem w_1_38 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 38 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 1, 1, 6, by norm_num, ⟨26, by norm_num⟩⟩
private theorem w_1_39 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 39 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨1, 1, 1, 6, by norm_num, ⟨26, by norm_num⟩⟩
private theorem w_1_40 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 40 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 0, 2, 6, by norm_num, ⟨6, by norm_num⟩⟩
private theorem w_1_41 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 41 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 0, 4, 5, by norm_num, ⟨12, by norm_num⟩⟩
private theorem w_1_42 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 42 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 1, 4, 5, by norm_num, ⟨53, by norm_num⟩⟩
private theorem w_1_43 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 43 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 3, 3, 5, by norm_num, ⟨78, by norm_num⟩⟩
private theorem w_1_44 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 44 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 2, 2, 6, by norm_num, ⟨52, by norm_num⟩⟩
private theorem w_1_45 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 45 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 0, 3, 6, by norm_num, ⟨9, by norm_num⟩⟩
private theorem w_1_46 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 46 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 3, 6, 1, by norm_num, ⟨111, by norm_num⟩⟩
private theorem w_1_47 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 47 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨1, 3, 6, 1, by norm_num, ⟨111, by norm_num⟩⟩
private theorem w_1_48 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 48 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 4, 4, 4, by norm_num, ⟨104, by norm_num⟩⟩
private theorem w_1_49 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 49 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 0, 0, 7, by norm_num, ⟨0, by norm_num⟩⟩
private theorem w_1_50 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 50 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 0, 1, 7, by norm_num, ⟨3, by norm_num⟩⟩
private theorem w_1_51 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 51 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 1, 1, 7, by norm_num, ⟨26, by norm_num⟩⟩
private theorem w_1_52 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 52 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 0, 4, 6, by norm_num, ⟨12, by norm_num⟩⟩
private theorem w_1_53 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 53 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 0, 2, 7, by norm_num, ⟨6, by norm_num⟩⟩
private theorem w_1_54 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 54 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 1, 2, 7, by norm_num, ⟨37, by norm_num⟩⟩
private theorem w_1_55 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 55 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨1, 1, 2, 7, by norm_num, ⟨37, by norm_num⟩⟩
private theorem w_1_56 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 56 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 2, 4, 6, by norm_num, ⟨74, by norm_num⟩⟩
private theorem w_1_57 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 57 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 2, 2, 7, by norm_num, ⟨52, by norm_num⟩⟩
private theorem w_1_58 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 58 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 0, 3, 7, by norm_num, ⟨9, by norm_num⟩⟩
private theorem w_1_59 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 59 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 5, 5, 3, by norm_num, ⟨130, by norm_num⟩⟩
private theorem w_1_60 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 60 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨1, 5, 5, 3, by norm_num, ⟨130, by norm_num⟩⟩
private theorem w_1_61 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 61 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 0, 5, 6, by norm_num, ⟨15, by norm_num⟩⟩
private theorem w_1_62 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 62 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 5, 1, 6, by norm_num, ⟨58, by norm_num⟩⟩
private theorem w_1_63 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 63 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨1, 5, 1, 6, by norm_num, ⟨58, by norm_num⟩⟩
private theorem w_1_64 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 64 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 0, 0, 8, by norm_num, ⟨0, by norm_num⟩⟩
private theorem w_1_65 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 65 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 0, 1, 8, by norm_num, ⟨3, by norm_num⟩⟩
private theorem w_1_66 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 66 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 1, 1, 8, by norm_num, ⟨26, by norm_num⟩⟩
private theorem w_1_67 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 67 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 3, 3, 7, by norm_num, ⟨78, by norm_num⟩⟩
private theorem w_1_68 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 68 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 0, 2, 8, by norm_num, ⟨6, by norm_num⟩⟩
private theorem w_1_69 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 69 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 1, 2, 8, by norm_num, ⟨37, by norm_num⟩⟩
private theorem w_1_70 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 70 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 3, 6, 5, by norm_num, ⟨111, by norm_num⟩⟩
private theorem w_1_71 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 71 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨1, 3, 6, 5, by norm_num, ⟨111, by norm_num⟩⟩
private theorem w_1_72 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 72 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 0, 6, 6, by norm_num, ⟨18, by norm_num⟩⟩
private theorem w_1_73 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 73 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 0, 3, 8, by norm_num, ⟨9, by norm_num⟩⟩
private theorem w_1_74 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 74 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 0, 5, 7, by norm_num, ⟨15, by norm_num⟩⟩
private theorem w_1_75 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 75 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 5, 1, 7, by norm_num, ⟨58, by norm_num⟩⟩
private theorem w_1_76 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 76 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 6, 6, 2, by norm_num, ⟨156, by norm_num⟩⟩
private theorem w_1_77 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 77 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 2, 8, 3, by norm_num, ⟨106, by norm_num⟩⟩
private theorem w_1_78 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 78 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 2, 5, 7, by norm_num, ⟨83, by norm_num⟩⟩
private theorem w_1_79 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 79 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨1, 2, 5, 7, by norm_num, ⟨83, by norm_num⟩⟩
private theorem w_1_80 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 80 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 0, 4, 8, by norm_num, ⟨12, by norm_num⟩⟩
private theorem w_1_81 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 81 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 0, 0, 9, by norm_num, ⟨0, by norm_num⟩⟩
private theorem w_1_82 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 82 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 0, 1, 9, by norm_num, ⟨3, by norm_num⟩⟩
private theorem w_1_83 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 83 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 1, 1, 9, by norm_num, ⟨26, by norm_num⟩⟩
private theorem w_1_84 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 84 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 2, 4, 8, by norm_num, ⟨74, by norm_num⟩⟩
private theorem w_1_85 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 85 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 0, 2, 9, by norm_num, ⟨6, by norm_num⟩⟩
private theorem w_1_86 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 86 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 1, 2, 9, by norm_num, ⟨37, by norm_num⟩⟩
private theorem w_1_87 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 87 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨1, 1, 2, 9, by norm_num, ⟨37, by norm_num⟩⟩
private theorem w_1_88 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 88 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 6, 6, 4, by norm_num, ⟨156, by norm_num⟩⟩
private theorem w_1_89 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 89 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 0, 5, 8, by norm_num, ⟨15, by norm_num⟩⟩
private theorem w_1_90 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 90 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 0, 3, 9, by norm_num, ⟨9, by norm_num⟩⟩
private theorem w_1_91 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 91 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 1, 9, 3, by norm_num, ⟨82, by norm_num⟩⟩
private theorem w_1_92 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 92 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨1, 1, 9, 3, by norm_num, ⟨82, by norm_num⟩⟩
private theorem w_1_93 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 93 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 2, 5, 8, by norm_num, ⟨83, by norm_num⟩⟩
private theorem w_1_94 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 94 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 3, 6, 7, by norm_num, ⟨111, by norm_num⟩⟩
private theorem w_1_95 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 95 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨1, 3, 6, 7, by norm_num, ⟨111, by norm_num⟩⟩
private theorem w_1_96 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 96 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 4, 4, 8, by norm_num, ⟨104, by norm_num⟩⟩
private theorem w_1_97 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 97 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 0, 4, 9, by norm_num, ⟨12, by norm_num⟩⟩
private theorem w_1_98 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 98 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 0, 7, 7, by norm_num, ⟨21, by norm_num⟩⟩
private theorem w_1_99 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 99 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 3, 3, 9, by norm_num, ⟨78, by norm_num⟩⟩
private theorem w_1_100 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 100 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 0, 0, 10, by norm_num, ⟨0, by norm_num⟩⟩
private theorem w_1_101 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 101 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 0, 1, 10, by norm_num, ⟨3, by norm_num⟩⟩
private theorem w_1_102 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 102 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 1, 1, 10, by norm_num, ⟨26, by norm_num⟩⟩
private theorem w_1_103 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 103 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨1, 1, 1, 10, by norm_num, ⟨26, by norm_num⟩⟩
private theorem w_1_104 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 104 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 0, 2, 10, by norm_num, ⟨6, by norm_num⟩⟩
private theorem w_1_105 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 105 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 1, 2, 10, by norm_num, ⟨37, by norm_num⟩⟩
private theorem w_1_106 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 106 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 0, 5, 9, by norm_num, ⟨15, by norm_num⟩⟩
private theorem w_1_107 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 107 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 1, 9, 5, by norm_num, ⟨82, by norm_num⟩⟩
private theorem w_1_108 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 108 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 2, 2, 10, by norm_num, ⟨52, by norm_num⟩⟩
private theorem w_1_109 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 109 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 0, 3, 10, by norm_num, ⟨9, by norm_num⟩⟩
private theorem w_1_110 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 110 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 2, 5, 9, by norm_num, ⟨83, by norm_num⟩⟩
private theorem w_1_111 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 111 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨1, 2, 5, 9, by norm_num, ⟨83, by norm_num⟩⟩
private theorem w_1_112 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 112 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨2, 4, 4, 8, by norm_num, ⟨104, by norm_num⟩⟩
private theorem w_1_113 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 113 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 0, 7, 8, by norm_num, ⟨21, by norm_num⟩⟩
private theorem w_1_114 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 114 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 5, 5, 8, by norm_num, ⟨130, by norm_num⟩⟩
private theorem w_1_115 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 115 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 9, 5, 3, by norm_num, ⟨174, by norm_num⟩⟩
private theorem w_1_116 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 116 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 0, 4, 10, by norm_num, ⟨12, by norm_num⟩⟩
private theorem w_1_117 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 117 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 0, 6, 9, by norm_num, ⟨18, by norm_num⟩⟩
private theorem w_1_118 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 118 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 1, 9, 6, by norm_num, ⟨82, by norm_num⟩⟩
private theorem w_1_119 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 119 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨1, 1, 9, 6, by norm_num, ⟨82, by norm_num⟩⟩
private theorem w_1_120 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 120 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 2, 4, 10, by norm_num, ⟨74, by norm_num⟩⟩
private theorem w_1_121 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 121 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 0, 0, 11, by norm_num, ⟨0, by norm_num⟩⟩
private theorem w_1_122 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 122 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 0, 1, 11, by norm_num, ⟨3, by norm_num⟩⟩
private theorem w_1_123 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 123 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 1, 1, 11, by norm_num, ⟨26, by norm_num⟩⟩
private theorem w_1_124 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 124 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨1, 1, 1, 11, by norm_num, ⟨26, by norm_num⟩⟩
private theorem w_1_125 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 125 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 0, 2, 11, by norm_num, ⟨6, by norm_num⟩⟩
private theorem w_1_126 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 126 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 1, 2, 11, by norm_num, ⟨37, by norm_num⟩⟩
private theorem w_1_127 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 127 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨1, 1, 2, 11, by norm_num, ⟨37, by norm_num⟩⟩
private theorem w_1_128 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 128 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 0, 8, 8, by norm_num, ⟨24, by norm_num⟩⟩
private theorem w_1_129 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 129 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 2, 2, 11, by norm_num, ⟨52, by norm_num⟩⟩
private theorem w_1_130 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 130 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 0, 3, 11, by norm_num, ⟨9, by norm_num⟩⟩
private theorem w_1_131 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 131 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 1, 9, 7, by norm_num, ⟨82, by norm_num⟩⟩
private theorem w_1_132 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 132 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 2, 8, 8, by norm_num, ⟨106, by norm_num⟩⟩
private theorem w_1_133 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 133 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨1, 2, 8, 8, by norm_num, ⟨106, by norm_num⟩⟩
private theorem w_1_134 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 134 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 5, 10, 3, by norm_num, ⟨185, by norm_num⟩⟩
private theorem w_1_135 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 135 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨1, 5, 10, 3, by norm_num, ⟨185, by norm_num⟩⟩
private theorem w_1_136 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 136 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 0, 6, 10, by norm_num, ⟨18, by norm_num⟩⟩
private theorem w_1_137 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 137 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 0, 4, 11, by norm_num, ⟨12, by norm_num⟩⟩
private theorem w_1_138 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 138 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 1, 4, 11, by norm_num, ⟨53, by norm_num⟩⟩
private theorem w_1_139 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 139 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 3, 3, 11, by norm_num, ⟨78, by norm_num⟩⟩
private theorem w_1_140 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 140 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 10, 2, 6, by norm_num, ⟨116, by norm_num⟩⟩
private theorem w_1_141 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 141 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 2, 4, 11, by norm_num, ⟨74, by norm_num⟩⟩
private theorem w_1_142 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 142 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 9, 5, 6, by norm_num, ⟨174, by norm_num⟩⟩
private theorem w_1_143 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 143 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨1, 9, 5, 6, by norm_num, ⟨174, by norm_num⟩⟩
private theorem w_1_144 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 144 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 0, 0, 12, by norm_num, ⟨0, by norm_num⟩⟩
private theorem w_1_145 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 145 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 0, 1, 12, by norm_num, ⟨3, by norm_num⟩⟩
private theorem w_1_146 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 146 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 0, 5, 11, by norm_num, ⟨15, by norm_num⟩⟩
private theorem w_1_147 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 147 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 5, 1, 11, by norm_num, ⟨58, by norm_num⟩⟩
private theorem w_1_148 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 148 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 0, 2, 12, by norm_num, ⟨6, by norm_num⟩⟩
private theorem w_1_149 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 149 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 0, 7, 10, by norm_num, ⟨21, by norm_num⟩⟩
private theorem w_1_150 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 150 ∧ IsSquare (1 * y ^ 2 + 666 * y * z + 9 * z ^ 2) :=
  ⟨0, 2, 5, 11, by norm_num, ⟨83, by norm_num⟩⟩
private theorem w_2_0 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 0 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 0, 0, 0, by norm_num, ⟨0, by norm_num⟩⟩
private theorem w_2_1 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 1 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 0, 0, 1, by norm_num, ⟨0, by norm_num⟩⟩
private theorem w_2_2 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 2 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 0, 1, 1, by norm_num, ⟨13, by norm_num⟩⟩
private theorem w_2_3 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 3 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 1, 1, 1, by norm_num, ⟨39, by norm_num⟩⟩
private theorem w_2_4 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 4 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 0, 0, 2, by norm_num, ⟨0, by norm_num⟩⟩
private theorem w_2_5 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 5 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 0, 1, 2, by norm_num, ⟨13, by norm_num⟩⟩
private theorem w_2_6 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 6 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 1, 1, 2, by norm_num, ⟨39, by norm_num⟩⟩
private theorem w_2_7 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 7 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨1, 1, 1, 2, by norm_num, ⟨39, by norm_num⟩⟩
private theorem w_2_8 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 8 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 0, 2, 2, by norm_num, ⟨26, by norm_num⟩⟩
private theorem w_2_9 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 9 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 0, 0, 3, by norm_num, ⟨0, by norm_num⟩⟩
private theorem w_2_10 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 10 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 0, 1, 3, by norm_num, ⟨13, by norm_num⟩⟩
private theorem w_2_11 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 11 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 1, 1, 3, by norm_num, ⟨39, by norm_num⟩⟩
private theorem w_2_12 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 12 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 2, 2, 2, by norm_num, ⟨78, by norm_num⟩⟩
private theorem w_2_13 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 13 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 0, 2, 3, by norm_num, ⟨26, by norm_num⟩⟩
private theorem w_2_14 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 14 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 1, 2, 3, by norm_num, ⟨58, by norm_num⟩⟩
private theorem w_2_15 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 15 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨1, 1, 2, 3, by norm_num, ⟨58, by norm_num⟩⟩
private theorem w_2_16 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 16 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 0, 0, 4, by norm_num, ⟨0, by norm_num⟩⟩
private theorem w_2_17 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 17 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 0, 1, 4, by norm_num, ⟨13, by norm_num⟩⟩
private theorem w_2_18 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 18 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 0, 3, 3, by norm_num, ⟨39, by norm_num⟩⟩
private theorem w_2_19 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 19 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 3, 3, 1, by norm_num, ⟨117, by norm_num⟩⟩
private theorem w_2_20 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 20 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 0, 2, 4, by norm_num, ⟨26, by norm_num⟩⟩
private theorem w_2_21 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 21 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 1, 2, 4, by norm_num, ⟨58, by norm_num⟩⟩
private theorem w_2_22 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 22 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 3, 2, 3, by norm_num, ⟨94, by norm_num⟩⟩
private theorem w_2_23 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 23 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨1, 3, 2, 3, by norm_num, ⟨94, by norm_num⟩⟩
private theorem w_2_24 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 24 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 2, 2, 4, by norm_num, ⟨78, by norm_num⟩⟩
private theorem w_2_25 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 25 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 0, 0, 5, by norm_num, ⟨0, by norm_num⟩⟩
private theorem w_2_26 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 26 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 0, 1, 5, by norm_num, ⟨13, by norm_num⟩⟩
private theorem w_2_27 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 27 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 1, 1, 5, by norm_num, ⟨39, by norm_num⟩⟩
private theorem w_2_28 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 28 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨1, 1, 1, 5, by norm_num, ⟨39, by norm_num⟩⟩
private theorem w_2_29 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 29 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 0, 2, 5, by norm_num, ⟨26, by norm_num⟩⟩
private theorem w_2_30 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 30 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 1, 2, 5, by norm_num, ⟨58, by norm_num⟩⟩
private theorem w_2_31 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 31 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨1, 1, 2, 5, by norm_num, ⟨58, by norm_num⟩⟩
private theorem w_2_32 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 32 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 0, 4, 4, by norm_num, ⟨52, by norm_num⟩⟩
private theorem w_2_33 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 33 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 2, 2, 5, by norm_num, ⟨78, by norm_num⟩⟩
private theorem w_2_34 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 34 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 0, 3, 5, by norm_num, ⟨39, by norm_num⟩⟩
private theorem w_2_35 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 35 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨1, 0, 3, 5, by norm_num, ⟨39, by norm_num⟩⟩
private theorem w_2_36 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 36 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 0, 0, 6, by norm_num, ⟨0, by norm_num⟩⟩
private theorem w_2_37 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 37 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 0, 1, 6, by norm_num, ⟨13, by norm_num⟩⟩
private theorem w_2_38 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 38 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 1, 1, 6, by norm_num, ⟨39, by norm_num⟩⟩
private theorem w_2_39 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 39 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨1, 1, 1, 6, by norm_num, ⟨39, by norm_num⟩⟩
private theorem w_2_40 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 40 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 0, 2, 6, by norm_num, ⟨26, by norm_num⟩⟩
private theorem w_2_41 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 41 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 0, 4, 5, by norm_num, ⟨52, by norm_num⟩⟩
private theorem w_2_42 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 42 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨1, 0, 4, 5, by norm_num, ⟨52, by norm_num⟩⟩
private theorem w_2_43 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 43 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 3, 3, 5, by norm_num, ⟨117, by norm_num⟩⟩
private theorem w_2_44 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 44 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 2, 2, 6, by norm_num, ⟨78, by norm_num⟩⟩
private theorem w_2_45 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 45 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 0, 3, 6, by norm_num, ⟨39, by norm_num⟩⟩
private theorem w_2_46 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 46 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 3, 6, 1, by norm_num, ⟨174, by norm_num⟩⟩
private theorem w_2_47 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 47 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨1, 3, 6, 1, by norm_num, ⟨174, by norm_num⟩⟩
private theorem w_2_48 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 48 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 4, 4, 4, by norm_num, ⟨156, by norm_num⟩⟩
private theorem w_2_49 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 49 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 0, 0, 7, by norm_num, ⟨0, by norm_num⟩⟩
private theorem w_2_50 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 50 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 0, 1, 7, by norm_num, ⟨13, by norm_num⟩⟩
private theorem w_2_51 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 51 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 1, 1, 7, by norm_num, ⟨39, by norm_num⟩⟩
private theorem w_2_52 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 52 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 0, 4, 6, by norm_num, ⟨52, by norm_num⟩⟩
private theorem w_2_53 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 53 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 0, 2, 7, by norm_num, ⟨26, by norm_num⟩⟩
private theorem w_2_54 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 54 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 1, 2, 7, by norm_num, ⟨58, by norm_num⟩⟩
private theorem w_2_55 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 55 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨1, 1, 2, 7, by norm_num, ⟨58, by norm_num⟩⟩
private theorem w_2_56 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 56 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 2, 4, 6, by norm_num, ⟨116, by norm_num⟩⟩
private theorem w_2_57 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 57 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 2, 2, 7, by norm_num, ⟨78, by norm_num⟩⟩
private theorem w_2_58 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 58 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 0, 3, 7, by norm_num, ⟨39, by norm_num⟩⟩
private theorem w_2_59 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 59 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 3, 7, 1, by norm_num, ⟨191, by norm_num⟩⟩
private theorem w_2_60 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 60 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨1, 3, 7, 1, by norm_num, ⟨191, by norm_num⟩⟩
private theorem w_2_61 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 61 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 0, 5, 6, by norm_num, ⟨65, by norm_num⟩⟩
private theorem w_2_62 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 62 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 3, 2, 7, by norm_num, ⟨94, by norm_num⟩⟩
private theorem w_2_63 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 63 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨1, 3, 2, 7, by norm_num, ⟨94, by norm_num⟩⟩
private theorem w_2_64 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 64 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 0, 0, 8, by norm_num, ⟨0, by norm_num⟩⟩
private theorem w_2_65 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 65 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 0, 1, 8, by norm_num, ⟨13, by norm_num⟩⟩
private theorem w_2_66 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 66 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 1, 1, 8, by norm_num, ⟨39, by norm_num⟩⟩
private theorem w_2_67 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 67 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 3, 3, 7, by norm_num, ⟨117, by norm_num⟩⟩
private theorem w_2_68 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 68 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 0, 2, 8, by norm_num, ⟨26, by norm_num⟩⟩
private theorem w_2_69 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 69 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 1, 2, 8, by norm_num, ⟨58, by norm_num⟩⟩
private theorem w_2_70 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 70 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 3, 6, 5, by norm_num, ⟨174, by norm_num⟩⟩
private theorem w_2_71 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 71 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨1, 3, 6, 5, by norm_num, ⟨174, by norm_num⟩⟩
private theorem w_2_72 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 72 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 0, 6, 6, by norm_num, ⟨78, by norm_num⟩⟩
private theorem w_2_73 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 73 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 0, 3, 8, by norm_num, ⟨39, by norm_num⟩⟩
private theorem w_2_74 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 74 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 0, 5, 7, by norm_num, ⟨65, by norm_num⟩⟩
private theorem w_2_75 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 75 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 5, 5, 5, by norm_num, ⟨195, by norm_num⟩⟩
private theorem w_2_76 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 76 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 6, 6, 2, by norm_num, ⟨234, by norm_num⟩⟩
private theorem w_2_77 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 77 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 3, 2, 8, by norm_num, ⟨94, by norm_num⟩⟩
private theorem w_2_78 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 78 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 7, 2, 5, by norm_num, ⟨142, by norm_num⟩⟩
private theorem w_2_79 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 79 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨1, 7, 2, 5, by norm_num, ⟨142, by norm_num⟩⟩
private theorem w_2_80 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 80 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 0, 4, 8, by norm_num, ⟨52, by norm_num⟩⟩
private theorem w_2_81 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 81 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 0, 0, 9, by norm_num, ⟨0, by norm_num⟩⟩
private theorem w_2_82 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 82 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 0, 1, 9, by norm_num, ⟨13, by norm_num⟩⟩
private theorem w_2_83 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 83 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 1, 1, 9, by norm_num, ⟨39, by norm_num⟩⟩
private theorem w_2_84 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 84 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 2, 4, 8, by norm_num, ⟨116, by norm_num⟩⟩
private theorem w_2_85 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 85 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 0, 2, 9, by norm_num, ⟨26, by norm_num⟩⟩
private theorem w_2_86 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 86 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 1, 2, 9, by norm_num, ⟨58, by norm_num⟩⟩
private theorem w_2_87 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 87 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨1, 1, 2, 9, by norm_num, ⟨58, by norm_num⟩⟩
private theorem w_2_88 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 88 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 6, 4, 6, by norm_num, ⟨188, by norm_num⟩⟩
private theorem w_2_89 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 89 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 0, 5, 8, by norm_num, ⟨65, by norm_num⟩⟩
private theorem w_2_90 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 90 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 0, 3, 9, by norm_num, ⟨39, by norm_num⟩⟩
private theorem w_2_91 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 91 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨1, 0, 3, 9, by norm_num, ⟨39, by norm_num⟩⟩
private theorem w_2_92 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 92 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨2, 6, 6, 2, by norm_num, ⟨234, by norm_num⟩⟩
private theorem w_2_93 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 93 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨2, 3, 2, 8, by norm_num, ⟨94, by norm_num⟩⟩
private theorem w_2_94 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 94 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 3, 2, 9, by norm_num, ⟨94, by norm_num⟩⟩
private theorem w_2_95 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 95 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨1, 3, 2, 9, by norm_num, ⟨94, by norm_num⟩⟩
private theorem w_2_96 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 96 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 4, 4, 8, by norm_num, ⟨156, by norm_num⟩⟩
private theorem w_2_97 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 97 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 0, 4, 9, by norm_num, ⟨52, by norm_num⟩⟩
private theorem w_2_98 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 98 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 0, 7, 7, by norm_num, ⟨91, by norm_num⟩⟩
private theorem w_2_99 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 99 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 3, 3, 9, by norm_num, ⟨117, by norm_num⟩⟩
private theorem w_2_100 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 100 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 0, 0, 10, by norm_num, ⟨0, by norm_num⟩⟩
private theorem w_2_101 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 101 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 0, 1, 10, by norm_num, ⟨13, by norm_num⟩⟩
private theorem w_2_102 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 102 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 1, 1, 10, by norm_num, ⟨39, by norm_num⟩⟩
private theorem w_2_103 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 103 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨1, 1, 1, 10, by norm_num, ⟨39, by norm_num⟩⟩
private theorem w_2_104 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 104 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 0, 2, 10, by norm_num, ⟨26, by norm_num⟩⟩
private theorem w_2_105 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 105 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 1, 2, 10, by norm_num, ⟨58, by norm_num⟩⟩
private theorem w_2_106 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 106 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 0, 5, 9, by norm_num, ⟨65, by norm_num⟩⟩
private theorem w_2_107 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 107 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 3, 7, 7, by norm_num, ⟨191, by norm_num⟩⟩
private theorem w_2_108 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 108 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 2, 2, 10, by norm_num, ⟨78, by norm_num⟩⟩
private theorem w_2_109 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 109 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 0, 3, 10, by norm_num, ⟨39, by norm_num⟩⟩
private theorem w_2_110 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 110 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 1, 10, 3, by norm_num, ⟨174, by norm_num⟩⟩
private theorem w_2_111 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 111 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨1, 1, 10, 3, by norm_num, ⟨174, by norm_num⟩⟩
private theorem w_2_112 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 112 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨2, 4, 4, 8, by norm_num, ⟨156, by norm_num⟩⟩
private theorem w_2_113 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 113 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 0, 7, 8, by norm_num, ⟨91, by norm_num⟩⟩
private theorem w_2_114 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 114 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 5, 5, 8, by norm_num, ⟨195, by norm_num⟩⟩
private theorem w_2_115 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 115 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨1, 5, 5, 8, by norm_num, ⟨195, by norm_num⟩⟩
private theorem w_2_116 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 116 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 0, 4, 10, by norm_num, ⟨52, by norm_num⟩⟩
private theorem w_2_117 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 117 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 0, 6, 9, by norm_num, ⟨78, by norm_num⟩⟩
private theorem w_2_118 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 118 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 3, 3, 10, by norm_num, ⟨117, by norm_num⟩⟩
private theorem w_2_119 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 119 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨1, 3, 3, 10, by norm_num, ⟨117, by norm_num⟩⟩
private theorem w_2_120 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 120 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 2, 4, 10, by norm_num, ⟨116, by norm_num⟩⟩
private theorem w_2_121 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 121 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 0, 0, 11, by norm_num, ⟨0, by norm_num⟩⟩
private theorem w_2_122 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 122 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 0, 1, 11, by norm_num, ⟨13, by norm_num⟩⟩
private theorem w_2_123 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 123 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 1, 1, 11, by norm_num, ⟨39, by norm_num⟩⟩
private theorem w_2_124 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 124 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨1, 1, 1, 11, by norm_num, ⟨39, by norm_num⟩⟩
private theorem w_2_125 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 125 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 0, 2, 11, by norm_num, ⟨26, by norm_num⟩⟩
private theorem w_2_126 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 126 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 1, 2, 11, by norm_num, ⟨58, by norm_num⟩⟩
private theorem w_2_127 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 127 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨1, 1, 2, 11, by norm_num, ⟨58, by norm_num⟩⟩
private theorem w_2_128 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 128 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 0, 8, 8, by norm_num, ⟨104, by norm_num⟩⟩
private theorem w_2_129 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 129 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 2, 2, 11, by norm_num, ⟨78, by norm_num⟩⟩
private theorem w_2_130 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 130 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 0, 3, 11, by norm_num, ⟨39, by norm_num⟩⟩
private theorem w_2_131 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 131 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 5, 5, 9, by norm_num, ⟨195, by norm_num⟩⟩
private theorem w_2_132 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 132 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 4, 4, 10, by norm_num, ⟨156, by norm_num⟩⟩
private theorem w_2_133 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 133 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 6, 4, 9, by norm_num, ⟨188, by norm_num⟩⟩
private theorem w_2_134 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 134 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 3, 2, 11, by norm_num, ⟨94, by norm_num⟩⟩
private theorem w_2_135 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 135 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨1, 3, 2, 11, by norm_num, ⟨94, by norm_num⟩⟩
private theorem w_2_136 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 136 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 0, 6, 10, by norm_num, ⟨78, by norm_num⟩⟩
private theorem w_2_137 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 137 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 0, 4, 11, by norm_num, ⟨52, by norm_num⟩⟩
private theorem w_2_138 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 138 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨1, 0, 4, 11, by norm_num, ⟨52, by norm_num⟩⟩
private theorem w_2_139 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 139 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 3, 3, 11, by norm_num, ⟨117, by norm_num⟩⟩
private theorem w_2_140 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 140 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨1, 3, 3, 11, by norm_num, ⟨117, by norm_num⟩⟩
private theorem w_2_141 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 141 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 2, 4, 11, by norm_num, ⟨116, by norm_num⟩⟩
private theorem w_2_142 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 142 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 9, 6, 5, by norm_num, ⟨282, by norm_num⟩⟩
private theorem w_2_143 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 143 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨1, 9, 6, 5, by norm_num, ⟨282, by norm_num⟩⟩
private theorem w_2_144 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 144 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 0, 0, 12, by norm_num, ⟨0, by norm_num⟩⟩
private theorem w_2_145 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 145 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 0, 1, 12, by norm_num, ⟨13, by norm_num⟩⟩
private theorem w_2_146 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 146 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 0, 5, 11, by norm_num, ⟨65, by norm_num⟩⟩
private theorem w_2_147 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 147 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 7, 7, 7, by norm_num, ⟨273, by norm_num⟩⟩
private theorem w_2_148 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 148 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 0, 2, 12, by norm_num, ⟨26, by norm_num⟩⟩
private theorem w_2_149 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 149 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 0, 7, 10, by norm_num, ⟨91, by norm_num⟩⟩
private theorem w_2_150 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 150 ∧ IsSquare (16 * y ^ 2 + 1336 * y * z + 169 * z ^ 2) :=
  ⟨0, 1, 10, 7, by norm_num, ⟨174, by norm_num⟩⟩
private theorem w_3_0 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 0 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 0, 0, 0, by norm_num, ⟨0, by norm_num⟩⟩
private theorem w_3_1 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 1 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 0, 0, 1, by norm_num, ⟨0, by norm_num⟩⟩
private theorem w_3_2 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 2 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 0, 1, 1, by norm_num, ⟨6, by norm_num⟩⟩
private theorem w_3_3 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 3 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 1, 1, 1, by norm_num, ⟨31, by norm_num⟩⟩
private theorem w_3_4 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 4 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 0, 0, 2, by norm_num, ⟨0, by norm_num⟩⟩
private theorem w_3_5 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 5 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 0, 1, 2, by norm_num, ⟨6, by norm_num⟩⟩
private theorem w_3_6 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 6 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 1, 1, 2, by norm_num, ⟨31, by norm_num⟩⟩
private theorem w_3_7 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 7 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨1, 1, 1, 2, by norm_num, ⟨31, by norm_num⟩⟩
private theorem w_3_8 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 8 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 0, 2, 2, by norm_num, ⟨12, by norm_num⟩⟩
private theorem w_3_9 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 9 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 0, 0, 3, by norm_num, ⟨0, by norm_num⟩⟩
private theorem w_3_10 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 10 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 0, 1, 3, by norm_num, ⟨6, by norm_num⟩⟩
private theorem w_3_11 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 11 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 1, 1, 3, by norm_num, ⟨31, by norm_num⟩⟩
private theorem w_3_12 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 12 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 2, 2, 2, by norm_num, ⟨62, by norm_num⟩⟩
private theorem w_3_13 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 13 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 0, 2, 3, by norm_num, ⟨12, by norm_num⟩⟩
private theorem w_3_14 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 14 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 2, 1, 3, by norm_num, ⟨44, by norm_num⟩⟩
private theorem w_3_15 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 15 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨1, 2, 1, 3, by norm_num, ⟨44, by norm_num⟩⟩
private theorem w_3_16 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 16 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 0, 0, 4, by norm_num, ⟨0, by norm_num⟩⟩
private theorem w_3_17 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 17 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 0, 1, 4, by norm_num, ⟨6, by norm_num⟩⟩
private theorem w_3_18 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 18 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 0, 3, 3, by norm_num, ⟨18, by norm_num⟩⟩
private theorem w_3_19 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 19 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 3, 3, 1, by norm_num, ⟨93, by norm_num⟩⟩
private theorem w_3_20 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 20 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 0, 2, 4, by norm_num, ⟨12, by norm_num⟩⟩
private theorem w_3_21 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 21 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 2, 1, 4, by norm_num, ⟨44, by norm_num⟩⟩
private theorem w_3_22 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 22 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 3, 3, 2, by norm_num, ⟨93, by norm_num⟩⟩
private theorem w_3_23 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 23 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨1, 3, 3, 2, by norm_num, ⟨93, by norm_num⟩⟩
private theorem w_3_24 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 24 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 2, 2, 4, by norm_num, ⟨62, by norm_num⟩⟩
private theorem w_3_25 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 25 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 0, 0, 5, by norm_num, ⟨0, by norm_num⟩⟩
private theorem w_3_26 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 26 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 0, 1, 5, by norm_num, ⟨6, by norm_num⟩⟩
private theorem w_3_27 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 27 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 1, 1, 5, by norm_num, ⟨31, by norm_num⟩⟩
private theorem w_3_28 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 28 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨1, 1, 1, 5, by norm_num, ⟨31, by norm_num⟩⟩
private theorem w_3_29 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 29 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 0, 2, 5, by norm_num, ⟨12, by norm_num⟩⟩
private theorem w_3_30 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 30 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 2, 1, 5, by norm_num, ⟨44, by norm_num⟩⟩
private theorem w_3_31 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 31 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨1, 2, 1, 5, by norm_num, ⟨44, by norm_num⟩⟩
private theorem w_3_32 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 32 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 0, 4, 4, by norm_num, ⟨24, by norm_num⟩⟩
private theorem w_3_33 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 33 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 2, 2, 5, by norm_num, ⟨62, by norm_num⟩⟩
private theorem w_3_34 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 34 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 0, 3, 5, by norm_num, ⟨18, by norm_num⟩⟩
private theorem w_3_35 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 35 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨1, 0, 3, 5, by norm_num, ⟨18, by norm_num⟩⟩
private theorem w_3_36 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 36 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 0, 0, 6, by norm_num, ⟨0, by norm_num⟩⟩
private theorem w_3_37 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 37 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 0, 1, 6, by norm_num, ⟨6, by norm_num⟩⟩
private theorem w_3_38 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 38 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 1, 1, 6, by norm_num, ⟨31, by norm_num⟩⟩
private theorem w_3_39 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 39 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨1, 1, 1, 6, by norm_num, ⟨31, by norm_num⟩⟩
private theorem w_3_40 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 40 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 0, 2, 6, by norm_num, ⟨12, by norm_num⟩⟩
private theorem w_3_41 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 41 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 0, 4, 5, by norm_num, ⟨24, by norm_num⟩⟩
private theorem w_3_42 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 42 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨1, 0, 4, 5, by norm_num, ⟨24, by norm_num⟩⟩
private theorem w_3_43 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 43 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 3, 3, 5, by norm_num, ⟨93, by norm_num⟩⟩
private theorem w_3_44 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 44 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 2, 2, 6, by norm_num, ⟨62, by norm_num⟩⟩
private theorem w_3_45 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 45 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 0, 3, 6, by norm_num, ⟨18, by norm_num⟩⟩
private theorem w_3_46 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 46 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 6, 3, 1, by norm_num, ⟨132, by norm_num⟩⟩
private theorem w_3_47 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 47 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨1, 6, 3, 1, by norm_num, ⟨132, by norm_num⟩⟩
private theorem w_3_48 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 48 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 4, 4, 4, by norm_num, ⟨124, by norm_num⟩⟩
private theorem w_3_49 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 49 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 0, 0, 7, by norm_num, ⟨0, by norm_num⟩⟩
private theorem w_3_50 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 50 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 0, 1, 7, by norm_num, ⟨6, by norm_num⟩⟩
private theorem w_3_51 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 51 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 1, 1, 7, by norm_num, ⟨31, by norm_num⟩⟩
private theorem w_3_52 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 52 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 0, 4, 6, by norm_num, ⟨24, by norm_num⟩⟩
private theorem w_3_53 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 53 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 0, 2, 7, by norm_num, ⟨12, by norm_num⟩⟩
private theorem w_3_54 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 54 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 2, 1, 7, by norm_num, ⟨44, by norm_num⟩⟩
private theorem w_3_55 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 55 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨1, 2, 1, 7, by norm_num, ⟨44, by norm_num⟩⟩
private theorem w_3_56 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 56 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 4, 2, 6, by norm_num, ⟨88, by norm_num⟩⟩
private theorem w_3_57 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 57 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 2, 2, 7, by norm_num, ⟨62, by norm_num⟩⟩
private theorem w_3_58 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 58 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 0, 3, 7, by norm_num, ⟨18, by norm_num⟩⟩
private theorem w_3_59 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 59 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 5, 5, 3, by norm_num, ⟨155, by norm_num⟩⟩
private theorem w_3_60 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 60 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨1, 5, 5, 3, by norm_num, ⟨155, by norm_num⟩⟩
private theorem w_3_61 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 61 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 0, 5, 6, by norm_num, ⟨30, by norm_num⟩⟩
private theorem w_3_62 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 62 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 7, 3, 2, by norm_num, ⟨143, by norm_num⟩⟩
private theorem w_3_63 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 63 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨1, 7, 3, 2, by norm_num, ⟨143, by norm_num⟩⟩
private theorem w_3_64 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 64 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 0, 0, 8, by norm_num, ⟨0, by norm_num⟩⟩
private theorem w_3_65 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 65 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 0, 1, 8, by norm_num, ⟨6, by norm_num⟩⟩
private theorem w_3_66 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 66 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 1, 1, 8, by norm_num, ⟨31, by norm_num⟩⟩
private theorem w_3_67 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 67 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 3, 3, 7, by norm_num, ⟨93, by norm_num⟩⟩
private theorem w_3_68 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 68 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 0, 2, 8, by norm_num, ⟨12, by norm_num⟩⟩
private theorem w_3_69 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 69 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 2, 1, 8, by norm_num, ⟨44, by norm_num⟩⟩
private theorem w_3_70 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 70 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 6, 3, 5, by norm_num, ⟨132, by norm_num⟩⟩
private theorem w_3_71 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 71 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨1, 6, 3, 5, by norm_num, ⟨132, by norm_num⟩⟩
private theorem w_3_72 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 72 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 0, 6, 6, by norm_num, ⟨36, by norm_num⟩⟩
private theorem w_3_73 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 73 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 0, 3, 8, by norm_num, ⟨18, by norm_num⟩⟩
private theorem w_3_74 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 74 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 0, 5, 7, by norm_num, ⟨30, by norm_num⟩⟩
private theorem w_3_75 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 75 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 5, 5, 5, by norm_num, ⟨155, by norm_num⟩⟩
private theorem w_3_76 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 76 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 6, 6, 2, by norm_num, ⟨186, by norm_num⟩⟩
private theorem w_3_77 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 77 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨1, 6, 6, 2, by norm_num, ⟨186, by norm_num⟩⟩
private theorem w_3_78 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 78 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 2, 5, 7, by norm_num, ⟨100, by norm_num⟩⟩
private theorem w_3_79 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 79 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨1, 2, 5, 7, by norm_num, ⟨100, by norm_num⟩⟩
private theorem w_3_80 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 80 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 0, 4, 8, by norm_num, ⟨24, by norm_num⟩⟩
private theorem w_3_81 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 81 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 0, 0, 9, by norm_num, ⟨0, by norm_num⟩⟩
private theorem w_3_82 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 82 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 0, 1, 9, by norm_num, ⟨6, by norm_num⟩⟩
private theorem w_3_83 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 83 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 1, 1, 9, by norm_num, ⟨31, by norm_num⟩⟩
private theorem w_3_84 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 84 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 4, 2, 8, by norm_num, ⟨88, by norm_num⟩⟩
private theorem w_3_85 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 85 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 0, 2, 9, by norm_num, ⟨12, by norm_num⟩⟩
private theorem w_3_86 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 86 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 2, 1, 9, by norm_num, ⟨44, by norm_num⟩⟩
private theorem w_3_87 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 87 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨1, 2, 1, 9, by norm_num, ⟨44, by norm_num⟩⟩
private theorem w_3_88 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 88 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 6, 6, 4, by norm_num, ⟨186, by norm_num⟩⟩
private theorem w_3_89 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 89 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 0, 5, 8, by norm_num, ⟨30, by norm_num⟩⟩
private theorem w_3_90 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 90 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 0, 3, 9, by norm_num, ⟨18, by norm_num⟩⟩
private theorem w_3_91 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 91 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨1, 0, 3, 9, by norm_num, ⟨18, by norm_num⟩⟩
private theorem w_3_92 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 92 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨2, 6, 6, 2, by norm_num, ⟨186, by norm_num⟩⟩
private theorem w_3_93 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 93 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 2, 5, 8, by norm_num, ⟨100, by norm_num⟩⟩
private theorem w_3_94 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 94 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 6, 3, 7, by norm_num, ⟨132, by norm_num⟩⟩
private theorem w_3_95 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 95 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨1, 6, 3, 7, by norm_num, ⟨132, by norm_num⟩⟩
private theorem w_3_96 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 96 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 4, 4, 8, by norm_num, ⟨124, by norm_num⟩⟩
private theorem w_3_97 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 97 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 0, 4, 9, by norm_num, ⟨24, by norm_num⟩⟩
private theorem w_3_98 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 98 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 0, 7, 7, by norm_num, ⟨42, by norm_num⟩⟩
private theorem w_3_99 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 99 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 3, 3, 9, by norm_num, ⟨93, by norm_num⟩⟩
private theorem w_3_100 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 100 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 0, 0, 10, by norm_num, ⟨0, by norm_num⟩⟩
private theorem w_3_101 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 101 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 0, 1, 10, by norm_num, ⟨6, by norm_num⟩⟩
private theorem w_3_102 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 102 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 1, 1, 10, by norm_num, ⟨31, by norm_num⟩⟩
private theorem w_3_103 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 103 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨1, 1, 1, 10, by norm_num, ⟨31, by norm_num⟩⟩
private theorem w_3_104 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 104 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 0, 2, 10, by norm_num, ⟨12, by norm_num⟩⟩
private theorem w_3_105 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 105 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 2, 1, 10, by norm_num, ⟨44, by norm_num⟩⟩
private theorem w_3_106 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 106 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 0, 5, 9, by norm_num, ⟨30, by norm_num⟩⟩
private theorem w_3_107 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 107 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 7, 3, 7, by norm_num, ⟨143, by norm_num⟩⟩
private theorem w_3_108 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 108 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 2, 2, 10, by norm_num, ⟨62, by norm_num⟩⟩
private theorem w_3_109 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 109 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 0, 3, 10, by norm_num, ⟨18, by norm_num⟩⟩
private theorem w_3_110 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 110 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 2, 5, 9, by norm_num, ⟨100, by norm_num⟩⟩
private theorem w_3_111 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 111 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨1, 2, 5, 9, by norm_num, ⟨100, by norm_num⟩⟩
private theorem w_3_112 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 112 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨2, 4, 4, 8, by norm_num, ⟨124, by norm_num⟩⟩
private theorem w_3_113 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 113 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 0, 7, 8, by norm_num, ⟨42, by norm_num⟩⟩
private theorem w_3_114 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 114 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 5, 5, 8, by norm_num, ⟨155, by norm_num⟩⟩
private theorem w_3_115 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 115 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨1, 5, 5, 8, by norm_num, ⟨155, by norm_num⟩⟩
private theorem w_3_116 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 116 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 0, 4, 10, by norm_num, ⟨24, by norm_num⟩⟩
private theorem w_3_117 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 117 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 0, 6, 9, by norm_num, ⟨36, by norm_num⟩⟩
private theorem w_3_118 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 118 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 3, 3, 10, by norm_num, ⟨93, by norm_num⟩⟩
private theorem w_3_119 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 119 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨1, 3, 3, 10, by norm_num, ⟨93, by norm_num⟩⟩
private theorem w_3_120 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 120 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 4, 2, 10, by norm_num, ⟨88, by norm_num⟩⟩
private theorem w_3_121 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 121 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 0, 0, 11, by norm_num, ⟨0, by norm_num⟩⟩
private theorem w_3_122 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 122 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 0, 1, 11, by norm_num, ⟨6, by norm_num⟩⟩
private theorem w_3_123 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 123 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 1, 1, 11, by norm_num, ⟨31, by norm_num⟩⟩
private theorem w_3_124 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 124 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨1, 1, 1, 11, by norm_num, ⟨31, by norm_num⟩⟩
private theorem w_3_125 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 125 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 0, 2, 11, by norm_num, ⟨12, by norm_num⟩⟩
private theorem w_3_126 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 126 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 2, 1, 11, by norm_num, ⟨44, by norm_num⟩⟩
private theorem w_3_127 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 127 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨1, 2, 1, 11, by norm_num, ⟨44, by norm_num⟩⟩
private theorem w_3_128 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 128 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 0, 8, 8, by norm_num, ⟨48, by norm_num⟩⟩
private theorem w_3_129 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 129 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 2, 2, 11, by norm_num, ⟨62, by norm_num⟩⟩
private theorem w_3_130 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 130 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 0, 3, 11, by norm_num, ⟨18, by norm_num⟩⟩
private theorem w_3_131 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 131 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 5, 5, 9, by norm_num, ⟨155, by norm_num⟩⟩
private theorem w_3_132 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 132 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 4, 4, 10, by norm_num, ⟨124, by norm_num⟩⟩
private theorem w_3_133 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 133 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨1, 4, 4, 10, by norm_num, ⟨124, by norm_num⟩⟩
private theorem w_3_134 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 134 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 7, 7, 6, by norm_num, ⟨217, by norm_num⟩⟩
private theorem w_3_135 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 135 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨1, 7, 7, 6, by norm_num, ⟨217, by norm_num⟩⟩
private theorem w_3_136 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 136 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 0, 6, 10, by norm_num, ⟨36, by norm_num⟩⟩
private theorem w_3_137 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 137 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 0, 4, 11, by norm_num, ⟨24, by norm_num⟩⟩
private theorem w_3_138 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 138 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨1, 0, 4, 11, by norm_num, ⟨24, by norm_num⟩⟩
private theorem w_3_139 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 139 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 3, 3, 11, by norm_num, ⟨93, by norm_num⟩⟩
private theorem w_3_140 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 140 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨1, 3, 3, 11, by norm_num, ⟨93, by norm_num⟩⟩
private theorem w_3_141 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 141 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 4, 2, 11, by norm_num, ⟨88, by norm_num⟩⟩
private theorem w_3_142 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 142 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨1, 4, 2, 11, by norm_num, ⟨88, by norm_num⟩⟩
private theorem w_3_143 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 143 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨3, 7, 3, 2, by norm_num, ⟨143, by norm_num⟩⟩
private theorem w_3_144 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 144 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 0, 0, 12, by norm_num, ⟨0, by norm_num⟩⟩
private theorem w_3_145 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 145 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 0, 1, 12, by norm_num, ⟨6, by norm_num⟩⟩
private theorem w_3_146 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 146 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 0, 5, 11, by norm_num, ⟨30, by norm_num⟩⟩
private theorem w_3_147 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 147 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 7, 7, 7, by norm_num, ⟨217, by norm_num⟩⟩
private theorem w_3_148 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 148 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 0, 2, 12, by norm_num, ⟨12, by norm_num⟩⟩
private theorem w_3_149 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 149 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 0, 7, 10, by norm_num, ⟨42, by norm_num⟩⟩
private theorem w_3_150 : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 150 ∧ IsSquare (25 * y ^ 2 + 900 * y * z + 36 * z ^ 2) :=
  ⟨0, 2, 5, 11, by norm_num, ⟨100, by norm_num⟩⟩
private theorem exists_0 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 0 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_0
  · exact w_1_0
  · exact w_2_0
  · exact w_3_0
private theorem exists_1 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 1 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_1
  · exact w_1_1
  · exact w_2_1
  · exact w_3_1
private theorem exists_2 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 2 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_2
  · exact w_1_2
  · exact w_2_2
  · exact w_3_2
private theorem exists_3 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 3 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_3
  · exact w_1_3
  · exact w_2_3
  · exact w_3_3
private theorem exists_4 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 4 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_4
  · exact w_1_4
  · exact w_2_4
  · exact w_3_4
private theorem exists_5 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 5 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_5
  · exact w_1_5
  · exact w_2_5
  · exact w_3_5
private theorem exists_6 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 6 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_6
  · exact w_1_6
  · exact w_2_6
  · exact w_3_6
private theorem exists_7 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 7 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_7
  · exact w_1_7
  · exact w_2_7
  · exact w_3_7
private theorem exists_8 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 8 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_8
  · exact w_1_8
  · exact w_2_8
  · exact w_3_8
private theorem exists_9 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 9 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_9
  · exact w_1_9
  · exact w_2_9
  · exact w_3_9
private theorem exists_10 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 10 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_10
  · exact w_1_10
  · exact w_2_10
  · exact w_3_10
private theorem exists_11 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 11 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_11
  · exact w_1_11
  · exact w_2_11
  · exact w_3_11
private theorem exists_12 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 12 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_12
  · exact w_1_12
  · exact w_2_12
  · exact w_3_12
private theorem exists_13 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 13 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_13
  · exact w_1_13
  · exact w_2_13
  · exact w_3_13
private theorem exists_14 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 14 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_14
  · exact w_1_14
  · exact w_2_14
  · exact w_3_14
private theorem exists_15 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 15 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_15
  · exact w_1_15
  · exact w_2_15
  · exact w_3_15
private theorem exists_16 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 16 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_16
  · exact w_1_16
  · exact w_2_16
  · exact w_3_16
private theorem exists_17 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 17 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_17
  · exact w_1_17
  · exact w_2_17
  · exact w_3_17
private theorem exists_18 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 18 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_18
  · exact w_1_18
  · exact w_2_18
  · exact w_3_18
private theorem exists_19 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 19 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_19
  · exact w_1_19
  · exact w_2_19
  · exact w_3_19
private theorem exists_20 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 20 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_20
  · exact w_1_20
  · exact w_2_20
  · exact w_3_20
private theorem exists_21 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 21 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_21
  · exact w_1_21
  · exact w_2_21
  · exact w_3_21
private theorem exists_22 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 22 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_22
  · exact w_1_22
  · exact w_2_22
  · exact w_3_22
private theorem exists_23 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 23 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_23
  · exact w_1_23
  · exact w_2_23
  · exact w_3_23
private theorem exists_24 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 24 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_24
  · exact w_1_24
  · exact w_2_24
  · exact w_3_24
private theorem exists_25 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 25 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_25
  · exact w_1_25
  · exact w_2_25
  · exact w_3_25
private theorem exists_26 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 26 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_26
  · exact w_1_26
  · exact w_2_26
  · exact w_3_26
private theorem exists_27 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 27 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_27
  · exact w_1_27
  · exact w_2_27
  · exact w_3_27
private theorem exists_28 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 28 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_28
  · exact w_1_28
  · exact w_2_28
  · exact w_3_28
private theorem exists_29 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 29 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_29
  · exact w_1_29
  · exact w_2_29
  · exact w_3_29
private theorem exists_30 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 30 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_30
  · exact w_1_30
  · exact w_2_30
  · exact w_3_30
private theorem exists_31 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 31 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_31
  · exact w_1_31
  · exact w_2_31
  · exact w_3_31
private theorem exists_32 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 32 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_32
  · exact w_1_32
  · exact w_2_32
  · exact w_3_32
private theorem exists_33 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 33 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_33
  · exact w_1_33
  · exact w_2_33
  · exact w_3_33
private theorem exists_34 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 34 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_34
  · exact w_1_34
  · exact w_2_34
  · exact w_3_34
private theorem exists_35 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 35 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_35
  · exact w_1_35
  · exact w_2_35
  · exact w_3_35
private theorem exists_36 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 36 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_36
  · exact w_1_36
  · exact w_2_36
  · exact w_3_36
private theorem exists_37 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 37 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_37
  · exact w_1_37
  · exact w_2_37
  · exact w_3_37
private theorem exists_38 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 38 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_38
  · exact w_1_38
  · exact w_2_38
  · exact w_3_38
private theorem exists_39 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 39 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_39
  · exact w_1_39
  · exact w_2_39
  · exact w_3_39
private theorem exists_40 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 40 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_40
  · exact w_1_40
  · exact w_2_40
  · exact w_3_40
private theorem exists_41 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 41 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_41
  · exact w_1_41
  · exact w_2_41
  · exact w_3_41
private theorem exists_42 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 42 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_42
  · exact w_1_42
  · exact w_2_42
  · exact w_3_42
private theorem exists_43 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 43 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_43
  · exact w_1_43
  · exact w_2_43
  · exact w_3_43
private theorem exists_44 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 44 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_44
  · exact w_1_44
  · exact w_2_44
  · exact w_3_44
private theorem exists_45 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 45 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_45
  · exact w_1_45
  · exact w_2_45
  · exact w_3_45
private theorem exists_46 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 46 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_46
  · exact w_1_46
  · exact w_2_46
  · exact w_3_46
private theorem exists_47 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 47 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_47
  · exact w_1_47
  · exact w_2_47
  · exact w_3_47
private theorem exists_48 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 48 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_48
  · exact w_1_48
  · exact w_2_48
  · exact w_3_48
private theorem exists_49 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 49 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_49
  · exact w_1_49
  · exact w_2_49
  · exact w_3_49
private theorem exists_50 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 50 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_50
  · exact w_1_50
  · exact w_2_50
  · exact w_3_50
private theorem exists_51 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 51 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_51
  · exact w_1_51
  · exact w_2_51
  · exact w_3_51
private theorem exists_52 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 52 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_52
  · exact w_1_52
  · exact w_2_52
  · exact w_3_52
private theorem exists_53 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 53 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_53
  · exact w_1_53
  · exact w_2_53
  · exact w_3_53
private theorem exists_54 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 54 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_54
  · exact w_1_54
  · exact w_2_54
  · exact w_3_54
private theorem exists_55 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 55 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_55
  · exact w_1_55
  · exact w_2_55
  · exact w_3_55
private theorem exists_56 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 56 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_56
  · exact w_1_56
  · exact w_2_56
  · exact w_3_56
private theorem exists_57 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 57 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_57
  · exact w_1_57
  · exact w_2_57
  · exact w_3_57
private theorem exists_58 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 58 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_58
  · exact w_1_58
  · exact w_2_58
  · exact w_3_58
private theorem exists_59 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 59 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_59
  · exact w_1_59
  · exact w_2_59
  · exact w_3_59
private theorem exists_60 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 60 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_60
  · exact w_1_60
  · exact w_2_60
  · exact w_3_60
private theorem exists_61 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 61 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_61
  · exact w_1_61
  · exact w_2_61
  · exact w_3_61
private theorem exists_62 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 62 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_62
  · exact w_1_62
  · exact w_2_62
  · exact w_3_62
private theorem exists_63 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 63 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_63
  · exact w_1_63
  · exact w_2_63
  · exact w_3_63
private theorem exists_64 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 64 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_64
  · exact w_1_64
  · exact w_2_64
  · exact w_3_64
private theorem exists_65 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 65 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_65
  · exact w_1_65
  · exact w_2_65
  · exact w_3_65
private theorem exists_66 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 66 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_66
  · exact w_1_66
  · exact w_2_66
  · exact w_3_66
private theorem exists_67 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 67 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_67
  · exact w_1_67
  · exact w_2_67
  · exact w_3_67
private theorem exists_68 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 68 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_68
  · exact w_1_68
  · exact w_2_68
  · exact w_3_68
private theorem exists_69 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 69 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_69
  · exact w_1_69
  · exact w_2_69
  · exact w_3_69
private theorem exists_70 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 70 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_70
  · exact w_1_70
  · exact w_2_70
  · exact w_3_70
private theorem exists_71 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 71 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_71
  · exact w_1_71
  · exact w_2_71
  · exact w_3_71
private theorem exists_72 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 72 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_72
  · exact w_1_72
  · exact w_2_72
  · exact w_3_72
private theorem exists_73 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 73 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_73
  · exact w_1_73
  · exact w_2_73
  · exact w_3_73
private theorem exists_74 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 74 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_74
  · exact w_1_74
  · exact w_2_74
  · exact w_3_74
private theorem exists_75 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 75 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_75
  · exact w_1_75
  · exact w_2_75
  · exact w_3_75
private theorem exists_76 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 76 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_76
  · exact w_1_76
  · exact w_2_76
  · exact w_3_76
private theorem exists_77 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 77 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_77
  · exact w_1_77
  · exact w_2_77
  · exact w_3_77
private theorem exists_78 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 78 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_78
  · exact w_1_78
  · exact w_2_78
  · exact w_3_78
private theorem exists_79 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 79 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_79
  · exact w_1_79
  · exact w_2_79
  · exact w_3_79
private theorem exists_80 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 80 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_80
  · exact w_1_80
  · exact w_2_80
  · exact w_3_80
private theorem exists_81 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 81 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_81
  · exact w_1_81
  · exact w_2_81
  · exact w_3_81
private theorem exists_82 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 82 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_82
  · exact w_1_82
  · exact w_2_82
  · exact w_3_82
private theorem exists_83 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 83 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_83
  · exact w_1_83
  · exact w_2_83
  · exact w_3_83
private theorem exists_84 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 84 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_84
  · exact w_1_84
  · exact w_2_84
  · exact w_3_84
private theorem exists_85 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 85 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_85
  · exact w_1_85
  · exact w_2_85
  · exact w_3_85
private theorem exists_86 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 86 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_86
  · exact w_1_86
  · exact w_2_86
  · exact w_3_86
private theorem exists_87 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 87 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_87
  · exact w_1_87
  · exact w_2_87
  · exact w_3_87
private theorem exists_88 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 88 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_88
  · exact w_1_88
  · exact w_2_88
  · exact w_3_88
private theorem exists_89 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 89 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_89
  · exact w_1_89
  · exact w_2_89
  · exact w_3_89
private theorem exists_90 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 90 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_90
  · exact w_1_90
  · exact w_2_90
  · exact w_3_90
private theorem exists_91 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 91 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_91
  · exact w_1_91
  · exact w_2_91
  · exact w_3_91
private theorem exists_92 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 92 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_92
  · exact w_1_92
  · exact w_2_92
  · exact w_3_92
private theorem exists_93 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 93 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_93
  · exact w_1_93
  · exact w_2_93
  · exact w_3_93
private theorem exists_94 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 94 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_94
  · exact w_1_94
  · exact w_2_94
  · exact w_3_94
private theorem exists_95 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 95 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_95
  · exact w_1_95
  · exact w_2_95
  · exact w_3_95
private theorem exists_96 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 96 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_96
  · exact w_1_96
  · exact w_2_96
  · exact w_3_96
private theorem exists_97 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 97 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_97
  · exact w_1_97
  · exact w_2_97
  · exact w_3_97
private theorem exists_98 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 98 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_98
  · exact w_1_98
  · exact w_2_98
  · exact w_3_98
private theorem exists_99 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 99 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_99
  · exact w_1_99
  · exact w_2_99
  · exact w_3_99
private theorem exists_100 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 100 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_100
  · exact w_1_100
  · exact w_2_100
  · exact w_3_100
private theorem exists_101 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 101 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_101
  · exact w_1_101
  · exact w_2_101
  · exact w_3_101
private theorem exists_102 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 102 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_102
  · exact w_1_102
  · exact w_2_102
  · exact w_3_102
private theorem exists_103 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 103 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_103
  · exact w_1_103
  · exact w_2_103
  · exact w_3_103
private theorem exists_104 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 104 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_104
  · exact w_1_104
  · exact w_2_104
  · exact w_3_104
private theorem exists_105 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 105 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_105
  · exact w_1_105
  · exact w_2_105
  · exact w_3_105
private theorem exists_106 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 106 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_106
  · exact w_1_106
  · exact w_2_106
  · exact w_3_106
private theorem exists_107 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 107 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_107
  · exact w_1_107
  · exact w_2_107
  · exact w_3_107
private theorem exists_108 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 108 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_108
  · exact w_1_108
  · exact w_2_108
  · exact w_3_108
private theorem exists_109 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 109 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_109
  · exact w_1_109
  · exact w_2_109
  · exact w_3_109
private theorem exists_110 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 110 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_110
  · exact w_1_110
  · exact w_2_110
  · exact w_3_110
private theorem exists_111 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 111 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_111
  · exact w_1_111
  · exact w_2_111
  · exact w_3_111
private theorem exists_112 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 112 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_112
  · exact w_1_112
  · exact w_2_112
  · exact w_3_112
private theorem exists_113 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 113 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_113
  · exact w_1_113
  · exact w_2_113
  · exact w_3_113
private theorem exists_114 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 114 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_114
  · exact w_1_114
  · exact w_2_114
  · exact w_3_114
private theorem exists_115 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 115 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_115
  · exact w_1_115
  · exact w_2_115
  · exact w_3_115
private theorem exists_116 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 116 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_116
  · exact w_1_116
  · exact w_2_116
  · exact w_3_116
private theorem exists_117 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 117 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_117
  · exact w_1_117
  · exact w_2_117
  · exact w_3_117
private theorem exists_118 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 118 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_118
  · exact w_1_118
  · exact w_2_118
  · exact w_3_118
private theorem exists_119 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 119 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_119
  · exact w_1_119
  · exact w_2_119
  · exact w_3_119
private theorem exists_120 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 120 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_120
  · exact w_1_120
  · exact w_2_120
  · exact w_3_120
private theorem exists_121 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 121 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_121
  · exact w_1_121
  · exact w_2_121
  · exact w_3_121
private theorem exists_122 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 122 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_122
  · exact w_1_122
  · exact w_2_122
  · exact w_3_122
private theorem exists_123 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 123 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_123
  · exact w_1_123
  · exact w_2_123
  · exact w_3_123
private theorem exists_124 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 124 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_124
  · exact w_1_124
  · exact w_2_124
  · exact w_3_124
private theorem exists_125 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 125 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_125
  · exact w_1_125
  · exact w_2_125
  · exact w_3_125
private theorem exists_126 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 126 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_126
  · exact w_1_126
  · exact w_2_126
  · exact w_3_126
private theorem exists_127 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 127 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_127
  · exact w_1_127
  · exact w_2_127
  · exact w_3_127
private theorem exists_128 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 128 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_128
  · exact w_1_128
  · exact w_2_128
  · exact w_3_128
private theorem exists_129 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 129 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_129
  · exact w_1_129
  · exact w_2_129
  · exact w_3_129
private theorem exists_130 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 130 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_130
  · exact w_1_130
  · exact w_2_130
  · exact w_3_130
private theorem exists_131 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 131 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_131
  · exact w_1_131
  · exact w_2_131
  · exact w_3_131
private theorem exists_132 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 132 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_132
  · exact w_1_132
  · exact w_2_132
  · exact w_3_132
private theorem exists_133 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 133 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_133
  · exact w_1_133
  · exact w_2_133
  · exact w_3_133
private theorem exists_134 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 134 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_134
  · exact w_1_134
  · exact w_2_134
  · exact w_3_134
private theorem exists_135 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 135 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_135
  · exact w_1_135
  · exact w_2_135
  · exact w_3_135
private theorem exists_136 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 136 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_136
  · exact w_1_136
  · exact w_2_136
  · exact w_3_136
private theorem exists_137 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 137 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_137
  · exact w_1_137
  · exact w_2_137
  · exact w_3_137
private theorem exists_138 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 138 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_138
  · exact w_1_138
  · exact w_2_138
  · exact w_3_138
private theorem exists_139 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 139 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_139
  · exact w_1_139
  · exact w_2_139
  · exact w_3_139
private theorem exists_140 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 140 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_140
  · exact w_1_140
  · exact w_2_140
  · exact w_3_140
private theorem exists_141 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 141 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_141
  · exact w_1_141
  · exact w_2_141
  · exact w_3_141
private theorem exists_142 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 142 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_142
  · exact w_1_142
  · exact w_2_142
  · exact w_3_142
private theorem exists_143 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 143 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_143
  · exact w_1_143
  · exact w_2_143
  · exact w_3_143
private theorem exists_144 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 144 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_144
  · exact w_1_144
  · exact w_2_144
  · exact w_3_144
private theorem exists_145 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 145 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_145
  · exact w_1_145
  · exact w_2_145
  · exact w_3_145
private theorem exists_146 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 146 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_146
  · exact w_1_146
  · exact w_2_146
  · exact w_3_146
private theorem exists_147 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 147 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_147
  · exact w_1_147
  · exact w_2_147
  · exact w_3_147
private theorem exists_148 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 148 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_148
  · exact w_1_148
  · exact w_2_148
  · exact w_3_148
private theorem exists_149 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 149 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_149
  · exact w_1_149
  · exact w_2_149
  · exact w_3_149
private theorem exists_150 (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) : ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 150 ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact w_0_150
  · exact w_1_150
  · exact w_2_150
  · exact w_3_150
private theorem exists_block_0_19 (n : ℕ) (hlo : 0 ≤ n) (hhi : n ≤ 19) (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) :
    ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  interval_cases n
  · exact exists_0 a b c hf
  · exact exists_1 a b c hf
  · exact exists_2 a b c hf
  · exact exists_3 a b c hf
  · exact exists_4 a b c hf
  · exact exists_5 a b c hf
  · exact exists_6 a b c hf
  · exact exists_7 a b c hf
  · exact exists_8 a b c hf
  · exact exists_9 a b c hf
  · exact exists_10 a b c hf
  · exact exists_11 a b c hf
  · exact exists_12 a b c hf
  · exact exists_13 a b c hf
  · exact exists_14 a b c hf
  · exact exists_15 a b c hf
  · exact exists_16 a b c hf
  · exact exists_17 a b c hf
  · exact exists_18 a b c hf
  · exact exists_19 a b c hf
private theorem exists_block_20_39 (n : ℕ) (hlo : 20 ≤ n) (hhi : n ≤ 39) (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) :
    ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  interval_cases n
  · exact exists_20 a b c hf
  · exact exists_21 a b c hf
  · exact exists_22 a b c hf
  · exact exists_23 a b c hf
  · exact exists_24 a b c hf
  · exact exists_25 a b c hf
  · exact exists_26 a b c hf
  · exact exists_27 a b c hf
  · exact exists_28 a b c hf
  · exact exists_29 a b c hf
  · exact exists_30 a b c hf
  · exact exists_31 a b c hf
  · exact exists_32 a b c hf
  · exact exists_33 a b c hf
  · exact exists_34 a b c hf
  · exact exists_35 a b c hf
  · exact exists_36 a b c hf
  · exact exists_37 a b c hf
  · exact exists_38 a b c hf
  · exact exists_39 a b c hf
private theorem exists_block_40_59 (n : ℕ) (hlo : 40 ≤ n) (hhi : n ≤ 59) (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) :
    ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  interval_cases n
  · exact exists_40 a b c hf
  · exact exists_41 a b c hf
  · exact exists_42 a b c hf
  · exact exists_43 a b c hf
  · exact exists_44 a b c hf
  · exact exists_45 a b c hf
  · exact exists_46 a b c hf
  · exact exists_47 a b c hf
  · exact exists_48 a b c hf
  · exact exists_49 a b c hf
  · exact exists_50 a b c hf
  · exact exists_51 a b c hf
  · exact exists_52 a b c hf
  · exact exists_53 a b c hf
  · exact exists_54 a b c hf
  · exact exists_55 a b c hf
  · exact exists_56 a b c hf
  · exact exists_57 a b c hf
  · exact exists_58 a b c hf
  · exact exists_59 a b c hf
private theorem exists_block_60_79 (n : ℕ) (hlo : 60 ≤ n) (hhi : n ≤ 79) (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) :
    ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  interval_cases n
  · exact exists_60 a b c hf
  · exact exists_61 a b c hf
  · exact exists_62 a b c hf
  · exact exists_63 a b c hf
  · exact exists_64 a b c hf
  · exact exists_65 a b c hf
  · exact exists_66 a b c hf
  · exact exists_67 a b c hf
  · exact exists_68 a b c hf
  · exact exists_69 a b c hf
  · exact exists_70 a b c hf
  · exact exists_71 a b c hf
  · exact exists_72 a b c hf
  · exact exists_73 a b c hf
  · exact exists_74 a b c hf
  · exact exists_75 a b c hf
  · exact exists_76 a b c hf
  · exact exists_77 a b c hf
  · exact exists_78 a b c hf
  · exact exists_79 a b c hf
private theorem exists_block_80_99 (n : ℕ) (hlo : 80 ≤ n) (hhi : n ≤ 99) (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) :
    ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  interval_cases n
  · exact exists_80 a b c hf
  · exact exists_81 a b c hf
  · exact exists_82 a b c hf
  · exact exists_83 a b c hf
  · exact exists_84 a b c hf
  · exact exists_85 a b c hf
  · exact exists_86 a b c hf
  · exact exists_87 a b c hf
  · exact exists_88 a b c hf
  · exact exists_89 a b c hf
  · exact exists_90 a b c hf
  · exact exists_91 a b c hf
  · exact exists_92 a b c hf
  · exact exists_93 a b c hf
  · exact exists_94 a b c hf
  · exact exists_95 a b c hf
  · exact exists_96 a b c hf
  · exact exists_97 a b c hf
  · exact exists_98 a b c hf
  · exact exists_99 a b c hf
private theorem exists_block_100_119 (n : ℕ) (hlo : 100 ≤ n) (hhi : n ≤ 119) (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) :
    ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  interval_cases n
  · exact exists_100 a b c hf
  · exact exists_101 a b c hf
  · exact exists_102 a b c hf
  · exact exists_103 a b c hf
  · exact exists_104 a b c hf
  · exact exists_105 a b c hf
  · exact exists_106 a b c hf
  · exact exists_107 a b c hf
  · exact exists_108 a b c hf
  · exact exists_109 a b c hf
  · exact exists_110 a b c hf
  · exact exists_111 a b c hf
  · exact exists_112 a b c hf
  · exact exists_113 a b c hf
  · exact exists_114 a b c hf
  · exact exists_115 a b c hf
  · exact exists_116 a b c hf
  · exact exists_117 a b c hf
  · exact exists_118 a b c hf
  · exact exists_119 a b c hf
private theorem exists_block_120_139 (n : ℕ) (hlo : 120 ≤ n) (hhi : n ≤ 139) (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) :
    ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  interval_cases n
  · exact exists_120 a b c hf
  · exact exists_121 a b c hf
  · exact exists_122 a b c hf
  · exact exists_123 a b c hf
  · exact exists_124 a b c hf
  · exact exists_125 a b c hf
  · exact exists_126 a b c hf
  · exact exists_127 a b c hf
  · exact exists_128 a b c hf
  · exact exists_129 a b c hf
  · exact exists_130 a b c hf
  · exact exists_131 a b c hf
  · exact exists_132 a b c hf
  · exact exists_133 a b c hf
  · exact exists_134 a b c hf
  · exact exists_135 a b c hf
  · exact exists_136 a b c hf
  · exact exists_137 a b c hf
  · exact exists_138 a b c hf
  · exact exists_139 a b c hf
private theorem exists_block_140_150 (n : ℕ) (hlo : 140 ≤ n) (hhi : n ≤ 150) (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) :
    ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  interval_cases n
  · exact exists_140 a b c hf
  · exact exists_141 a b c hf
  · exact exists_142 a b c hf
  · exact exists_143 a b c hf
  · exact exists_144 a b c hf
  · exact exists_145 a b c hf
  · exact exists_146 a b c hf
  · exact exists_147 a b c hf
  · exact exists_148 a b c hf
  · exact exists_149 a b c hf
  · exact exists_150 a b c hf

private theorem exists_of_range (n : ℕ) (hlo : 0 ≤ n) (hN : n ≤ 150) (a b c : ℕ) (hf : (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ))) :
    ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2) := by
  rcases Nat.lt_or_ge n 20 with h20 | h20
  · exact exists_block_0_19 n hlo (Nat.lt_succ_iff.mp h20) a b c hf
  rcases Nat.lt_or_ge n 40 with h40 | h40
  · exact exists_block_20_39 n h20 (Nat.lt_succ_iff.mp h40) a b c hf
  rcases Nat.lt_or_ge n 60 with h60 | h60
  · exact exists_block_40_59 n h40 (Nat.lt_succ_iff.mp h60) a b c hf
  rcases Nat.lt_or_ge n 80 with h80 | h80
  · exact exists_block_60_79 n h60 (Nat.lt_succ_iff.mp h80) a b c hf
  rcases Nat.lt_or_ge n 100 with h100 | h100
  · exact exists_block_80_99 n h80 (Nat.lt_succ_iff.mp h100) a b c hf
  rcases Nat.lt_or_ge n 120 with h120 | h120
  · exact exists_block_100_119 n h100 (Nat.lt_succ_iff.mp h120) a b c hf
  rcases Nat.lt_or_ge n 140 with h140 | h140
  · exact exists_block_120_139 n h120 (Nat.lt_succ_iff.mp h140) a b c hf
  exact exists_block_140_150 n h140 hN a b c hf

def H1 : Prop :=
  ∀ a b c : ℕ, (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ)) → ∀ n : ℕ, n ≤ 150 → ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2)

def H2 : Prop :=
  ∀ a b c : ℕ, (a, b, c) ∈ ({(1, 484, 44), (1, 666, 9), (16, 1336, 169), (25, 900, 36)} : Finset (ℕ × ℕ × ℕ)) → ∀ n : ℕ, 150 < n → ∃ x y z w : ℕ, x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧ IsSquare (a * y ^ 2 + b * y * z + c * z ^ 2)

theorem H1_holds : H1 := by
  intro a b c hf n hN
  exact exists_of_range n (Nat.zero_le n) hN a b c hf

theorem main : H1 → H2 → OMA.R_oeis_a282545_R1.H2 := by
  intro h1 h2 a b c hf n
  rcases Nat.lt_or_ge 150 n with h | h
  · exact h2 a b c hf n h
  · exact h1 a b c hf n h

end OMA.R_oeis_a282545_R1_H2_R1
