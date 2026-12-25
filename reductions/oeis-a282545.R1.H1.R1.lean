import OMAReductions.R_oeis_a282545_R1
import Mathlib

/-
  Every n with 0 < n ≤ 150 satisfies the leftover claim H1 of oeis-a282545.R1, by explicit witnesses.
  The leftover is every n > 150.
-/

namespace OMA.R_oeis_a282545_R1_H1_R1

private theorem exists_1 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 1 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨0, 1, 0, 0, by norm_num, by norm_num, ⟨1, by norm_num⟩⟩
private theorem exists_2 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 2 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨0, 1, 0, 1, by norm_num, by norm_num, ⟨1, by norm_num⟩⟩
private theorem exists_3 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 3 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨0, 1, 1, 1, by norm_num, by norm_num, ⟨33, by norm_num⟩⟩
private theorem exists_4 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 4 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨1, 1, 1, 1, by norm_num, by norm_num, ⟨33, by norm_num⟩⟩
private theorem exists_5 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 5 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨0, 1, 0, 2, by norm_num, by norm_num, ⟨1, by norm_num⟩⟩
private theorem exists_6 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 6 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨0, 1, 1, 2, by norm_num, by norm_num, ⟨33, by norm_num⟩⟩
private theorem exists_7 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 7 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨1, 1, 1, 2, by norm_num, by norm_num, ⟨33, by norm_num⟩⟩
private theorem exists_8 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 8 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨0, 2, 0, 2, by norm_num, by norm_num, ⟨2, by norm_num⟩⟩
private theorem exists_9 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 9 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨0, 2, 1, 2, by norm_num, by norm_num, ⟨46, by norm_num⟩⟩
private theorem exists_10 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 10 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨0, 1, 0, 3, by norm_num, by norm_num, ⟨1, by norm_num⟩⟩
private theorem exists_11 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 11 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨0, 1, 1, 3, by norm_num, by norm_num, ⟨33, by norm_num⟩⟩
private theorem exists_12 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 12 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨1, 1, 1, 3, by norm_num, by norm_num, ⟨33, by norm_num⟩⟩
private theorem exists_13 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 13 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨0, 2, 0, 3, by norm_num, by norm_num, ⟨2, by norm_num⟩⟩
private theorem exists_14 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 14 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨0, 2, 1, 3, by norm_num, by norm_num, ⟨46, by norm_num⟩⟩
private theorem exists_15 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 15 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨1, 2, 1, 3, by norm_num, by norm_num, ⟨46, by norm_num⟩⟩
private theorem exists_16 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 16 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨0, 4, 0, 0, by norm_num, by norm_num, ⟨4, by norm_num⟩⟩
private theorem exists_17 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 17 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨0, 1, 0, 4, by norm_num, by norm_num, ⟨1, by norm_num⟩⟩
private theorem exists_18 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 18 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨0, 1, 1, 4, by norm_num, by norm_num, ⟨33, by norm_num⟩⟩
private theorem exists_19 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 19 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨1, 1, 1, 4, by norm_num, by norm_num, ⟨33, by norm_num⟩⟩
private theorem exists_20 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 20 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨0, 2, 0, 4, by norm_num, by norm_num, ⟨2, by norm_num⟩⟩
private theorem exists_21 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 21 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨2, 1, 0, 2, by norm_num, by norm_num, ⟨1, by norm_num⟩⟩
private theorem exists_22 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 22 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨2, 1, 1, 2, by norm_num, by norm_num, ⟨33, by norm_num⟩⟩
private theorem exists_23 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 23 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨1, 2, 3, 3, by norm_num, by norm_num, ⟨82, by norm_num⟩⟩
private theorem exists_24 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 24 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨0, 2, 2, 4, by norm_num, by norm_num, ⟨66, by norm_num⟩⟩
private theorem exists_25 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 25 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨1, 2, 2, 4, by norm_num, by norm_num, ⟨66, by norm_num⟩⟩
private theorem exists_26 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 26 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨0, 1, 0, 5, by norm_num, by norm_num, ⟨1, by norm_num⟩⟩
private theorem exists_27 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 27 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨0, 1, 1, 5, by norm_num, by norm_num, ⟨33, by norm_num⟩⟩
private theorem exists_28 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 28 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨1, 1, 1, 5, by norm_num, by norm_num, ⟨33, by norm_num⟩⟩
private theorem exists_29 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 29 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨0, 2, 0, 5, by norm_num, by norm_num, ⟨2, by norm_num⟩⟩
private theorem exists_30 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 30 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨0, 2, 1, 5, by norm_num, by norm_num, ⟨46, by norm_num⟩⟩
private theorem exists_31 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 31 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨1, 2, 1, 5, by norm_num, by norm_num, ⟨46, by norm_num⟩⟩
private theorem exists_32 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 32 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨0, 4, 0, 4, by norm_num, by norm_num, ⟨4, by norm_num⟩⟩
private theorem exists_33 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 33 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨2, 1, 0, 4, by norm_num, by norm_num, ⟨1, by norm_num⟩⟩
private theorem exists_34 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 34 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨2, 1, 1, 4, by norm_num, by norm_num, ⟨33, by norm_num⟩⟩
private theorem exists_35 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 35 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨1, 3, 0, 5, by norm_num, by norm_num, ⟨3, by norm_num⟩⟩
private theorem exists_36 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 36 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨2, 2, 0, 4, by norm_num, by norm_num, ⟨2, by norm_num⟩⟩
private theorem exists_37 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 37 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨0, 1, 0, 6, by norm_num, by norm_num, ⟨1, by norm_num⟩⟩
private theorem exists_38 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 38 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨0, 1, 1, 6, by norm_num, by norm_num, ⟨33, by norm_num⟩⟩
private theorem exists_39 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 39 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨1, 1, 1, 6, by norm_num, by norm_num, ⟨33, by norm_num⟩⟩
private theorem exists_40 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 40 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨0, 2, 0, 6, by norm_num, by norm_num, ⟨2, by norm_num⟩⟩
private theorem exists_41 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 41 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨0, 2, 1, 6, by norm_num, by norm_num, ⟨46, by norm_num⟩⟩
private theorem exists_42 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 42 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨2, 1, 0, 5, by norm_num, by norm_num, ⟨1, by norm_num⟩⟩
private theorem exists_43 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 43 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨2, 1, 1, 5, by norm_num, by norm_num, ⟨33, by norm_num⟩⟩
private theorem exists_44 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 44 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨0, 2, 2, 6, by norm_num, by norm_num, ⟨66, by norm_num⟩⟩
private theorem exists_45 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 45 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨1, 2, 2, 6, by norm_num, by norm_num, ⟨66, by norm_num⟩⟩
private theorem exists_46 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 46 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨2, 2, 1, 5, by norm_num, by norm_num, ⟨46, by norm_num⟩⟩
private theorem exists_47 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 47 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨1, 6, 3, 1, by norm_num, by norm_num, ⟨138, by norm_num⟩⟩
private theorem exists_48 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 48 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨0, 4, 4, 4, by norm_num, by norm_num, ⟨132, by norm_num⟩⟩
private theorem exists_49 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 49 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨0, 2, 3, 6, by norm_num, by norm_num, ⟨82, by norm_num⟩⟩
private theorem exists_50 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 50 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨0, 1, 0, 7, by norm_num, by norm_num, ⟨1, by norm_num⟩⟩
private theorem exists_51 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 51 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨0, 1, 1, 7, by norm_num, by norm_num, ⟨33, by norm_num⟩⟩
private theorem exists_52 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 52 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨1, 1, 1, 7, by norm_num, by norm_num, ⟨33, by norm_num⟩⟩
private theorem exists_53 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 53 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨2, 1, 0, 6, by norm_num, by norm_num, ⟨1, by norm_num⟩⟩
private theorem exists_54 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 54 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨2, 1, 1, 6, by norm_num, by norm_num, ⟨33, by norm_num⟩⟩
private theorem exists_55 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 55 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨1, 2, 1, 7, by norm_num, by norm_num, ⟨46, by norm_num⟩⟩
private theorem exists_56 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 56 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨2, 2, 0, 6, by norm_num, by norm_num, ⟨2, by norm_num⟩⟩
private theorem exists_57 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 57 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨0, 2, 2, 7, by norm_num, by norm_num, ⟨66, by norm_num⟩⟩
private theorem exists_58 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 58 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨1, 2, 2, 7, by norm_num, by norm_num, ⟨66, by norm_num⟩⟩
private theorem exists_59 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 59 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨0, 3, 7, 1, by norm_num, by norm_num, ⟨157, by norm_num⟩⟩
private theorem exists_60 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 60 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨2, 2, 2, 6, by norm_num, by norm_num, ⟨66, by norm_num⟩⟩
private theorem exists_61 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 61 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨2, 3, 0, 6, by norm_num, by norm_num, ⟨3, by norm_num⟩⟩
private theorem exists_62 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 62 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨0, 2, 3, 7, by norm_num, by norm_num, ⟨82, by norm_num⟩⟩
private theorem exists_63 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 63 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨1, 2, 3, 7, by norm_num, by norm_num, ⟨82, by norm_num⟩⟩
private theorem exists_64 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 64 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨2, 4, 4, 4, by norm_num, by norm_num, ⟨132, by norm_num⟩⟩
private theorem exists_65 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 65 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨0, 1, 0, 8, by norm_num, by norm_num, ⟨1, by norm_num⟩⟩
private theorem exists_66 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 66 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨0, 1, 1, 8, by norm_num, by norm_num, ⟨33, by norm_num⟩⟩
private theorem exists_67 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 67 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨1, 1, 1, 8, by norm_num, by norm_num, ⟨33, by norm_num⟩⟩
private theorem exists_68 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 68 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨0, 2, 0, 8, by norm_num, by norm_num, ⟨2, by norm_num⟩⟩
private theorem exists_69 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 69 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨0, 2, 1, 8, by norm_num, by norm_num, ⟨46, by norm_num⟩⟩
private theorem exists_70 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 70 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨1, 2, 1, 8, by norm_num, by norm_num, ⟨46, by norm_num⟩⟩
private theorem exists_71 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 71 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨1, 6, 3, 5, by norm_num, by norm_num, ⟨138, by norm_num⟩⟩
private theorem exists_72 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 72 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨0, 2, 2, 8, by norm_num, by norm_num, ⟨66, by norm_num⟩⟩
private theorem exists_73 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 73 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨1, 2, 2, 8, by norm_num, by norm_num, ⟨66, by norm_num⟩⟩
private theorem exists_74 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 74 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨0, 3, 7, 4, by norm_num, by norm_num, ⟨157, by norm_num⟩⟩
private theorem exists_75 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 75 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨1, 3, 7, 4, by norm_num, by norm_num, ⟨157, by norm_num⟩⟩
private theorem exists_76 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 76 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨1, 5, 5, 5, by norm_num, by norm_num, ⟨165, by norm_num⟩⟩
private theorem exists_77 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 77 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨0, 2, 3, 8, by norm_num, by norm_num, ⟨82, by norm_num⟩⟩
private theorem exists_78 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 78 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨1, 2, 3, 8, by norm_num, by norm_num, ⟨82, by norm_num⟩⟩
private theorem exists_79 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 79 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨1, 7, 2, 5, by norm_num, by norm_num, ⟨121, by norm_num⟩⟩
private theorem exists_80 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 80 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨0, 4, 0, 8, by norm_num, by norm_num, ⟨4, by norm_num⟩⟩
private theorem exists_81 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 81 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨2, 1, 0, 8, by norm_num, by norm_num, ⟨1, by norm_num⟩⟩
private theorem exists_82 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 82 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨0, 1, 0, 9, by norm_num, by norm_num, ⟨1, by norm_num⟩⟩
private theorem exists_83 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 83 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨0, 1, 1, 9, by norm_num, by norm_num, ⟨33, by norm_num⟩⟩
private theorem exists_84 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 84 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨1, 1, 1, 9, by norm_num, by norm_num, ⟨33, by norm_num⟩⟩
private theorem exists_85 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 85 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨0, 2, 0, 9, by norm_num, by norm_num, ⟨2, by norm_num⟩⟩
private theorem exists_86 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 86 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨3, 1, 0, 2, by norm_num, by norm_num, ⟨1, by norm_num⟩⟩
private theorem exists_87 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 87 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨3, 1, 1, 2, by norm_num, by norm_num, ⟨33, by norm_num⟩⟩
private theorem exists_88 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 88 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨2, 2, 2, 8, by norm_num, by norm_num, ⟨66, by norm_num⟩⟩
private theorem exists_89 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 89 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨0, 2, 2, 9, by norm_num, by norm_num, ⟨66, by norm_num⟩⟩
private theorem exists_90 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 90 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨1, 2, 2, 9, by norm_num, by norm_num, ⟨66, by norm_num⟩⟩
private theorem exists_91 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 91 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨3, 1, 0, 3, by norm_num, by norm_num, ⟨1, by norm_num⟩⟩
private theorem exists_92 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 92 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨3, 1, 1, 3, by norm_num, by norm_num, ⟨33, by norm_num⟩⟩
private theorem exists_93 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 93 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨2, 2, 3, 8, by norm_num, by norm_num, ⟨82, by norm_num⟩⟩
private theorem exists_94 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 94 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨0, 2, 3, 9, by norm_num, by norm_num, ⟨82, by norm_num⟩⟩
private theorem exists_95 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 95 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨1, 2, 3, 9, by norm_num, by norm_num, ⟨82, by norm_num⟩⟩
private theorem exists_96 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 96 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨0, 4, 4, 8, by norm_num, by norm_num, ⟨132, by norm_num⟩⟩
private theorem exists_97 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 97 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨0, 4, 0, 9, by norm_num, by norm_num, ⟨4, by norm_num⟩⟩
private theorem exists_98 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 98 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨2, 1, 0, 9, by norm_num, by norm_num, ⟨1, by norm_num⟩⟩
private theorem exists_99 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 99 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨2, 1, 1, 9, by norm_num, by norm_num, ⟨33, by norm_num⟩⟩
private theorem exists_100 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 100 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨1, 3, 3, 9, by norm_num, by norm_num, ⟨99, by norm_num⟩⟩
private theorem exists_101 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 101 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨0, 1, 0, 10, by norm_num, by norm_num, ⟨1, by norm_num⟩⟩
private theorem exists_102 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 102 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨0, 1, 1, 10, by norm_num, by norm_num, ⟨33, by norm_num⟩⟩
private theorem exists_103 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 103 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨1, 1, 1, 10, by norm_num, by norm_num, ⟨33, by norm_num⟩⟩
private theorem exists_104 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 104 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨0, 2, 0, 10, by norm_num, by norm_num, ⟨2, by norm_num⟩⟩
private theorem exists_105 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 105 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨0, 1, 10, 2, by norm_num, by norm_num, ⟨129, by norm_num⟩⟩
private theorem exists_106 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 106 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨1, 1, 10, 2, by norm_num, by norm_num, ⟨129, by norm_num⟩⟩
private theorem exists_107 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 107 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨3, 1, 0, 5, by norm_num, by norm_num, ⟨1, by norm_num⟩⟩
private theorem exists_108 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 108 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨3, 1, 1, 5, by norm_num, by norm_num, ⟨33, by norm_num⟩⟩
private theorem exists_109 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 109 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨1, 2, 2, 10, by norm_num, by norm_num, ⟨66, by norm_num⟩⟩
private theorem exists_110 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 110 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨0, 1, 10, 3, by norm_num, by norm_num, ⟨129, by norm_num⟩⟩
private theorem exists_111 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 111 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨1, 1, 10, 3, by norm_num, by norm_num, ⟨129, by norm_num⟩⟩
private theorem exists_112 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 112 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨2, 4, 4, 8, by norm_num, by norm_num, ⟨132, by norm_num⟩⟩
private theorem exists_113 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 113 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨0, 2, 3, 10, by norm_num, by norm_num, ⟨82, by norm_num⟩⟩
private theorem exists_114 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 114 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨1, 2, 3, 10, by norm_num, by norm_num, ⟨82, by norm_num⟩⟩
private theorem exists_115 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 115 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨2, 3, 3, 9, by norm_num, by norm_num, ⟨99, by norm_num⟩⟩
private theorem exists_116 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 116 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨0, 4, 0, 10, by norm_num, by norm_num, ⟨4, by norm_num⟩⟩
private theorem exists_117 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 117 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨0, 1, 10, 4, by norm_num, by norm_num, ⟨129, by norm_num⟩⟩
private theorem exists_118 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 118 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨1, 1, 10, 4, by norm_num, by norm_num, ⟨129, by norm_num⟩⟩
private theorem exists_119 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 119 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨3, 1, 1, 6, by norm_num, by norm_num, ⟨33, by norm_num⟩⟩
private theorem exists_120 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 120 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨2, 2, 0, 10, by norm_num, by norm_num, ⟨2, by norm_num⟩⟩
private theorem exists_121 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 121 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨2, 1, 10, 2, by norm_num, by norm_num, ⟨129, by norm_num⟩⟩
private theorem exists_122 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 122 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨0, 1, 0, 11, by norm_num, by norm_num, ⟨1, by norm_num⟩⟩
private theorem exists_123 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 123 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨0, 1, 1, 11, by norm_num, by norm_num, ⟨33, by norm_num⟩⟩
private theorem exists_124 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 124 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨1, 1, 1, 11, by norm_num, by norm_num, ⟨33, by norm_num⟩⟩
private theorem exists_125 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 125 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨0, 2, 0, 11, by norm_num, by norm_num, ⟨2, by norm_num⟩⟩
private theorem exists_126 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 126 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨0, 1, 10, 5, by norm_num, by norm_num, ⟨129, by norm_num⟩⟩
private theorem exists_127 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 127 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨1, 1, 10, 5, by norm_num, by norm_num, ⟨129, by norm_num⟩⟩
private theorem exists_128 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 128 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨0, 8, 0, 8, by norm_num, by norm_num, ⟨8, by norm_num⟩⟩
private theorem exists_129 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 129 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨0, 2, 2, 11, by norm_num, by norm_num, ⟨66, by norm_num⟩⟩
private theorem exists_130 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 130 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨1, 2, 2, 11, by norm_num, by norm_num, ⟨66, by norm_num⟩⟩
private theorem exists_131 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 131 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨3, 1, 0, 7, by norm_num, by norm_num, ⟨1, by norm_num⟩⟩
private theorem exists_132 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 132 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨3, 1, 1, 7, by norm_num, by norm_num, ⟨33, by norm_num⟩⟩
private theorem exists_133 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 133 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨2, 1, 10, 4, by norm_num, by norm_num, ⟨129, by norm_num⟩⟩
private theorem exists_134 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 134 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨0, 2, 3, 11, by norm_num, by norm_num, ⟨82, by norm_num⟩⟩
private theorem exists_135 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 135 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨1, 2, 3, 11, by norm_num, by norm_num, ⟨82, by norm_num⟩⟩
private theorem exists_136 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 136 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨2, 4, 2, 10, by norm_num, by norm_num, ⟨92, by norm_num⟩⟩
private theorem exists_137 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 137 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨0, 1, 10, 6, by norm_num, by norm_num, ⟨129, by norm_num⟩⟩
private theorem exists_138 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 138 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨1, 1, 10, 6, by norm_num, by norm_num, ⟨129, by norm_num⟩⟩
private theorem exists_139 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 139 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨2, 1, 1, 11, by norm_num, by norm_num, ⟨33, by norm_num⟩⟩
private theorem exists_140 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 140 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨1, 3, 3, 11, by norm_num, by norm_num, ⟨99, by norm_num⟩⟩
private theorem exists_141 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 141 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨0, 2, 11, 4, by norm_num, by norm_num, ⟨174, by norm_num⟩⟩
private theorem exists_142 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 142 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨2, 1, 10, 5, by norm_num, by norm_num, ⟨129, by norm_num⟩⟩
private theorem exists_143 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 143 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨3, 2, 3, 7, by norm_num, by norm_num, ⟨82, by norm_num⟩⟩
private theorem exists_144 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 144 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨0, 8, 4, 8, by norm_num, by norm_num, ⟨184, by norm_num⟩⟩
private theorem exists_145 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 145 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨0, 1, 0, 12, by norm_num, by norm_num, ⟨1, by norm_num⟩⟩
private theorem exists_146 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 146 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨0, 1, 1, 12, by norm_num, by norm_num, ⟨33, by norm_num⟩⟩
private theorem exists_147 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 147 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨1, 1, 1, 12, by norm_num, by norm_num, ⟨33, by norm_num⟩⟩
private theorem exists_148 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 148 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨0, 2, 0, 12, by norm_num, by norm_num, ⟨2, by norm_num⟩⟩
private theorem exists_149 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 149 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨0, 2, 1, 12, by norm_num, by norm_num, ⟨46, by norm_num⟩⟩
private theorem exists_150 :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 150 ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) :=
  ⟨0, 1, 10, 7, by norm_num, by norm_num, ⟨129, by norm_num⟩⟩
private theorem exists_block_1_20 (n : ℕ) (hlo : 1 ≤ n) (hhi : n ≤ 20) :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) := by
  interval_cases n
  · exact exists_1
  · exact exists_2
  · exact exists_3
  · exact exists_4
  · exact exists_5
  · exact exists_6
  · exact exists_7
  · exact exists_8
  · exact exists_9
  · exact exists_10
  · exact exists_11
  · exact exists_12
  · exact exists_13
  · exact exists_14
  · exact exists_15
  · exact exists_16
  · exact exists_17
  · exact exists_18
  · exact exists_19
  · exact exists_20
private theorem exists_block_21_40 (n : ℕ) (hlo : 21 ≤ n) (hhi : n ≤ 40) :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) := by
  interval_cases n
  · exact exists_21
  · exact exists_22
  · exact exists_23
  · exact exists_24
  · exact exists_25
  · exact exists_26
  · exact exists_27
  · exact exists_28
  · exact exists_29
  · exact exists_30
  · exact exists_31
  · exact exists_32
  · exact exists_33
  · exact exists_34
  · exact exists_35
  · exact exists_36
  · exact exists_37
  · exact exists_38
  · exact exists_39
  · exact exists_40
private theorem exists_block_41_60 (n : ℕ) (hlo : 41 ≤ n) (hhi : n ≤ 60) :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) := by
  interval_cases n
  · exact exists_41
  · exact exists_42
  · exact exists_43
  · exact exists_44
  · exact exists_45
  · exact exists_46
  · exact exists_47
  · exact exists_48
  · exact exists_49
  · exact exists_50
  · exact exists_51
  · exact exists_52
  · exact exists_53
  · exact exists_54
  · exact exists_55
  · exact exists_56
  · exact exists_57
  · exact exists_58
  · exact exists_59
  · exact exists_60
private theorem exists_block_61_80 (n : ℕ) (hlo : 61 ≤ n) (hhi : n ≤ 80) :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) := by
  interval_cases n
  · exact exists_61
  · exact exists_62
  · exact exists_63
  · exact exists_64
  · exact exists_65
  · exact exists_66
  · exact exists_67
  · exact exists_68
  · exact exists_69
  · exact exists_70
  · exact exists_71
  · exact exists_72
  · exact exists_73
  · exact exists_74
  · exact exists_75
  · exact exists_76
  · exact exists_77
  · exact exists_78
  · exact exists_79
  · exact exists_80
private theorem exists_block_81_100 (n : ℕ) (hlo : 81 ≤ n) (hhi : n ≤ 100) :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) := by
  interval_cases n
  · exact exists_81
  · exact exists_82
  · exact exists_83
  · exact exists_84
  · exact exists_85
  · exact exists_86
  · exact exists_87
  · exact exists_88
  · exact exists_89
  · exact exists_90
  · exact exists_91
  · exact exists_92
  · exact exists_93
  · exact exists_94
  · exact exists_95
  · exact exists_96
  · exact exists_97
  · exact exists_98
  · exact exists_99
  · exact exists_100
private theorem exists_block_101_120 (n : ℕ) (hlo : 101 ≤ n) (hhi : n ≤ 120) :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) := by
  interval_cases n
  · exact exists_101
  · exact exists_102
  · exact exists_103
  · exact exists_104
  · exact exists_105
  · exact exists_106
  · exact exists_107
  · exact exists_108
  · exact exists_109
  · exact exists_110
  · exact exists_111
  · exact exists_112
  · exact exists_113
  · exact exists_114
  · exact exists_115
  · exact exists_116
  · exact exists_117
  · exact exists_118
  · exact exists_119
  · exact exists_120
private theorem exists_block_121_140 (n : ℕ) (hlo : 121 ≤ n) (hhi : n ≤ 140) :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) := by
  interval_cases n
  · exact exists_121
  · exact exists_122
  · exact exists_123
  · exact exists_124
  · exact exists_125
  · exact exists_126
  · exact exists_127
  · exact exists_128
  · exact exists_129
  · exact exists_130
  · exact exists_131
  · exact exists_132
  · exact exists_133
  · exact exists_134
  · exact exists_135
  · exact exists_136
  · exact exists_137
  · exact exists_138
  · exact exists_139
  · exact exists_140
private theorem exists_block_141_150 (n : ℕ) (hlo : 141 ≤ n) (hhi : n ≤ 150) :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) := by
  interval_cases n
  · exact exists_141
  · exact exists_142
  · exact exists_143
  · exact exists_144
  · exact exists_145
  · exact exists_146
  · exact exists_147
  · exact exists_148
  · exact exists_149
  · exact exists_150

private theorem exists_of_range (n : ℕ) (hn : 0 < n) (hN : n ≤ 150) :
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z) := by
  rcases Nat.lt_or_ge n 21 with h21 | h21
  · exact exists_block_1_20 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h21)
  rcases Nat.lt_or_ge n 41 with h41 | h41
  · exact exists_block_21_40 n h21 (Nat.lt_succ_iff.mp h41)
  rcases Nat.lt_or_ge n 61 with h61 | h61
  · exact exists_block_41_60 n h41 (Nat.lt_succ_iff.mp h61)
  rcases Nat.lt_or_ge n 81 with h81 | h81
  · exact exists_block_61_80 n h61 (Nat.lt_succ_iff.mp h81)
  rcases Nat.lt_or_ge n 101 with h101 | h101
  · exact exists_block_81_100 n h81 (Nat.lt_succ_iff.mp h101)
  rcases Nat.lt_or_ge n 121 with h121 | h121
  · exact exists_block_101_120 n h101 (Nat.lt_succ_iff.mp h121)
  rcases Nat.lt_or_ge n 141 with h141 | h141
  · exact exists_block_121_140 n h121 (Nat.lt_succ_iff.mp h141)
  exact exists_block_141_150 n h141 hN

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 150 →
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z)

def H2 : Prop :=
  ∀ n : ℕ, 150 < n →
    ∃ x y z w : ℕ, 0 < y ∧ x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧ IsSquare (y ^ 2 + 64 * z ^ 2 + 1024 * y * z)

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a282545_R1.H1 := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 150 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a282545_R1_H1_R1
