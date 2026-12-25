import OMAReductions.R_oeis_a282495_R2
import Mathlib

/-
  Every n with 0 < n ≤ 120 satisfies the leftover claim H2 of oeis-a282495.R2, by explicit witnesses.
  The leftover is every n > 120.
-/

namespace OMA.R_oeis_a282495_R2_H2_R1

private theorem exists_1 (_h0 : 0 < 1) (hc : Even 1) :
    ∃ x y z w : ℕ, 0 < w ∧ 1 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  absurd hc (by decide)
private theorem exists_2 (_h0 : 0 < 2) (hc : Even 2) :
    ∃ x y z w : ℕ, 0 < w ∧ 2 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  ⟨0, 1, 0, 1, by norm_num, by norm_num, ⟨1, by norm_num⟩⟩
private theorem exists_3 (_h0 : 0 < 3) (hc : Even 3) :
    ∃ x y z w : ℕ, 0 < w ∧ 3 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  absurd hc (by decide)
private theorem exists_4 (_h0 : 0 < 4) (hc : Even 4) :
    ∃ x y z w : ℕ, 0 < w ∧ 4 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  ⟨1, 1, 1, 1, by norm_num, by norm_num, ⟨17, by norm_num⟩⟩
private theorem exists_5 (_h0 : 0 < 5) (hc : Even 5) :
    ∃ x y z w : ℕ, 0 < w ∧ 5 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  absurd hc (by decide)
private theorem exists_6 (_h0 : 0 < 6) (hc : Even 6) :
    ∃ x y z w : ℕ, 0 < w ∧ 6 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  ⟨1, 2, 0, 1, by norm_num, by norm_num, ⟨2, by norm_num⟩⟩
private theorem exists_7 (_h0 : 0 < 7) (hc : Even 7) :
    ∃ x y z w : ℕ, 0 < w ∧ 7 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  absurd hc (by decide)
private theorem exists_8 (_h0 : 0 < 8) (hc : Even 8) :
    ∃ x y z w : ℕ, 0 < w ∧ 8 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  ⟨0, 2, 0, 2, by norm_num, by norm_num, ⟨2, by norm_num⟩⟩
private theorem exists_9 (_h0 : 0 < 9) (hc : Even 9) :
    ∃ x y z w : ℕ, 0 < w ∧ 9 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  absurd hc (by decide)
private theorem exists_10 (_h0 : 0 < 10) (hc : Even 10) :
    ∃ x y z w : ℕ, 0 < w ∧ 10 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  ⟨0, 3, 0, 1, by norm_num, by norm_num, ⟨3, by norm_num⟩⟩
private theorem exists_11 (_h0 : 0 < 11) (hc : Even 11) :
    ∃ x y z w : ℕ, 0 < w ∧ 11 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  absurd hc (by decide)
private theorem exists_12 (_h0 : 0 < 12) (hc : Even 12) :
    ∃ x y z w : ℕ, 0 < w ∧ 12 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  ⟨1, 1, 3, 1, by norm_num, by norm_num, ⟨35, by norm_num⟩⟩
private theorem exists_13 (_h0 : 0 < 13) (hc : Even 13) :
    ∃ x y z w : ℕ, 0 < w ∧ 13 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  absurd hc (by decide)
private theorem exists_14 (_h0 : 0 < 14) (hc : Even 14) :
    ∃ x y z w : ℕ, 0 < w ∧ 14 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  ⟨0, 1, 3, 2, by norm_num, by norm_num, ⟨35, by norm_num⟩⟩
private theorem exists_15 (_h0 : 0 < 15) (hc : Even 15) :
    ∃ x y z w : ℕ, 0 < w ∧ 15 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  absurd hc (by decide)
private theorem exists_16 (_h0 : 0 < 16) (hc : Even 16) :
    ∃ x y z w : ℕ, 0 < w ∧ 16 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  ⟨0, 0, 0, 4, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
private theorem exists_17 (_h0 : 0 < 17) (hc : Even 17) :
    ∃ x y z w : ℕ, 0 < w ∧ 17 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  absurd hc (by decide)
private theorem exists_18 (_h0 : 0 < 18) (hc : Even 18) :
    ∃ x y z w : ℕ, 0 < w ∧ 18 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  ⟨1, 4, 0, 1, by norm_num, by norm_num, ⟨4, by norm_num⟩⟩
private theorem exists_19 (_h0 : 0 < 19) (hc : Even 19) :
    ∃ x y z w : ℕ, 0 < w ∧ 19 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  absurd hc (by decide)
private theorem exists_20 (_h0 : 0 < 20) (hc : Even 20) :
    ∃ x y z w : ℕ, 0 < w ∧ 20 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  ⟨1, 3, 3, 1, by norm_num, by norm_num, ⟨51, by norm_num⟩⟩
private theorem exists_21 (_h0 : 0 < 21) (hc : Even 21) :
    ∃ x y z w : ℕ, 0 < w ∧ 21 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  absurd hc (by decide)
private theorem exists_22 (_h0 : 0 < 22) (hc : Even 22) :
    ∃ x y z w : ℕ, 0 < w ∧ 22 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  ⟨0, 3, 3, 2, by norm_num, by norm_num, ⟨51, by norm_num⟩⟩
private theorem exists_23 (_h0 : 0 < 23) (hc : Even 23) :
    ∃ x y z w : ℕ, 0 < w ∧ 23 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  absurd hc (by decide)
private theorem exists_24 (_h0 : 0 < 24) (hc : Even 24) :
    ∃ x y z w : ℕ, 0 < w ∧ 24 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  ⟨2, 2, 0, 2, by norm_num, by norm_num, ⟨2, by norm_num⟩⟩
private theorem exists_25 (_h0 : 0 < 25) (hc : Even 25) :
    ∃ x y z w : ℕ, 0 < w ∧ 25 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  absurd hc (by decide)
private theorem exists_26 (_h0 : 0 < 26) (hc : Even 26) :
    ∃ x y z w : ℕ, 0 < w ∧ 26 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  ⟨0, 5, 0, 1, by norm_num, by norm_num, ⟨5, by norm_num⟩⟩
private theorem exists_27 (_h0 : 0 < 27) (hc : Even 27) :
    ∃ x y z w : ℕ, 0 < w ∧ 27 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  absurd hc (by decide)
private theorem exists_28 (_h0 : 0 < 28) (hc : Even 28) :
    ∃ x y z w : ℕ, 0 < w ∧ 28 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  ⟨1, 5, 1, 1, by norm_num, by norm_num, ⟨35, by norm_num⟩⟩
private theorem exists_29 (_h0 : 0 < 29) (hc : Even 29) :
    ∃ x y z w : ℕ, 0 < w ∧ 29 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  absurd hc (by decide)
private theorem exists_30 (_h0 : 0 < 30) (hc : Even 30) :
    ∃ x y z w : ℕ, 0 < w ∧ 30 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  ⟨0, 5, 1, 2, by norm_num, by norm_num, ⟨35, by norm_num⟩⟩
private theorem exists_31 (_h0 : 0 < 31) (hc : Even 31) :
    ∃ x y z w : ℕ, 0 < w ∧ 31 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  absurd hc (by decide)
private theorem exists_32 (_h0 : 0 < 32) (hc : Even 32) :
    ∃ x y z w : ℕ, 0 < w ∧ 32 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  ⟨0, 4, 0, 4, by norm_num, by norm_num, ⟨4, by norm_num⟩⟩
private theorem exists_33 (_h0 : 0 < 33) (hc : Even 33) :
    ∃ x y z w : ℕ, 0 < w ∧ 33 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  absurd hc (by decide)
private theorem exists_34 (_h0 : 0 < 34) (hc : Even 34) :
    ∃ x y z w : ℕ, 0 < w ∧ 34 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  ⟨1, 4, 4, 1, by norm_num, by norm_num, ⟨68, by norm_num⟩⟩
private theorem exists_35 (_h0 : 0 < 35) (hc : Even 35) :
    ∃ x y z w : ℕ, 0 < w ∧ 35 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  absurd hc (by decide)
private theorem exists_36 (_h0 : 0 < 36) (hc : Even 36) :
    ∃ x y z w : ℕ, 0 < w ∧ 36 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  ⟨0, 4, 4, 2, by norm_num, by norm_num, ⟨68, by norm_num⟩⟩
private theorem exists_37 (_h0 : 0 < 37) (hc : Even 37) :
    ∃ x y z w : ℕ, 0 < w ∧ 37 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  absurd hc (by decide)
private theorem exists_38 (_h0 : 0 < 38) (hc : Even 38) :
    ∃ x y z w : ℕ, 0 < w ∧ 38 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  ⟨1, 6, 0, 1, by norm_num, by norm_num, ⟨6, by norm_num⟩⟩
private theorem exists_39 (_h0 : 0 < 39) (hc : Even 39) :
    ∃ x y z w : ℕ, 0 < w ∧ 39 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  absurd hc (by decide)
private theorem exists_40 (_h0 : 0 < 40) (hc : Even 40) :
    ∃ x y z w : ℕ, 0 < w ∧ 40 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  ⟨0, 6, 0, 2, by norm_num, by norm_num, ⟨6, by norm_num⟩⟩
private theorem exists_41 (_h0 : 0 < 41) (hc : Even 41) :
    ∃ x y z w : ℕ, 0 < w ∧ 41 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  absurd hc (by decide)
private theorem exists_42 (_h0 : 0 < 42) (hc : Even 42) :
    ∃ x y z w : ℕ, 0 < w ∧ 42 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  ⟨1, 2, 6, 1, by norm_num, by norm_num, ⟨70, by norm_num⟩⟩
private theorem exists_43 (_h0 : 0 < 43) (hc : Even 43) :
    ∃ x y z w : ℕ, 0 < w ∧ 43 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  absurd hc (by decide)
private theorem exists_44 (_h0 : 0 < 44) (hc : Even 44) :
    ∃ x y z w : ℕ, 0 < w ∧ 44 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  ⟨0, 2, 6, 2, by norm_num, by norm_num, ⟨70, by norm_num⟩⟩
private theorem exists_45 (_h0 : 0 < 45) (hc : Even 45) :
    ∃ x y z w : ℕ, 0 < w ∧ 45 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  absurd hc (by decide)
private theorem exists_46 (_h0 : 0 < 46) (hc : Even 46) :
    ∃ x y z w : ℕ, 0 < w ∧ 46 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  ⟨2, 5, 1, 2, by norm_num, by norm_num, ⟨35, by norm_num⟩⟩
private theorem exists_47 (_h0 : 0 < 47) (hc : Even 47) :
    ∃ x y z w : ℕ, 0 < w ∧ 47 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  absurd hc (by decide)
private theorem exists_48 (_h0 : 0 < 48) (hc : Even 48) :
    ∃ x y z w : ℕ, 0 < w ∧ 48 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  ⟨0, 4, 4, 4, by norm_num, by norm_num, ⟨68, by norm_num⟩⟩
private theorem exists_49 (_h0 : 0 < 49) (hc : Even 49) :
    ∃ x y z w : ℕ, 0 < w ∧ 49 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  absurd hc (by decide)
private theorem exists_50 (_h0 : 0 < 50) (hc : Even 50) :
    ∃ x y z w : ℕ, 0 < w ∧ 50 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  ⟨0, 7, 0, 1, by norm_num, by norm_num, ⟨7, by norm_num⟩⟩
private theorem exists_51 (_h0 : 0 < 51) (hc : Even 51) :
    ∃ x y z w : ℕ, 0 < w ∧ 51 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  absurd hc (by decide)
private theorem exists_52 (_h0 : 0 < 52) (hc : Even 52) :
    ∃ x y z w : ℕ, 0 < w ∧ 52 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  ⟨1, 5, 5, 1, by norm_num, by norm_num, ⟨85, by norm_num⟩⟩
private theorem exists_53 (_h0 : 0 < 53) (hc : Even 53) :
    ∃ x y z w : ℕ, 0 < w ∧ 53 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  absurd hc (by decide)
private theorem exists_54 (_h0 : 0 < 54) (hc : Even 54) :
    ∃ x y z w : ℕ, 0 < w ∧ 54 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  ⟨0, 7, 2, 1, by norm_num, by norm_num, ⟨59, by norm_num⟩⟩
private theorem exists_55 (_h0 : 0 < 55) (hc : Even 55) :
    ∃ x y z w : ℕ, 0 < w ∧ 55 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  absurd hc (by decide)
private theorem exists_56 (_h0 : 0 < 56) (hc : Even 56) :
    ∃ x y z w : ℕ, 0 < w ∧ 56 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  ⟨2, 6, 0, 2, by norm_num, by norm_num, ⟨6, by norm_num⟩⟩
private theorem exists_57 (_h0 : 0 < 57) (hc : Even 57) :
    ∃ x y z w : ℕ, 0 < w ∧ 57 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  absurd hc (by decide)
private theorem exists_58 (_h0 : 0 < 58) (hc : Even 58) :
    ∃ x y z w : ℕ, 0 < w ∧ 58 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  ⟨1, 7, 2, 2, by norm_num, by norm_num, ⟨59, by norm_num⟩⟩
private theorem exists_59 (_h0 : 0 < 59) (hc : Even 59) :
    ∃ x y z w : ℕ, 0 < w ∧ 59 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  absurd hc (by decide)
private theorem exists_60 (_h0 : 0 < 60) (hc : Even 60) :
    ∃ x y z w : ℕ, 0 < w ∧ 60 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  ⟨2, 2, 6, 2, by norm_num, by norm_num, ⟨70, by norm_num⟩⟩
private theorem exists_61 (_h0 : 0 < 61) (hc : Even 61) :
    ∃ x y z w : ℕ, 0 < w ∧ 61 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  absurd hc (by decide)
private theorem exists_62 (_h0 : 0 < 62) (hc : Even 62) :
    ∃ x y z w : ℕ, 0 < w ∧ 62 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  ⟨0, 5, 6, 1, by norm_num, by norm_num, ⟨95, by norm_num⟩⟩
private theorem exists_63 (_h0 : 0 < 63) (hc : Even 63) :
    ∃ x y z w : ℕ, 0 < w ∧ 63 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  absurd hc (by decide)
private theorem exists_64 (_h0 : 0 < 64) (hc : Even 64) :
    ∃ x y z w : ℕ, 0 < w ∧ 64 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  ⟨2, 4, 4, 4, by norm_num, by norm_num, ⟨68, by norm_num⟩⟩
private theorem exists_65 (_h0 : 0 < 65) (hc : Even 65) :
    ∃ x y z w : ℕ, 0 < w ∧ 65 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  absurd hc (by decide)
private theorem exists_66 (_h0 : 0 < 66) (hc : Even 66) :
    ∃ x y z w : ℕ, 0 < w ∧ 66 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  ⟨1, 8, 0, 1, by norm_num, by norm_num, ⟨8, by norm_num⟩⟩
private theorem exists_67 (_h0 : 0 < 67) (hc : Even 67) :
    ∃ x y z w : ℕ, 0 < w ∧ 67 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  absurd hc (by decide)
private theorem exists_68 (_h0 : 0 < 68) (hc : Even 68) :
    ∃ x y z w : ℕ, 0 < w ∧ 68 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  ⟨0, 8, 0, 2, by norm_num, by norm_num, ⟨8, by norm_num⟩⟩
private theorem exists_69 (_h0 : 0 < 69) (hc : Even 69) :
    ∃ x y z w : ℕ, 0 < w ∧ 69 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  absurd hc (by decide)
private theorem exists_70 (_h0 : 0 < 70) (hc : Even 70) :
    ∃ x y z w : ℕ, 0 < w ∧ 70 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  ⟨2, 7, 2, 1, by norm_num, by norm_num, ⟨59, by norm_num⟩⟩
private theorem exists_71 (_h0 : 0 < 71) (hc : Even 71) :
    ∃ x y z w : ℕ, 0 < w ∧ 71 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  absurd hc (by decide)
private theorem exists_72 (_h0 : 0 < 72) (hc : Even 72) :
    ∃ x y z w : ℕ, 0 < w ∧ 72 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  ⟨2, 2, 6, 4, by norm_num, by norm_num, ⟨70, by norm_num⟩⟩
private theorem exists_73 (_h0 : 0 < 73) (hc : Even 73) :
    ∃ x y z w : ℕ, 0 < w ∧ 73 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  absurd hc (by decide)
private theorem exists_74 (_h0 : 0 < 74) (hc : Even 74) :
    ∃ x y z w : ℕ, 0 < w ∧ 74 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  ⟨1, 6, 6, 1, by norm_num, by norm_num, ⟨102, by norm_num⟩⟩
private theorem exists_75 (_h0 : 0 < 75) (hc : Even 75) :
    ∃ x y z w : ℕ, 0 < w ∧ 75 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  absurd hc (by decide)
private theorem exists_76 (_h0 : 0 < 76) (hc : Even 76) :
    ∃ x y z w : ℕ, 0 < w ∧ 76 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  ⟨0, 6, 6, 2, by norm_num, by norm_num, ⟨102, by norm_num⟩⟩
private theorem exists_77 (_h0 : 0 < 77) (hc : Even 77) :
    ∃ x y z w : ℕ, 0 < w ∧ 77 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  absurd hc (by decide)
private theorem exists_78 (_h0 : 0 < 78) (hc : Even 78) :
    ∃ x y z w : ℕ, 0 < w ∧ 78 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  ⟨2, 5, 6, 1, by norm_num, by norm_num, ⟨95, by norm_num⟩⟩
private theorem exists_79 (_h0 : 0 < 79) (hc : Even 79) :
    ∃ x y z w : ℕ, 0 < w ∧ 79 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  absurd hc (by decide)
private theorem exists_80 (_h0 : 0 < 80) (hc : Even 80) :
    ∃ x y z w : ℕ, 0 < w ∧ 80 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  ⟨0, 8, 0, 4, by norm_num, by norm_num, ⟨8, by norm_num⟩⟩
private theorem exists_81 (_h0 : 0 < 81) (hc : Even 81) :
    ∃ x y z w : ℕ, 0 < w ∧ 81 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  absurd hc (by decide)
private theorem exists_82 (_h0 : 0 < 82) (hc : Even 82) :
    ∃ x y z w : ℕ, 0 < w ∧ 82 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  ⟨0, 9, 0, 1, by norm_num, by norm_num, ⟨9, by norm_num⟩⟩
private theorem exists_83 (_h0 : 0 < 83) (hc : Even 83) :
    ∃ x y z w : ℕ, 0 < w ∧ 83 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  absurd hc (by decide)
private theorem exists_84 (_h0 : 0 < 84) (hc : Even 84) :
    ∃ x y z w : ℕ, 0 < w ∧ 84 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  ⟨3, 1, 1, 1, by norm_num, by norm_num, ⟨17, by norm_num⟩⟩
private theorem exists_85 (_h0 : 0 < 85) (hc : Even 85) :
    ∃ x y z w : ℕ, 0 < w ∧ 85 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  absurd hc (by decide)
private theorem exists_86 (_h0 : 0 < 86) (hc : Even 86) :
    ∃ x y z w : ℕ, 0 < w ∧ 86 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  ⟨3, 2, 0, 1, by norm_num, by norm_num, ⟨2, by norm_num⟩⟩
private theorem exists_87 (_h0 : 0 < 87) (hc : Even 87) :
    ∃ x y z w : ℕ, 0 < w ∧ 87 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  absurd hc (by decide)
private theorem exists_88 (_h0 : 0 < 88) (hc : Even 88) :
    ∃ x y z w : ℕ, 0 < w ∧ 88 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  ⟨0, 6, 6, 4, by norm_num, by norm_num, ⟨102, by norm_num⟩⟩
private theorem exists_89 (_h0 : 0 < 89) (hc : Even 89) :
    ∃ x y z w : ℕ, 0 < w ∧ 89 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  absurd hc (by decide)
private theorem exists_90 (_h0 : 0 < 90) (hc : Even 90) :
    ∃ x y z w : ℕ, 0 < w ∧ 90 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  ⟨3, 2, 2, 1, by norm_num, by norm_num, ⟨34, by norm_num⟩⟩
private theorem exists_91 (_h0 : 0 < 91) (hc : Even 91) :
    ∃ x y z w : ℕ, 0 < w ∧ 91 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  absurd hc (by decide)
private theorem exists_92 (_h0 : 0 < 92) (hc : Even 92) :
    ∃ x y z w : ℕ, 0 < w ∧ 92 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  ⟨1, 3, 9, 1, by norm_num, by norm_num, ⟨105, by norm_num⟩⟩
private theorem exists_93 (_h0 : 0 < 93) (hc : Even 93) :
    ∃ x y z w : ℕ, 0 < w ∧ 93 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  absurd hc (by decide)
private theorem exists_94 (_h0 : 0 < 94) (hc : Even 94) :
    ∃ x y z w : ℕ, 0 < w ∧ 94 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  ⟨0, 3, 9, 2, by norm_num, by norm_num, ⟨105, by norm_num⟩⟩
private theorem exists_95 (_h0 : 0 < 95) (hc : Even 95) :
    ∃ x y z w : ℕ, 0 < w ∧ 95 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  absurd hc (by decide)
private theorem exists_96 (_h0 : 0 < 96) (hc : Even 96) :
    ∃ x y z w : ℕ, 0 < w ∧ 96 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  ⟨2, 8, 0, 4, by norm_num, by norm_num, ⟨8, by norm_num⟩⟩
private theorem exists_97 (_h0 : 0 < 97) (hc : Even 97) :
    ∃ x y z w : ℕ, 0 < w ∧ 97 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  absurd hc (by decide)
private theorem exists_98 (_h0 : 0 < 98) (hc : Even 98) :
    ∃ x y z w : ℕ, 0 < w ∧ 98 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  ⟨2, 9, 0, 1, by norm_num, by norm_num, ⟨9, by norm_num⟩⟩
private theorem exists_99 (_h0 : 0 < 99) (hc : Even 99) :
    ∃ x y z w : ℕ, 0 < w ∧ 99 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  absurd hc (by decide)
private theorem exists_100 (_h0 : 0 < 100) (hc : Even 100) :
    ∃ x y z w : ℕ, 0 < w ∧ 100 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  ⟨1, 7, 7, 1, by norm_num, by norm_num, ⟨119, by norm_num⟩⟩
private theorem exists_101 (_h0 : 0 < 101) (hc : Even 101) :
    ∃ x y z w : ℕ, 0 < w ∧ 101 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  absurd hc (by decide)
private theorem exists_102 (_h0 : 0 < 102) (hc : Even 102) :
    ∃ x y z w : ℕ, 0 < w ∧ 102 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  ⟨0, 1, 10, 1, by norm_num, by norm_num, ⟨91, by norm_num⟩⟩
private theorem exists_103 (_h0 : 0 < 103) (hc : Even 103) :
    ∃ x y z w : ℕ, 0 < w ∧ 103 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  absurd hc (by decide)
private theorem exists_104 (_h0 : 0 < 104) (hc : Even 104) :
    ∃ x y z w : ℕ, 0 < w ∧ 104 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  ⟨0, 10, 0, 2, by norm_num, by norm_num, ⟨10, by norm_num⟩⟩
private theorem exists_105 (_h0 : 0 < 105) (hc : Even 105) :
    ∃ x y z w : ℕ, 0 < w ∧ 105 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  absurd hc (by decide)
private theorem exists_106 (_h0 : 0 < 106) (hc : Even 106) :
    ∃ x y z w : ℕ, 0 < w ∧ 106 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  ⟨1, 10, 2, 1, by norm_num, by norm_num, ⟨70, by norm_num⟩⟩
private theorem exists_107 (_h0 : 0 < 107) (hc : Even 107) :
    ∃ x y z w : ℕ, 0 < w ∧ 107 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  absurd hc (by decide)
private theorem exists_108 (_h0 : 0 < 108) (hc : Even 108) :
    ∃ x y z w : ℕ, 0 < w ∧ 108 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  ⟨3, 5, 1, 1, by norm_num, by norm_num, ⟨35, by norm_num⟩⟩
private theorem exists_109 (_h0 : 0 < 109) (hc : Even 109) :
    ∃ x y z w : ℕ, 0 < w ∧ 109 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  absurd hc (by decide)
private theorem exists_110 (_h0 : 0 < 110) (hc : Even 110) :
    ∃ x y z w : ℕ, 0 < w ∧ 110 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  ⟨2, 3, 9, 2, by norm_num, by norm_num, ⟨105, by norm_num⟩⟩
private theorem exists_111 (_h0 : 0 < 111) (hc : Even 111) :
    ∃ x y z w : ℕ, 0 < w ∧ 111 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  absurd hc (by decide)
private theorem exists_112 (_h0 : 0 < 112) (hc : Even 112) :
    ∃ x y z w : ℕ, 0 < w ∧ 112 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  ⟨2, 4, 4, 8, by norm_num, by norm_num, ⟨68, by norm_num⟩⟩
private theorem exists_113 (_h0 : 0 < 113) (hc : Even 113) :
    ∃ x y z w : ℕ, 0 < w ∧ 113 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  absurd hc (by decide)
private theorem exists_114 (_h0 : 0 < 114) (hc : Even 114) :
    ∃ x y z w : ℕ, 0 < w ∧ 114 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  ⟨3, 4, 4, 1, by norm_num, by norm_num, ⟨68, by norm_num⟩⟩
private theorem exists_115 (_h0 : 0 < 115) (hc : Even 115) :
    ∃ x y z w : ℕ, 0 < w ∧ 115 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  absurd hc (by decide)
private theorem exists_116 (_h0 : 0 < 116) (hc : Even 116) :
    ∃ x y z w : ℕ, 0 < w ∧ 116 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  ⟨3, 5, 1, 3, by norm_num, by norm_num, ⟨35, by norm_num⟩⟩
private theorem exists_117 (_h0 : 0 < 117) (hc : Even 117) :
    ∃ x y z w : ℕ, 0 < w ∧ 117 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  absurd hc (by decide)
private theorem exists_118 (_h0 : 0 < 118) (hc : Even 118) :
    ∃ x y z w : ℕ, 0 < w ∧ 118 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  ⟨2, 1, 10, 1, by norm_num, by norm_num, ⟨91, by norm_num⟩⟩
private theorem exists_119 (_h0 : 0 < 119) (hc : Even 119) :
    ∃ x y z w : ℕ, 0 < w ∧ 119 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  absurd hc (by decide)
private theorem exists_120 (_h0 : 0 < 120) (hc : Even 120) :
    ∃ x y z w : ℕ, 0 < w ∧ 120 = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) :=
  ⟨2, 10, 0, 2, by norm_num, by norm_num, ⟨10, by norm_num⟩⟩
private theorem exists_block_1_20 (n : ℕ) (hlo : 1 ≤ n) (hhi : n ≤ 20) (_h0 : 0 < n) (hc : Even n) :
    ∃ x y z w : ℕ, 0 < w ∧ n = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) := by
  interval_cases n
  · exact exists_1 _h0 hc
  · exact exists_2 _h0 hc
  · exact exists_3 _h0 hc
  · exact exists_4 _h0 hc
  · exact exists_5 _h0 hc
  · exact exists_6 _h0 hc
  · exact exists_7 _h0 hc
  · exact exists_8 _h0 hc
  · exact exists_9 _h0 hc
  · exact exists_10 _h0 hc
  · exact exists_11 _h0 hc
  · exact exists_12 _h0 hc
  · exact exists_13 _h0 hc
  · exact exists_14 _h0 hc
  · exact exists_15 _h0 hc
  · exact exists_16 _h0 hc
  · exact exists_17 _h0 hc
  · exact exists_18 _h0 hc
  · exact exists_19 _h0 hc
  · exact exists_20 _h0 hc
private theorem exists_block_21_40 (n : ℕ) (hlo : 21 ≤ n) (hhi : n ≤ 40) (_h0 : 0 < n) (hc : Even n) :
    ∃ x y z w : ℕ, 0 < w ∧ n = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) := by
  interval_cases n
  · exact exists_21 _h0 hc
  · exact exists_22 _h0 hc
  · exact exists_23 _h0 hc
  · exact exists_24 _h0 hc
  · exact exists_25 _h0 hc
  · exact exists_26 _h0 hc
  · exact exists_27 _h0 hc
  · exact exists_28 _h0 hc
  · exact exists_29 _h0 hc
  · exact exists_30 _h0 hc
  · exact exists_31 _h0 hc
  · exact exists_32 _h0 hc
  · exact exists_33 _h0 hc
  · exact exists_34 _h0 hc
  · exact exists_35 _h0 hc
  · exact exists_36 _h0 hc
  · exact exists_37 _h0 hc
  · exact exists_38 _h0 hc
  · exact exists_39 _h0 hc
  · exact exists_40 _h0 hc
private theorem exists_block_41_60 (n : ℕ) (hlo : 41 ≤ n) (hhi : n ≤ 60) (_h0 : 0 < n) (hc : Even n) :
    ∃ x y z w : ℕ, 0 < w ∧ n = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) := by
  interval_cases n
  · exact exists_41 _h0 hc
  · exact exists_42 _h0 hc
  · exact exists_43 _h0 hc
  · exact exists_44 _h0 hc
  · exact exists_45 _h0 hc
  · exact exists_46 _h0 hc
  · exact exists_47 _h0 hc
  · exact exists_48 _h0 hc
  · exact exists_49 _h0 hc
  · exact exists_50 _h0 hc
  · exact exists_51 _h0 hc
  · exact exists_52 _h0 hc
  · exact exists_53 _h0 hc
  · exact exists_54 _h0 hc
  · exact exists_55 _h0 hc
  · exact exists_56 _h0 hc
  · exact exists_57 _h0 hc
  · exact exists_58 _h0 hc
  · exact exists_59 _h0 hc
  · exact exists_60 _h0 hc
private theorem exists_block_61_80 (n : ℕ) (hlo : 61 ≤ n) (hhi : n ≤ 80) (_h0 : 0 < n) (hc : Even n) :
    ∃ x y z w : ℕ, 0 < w ∧ n = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) := by
  interval_cases n
  · exact exists_61 _h0 hc
  · exact exists_62 _h0 hc
  · exact exists_63 _h0 hc
  · exact exists_64 _h0 hc
  · exact exists_65 _h0 hc
  · exact exists_66 _h0 hc
  · exact exists_67 _h0 hc
  · exact exists_68 _h0 hc
  · exact exists_69 _h0 hc
  · exact exists_70 _h0 hc
  · exact exists_71 _h0 hc
  · exact exists_72 _h0 hc
  · exact exists_73 _h0 hc
  · exact exists_74 _h0 hc
  · exact exists_75 _h0 hc
  · exact exists_76 _h0 hc
  · exact exists_77 _h0 hc
  · exact exists_78 _h0 hc
  · exact exists_79 _h0 hc
  · exact exists_80 _h0 hc
private theorem exists_block_81_100 (n : ℕ) (hlo : 81 ≤ n) (hhi : n ≤ 100) (_h0 : 0 < n) (hc : Even n) :
    ∃ x y z w : ℕ, 0 < w ∧ n = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) := by
  interval_cases n
  · exact exists_81 _h0 hc
  · exact exists_82 _h0 hc
  · exact exists_83 _h0 hc
  · exact exists_84 _h0 hc
  · exact exists_85 _h0 hc
  · exact exists_86 _h0 hc
  · exact exists_87 _h0 hc
  · exact exists_88 _h0 hc
  · exact exists_89 _h0 hc
  · exact exists_90 _h0 hc
  · exact exists_91 _h0 hc
  · exact exists_92 _h0 hc
  · exact exists_93 _h0 hc
  · exact exists_94 _h0 hc
  · exact exists_95 _h0 hc
  · exact exists_96 _h0 hc
  · exact exists_97 _h0 hc
  · exact exists_98 _h0 hc
  · exact exists_99 _h0 hc
  · exact exists_100 _h0 hc
private theorem exists_block_101_120 (n : ℕ) (hlo : 101 ≤ n) (hhi : n ≤ 120) (_h0 : 0 < n) (hc : Even n) :
    ∃ x y z w : ℕ, 0 < w ∧ n = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) := by
  interval_cases n
  · exact exists_101 _h0 hc
  · exact exists_102 _h0 hc
  · exact exists_103 _h0 hc
  · exact exists_104 _h0 hc
  · exact exists_105 _h0 hc
  · exact exists_106 _h0 hc
  · exact exists_107 _h0 hc
  · exact exists_108 _h0 hc
  · exact exists_109 _h0 hc
  · exact exists_110 _h0 hc
  · exact exists_111 _h0 hc
  · exact exists_112 _h0 hc
  · exact exists_113 _h0 hc
  · exact exists_114 _h0 hc
  · exact exists_115 _h0 hc
  · exact exists_116 _h0 hc
  · exact exists_117 _h0 hc
  · exact exists_118 _h0 hc
  · exact exists_119 _h0 hc
  · exact exists_120 _h0 hc

private theorem exists_of_range (n : ℕ) (hn : 0 < n) (hN : n ≤ 120) (_h0 : 0 < n) (hc : Even n) :
    ∃ x y z w : ℕ, 0 < w ∧ n = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2) := by
  rcases Nat.lt_or_ge n 21 with h21 | h21
  · exact exists_block_1_20 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h21) _h0 hc
  rcases Nat.lt_or_ge n 41 with h41 | h41
  · exact exists_block_21_40 n h21 (Nat.lt_succ_iff.mp h41) _h0 hc
  rcases Nat.lt_or_ge n 61 with h61 | h61
  · exact exists_block_41_60 n h41 (Nat.lt_succ_iff.mp h61) _h0 hc
  rcases Nat.lt_or_ge n 81 with h81 | h81
  · exact exists_block_61_80 n h61 (Nat.lt_succ_iff.mp h81) _h0 hc
  rcases Nat.lt_or_ge n 101 with h101 | h101
  · exact exists_block_81_100 n h81 (Nat.lt_succ_iff.mp h101) _h0 hc
  exact exists_block_101_120 n h101 hN _h0 hc

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 120 → 0 < n → Even n → (∀ k : ℕ, 1 < k → ¬ k ^ 4 ∣ n) →
    ∃ x y z w : ℕ, 0 < w ∧ n = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2)

def H2 : Prop :=
  ∀ n : ℕ, 120 < n → 0 < n → Even n → (∀ k : ℕ, 1 < k → ¬ k ^ 4 ∣ n) →
    ∃ x y z w : ℕ, 0 < w ∧ n = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2)

theorem H1_holds : H1 := by
  intro n hn hN _h0 hc _hk4
  exact exists_of_range n hn hN _h0 hc

theorem main : H1 → H2 → OMA.R_oeis_a282495_R2.H2 := by
  intro h1 h2 n hn hc hk4
  rcases Nat.lt_or_ge 120 n with h | h
  · exact h2 n h hn hc hk4
  · exact h1 n hn h hn hc hk4

end OMA.R_oeis_a282495_R2_H2_R1
