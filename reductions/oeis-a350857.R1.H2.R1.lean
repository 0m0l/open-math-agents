import OMAReductions.R_oeis_a350857_R1
import Mathlib

/-
  Every n with 0 < n ≤ 150 satisfies the leftover claim H2 of oeis-a350857.R1, by explicit witnesses.
  The leftover is every n > 150.
-/

namespace OMA.R_oeis_a350857_R1_H2_R1

private theorem exists_1 (ho : Odd 1) (h1 : 1 ≠ 95) (h2 : 1 ≠ 255) (hn : ¬ ∃ y z : ℕ, 1 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 1 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  by exact absurd ⟨0, 1, by norm_num⟩ hn
private theorem exists_2 (ho : Odd 2) (h1 : 2 ≠ 95) (h2 : 2 ≠ 255) (hn : ¬ ∃ y z : ℕ, 2 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 2 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  absurd ho (by decide)
private theorem exists_3 (ho : Odd 3) (h1 : 3 ≠ 95) (h2 : 3 ≠ 255) (hn : ¬ ∃ y z : ℕ, 3 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 3 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  ⟨0, 1, 1, 1, Or.inl ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_4 (ho : Odd 4) (h1 : 4 ≠ 95) (h2 : 4 ≠ 255) (hn : ¬ ∃ y z : ℕ, 4 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 4 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  absurd ho (by decide)
private theorem exists_5 (ho : Odd 5) (h1 : 5 ≠ 95) (h2 : 5 ≠ 255) (hn : ¬ ∃ y z : ℕ, 5 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 5 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  by exact absurd ⟨1, 2, by norm_num⟩ hn
private theorem exists_6 (ho : Odd 6) (h1 : 6 ≠ 95) (h2 : 6 ≠ 255) (hn : ¬ ∃ y z : ℕ, 6 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 6 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  absurd ho (by decide)
private theorem exists_7 (ho : Odd 7) (h1 : 7 ≠ 95) (h2 : 7 ≠ 255) (hn : ¬ ∃ y z : ℕ, 7 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 7 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  ⟨1, 0, 1, 2, Or.inl ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_8 (ho : Odd 8) (h1 : 8 ≠ 95) (h2 : 8 ≠ 255) (hn : ¬ ∃ y z : ℕ, 8 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 8 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  absurd ho (by decide)
private theorem exists_9 (ho : Odd 9) (h1 : 9 ≠ 95) (h2 : 9 ≠ 255) (hn : ¬ ∃ y z : ℕ, 9 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 9 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  by exact absurd ⟨0, 3, by norm_num⟩ hn
private theorem exists_10 (ho : Odd 10) (h1 : 10 ≠ 95) (h2 : 10 ≠ 255) (hn : ¬ ∃ y z : ℕ, 10 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 10 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  absurd ho (by decide)
private theorem exists_11 (ho : Odd 11) (h1 : 11 ≠ 95) (h2 : 11 ≠ 255) (hn : ¬ ∃ y z : ℕ, 11 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 11 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  ⟨0, 1, 1, 3, Or.inl ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_12 (ho : Odd 12) (h1 : 12 ≠ 95) (h2 : 12 ≠ 255) (hn : ¬ ∃ y z : ℕ, 12 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 12 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  absurd ho (by decide)
private theorem exists_13 (ho : Odd 13) (h1 : 13 ≠ 95) (h2 : 13 ≠ 255) (hn : ¬ ∃ y z : ℕ, 13 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 13 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  by exact absurd ⟨2, 3, by norm_num⟩ hn
private theorem exists_14 (ho : Odd 14) (h1 : 14 ≠ 95) (h2 : 14 ≠ 255) (hn : ¬ ∃ y z : ℕ, 14 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 14 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  absurd ho (by decide)
private theorem exists_15 (ho : Odd 15) (h1 : 15 ≠ 95) (h2 : 15 ≠ 255) (hn : ¬ ∃ y z : ℕ, 15 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 15 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  ⟨1, 0, 2, 3, Or.inl ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_16 (ho : Odd 16) (h1 : 16 ≠ 95) (h2 : 16 ≠ 255) (hn : ¬ ∃ y z : ℕ, 16 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 16 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  absurd ho (by decide)
private theorem exists_17 (ho : Odd 17) (h1 : 17 ≠ 95) (h2 : 17 ≠ 255) (hn : ¬ ∃ y z : ℕ, 17 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 17 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  by exact absurd ⟨1, 4, by norm_num⟩ hn
private theorem exists_18 (ho : Odd 18) (h1 : 18 ≠ 95) (h2 : 18 ≠ 255) (hn : ¬ ∃ y z : ℕ, 18 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 18 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  absurd ho (by decide)
private theorem exists_19 (ho : Odd 19) (h1 : 19 ≠ 95) (h2 : 19 ≠ 255) (hn : ¬ ∃ y z : ℕ, 19 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 19 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  ⟨0, 1, 3, 3, Or.inl ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_20 (ho : Odd 20) (h1 : 20 ≠ 95) (h2 : 20 ≠ 255) (hn : ¬ ∃ y z : ℕ, 20 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 20 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  absurd ho (by decide)
private theorem exists_21 (ho : Odd 21) (h1 : 21 ≠ 95) (h2 : 21 ≠ 255) (hn : ¬ ∃ y z : ℕ, 21 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 21 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  ⟨0, 1, 2, 4, Or.inl ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_22 (ho : Odd 22) (h1 : 22 ≠ 95) (h2 : 22 ≠ 255) (hn : ¬ ∃ y z : ℕ, 22 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 22 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  absurd ho (by decide)
private theorem exists_23 (ho : Odd 23) (h1 : 23 ≠ 95) (h2 : 23 ≠ 255) (hn : ¬ ∃ y z : ℕ, 23 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 23 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  ⟨1, 1, 2, 4, Or.inl ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_24 (ho : Odd 24) (h1 : 24 ≠ 95) (h2 : 24 ≠ 255) (hn : ¬ ∃ y z : ℕ, 24 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 24 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  absurd ho (by decide)
private theorem exists_25 (ho : Odd 25) (h1 : 25 ≠ 95) (h2 : 25 ≠ 255) (hn : ¬ ∃ y z : ℕ, 25 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 25 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  by exact absurd ⟨0, 5, by norm_num⟩ hn
private theorem exists_26 (ho : Odd 26) (h1 : 26 ≠ 95) (h2 : 26 ≠ 255) (hn : ¬ ∃ y z : ℕ, 26 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 26 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  absurd ho (by decide)
private theorem exists_27 (ho : Odd 27) (h1 : 27 ≠ 95) (h2 : 27 ≠ 255) (hn : ¬ ∃ y z : ℕ, 27 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 27 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  ⟨0, 1, 1, 5, Or.inl ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_28 (ho : Odd 28) (h1 : 28 ≠ 95) (h2 : 28 ≠ 255) (hn : ¬ ∃ y z : ℕ, 28 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 28 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  absurd ho (by decide)
private theorem exists_29 (ho : Odd 29) (h1 : 29 ≠ 95) (h2 : 29 ≠ 255) (hn : ¬ ∃ y z : ℕ, 29 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 29 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  by exact absurd ⟨2, 5, by norm_num⟩ hn
private theorem exists_30 (ho : Odd 30) (h1 : 30 ≠ 95) (h2 : 30 ≠ 255) (hn : ¬ ∃ y z : ℕ, 30 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 30 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  absurd ho (by decide)
private theorem exists_31 (ho : Odd 31) (h1 : 31 ≠ 95) (h2 : 31 ≠ 255) (hn : ¬ ∃ y z : ℕ, 31 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 31 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  ⟨1, 0, 2, 5, Or.inl ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_32 (ho : Odd 32) (h1 : 32 ≠ 95) (h2 : 32 ≠ 255) (hn : ¬ ∃ y z : ℕ, 32 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 32 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  absurd ho (by decide)
private theorem exists_33 (ho : Odd 33) (h1 : 33 ≠ 95) (h2 : 33 ≠ 255) (hn : ¬ ∃ y z : ℕ, 33 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 33 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  ⟨0, 1, 4, 4, Or.inl ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_34 (ho : Odd 34) (h1 : 34 ≠ 95) (h2 : 34 ≠ 255) (hn : ¬ ∃ y z : ℕ, 34 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 34 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  absurd ho (by decide)
private theorem exists_35 (ho : Odd 35) (h1 : 35 ≠ 95) (h2 : 35 ≠ 255) (hn : ¬ ∃ y z : ℕ, 35 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 35 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  ⟨0, 1, 3, 5, Or.inl ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_36 (ho : Odd 36) (h1 : 36 ≠ 95) (h2 : 36 ≠ 255) (hn : ¬ ∃ y z : ℕ, 36 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 36 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  absurd ho (by decide)
private theorem exists_37 (ho : Odd 37) (h1 : 37 ≠ 95) (h2 : 37 ≠ 255) (hn : ¬ ∃ y z : ℕ, 37 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 37 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  by exact absurd ⟨1, 6, by norm_num⟩ hn
private theorem exists_38 (ho : Odd 38) (h1 : 38 ≠ 95) (h2 : 38 ≠ 255) (hn : ¬ ∃ y z : ℕ, 38 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 38 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  absurd ho (by decide)
private theorem exists_39 (ho : Odd 39) (h1 : 39 ≠ 95) (h2 : 39 ≠ 255) (hn : ¬ ∃ y z : ℕ, 39 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 39 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  ⟨1, 0, 1, 6, Or.inl ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_40 (ho : Odd 40) (h1 : 40 ≠ 95) (h2 : 40 ≠ 255) (hn : ¬ ∃ y z : ℕ, 40 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 40 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  absurd ho (by decide)
private theorem exists_41 (ho : Odd 41) (h1 : 41 ≠ 95) (h2 : 41 ≠ 255) (hn : ¬ ∃ y z : ℕ, 41 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 41 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  by exact absurd ⟨4, 5, by norm_num⟩ hn
private theorem exists_42 (ho : Odd 42) (h1 : 42 ≠ 95) (h2 : 42 ≠ 255) (hn : ¬ ∃ y z : ℕ, 42 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 42 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  absurd ho (by decide)
private theorem exists_43 (ho : Odd 43) (h1 : 43 ≠ 95) (h2 : 43 ≠ 255) (hn : ¬ ∃ y z : ℕ, 43 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 43 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  ⟨1, 0, 4, 5, Or.inl ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_44 (ho : Odd 44) (h1 : 44 ≠ 95) (h2 : 44 ≠ 255) (hn : ¬ ∃ y z : ℕ, 44 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 44 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  absurd ho (by decide)
private theorem exists_45 (ho : Odd 45) (h1 : 45 ≠ 95) (h2 : 45 ≠ 255) (hn : ¬ ∃ y z : ℕ, 45 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 45 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  by exact absurd ⟨3, 6, by norm_num⟩ hn
private theorem exists_46 (ho : Odd 46) (h1 : 46 ≠ 95) (h2 : 46 ≠ 255) (hn : ¬ ∃ y z : ℕ, 46 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 46 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  absurd ho (by decide)
private theorem exists_47 (ho : Odd 47) (h1 : 47 ≠ 95) (h2 : 47 ≠ 255) (hn : ¬ ∃ y z : ℕ, 47 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 47 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  ⟨1, 0, 3, 6, Or.inl ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_48 (ho : Odd 48) (h1 : 48 ≠ 95) (h2 : 48 ≠ 255) (hn : ¬ ∃ y z : ℕ, 48 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 48 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  absurd ho (by decide)
private theorem exists_49 (ho : Odd 49) (h1 : 49 ≠ 95) (h2 : 49 ≠ 255) (hn : ¬ ∃ y z : ℕ, 49 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 49 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  by exact absurd ⟨0, 7, by norm_num⟩ hn
private theorem exists_50 (ho : Odd 50) (h1 : 50 ≠ 95) (h2 : 50 ≠ 255) (hn : ¬ ∃ y z : ℕ, 50 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 50 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  absurd ho (by decide)
private theorem exists_51 (ho : Odd 51) (h1 : 51 ≠ 95) (h2 : 51 ≠ 255) (hn : ¬ ∃ y z : ℕ, 51 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 51 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  ⟨0, 1, 1, 7, Or.inl ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_52 (ho : Odd 52) (h1 : 52 ≠ 95) (h2 : 52 ≠ 255) (hn : ¬ ∃ y z : ℕ, 52 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 52 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  absurd ho (by decide)
private theorem exists_53 (ho : Odd 53) (h1 : 53 ≠ 95) (h2 : 53 ≠ 255) (hn : ¬ ∃ y z : ℕ, 53 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 53 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  by exact absurd ⟨2, 7, by norm_num⟩ hn
private theorem exists_54 (ho : Odd 54) (h1 : 54 ≠ 95) (h2 : 54 ≠ 255) (hn : ¬ ∃ y z : ℕ, 54 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 54 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  absurd ho (by decide)
private theorem exists_55 (ho : Odd 55) (h1 : 55 ≠ 95) (h2 : 55 ≠ 255) (hn : ¬ ∃ y z : ℕ, 55 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 55 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  ⟨1, 0, 2, 7, Or.inl ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_56 (ho : Odd 56) (h1 : 56 ≠ 95) (h2 : 56 ≠ 255) (hn : ¬ ∃ y z : ℕ, 56 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 56 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  absurd ho (by decide)
private theorem exists_57 (ho : Odd 57) (h1 : 57 ≠ 95) (h2 : 57 ≠ 255) (hn : ¬ ∃ y z : ℕ, 57 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 57 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  ⟨0, 2, 4, 5, Or.inl ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_58 (ho : Odd 58) (h1 : 58 ≠ 95) (h2 : 58 ≠ 255) (hn : ¬ ∃ y z : ℕ, 58 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 58 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  absurd ho (by decide)
private theorem exists_59 (ho : Odd 59) (h1 : 59 ≠ 95) (h2 : 59 ≠ 255) (hn : ¬ ∃ y z : ℕ, 59 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 59 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  ⟨0, 1, 3, 7, Or.inl ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_60 (ho : Odd 60) (h1 : 60 ≠ 95) (h2 : 60 ≠ 255) (hn : ¬ ∃ y z : ℕ, 60 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 60 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  absurd ho (by decide)
private theorem exists_61 (ho : Odd 61) (h1 : 61 ≠ 95) (h2 : 61 ≠ 255) (hn : ¬ ∃ y z : ℕ, 61 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 61 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  by exact absurd ⟨5, 6, by norm_num⟩ hn
private theorem exists_62 (ho : Odd 62) (h1 : 62 ≠ 95) (h2 : 62 ≠ 255) (hn : ¬ ∃ y z : ℕ, 62 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 62 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  absurd ho (by decide)
private theorem exists_63 (ho : Odd 63) (h1 : 63 ≠ 95) (h2 : 63 ≠ 255) (hn : ¬ ∃ y z : ℕ, 63 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 63 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  ⟨1, 0, 5, 6, Or.inl ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_64 (ho : Odd 64) (h1 : 64 ≠ 95) (h2 : 64 ≠ 255) (hn : ¬ ∃ y z : ℕ, 64 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 64 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  absurd ho (by decide)
private theorem exists_65 (ho : Odd 65) (h1 : 65 ≠ 95) (h2 : 65 ≠ 255) (hn : ¬ ∃ y z : ℕ, 65 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 65 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  by exact absurd ⟨1, 8, by norm_num⟩ hn
private theorem exists_66 (ho : Odd 66) (h1 : 66 ≠ 95) (h2 : 66 ≠ 255) (hn : ¬ ∃ y z : ℕ, 66 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 66 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  absurd ho (by decide)
private theorem exists_67 (ho : Odd 67) (h1 : 67 ≠ 95) (h2 : 67 ≠ 255) (hn : ¬ ∃ y z : ℕ, 67 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 67 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  ⟨1, 0, 1, 8, Or.inl ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_68 (ho : Odd 68) (h1 : 68 ≠ 95) (h2 : 68 ≠ 255) (hn : ¬ ∃ y z : ℕ, 68 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 68 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  absurd ho (by decide)
private theorem exists_69 (ho : Odd 69) (h1 : 69 ≠ 95) (h2 : 69 ≠ 255) (hn : ¬ ∃ y z : ℕ, 69 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 69 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  ⟨0, 1, 2, 8, Or.inl ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_70 (ho : Odd 70) (h1 : 70 ≠ 95) (h2 : 70 ≠ 255) (hn : ¬ ∃ y z : ℕ, 70 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 70 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  absurd ho (by decide)
private theorem exists_71 (ho : Odd 71) (h1 : 71 ≠ 95) (h2 : 71 ≠ 255) (hn : ¬ ∃ y z : ℕ, 71 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 71 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  ⟨1, 1, 2, 8, Or.inl ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_72 (ho : Odd 72) (h1 : 72 ≠ 95) (h2 : 72 ≠ 255) (hn : ¬ ∃ y z : ℕ, 72 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 72 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  absurd ho (by decide)
private theorem exists_73 (ho : Odd 73) (h1 : 73 ≠ 95) (h2 : 73 ≠ 255) (hn : ¬ ∃ y z : ℕ, 73 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 73 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  by exact absurd ⟨3, 8, by norm_num⟩ hn
private theorem exists_74 (ho : Odd 74) (h1 : 74 ≠ 95) (h2 : 74 ≠ 255) (hn : ¬ ∃ y z : ℕ, 74 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 74 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  absurd ho (by decide)
private theorem exists_75 (ho : Odd 75) (h1 : 75 ≠ 95) (h2 : 75 ≠ 255) (hn : ¬ ∃ y z : ℕ, 75 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 75 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  ⟨0, 1, 5, 7, Or.inl ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_76 (ho : Odd 76) (h1 : 76 ≠ 95) (h2 : 76 ≠ 255) (hn : ¬ ∃ y z : ℕ, 76 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 76 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  absurd ho (by decide)
private theorem exists_77 (ho : Odd 77) (h1 : 77 ≠ 95) (h2 : 77 ≠ 255) (hn : ¬ ∃ y z : ℕ, 77 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 77 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  ⟨0, 2, 5, 6, Or.inl ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_78 (ho : Odd 78) (h1 : 78 ≠ 95) (h2 : 78 ≠ 255) (hn : ¬ ∃ y z : ℕ, 78 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 78 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  absurd ho (by decide)
private theorem exists_79 (ho : Odd 79) (h1 : 79 ≠ 95) (h2 : 79 ≠ 255) (hn : ¬ ∃ y z : ℕ, 79 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 79 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  ⟨1, 2, 5, 6, Or.inl ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_80 (ho : Odd 80) (h1 : 80 ≠ 95) (h2 : 80 ≠ 255) (hn : ¬ ∃ y z : ℕ, 80 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 80 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  absurd ho (by decide)
private theorem exists_81 (ho : Odd 81) (h1 : 81 ≠ 95) (h2 : 81 ≠ 255) (hn : ¬ ∃ y z : ℕ, 81 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 81 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  by exact absurd ⟨0, 9, by norm_num⟩ hn
private theorem exists_82 (ho : Odd 82) (h1 : 82 ≠ 95) (h2 : 82 ≠ 255) (hn : ¬ ∃ y z : ℕ, 82 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 82 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  absurd ho (by decide)
private theorem exists_83 (ho : Odd 83) (h1 : 83 ≠ 95) (h2 : 83 ≠ 255) (hn : ¬ ∃ y z : ℕ, 83 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 83 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  ⟨0, 1, 1, 9, Or.inl ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_84 (ho : Odd 84) (h1 : 84 ≠ 95) (h2 : 84 ≠ 255) (hn : ¬ ∃ y z : ℕ, 84 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 84 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  absurd ho (by decide)
private theorem exists_85 (ho : Odd 85) (h1 : 85 ≠ 95) (h2 : 85 ≠ 255) (hn : ¬ ∃ y z : ℕ, 85 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 85 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  by exact absurd ⟨2, 9, by norm_num⟩ hn
private theorem exists_86 (ho : Odd 86) (h1 : 86 ≠ 95) (h2 : 86 ≠ 255) (hn : ¬ ∃ y z : ℕ, 86 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 86 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  absurd ho (by decide)
private theorem exists_87 (ho : Odd 87) (h1 : 87 ≠ 95) (h2 : 87 ≠ 255) (hn : ¬ ∃ y z : ℕ, 87 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 87 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  ⟨1, 0, 2, 9, Or.inl ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_88 (ho : Odd 88) (h1 : 88 ≠ 95) (h2 : 88 ≠ 255) (hn : ¬ ∃ y z : ℕ, 88 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 88 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  absurd ho (by decide)
private theorem exists_89 (ho : Odd 89) (h1 : 89 ≠ 95) (h2 : 89 ≠ 255) (hn : ¬ ∃ y z : ℕ, 89 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 89 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  by exact absurd ⟨5, 8, by norm_num⟩ hn
private theorem exists_90 (ho : Odd 90) (h1 : 90 ≠ 95) (h2 : 90 ≠ 255) (hn : ¬ ∃ y z : ℕ, 90 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 90 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  absurd ho (by decide)
private theorem exists_91 (ho : Odd 91) (h1 : 91 ≠ 95) (h2 : 91 ≠ 255) (hn : ¬ ∃ y z : ℕ, 91 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 91 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  ⟨0, 1, 3, 9, Or.inl ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_92 (ho : Odd 92) (h1 : 92 ≠ 95) (h2 : 92 ≠ 255) (hn : ¬ ∃ y z : ℕ, 92 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 92 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  absurd ho (by decide)
private theorem exists_93 (ho : Odd 93) (h1 : 93 ≠ 95) (h2 : 93 ≠ 255) (hn : ¬ ∃ y z : ℕ, 93 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 93 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  ⟨1, 1, 3, 9, Or.inl ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_94 (ho : Odd 94) (h1 : 94 ≠ 95) (h2 : 94 ≠ 255) (hn : ¬ ∃ y z : ℕ, 94 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 94 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  absurd ho (by decide)
private theorem exists_95 (ho : Odd 95) (h1 : 95 ≠ 95) (h2 : 95 ≠ 255) (hn : ¬ ∃ y z : ℕ, 95 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 95 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  by exact absurd rfl h1
private theorem exists_96 (ho : Odd 96) (h1 : 96 ≠ 95) (h2 : 96 ≠ 255) (hn : ¬ ∃ y z : ℕ, 96 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 96 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  absurd ho (by decide)
private theorem exists_97 (ho : Odd 97) (h1 : 97 ≠ 95) (h2 : 97 ≠ 255) (hn : ¬ ∃ y z : ℕ, 97 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 97 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  by exact absurd ⟨4, 9, by norm_num⟩ hn
private theorem exists_98 (ho : Odd 98) (h1 : 98 ≠ 95) (h2 : 98 ≠ 255) (hn : ¬ ∃ y z : ℕ, 98 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 98 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  absurd ho (by decide)
private theorem exists_99 (ho : Odd 99) (h1 : 99 ≠ 95) (h2 : 99 ≠ 255) (hn : ¬ ∃ y z : ℕ, 99 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 99 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  ⟨0, 1, 7, 7, Or.inl ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_100 (ho : Odd 100) (h1 : 100 ≠ 95) (h2 : 100 ≠ 255) (hn : ¬ ∃ y z : ℕ, 100 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 100 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  absurd ho (by decide)
private theorem exists_101 (ho : Odd 101) (h1 : 101 ≠ 95) (h2 : 101 ≠ 255) (hn : ¬ ∃ y z : ℕ, 101 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 101 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  by exact absurd ⟨1, 10, by norm_num⟩ hn
private theorem exists_102 (ho : Odd 102) (h1 : 102 ≠ 95) (h2 : 102 ≠ 255) (hn : ¬ ∃ y z : ℕ, 102 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 102 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  absurd ho (by decide)
private theorem exists_103 (ho : Odd 103) (h1 : 103 ≠ 95) (h2 : 103 ≠ 255) (hn : ¬ ∃ y z : ℕ, 103 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 103 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  ⟨1, 0, 1, 10, Or.inl ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_104 (ho : Odd 104) (h1 : 104 ≠ 95) (h2 : 104 ≠ 255) (hn : ¬ ∃ y z : ℕ, 104 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 104 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  absurd ho (by decide)
private theorem exists_105 (ho : Odd 105) (h1 : 105 ≠ 95) (h2 : 105 ≠ 255) (hn : ¬ ∃ y z : ℕ, 105 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 105 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  ⟨0, 1, 2, 10, Or.inl ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_106 (ho : Odd 106) (h1 : 106 ≠ 95) (h2 : 106 ≠ 255) (hn : ¬ ∃ y z : ℕ, 106 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 106 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  absurd ho (by decide)
private theorem exists_107 (ho : Odd 107) (h1 : 107 ≠ 95) (h2 : 107 ≠ 255) (hn : ¬ ∃ y z : ℕ, 107 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 107 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  ⟨0, 1, 5, 9, Or.inl ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_108 (ho : Odd 108) (h1 : 108 ≠ 95) (h2 : 108 ≠ 255) (hn : ¬ ∃ y z : ℕ, 108 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 108 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  absurd ho (by decide)
private theorem exists_109 (ho : Odd 109) (h1 : 109 ≠ 95) (h2 : 109 ≠ 255) (hn : ¬ ∃ y z : ℕ, 109 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 109 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  by exact absurd ⟨3, 10, by norm_num⟩ hn
private theorem exists_110 (ho : Odd 110) (h1 : 110 ≠ 95) (h2 : 110 ≠ 255) (hn : ¬ ∃ y z : ℕ, 110 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 110 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  absurd ho (by decide)
private theorem exists_111 (ho : Odd 111) (h1 : 111 ≠ 95) (h2 : 111 ≠ 255) (hn : ¬ ∃ y z : ℕ, 111 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 111 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  ⟨1, 0, 3, 10, Or.inl ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_112 (ho : Odd 112) (h1 : 112 ≠ 95) (h2 : 112 ≠ 255) (hn : ¬ ∃ y z : ℕ, 112 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 112 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  absurd ho (by decide)
private theorem exists_113 (ho : Odd 113) (h1 : 113 ≠ 95) (h2 : 113 ≠ 255) (hn : ¬ ∃ y z : ℕ, 113 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 113 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  by exact absurd ⟨7, 8, by norm_num⟩ hn
private theorem exists_114 (ho : Odd 114) (h1 : 114 ≠ 95) (h2 : 114 ≠ 255) (hn : ¬ ∃ y z : ℕ, 114 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 114 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  absurd ho (by decide)
private theorem exists_115 (ho : Odd 115) (h1 : 115 ≠ 95) (h2 : 115 ≠ 255) (hn : ¬ ∃ y z : ℕ, 115 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 115 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  ⟨0, 3, 3, 5, Or.inl ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_116 (ho : Odd 116) (h1 : 116 ≠ 95) (h2 : 116 ≠ 255) (hn : ¬ ∃ y z : ℕ, 116 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 116 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  absurd ho (by decide)
private theorem exists_117 (ho : Odd 117) (h1 : 117 ≠ 95) (h2 : 117 ≠ 255) (hn : ¬ ∃ y z : ℕ, 117 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 117 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  by exact absurd ⟨6, 9, by norm_num⟩ hn
private theorem exists_118 (ho : Odd 118) (h1 : 118 ≠ 95) (h2 : 118 ≠ 255) (hn : ¬ ∃ y z : ℕ, 118 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 118 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  absurd ho (by decide)
private theorem exists_119 (ho : Odd 119) (h1 : 119 ≠ 95) (h2 : 119 ≠ 255) (hn : ¬ ∃ y z : ℕ, 119 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 119 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  ⟨1, 0, 6, 9, Or.inl ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_120 (ho : Odd 120) (h1 : 120 ≠ 95) (h2 : 120 ≠ 255) (hn : ¬ ∃ y z : ℕ, 120 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 120 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  absurd ho (by decide)
private theorem exists_121 (ho : Odd 121) (h1 : 121 ≠ 95) (h2 : 121 ≠ 255) (hn : ¬ ∃ y z : ℕ, 121 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 121 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  by exact absurd ⟨0, 11, by norm_num⟩ hn
private theorem exists_122 (ho : Odd 122) (h1 : 122 ≠ 95) (h2 : 122 ≠ 255) (hn : ¬ ∃ y z : ℕ, 122 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 122 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  absurd ho (by decide)
private theorem exists_123 (ho : Odd 123) (h1 : 123 ≠ 95) (h2 : 123 ≠ 255) (hn : ¬ ∃ y z : ℕ, 123 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 123 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  ⟨0, 1, 1, 11, Or.inl ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_124 (ho : Odd 124) (h1 : 124 ≠ 95) (h2 : 124 ≠ 255) (hn : ¬ ∃ y z : ℕ, 124 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 124 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  absurd ho (by decide)
private theorem exists_125 (ho : Odd 125) (h1 : 125 ≠ 95) (h2 : 125 ≠ 255) (hn : ¬ ∃ y z : ℕ, 125 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 125 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  by exact absurd ⟨2, 11, by norm_num⟩ hn
private theorem exists_126 (ho : Odd 126) (h1 : 126 ≠ 95) (h2 : 126 ≠ 255) (hn : ¬ ∃ y z : ℕ, 126 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 126 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  absurd ho (by decide)
private theorem exists_127 (ho : Odd 127) (h1 : 127 ≠ 95) (h2 : 127 ≠ 255) (hn : ¬ ∃ y z : ℕ, 127 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 127 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  ⟨1, 0, 2, 11, Or.inl ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_128 (ho : Odd 128) (h1 : 128 ≠ 95) (h2 : 128 ≠ 255) (hn : ¬ ∃ y z : ℕ, 128 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 128 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  absurd ho (by decide)
private theorem exists_129 (ho : Odd 129) (h1 : 129 ≠ 95) (h2 : 129 ≠ 255) (hn : ¬ ∃ y z : ℕ, 129 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 129 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  ⟨0, 1, 8, 8, Or.inl ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_130 (ho : Odd 130) (h1 : 130 ≠ 95) (h2 : 130 ≠ 255) (hn : ¬ ∃ y z : ℕ, 130 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 130 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  absurd ho (by decide)
private theorem exists_131 (ho : Odd 131) (h1 : 131 ≠ 95) (h2 : 131 ≠ 255) (hn : ¬ ∃ y z : ℕ, 131 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 131 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  ⟨0, 1, 3, 11, Or.inl ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_132 (ho : Odd 132) (h1 : 132 ≠ 95) (h2 : 132 ≠ 255) (hn : ¬ ∃ y z : ℕ, 132 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 132 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  absurd ho (by decide)
private theorem exists_133 (ho : Odd 133) (h1 : 133 ≠ 95) (h2 : 133 ≠ 255) (hn : ¬ ∃ y z : ℕ, 133 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 133 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  ⟨0, 2, 6, 9, Or.inl ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_134 (ho : Odd 134) (h1 : 134 ≠ 95) (h2 : 134 ≠ 255) (hn : ¬ ∃ y z : ℕ, 134 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 134 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  absurd ho (by decide)
private theorem exists_135 (ho : Odd 135) (h1 : 135 ≠ 95) (h2 : 135 ≠ 255) (hn : ¬ ∃ y z : ℕ, 135 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 135 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  ⟨1, 2, 6, 9, Or.inl ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_136 (ho : Odd 136) (h1 : 136 ≠ 95) (h2 : 136 ≠ 255) (hn : ¬ ∃ y z : ℕ, 136 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 136 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  absurd ho (by decide)
private theorem exists_137 (ho : Odd 137) (h1 : 137 ≠ 95) (h2 : 137 ≠ 255) (hn : ¬ ∃ y z : ℕ, 137 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 137 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  by exact absurd ⟨4, 11, by norm_num⟩ hn
private theorem exists_138 (ho : Odd 138) (h1 : 138 ≠ 95) (h2 : 138 ≠ 255) (hn : ¬ ∃ y z : ℕ, 138 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 138 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  absurd ho (by decide)
private theorem exists_139 (ho : Odd 139) (h1 : 139 ≠ 95) (h2 : 139 ≠ 255) (hn : ¬ ∃ y z : ℕ, 139 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 139 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  ⟨0, 3, 3, 7, Or.inl ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_140 (ho : Odd 140) (h1 : 140 ≠ 95) (h2 : 140 ≠ 255) (hn : ¬ ∃ y z : ℕ, 140 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 140 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  absurd ho (by decide)
private theorem exists_141 (ho : Odd 141) (h1 : 141 ≠ 95) (h2 : 141 ≠ 255) (hn : ¬ ∃ y z : ℕ, 141 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 141 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  ⟨0, 2, 2, 11, Or.inl ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_142 (ho : Odd 142) (h1 : 142 ≠ 95) (h2 : 142 ≠ 255) (hn : ¬ ∃ y z : ℕ, 142 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 142 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  absurd ho (by decide)
private theorem exists_143 (ho : Odd 143) (h1 : 143 ≠ 95) (h2 : 143 ≠ 255) (hn : ¬ ∃ y z : ℕ, 143 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 143 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  ⟨1, 2, 2, 11, Or.inl ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_144 (ho : Odd 144) (h1 : 144 ≠ 95) (h2 : 144 ≠ 255) (hn : ¬ ∃ y z : ℕ, 144 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 144 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  absurd ho (by decide)
private theorem exists_145 (ho : Odd 145) (h1 : 145 ≠ 95) (h2 : 145 ≠ 255) (hn : ¬ ∃ y z : ℕ, 145 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 145 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  by exact absurd ⟨1, 12, by norm_num⟩ hn
private theorem exists_146 (ho : Odd 146) (h1 : 146 ≠ 95) (h2 : 146 ≠ 255) (hn : ¬ ∃ y z : ℕ, 146 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 146 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  absurd ho (by decide)
private theorem exists_147 (ho : Odd 147) (h1 : 147 ≠ 95) (h2 : 147 ≠ 255) (hn : ¬ ∃ y z : ℕ, 147 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 147 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  ⟨0, 1, 5, 11, Or.inl ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_148 (ho : Odd 148) (h1 : 148 ≠ 95) (h2 : 148 ≠ 255) (hn : ¬ ∃ y z : ℕ, 148 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 148 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  absurd ho (by decide)
private theorem exists_149 (ho : Odd 149) (h1 : 149 ≠ 95) (h2 : 149 ≠ 255) (hn : ¬ ∃ y z : ℕ, 149 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 149 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  by exact absurd ⟨7, 10, by norm_num⟩ hn
private theorem exists_150 (ho : Odd 150) (h1 : 150 ≠ 95) (h2 : 150 ≠ 255) (hn : ¬ ∃ y z : ℕ, 150 = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ 150 = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 :=
  absurd ho (by decide)
private theorem exists_block_1_20 (n : ℕ) (hlo : 1 ≤ n) (hhi : n ≤ 20) (ho : Odd n) (h1 : n ≠ 95) (h2 : n ≠ 255) (hn : ¬ ∃ y z : ℕ, n = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ n = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  interval_cases n
  · exact exists_1 ho h1 h2 hn
  · exact exists_2 ho h1 h2 hn
  · exact exists_3 ho h1 h2 hn
  · exact exists_4 ho h1 h2 hn
  · exact exists_5 ho h1 h2 hn
  · exact exists_6 ho h1 h2 hn
  · exact exists_7 ho h1 h2 hn
  · exact exists_8 ho h1 h2 hn
  · exact exists_9 ho h1 h2 hn
  · exact exists_10 ho h1 h2 hn
  · exact exists_11 ho h1 h2 hn
  · exact exists_12 ho h1 h2 hn
  · exact exists_13 ho h1 h2 hn
  · exact exists_14 ho h1 h2 hn
  · exact exists_15 ho h1 h2 hn
  · exact exists_16 ho h1 h2 hn
  · exact exists_17 ho h1 h2 hn
  · exact exists_18 ho h1 h2 hn
  · exact exists_19 ho h1 h2 hn
  · exact exists_20 ho h1 h2 hn
private theorem exists_block_21_40 (n : ℕ) (hlo : 21 ≤ n) (hhi : n ≤ 40) (ho : Odd n) (h1 : n ≠ 95) (h2 : n ≠ 255) (hn : ¬ ∃ y z : ℕ, n = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ n = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  interval_cases n
  · exact exists_21 ho h1 h2 hn
  · exact exists_22 ho h1 h2 hn
  · exact exists_23 ho h1 h2 hn
  · exact exists_24 ho h1 h2 hn
  · exact exists_25 ho h1 h2 hn
  · exact exists_26 ho h1 h2 hn
  · exact exists_27 ho h1 h2 hn
  · exact exists_28 ho h1 h2 hn
  · exact exists_29 ho h1 h2 hn
  · exact exists_30 ho h1 h2 hn
  · exact exists_31 ho h1 h2 hn
  · exact exists_32 ho h1 h2 hn
  · exact exists_33 ho h1 h2 hn
  · exact exists_34 ho h1 h2 hn
  · exact exists_35 ho h1 h2 hn
  · exact exists_36 ho h1 h2 hn
  · exact exists_37 ho h1 h2 hn
  · exact exists_38 ho h1 h2 hn
  · exact exists_39 ho h1 h2 hn
  · exact exists_40 ho h1 h2 hn
private theorem exists_block_41_60 (n : ℕ) (hlo : 41 ≤ n) (hhi : n ≤ 60) (ho : Odd n) (h1 : n ≠ 95) (h2 : n ≠ 255) (hn : ¬ ∃ y z : ℕ, n = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ n = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  interval_cases n
  · exact exists_41 ho h1 h2 hn
  · exact exists_42 ho h1 h2 hn
  · exact exists_43 ho h1 h2 hn
  · exact exists_44 ho h1 h2 hn
  · exact exists_45 ho h1 h2 hn
  · exact exists_46 ho h1 h2 hn
  · exact exists_47 ho h1 h2 hn
  · exact exists_48 ho h1 h2 hn
  · exact exists_49 ho h1 h2 hn
  · exact exists_50 ho h1 h2 hn
  · exact exists_51 ho h1 h2 hn
  · exact exists_52 ho h1 h2 hn
  · exact exists_53 ho h1 h2 hn
  · exact exists_54 ho h1 h2 hn
  · exact exists_55 ho h1 h2 hn
  · exact exists_56 ho h1 h2 hn
  · exact exists_57 ho h1 h2 hn
  · exact exists_58 ho h1 h2 hn
  · exact exists_59 ho h1 h2 hn
  · exact exists_60 ho h1 h2 hn
private theorem exists_block_61_80 (n : ℕ) (hlo : 61 ≤ n) (hhi : n ≤ 80) (ho : Odd n) (h1 : n ≠ 95) (h2 : n ≠ 255) (hn : ¬ ∃ y z : ℕ, n = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ n = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  interval_cases n
  · exact exists_61 ho h1 h2 hn
  · exact exists_62 ho h1 h2 hn
  · exact exists_63 ho h1 h2 hn
  · exact exists_64 ho h1 h2 hn
  · exact exists_65 ho h1 h2 hn
  · exact exists_66 ho h1 h2 hn
  · exact exists_67 ho h1 h2 hn
  · exact exists_68 ho h1 h2 hn
  · exact exists_69 ho h1 h2 hn
  · exact exists_70 ho h1 h2 hn
  · exact exists_71 ho h1 h2 hn
  · exact exists_72 ho h1 h2 hn
  · exact exists_73 ho h1 h2 hn
  · exact exists_74 ho h1 h2 hn
  · exact exists_75 ho h1 h2 hn
  · exact exists_76 ho h1 h2 hn
  · exact exists_77 ho h1 h2 hn
  · exact exists_78 ho h1 h2 hn
  · exact exists_79 ho h1 h2 hn
  · exact exists_80 ho h1 h2 hn
private theorem exists_block_81_100 (n : ℕ) (hlo : 81 ≤ n) (hhi : n ≤ 100) (ho : Odd n) (h1 : n ≠ 95) (h2 : n ≠ 255) (hn : ¬ ∃ y z : ℕ, n = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ n = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  interval_cases n
  · exact exists_81 ho h1 h2 hn
  · exact exists_82 ho h1 h2 hn
  · exact exists_83 ho h1 h2 hn
  · exact exists_84 ho h1 h2 hn
  · exact exists_85 ho h1 h2 hn
  · exact exists_86 ho h1 h2 hn
  · exact exists_87 ho h1 h2 hn
  · exact exists_88 ho h1 h2 hn
  · exact exists_89 ho h1 h2 hn
  · exact exists_90 ho h1 h2 hn
  · exact exists_91 ho h1 h2 hn
  · exact exists_92 ho h1 h2 hn
  · exact exists_93 ho h1 h2 hn
  · exact exists_94 ho h1 h2 hn
  · exact exists_95 ho h1 h2 hn
  · exact exists_96 ho h1 h2 hn
  · exact exists_97 ho h1 h2 hn
  · exact exists_98 ho h1 h2 hn
  · exact exists_99 ho h1 h2 hn
  · exact exists_100 ho h1 h2 hn
private theorem exists_block_101_120 (n : ℕ) (hlo : 101 ≤ n) (hhi : n ≤ 120) (ho : Odd n) (h1 : n ≠ 95) (h2 : n ≠ 255) (hn : ¬ ∃ y z : ℕ, n = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ n = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  interval_cases n
  · exact exists_101 ho h1 h2 hn
  · exact exists_102 ho h1 h2 hn
  · exact exists_103 ho h1 h2 hn
  · exact exists_104 ho h1 h2 hn
  · exact exists_105 ho h1 h2 hn
  · exact exists_106 ho h1 h2 hn
  · exact exists_107 ho h1 h2 hn
  · exact exists_108 ho h1 h2 hn
  · exact exists_109 ho h1 h2 hn
  · exact exists_110 ho h1 h2 hn
  · exact exists_111 ho h1 h2 hn
  · exact exists_112 ho h1 h2 hn
  · exact exists_113 ho h1 h2 hn
  · exact exists_114 ho h1 h2 hn
  · exact exists_115 ho h1 h2 hn
  · exact exists_116 ho h1 h2 hn
  · exact exists_117 ho h1 h2 hn
  · exact exists_118 ho h1 h2 hn
  · exact exists_119 ho h1 h2 hn
  · exact exists_120 ho h1 h2 hn
private theorem exists_block_121_140 (n : ℕ) (hlo : 121 ≤ n) (hhi : n ≤ 140) (ho : Odd n) (h1 : n ≠ 95) (h2 : n ≠ 255) (hn : ¬ ∃ y z : ℕ, n = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ n = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  interval_cases n
  · exact exists_121 ho h1 h2 hn
  · exact exists_122 ho h1 h2 hn
  · exact exists_123 ho h1 h2 hn
  · exact exists_124 ho h1 h2 hn
  · exact exists_125 ho h1 h2 hn
  · exact exists_126 ho h1 h2 hn
  · exact exists_127 ho h1 h2 hn
  · exact exists_128 ho h1 h2 hn
  · exact exists_129 ho h1 h2 hn
  · exact exists_130 ho h1 h2 hn
  · exact exists_131 ho h1 h2 hn
  · exact exists_132 ho h1 h2 hn
  · exact exists_133 ho h1 h2 hn
  · exact exists_134 ho h1 h2 hn
  · exact exists_135 ho h1 h2 hn
  · exact exists_136 ho h1 h2 hn
  · exact exists_137 ho h1 h2 hn
  · exact exists_138 ho h1 h2 hn
  · exact exists_139 ho h1 h2 hn
  · exact exists_140 ho h1 h2 hn
private theorem exists_block_141_150 (n : ℕ) (hlo : 141 ≤ n) (hhi : n ≤ 150) (ho : Odd n) (h1 : n ≠ 95) (h2 : n ≠ 255) (hn : ¬ ∃ y z : ℕ, n = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ n = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  interval_cases n
  · exact exists_141 ho h1 h2 hn
  · exact exists_142 ho h1 h2 hn
  · exact exists_143 ho h1 h2 hn
  · exact exists_144 ho h1 h2 hn
  · exact exists_145 ho h1 h2 hn
  · exact exists_146 ho h1 h2 hn
  · exact exists_147 ho h1 h2 hn
  · exact exists_148 ho h1 h2 hn
  · exact exists_149 ho h1 h2 hn
  · exact exists_150 ho h1 h2 hn

private theorem exists_of_range (n : ℕ) (hpos : 0 < n) (hN : n ≤ 150) (ho : Odd n) (h1 : n ≠ 95) (h2 : n ≠ 255) (hn : ¬ ∃ y z : ℕ, n = y ^ 2 + z ^ 2) :
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ n = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  rcases Nat.lt_or_ge n 21 with h21 | h21
  · exact exists_block_1_20 n (Nat.succ_le_of_lt hpos) (Nat.lt_succ_iff.mp h21) ho h1 h2 hn
  rcases Nat.lt_or_ge n 41 with h41 | h41
  · exact exists_block_21_40 n h21 (Nat.lt_succ_iff.mp h41) ho h1 h2 hn
  rcases Nat.lt_or_ge n 61 with h61 | h61
  · exact exists_block_41_60 n h41 (Nat.lt_succ_iff.mp h61) ho h1 h2 hn
  rcases Nat.lt_or_ge n 81 with h81 | h81
  · exact exists_block_61_80 n h61 (Nat.lt_succ_iff.mp h81) ho h1 h2 hn
  rcases Nat.lt_or_ge n 101 with h101 | h101
  · exact exists_block_81_100 n h81 (Nat.lt_succ_iff.mp h101) ho h1 h2 hn
  rcases Nat.lt_or_ge n 121 with h121 | h121
  · exact exists_block_101_120 n h101 (Nat.lt_succ_iff.mp h121) ho h1 h2 hn
  rcases Nat.lt_or_ge n 141 with h141 | h141
  · exact exists_block_121_140 n h121 (Nat.lt_succ_iff.mp h141) ho h1 h2 hn
  exact exists_block_141_150 n h141 hN ho h1 h2 hn

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 150 → Odd n → n ≠ 95 → n ≠ 255 → (¬ ∃ y z : ℕ, n = y ^ 2 + z ^ 2) →
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ n = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2

def H2 : Prop :=
  ∀ n : ℕ, 150 < n → Odd n → n ≠ 95 → n ≠ 255 → (¬ ∃ y z : ℕ, n = y ^ 2 + z ^ 2) →
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ n = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2

theorem H1_holds : H1 := by
  intro n hn hN ho h1 h2 hns
  exact exists_of_range n hn hN ho h1 h2 hns

theorem main : H1 → H2 → OMA.R_oeis_a350857_R1.H2 := by
  intro hA hB n ho hn95 hn255 hns
  by_cases hz : n = 0
  · subst hz; exact absurd ho (by decide)
  have hn : 0 < n := Nat.pos_of_ne_zero hz
  rcases Nat.lt_or_ge 150 n with h | h
  · exact hB n h ho hn95 hn255 hns
  · exact hA n hn h ho hn95 hn255 hns

end OMA.R_oeis_a350857_R1_H2_R1
