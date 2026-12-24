import OMAReductions.R_OeisA229969_conjecture_5b_R1
import Mathlib

/-
  Every n with 1002 < n ≤ 1152 satisfies the leftover claim H2 of OeisA229969.conjecture_5b.R1, by explicit witnesses.
  The leftover is every n > 1152.
-/

namespace OMA.R_OeisA229969_conjecture_5b_R1_H2_R1

private theorem exists_1003 (h2 : 1003 > 2) (h16 : 1003 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1003 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 192, 810, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1004 (h2 : 1004 > 2) (h16 : 1004 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1004 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 174, 828, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1005 (h2 : 1005 > 2) (h16 : 1005 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1005 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 28, 976, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1006 (h2 : 1006 > 2) (h16 : 1006 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1006 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 18, 986, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1007 (h2 : 1007 > 2) (h16 : 1007 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1007 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 70, 936, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1008 (h2 : 1008 > 2) (h16 : 1008 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1008 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 56, 950, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1009 (h2 : 1009 > 2) (h16 : 1009 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1009 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 12, 996, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1010 (h2 : 1010 > 2) (h16 : 1010 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1010 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 1, 1008, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1011 (h2 : 1011 > 2) (h16 : 1011 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1011 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 2, 1008, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1012 (h2 : 1012 > 2) (h16 : 1012 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1012 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 2, 1008, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1013 (h2 : 1013 > 2) (h16 : 1013 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1013 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 16, 996, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1014 (h2 : 1014 > 2) (h16 : 1014 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1014 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 1, 1012, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1015 (h2 : 1015 > 2) (h16 : 1015 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1015 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 18, 996, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1016 (h2 : 1016 > 2) (h16 : 1016 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1016 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 18, 996, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1017 (h2 : 1017 > 2) (h16 : 1017 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1017 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 4, 1012, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1018 (h2 : 1018 > 2) (h16 : 1018 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1018 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 2, 1014, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1019 (h2 : 1019 > 2) (h16 : 1019 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1019 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 6, 1012, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1020 (h2 : 1020 > 2) (h16 : 1020 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1020 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 1, 1018, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1021 (h2 : 1021 > 2) (h16 : 1021 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1021 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 12, 1008, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1022 (h2 : 1022 > 2) (h16 : 1022 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1022 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 1, 1020, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1023 (h2 : 1023 > 2) (h16 : 1023 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1023 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 4, 1018, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1024 (h2 : 1024 > 2) (h16 : 1024 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1024 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 224, 798, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1025 (h2 : 1025 > 2) (h16 : 1025 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1025 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 196, 828, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1026 (h2 : 1026 > 2) (h16 : 1026 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1026 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 86, 938, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1027 (h2 : 1027 > 2) (h16 : 1027 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1027 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 6, 1020, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1028 (h2 : 1028 > 2) (h16 : 1028 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1028 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 30, 996, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1029 (h2 : 1029 > 2) (h16 : 1029 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1029 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 10, 1018, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1030 (h2 : 1030 > 2) (h16 : 1030 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1030 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 2, 1026, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1031 (h2 : 1031 > 2) (h16 : 1031 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1031 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 18, 1012, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1032 (h2 : 1032 > 2) (h16 : 1032 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1032 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 1, 1030, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1033 (h2 : 1033 > 2) (h16 : 1033 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1033 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 12, 1020, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1034 (h2 : 1034 > 2) (h16 : 1034 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1034 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 1, 1032, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1035 (h2 : 1035 > 2) (h16 : 1035 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1035 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 106, 928, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1036 (h2 : 1036 > 2) (h16 : 1036 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1036 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 8, 1026, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1037 (h2 : 1037 > 2) (h16 : 1037 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1037 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 4, 1032, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1038 (h2 : 1038 > 2) (h16 : 1038 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1038 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 2, 1034, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1039 (h2 : 1039 > 2) (h16 : 1039 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1039 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 30, 1008, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1040 (h2 : 1040 > 2) (h16 : 1040 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1040 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 1, 1038, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1041 (h2 : 1041 > 2) (h16 : 1041 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1041 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 10, 1030, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1042 (h2 : 1042 > 2) (h16 : 1042 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1042 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 140, 900, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1043 (h2 : 1043 > 2) (h16 : 1043 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1043 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 4, 1038, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1044 (h2 : 1044 > 2) (h16 : 1044 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1044 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 2, 1040, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1045 (h2 : 1045 > 2) (h16 : 1045 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1045 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 6, 1038, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1046 (h2 : 1046 > 2) (h16 : 1046 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1046 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 48, 996, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1047 (h2 : 1047 > 2) (h16 : 1047 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1047 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 16, 1030, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1048 (h2 : 1048 > 2) (h16 : 1048 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1048 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 2, 1044, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1049 (h2 : 1049 > 2) (h16 : 1049 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1049 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 18, 1030, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1050 (h2 : 1050 > 2) (h16 : 1050 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1050 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 1, 1048, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1051 (h2 : 1051 > 2) (h16 : 1051 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1051 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 12, 1038, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1052 (h2 : 1052 > 2) (h16 : 1052 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1052 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 1, 1050, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1053 (h2 : 1053 > 2) (h16 : 1053 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1053 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 190, 862, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1054 (h2 : 1054 > 2) (h16 : 1054 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1054 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 8, 1044, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1055 (h2 : 1055 > 2) (h16 : 1055 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1055 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 4, 1050, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1056 (h2 : 1056 > 2) (h16 : 1056 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1056 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 14, 1040, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1057 (h2 : 1057 > 2) (h16 : 1057 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1057 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 6, 1050, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1058 (h2 : 1058 > 2) (h16 : 1058 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1058 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 30, 1026, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1059 (h2 : 1059 > 2) (h16 : 1059 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1059 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 88, 970, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1060 (h2 : 1060 > 2) (h16 : 1060 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1060 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 2, 1056, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1061 (h2 : 1061 > 2) (h16 : 1061 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1061 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 10, 1050, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1062 (h2 : 1062 > 2) (h16 : 1062 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1062 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 1, 1060, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1063 (h2 : 1063 > 2) (h16 : 1063 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1063 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 12, 1050, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1064 (h2 : 1064 > 2) (h16 : 1064 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1064 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 1, 1062, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1065 (h2 : 1065 > 2) (h16 : 1065 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1065 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 4, 1060, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1066 (h2 : 1066 > 2) (h16 : 1066 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1066 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 114, 950, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1067 (h2 : 1067 > 2) (h16 : 1067 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1067 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 6, 1060, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1068 (h2 : 1068 > 2) (h16 : 1068 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1068 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 2, 1064, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1069 (h2 : 1069 > 2) (h16 : 1069 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1069 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 6, 1062, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1070 (h2 : 1070 > 2) (h16 : 1070 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1070 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 1, 1068, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1071 (h2 : 1071 > 2) (h16 : 1071 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1071 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 2, 1068, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1072 (h2 : 1072 > 2) (h16 : 1072 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1072 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 2, 1068, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1073 (h2 : 1073 > 2) (h16 : 1073 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1073 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 4, 1068, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1074 (h2 : 1074 > 2) (h16 : 1074 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1074 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 2, 1070, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1075 (h2 : 1075 > 2) (h16 : 1075 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1075 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 36, 1038, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1076 (h2 : 1076 > 2) (h16 : 1076 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1076 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 18, 1056, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1077 (h2 : 1077 > 2) (h16 : 1077 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1077 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 46, 1030, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1078 (h2 : 1078 > 2) (h16 : 1078 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1078 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 6, 1070, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1079 (h2 : 1079 > 2) (h16 : 1079 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1079 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 16, 1062, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1080 (h2 : 1080 > 2) (h16 : 1080 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1080 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 2, 1076, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1081 (h2 : 1081 > 2) (h16 : 1081 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1081 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 42, 1038, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1082 (h2 : 1082 > 2) (h16 : 1082 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1082 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 210, 870, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1083 (h2 : 1083 > 2) (h16 : 1083 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1083 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 22, 1060, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1084 (h2 : 1084 > 2) (h16 : 1084 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1084 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 2, 1080, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1085 (h2 : 1085 > 2) (h16 : 1085 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1085 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 66, 1018, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1086 (h2 : 1086 > 2) (h16 : 1086 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1086 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 8, 1076, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1087 (h2 : 1087 > 2) (h16 : 1087 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1087 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 150, 936, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1088 (h2 : 1088 > 2) (h16 : 1088 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1088 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 1, 1086, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1089 (h2 : 1089 > 2) (h16 : 1089 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1089 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 70, 1018, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1090 (h2 : 1090 > 2) (h16 : 1090 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1090 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 8, 1080, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1091 (h2 : 1091 > 2) (h16 : 1091 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1091 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 22, 1068, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1092 (h2 : 1092 > 2) (h16 : 1092 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1092 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 1, 1090, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1093 (h2 : 1093 > 2) (h16 : 1093 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1093 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 42, 1050, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1094 (h2 : 1094 > 2) (h16 : 1094 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1094 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 1, 1092, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1095 (h2 : 1095 > 2) (h16 : 1095 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1095 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 148, 946, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1096 (h2 : 1096 > 2) (h16 : 1096 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1096 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 14, 1080, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1097 (h2 : 1097 > 2) (h16 : 1097 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1097 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 10, 1086, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1098 (h2 : 1098 > 2) (h16 : 1098 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1098 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 1, 1096, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1099 (h2 : 1099 > 2) (h16 : 1099 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1099 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 6, 1092, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1100 (h2 : 1100 > 2) (h16 : 1100 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1100 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 18, 1080, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1101 (h2 : 1101 > 2) (h16 : 1101 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1101 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 52, 1048, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1102 (h2 : 1102 > 2) (h16 : 1102 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1102 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 20, 1080, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1103 (h2 : 1103 > 2) (h16 : 1103 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1103 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 6, 1096, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1104 (h2 : 1104 > 2) (h16 : 1104 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1104 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 1, 1102, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1105 (h2 : 1105 > 2) (h16 : 1105 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1105 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 36, 1068, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1106 (h2 : 1106 > 2) (h16 : 1106 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1106 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 36, 1068, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1107 (h2 : 1107 > 2) (h16 : 1107 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1107 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 4, 1102, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1108 (h2 : 1108 > 2) (h16 : 1108 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1108 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 26, 1080, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1109 (h2 : 1109 > 2) (h16 : 1109 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1109 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 22, 1086, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1110 (h2 : 1110 > 2) (h16 : 1110 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1110 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 1, 1108, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1111 (h2 : 1111 > 2) (h16 : 1111 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1111 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 438, 672, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1112 (h2 : 1112 > 2) (h16 : 1112 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1112 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 30, 1080, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1113 (h2 : 1113 > 2) (h16 : 1113 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1113 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 22, 1090, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1114 (h2 : 1114 > 2) (h16 : 1114 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1114 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 2, 1110, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1115 (h2 : 1115 > 2) (h16 : 1115 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1115 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 96, 1018, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1116 (h2 : 1116 > 2) (h16 : 1116 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1116 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 8, 1106, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1117 (h2 : 1117 > 2) (h16 : 1117 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1117 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 180, 936, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1118 (h2 : 1118 > 2) (h16 : 1118 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1118 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 1, 1116, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1119 (h2 : 1119 > 2) (h16 : 1119 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1119 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 22, 1096, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1120 (h2 : 1120 > 2) (h16 : 1120 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1120 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 48, 1070, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1121 (h2 : 1121 > 2) (h16 : 1121 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1121 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 12, 1108, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1122 (h2 : 1122 > 2) (h16 : 1122 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1122 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 2, 1118, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1123 (h2 : 1123 > 2) (h16 : 1123 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1123 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 36, 1086, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1124 (h2 : 1124 > 2) (h16 : 1124 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1124 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 1, 1122, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1125 (h2 : 1125 > 2) (h16 : 1125 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1125 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 16, 1108, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1126 (h2 : 1126 > 2) (h16 : 1126 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1126 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 6, 1118, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1127 (h2 : 1127 > 2) (h16 : 1127 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1127 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 10, 1116, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1128 (h2 : 1128 > 2) (h16 : 1128 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1128 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 56, 1070, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1129 (h2 : 1129 > 2) (h16 : 1129 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1129 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 6, 1122, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1130 (h2 : 1130 > 2) (h16 : 1130 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1130 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 1, 1128, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1131 (h2 : 1131 > 2) (h16 : 1131 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1131 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 70, 1060, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1132 (h2 : 1132 > 2) (h16 : 1132 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1132 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 50, 1080, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1133 (h2 : 1133 > 2) (h16 : 1133 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1133 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 4, 1128, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1134 (h2 : 1134 > 2) (h16 : 1134 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1134 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 56, 1076, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1135 (h2 : 1135 > 2) (h16 : 1135 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1135 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 18, 1116, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1136 (h2 : 1136 > 2) (h16 : 1136 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1136 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 54, 1080, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1137 (h2 : 1137 > 2) (h16 : 1137 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1137 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 196, 940, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1138 (h2 : 1138 > 2) (h16 : 1138 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1138 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 2, 1134, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1139 (h2 : 1139 > 2) (h16 : 1139 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1139 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 52, 1086, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1140 (h2 : 1140 > 2) (h16 : 1140 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1140 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 2, 1136, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1141 (h2 : 1141 > 2) (h16 : 1141 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1141 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 12, 1128, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1142 (h2 : 1142 > 2) (h16 : 1142 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1142 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 30, 1110, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1143 (h2 : 1143 > 2) (h16 : 1143 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1143 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 46, 1096, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1144 (h2 : 1144 > 2) (h16 : 1144 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1144 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 2, 1140, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1145 (h2 : 1145 > 2) (h16 : 1145 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1145 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 16, 1128, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1146 (h2 : 1146 > 2) (h16 : 1146 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1146 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 74, 1070, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1147 (h2 : 1147 > 2) (h16 : 1147 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1147 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 96, 1050, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1148 (h2 : 1148 > 2) (h16 : 1148 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1148 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 6, 1140, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1149 (h2 : 1149 > 2) (h16 : 1149 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1149 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 52, 1096, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1150 (h2 : 1150 > 2) (h16 : 1150 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1150 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 2, 1146, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1151 (h2 : 1151 > 2) (h16 : 1151 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1151 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 58, 1092, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1152 (h2 : 1152 > 2) (h16 : 1152 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1152 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 1, 1150, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_1003_1022 (n : ℕ) (hlo : 1003 ≤ n) (hhi : n ≤ 1022) (h2p : n > 2) (h16p : n ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime := by
  interval_cases n
  · exact exists_1003 h2p h16p
  · exact exists_1004 h2p h16p
  · exact exists_1005 h2p h16p
  · exact exists_1006 h2p h16p
  · exact exists_1007 h2p h16p
  · exact exists_1008 h2p h16p
  · exact exists_1009 h2p h16p
  · exact exists_1010 h2p h16p
  · exact exists_1011 h2p h16p
  · exact exists_1012 h2p h16p
  · exact exists_1013 h2p h16p
  · exact exists_1014 h2p h16p
  · exact exists_1015 h2p h16p
  · exact exists_1016 h2p h16p
  · exact exists_1017 h2p h16p
  · exact exists_1018 h2p h16p
  · exact exists_1019 h2p h16p
  · exact exists_1020 h2p h16p
  · exact exists_1021 h2p h16p
  · exact exists_1022 h2p h16p
private theorem exists_block_1023_1042 (n : ℕ) (hlo : 1023 ≤ n) (hhi : n ≤ 1042) (h2p : n > 2) (h16p : n ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime := by
  interval_cases n
  · exact exists_1023 h2p h16p
  · exact exists_1024 h2p h16p
  · exact exists_1025 h2p h16p
  · exact exists_1026 h2p h16p
  · exact exists_1027 h2p h16p
  · exact exists_1028 h2p h16p
  · exact exists_1029 h2p h16p
  · exact exists_1030 h2p h16p
  · exact exists_1031 h2p h16p
  · exact exists_1032 h2p h16p
  · exact exists_1033 h2p h16p
  · exact exists_1034 h2p h16p
  · exact exists_1035 h2p h16p
  · exact exists_1036 h2p h16p
  · exact exists_1037 h2p h16p
  · exact exists_1038 h2p h16p
  · exact exists_1039 h2p h16p
  · exact exists_1040 h2p h16p
  · exact exists_1041 h2p h16p
  · exact exists_1042 h2p h16p
private theorem exists_block_1043_1062 (n : ℕ) (hlo : 1043 ≤ n) (hhi : n ≤ 1062) (h2p : n > 2) (h16p : n ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime := by
  interval_cases n
  · exact exists_1043 h2p h16p
  · exact exists_1044 h2p h16p
  · exact exists_1045 h2p h16p
  · exact exists_1046 h2p h16p
  · exact exists_1047 h2p h16p
  · exact exists_1048 h2p h16p
  · exact exists_1049 h2p h16p
  · exact exists_1050 h2p h16p
  · exact exists_1051 h2p h16p
  · exact exists_1052 h2p h16p
  · exact exists_1053 h2p h16p
  · exact exists_1054 h2p h16p
  · exact exists_1055 h2p h16p
  · exact exists_1056 h2p h16p
  · exact exists_1057 h2p h16p
  · exact exists_1058 h2p h16p
  · exact exists_1059 h2p h16p
  · exact exists_1060 h2p h16p
  · exact exists_1061 h2p h16p
  · exact exists_1062 h2p h16p
private theorem exists_block_1063_1082 (n : ℕ) (hlo : 1063 ≤ n) (hhi : n ≤ 1082) (h2p : n > 2) (h16p : n ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime := by
  interval_cases n
  · exact exists_1063 h2p h16p
  · exact exists_1064 h2p h16p
  · exact exists_1065 h2p h16p
  · exact exists_1066 h2p h16p
  · exact exists_1067 h2p h16p
  · exact exists_1068 h2p h16p
  · exact exists_1069 h2p h16p
  · exact exists_1070 h2p h16p
  · exact exists_1071 h2p h16p
  · exact exists_1072 h2p h16p
  · exact exists_1073 h2p h16p
  · exact exists_1074 h2p h16p
  · exact exists_1075 h2p h16p
  · exact exists_1076 h2p h16p
  · exact exists_1077 h2p h16p
  · exact exists_1078 h2p h16p
  · exact exists_1079 h2p h16p
  · exact exists_1080 h2p h16p
  · exact exists_1081 h2p h16p
  · exact exists_1082 h2p h16p
private theorem exists_block_1083_1102 (n : ℕ) (hlo : 1083 ≤ n) (hhi : n ≤ 1102) (h2p : n > 2) (h16p : n ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime := by
  interval_cases n
  · exact exists_1083 h2p h16p
  · exact exists_1084 h2p h16p
  · exact exists_1085 h2p h16p
  · exact exists_1086 h2p h16p
  · exact exists_1087 h2p h16p
  · exact exists_1088 h2p h16p
  · exact exists_1089 h2p h16p
  · exact exists_1090 h2p h16p
  · exact exists_1091 h2p h16p
  · exact exists_1092 h2p h16p
  · exact exists_1093 h2p h16p
  · exact exists_1094 h2p h16p
  · exact exists_1095 h2p h16p
  · exact exists_1096 h2p h16p
  · exact exists_1097 h2p h16p
  · exact exists_1098 h2p h16p
  · exact exists_1099 h2p h16p
  · exact exists_1100 h2p h16p
  · exact exists_1101 h2p h16p
  · exact exists_1102 h2p h16p
private theorem exists_block_1103_1122 (n : ℕ) (hlo : 1103 ≤ n) (hhi : n ≤ 1122) (h2p : n > 2) (h16p : n ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime := by
  interval_cases n
  · exact exists_1103 h2p h16p
  · exact exists_1104 h2p h16p
  · exact exists_1105 h2p h16p
  · exact exists_1106 h2p h16p
  · exact exists_1107 h2p h16p
  · exact exists_1108 h2p h16p
  · exact exists_1109 h2p h16p
  · exact exists_1110 h2p h16p
  · exact exists_1111 h2p h16p
  · exact exists_1112 h2p h16p
  · exact exists_1113 h2p h16p
  · exact exists_1114 h2p h16p
  · exact exists_1115 h2p h16p
  · exact exists_1116 h2p h16p
  · exact exists_1117 h2p h16p
  · exact exists_1118 h2p h16p
  · exact exists_1119 h2p h16p
  · exact exists_1120 h2p h16p
  · exact exists_1121 h2p h16p
  · exact exists_1122 h2p h16p
private theorem exists_block_1123_1142 (n : ℕ) (hlo : 1123 ≤ n) (hhi : n ≤ 1142) (h2p : n > 2) (h16p : n ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime := by
  interval_cases n
  · exact exists_1123 h2p h16p
  · exact exists_1124 h2p h16p
  · exact exists_1125 h2p h16p
  · exact exists_1126 h2p h16p
  · exact exists_1127 h2p h16p
  · exact exists_1128 h2p h16p
  · exact exists_1129 h2p h16p
  · exact exists_1130 h2p h16p
  · exact exists_1131 h2p h16p
  · exact exists_1132 h2p h16p
  · exact exists_1133 h2p h16p
  · exact exists_1134 h2p h16p
  · exact exists_1135 h2p h16p
  · exact exists_1136 h2p h16p
  · exact exists_1137 h2p h16p
  · exact exists_1138 h2p h16p
  · exact exists_1139 h2p h16p
  · exact exists_1140 h2p h16p
  · exact exists_1141 h2p h16p
  · exact exists_1142 h2p h16p
private theorem exists_block_1143_1152 (n : ℕ) (hlo : 1143 ≤ n) (hhi : n ≤ 1152) (h2p : n > 2) (h16p : n ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime := by
  interval_cases n
  · exact exists_1143 h2p h16p
  · exact exists_1144 h2p h16p
  · exact exists_1145 h2p h16p
  · exact exists_1146 h2p h16p
  · exact exists_1147 h2p h16p
  · exact exists_1148 h2p h16p
  · exact exists_1149 h2p h16p
  · exact exists_1150 h2p h16p
  · exact exists_1151 h2p h16p
  · exact exists_1152 h2p h16p

private theorem exists_of_range (n : ℕ) (hn : 1002 < n) (hN : n ≤ 1152) (h2p : n > 2) (h16p : n ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime := by
  rcases Nat.lt_or_ge n 1023 with h1023 | h1023
  · exact exists_block_1003_1022 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h1023) h2p h16p
  rcases Nat.lt_or_ge n 1043 with h1043 | h1043
  · exact exists_block_1023_1042 n h1023 (Nat.lt_succ_iff.mp h1043) h2p h16p
  rcases Nat.lt_or_ge n 1063 with h1063 | h1063
  · exact exists_block_1043_1062 n h1043 (Nat.lt_succ_iff.mp h1063) h2p h16p
  rcases Nat.lt_or_ge n 1083 with h1083 | h1083
  · exact exists_block_1063_1082 n h1063 (Nat.lt_succ_iff.mp h1083) h2p h16p
  rcases Nat.lt_or_ge n 1103 with h1103 | h1103
  · exact exists_block_1083_1102 n h1083 (Nat.lt_succ_iff.mp h1103) h2p h16p
  rcases Nat.lt_or_ge n 1123 with h1123 | h1123
  · exact exists_block_1103_1122 n h1103 (Nat.lt_succ_iff.mp h1123) h2p h16p
  rcases Nat.lt_or_ge n 1143 with h1143 | h1143
  · exact exists_block_1123_1142 n h1123 (Nat.lt_succ_iff.mp h1143) h2p h16p
  exact exists_block_1143_1152 n h1143 hN h2p h16p

def H1 : Prop :=
  ∀ n : ℕ, 1002 < n → n ≤ 1152 → n > 2 → n ≠ 16 →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 1152 < n → n > 2 → n ≠ 16 →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime

theorem H1_holds : H1 := by
  intro n hn hN h2p h16p
  exact exists_of_range n hn hN h2p h16p

theorem main : H1 → H2 → OMA.R_OeisA229969_conjecture_5b_R1.H2 := by
  intro h1 h2 n h2p h16p hn
  rcases Nat.lt_or_ge 1152 n with h | h
  · exact h2 n h h2p h16p
  · exact h1 n hn h h2p h16p

end OMA.R_OeisA229969_conjecture_5b_R1_H2_R1
