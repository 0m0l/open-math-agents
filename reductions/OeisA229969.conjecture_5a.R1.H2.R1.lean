import OMAReductions.R_OeisA229969_conjecture_5a_R1
import Mathlib

/-
  Every n with 1005 < n ≤ 1155 satisfies the leftover claim H2 of OeisA229969.conjecture_5a.R1, by explicit witnesses.
  The leftover is every n > 1155.
-/

namespace OMA.R_OeisA229969_conjecture_5a_R1_H2_R1

private theorem exists_1006 (h5 : 1006 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1006 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 2, 1002, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1007 (h5 : 1007 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1007 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 225, 780, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1008 (h5 : 1008 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1008 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 4, 1002, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1009 (h5 : 1009 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1009 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨6, 28, 975, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1010 (h5 : 1010 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1010 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 2, 1006, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1011 (h5 : 1011 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1011 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 7, 1002, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1012 (h5 : 1012 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1012 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨6, 4, 1002, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1013 (h5 : 1013 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1013 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 2, 1009, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1014 (h5 : 1014 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1014 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 100, 912, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1015 (h5 : 1015 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1015 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨6, 4, 1005, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1016 (h5 : 1016 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1016 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 120, 894, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1017 (h5 : 1017 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1017 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 6, 1009, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1018 (h5 : 1018 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1018 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 2, 1014, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1019 (h5 : 1019 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1019 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 2, 1015, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1020 (h5 : 1020 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1020 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 12, 1006, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1021 (h5 : 1021 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1021 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨6, 25, 990, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1022 (h5 : 1022 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1022 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 54, 966, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1023 (h5 : 1023 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1023 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 6, 1015, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1024 (h5 : 1024 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1024 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 2, 1020, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1025 (h5 : 1025 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1025 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 36, 987, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1026 (h5 : 1026 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1026 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 4, 1020, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1027 (h5 : 1027 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1027 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨6, 12, 1009, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1028 (h5 : 1028 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1028 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 90, 936, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1029 (h5 : 1029 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1029 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 37, 990, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1030 (h5 : 1030 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1030 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨6, 40, 984, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1031 (h5 : 1031 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1031 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 2, 1027, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1032 (h5 : 1032 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1032 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 16, 1014, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1033 (h5 : 1033 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1033 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨6, 10, 1017, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1034 (h5 : 1034 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1034 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 12, 1020, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1035 (h5 : 1035 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1035 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 57, 976, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1036 (h5 : 1036 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1036 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 2, 1032, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1037 (h5 : 1037 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1037 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 15, 1020, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1038 (h5 : 1038 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1038 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 4, 1032, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1039 (h5 : 1039 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1039 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 2, 1035, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1040 (h5 : 1040 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1040 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 132, 906, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1041 (h5 : 1041 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1041 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 4, 1035, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1042 (h5 : 1042 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1042 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨6, 84, 952, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1043 (h5 : 1043 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1043 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 21, 1020, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1044 (h5 : 1044 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1044 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 42, 1000, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1045 (h5 : 1045 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1045 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 2, 1041, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1046 (h5 : 1046 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1046 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 2, 1042, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1047 (h5 : 1047 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1047 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 30, 1015, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1048 (h5 : 1048 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1048 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 2, 1044, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1049 (h5 : 1049 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1049 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 2, 1045, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1050 (h5 : 1050 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1050 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 112, 936, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1051 (h5 : 1051 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1051 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨6, 30, 1015, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1052 (h5 : 1052 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1052 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 6, 1044, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1053 (h5 : 1053 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1053 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 6, 1045, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1054 (h5 : 1054 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1054 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 2, 1050, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1055 (h5 : 1055 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1055 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 12, 1041, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1056 (h5 : 1056 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1056 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 12, 1042, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1057 (h5 : 1057 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1057 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨6, 1, 1050, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1058 (h5 : 1058 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1058 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 6, 1050, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1059 (h5 : 1059 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1059 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 7, 1050, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1060 (h5 : 1060 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1060 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 2, 1056, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1061 (h5 : 1061 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1061 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 2, 1057, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1062 (h5 : 1062 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1062 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 10, 1050, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1063 (h5 : 1063 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1063 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨6, 4, 1053, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1064 (h5 : 1064 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1064 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 42, 1020, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1065 (h5 : 1065 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1065 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 21, 1042, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1066 (h5 : 1066 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1066 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨6, 10, 1050, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1067 (h5 : 1067 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1067 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 15, 1050, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1068 (h5 : 1068 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1068 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 10, 1056, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1069 (h5 : 1069 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1069 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 2, 1065, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1070 (h5 : 1070 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1070 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 2, 1066, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1071 (h5 : 1071 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1071 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 4, 1065, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1072 (h5 : 1072 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1072 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨6, 12, 1054, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1073 (h5 : 1073 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1073 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 2, 1069, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1074 (h5 : 1074 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1074 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 22, 1050, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1075 (h5 : 1075 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1075 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 2, 1071, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1076 (h5 : 1076 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1076 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 2, 1072, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1077 (h5 : 1077 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1077 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 4, 1071, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1078 (h5 : 1078 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1078 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨6, 22, 1050, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1079 (h5 : 1079 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1079 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 27, 1050, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1080 (h5 : 1080 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1080 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 12, 1066, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1081 (h5 : 1081 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1081 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 2, 1077, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1082 (h5 : 1082 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1082 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 24, 1056, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1083 (h5 : 1083 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1083 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 10, 1071, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1084 (h5 : 1084 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1084 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨6, 18, 1060, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1085 (h5 : 1085 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1085 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 2, 1081, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1086 (h5 : 1086 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1086 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 40, 1044, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1087 (h5 : 1087 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1087 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨6, 22, 1059, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1088 (h5 : 1088 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1088 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 36, 1050, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1089 (h5 : 1089 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1089 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 42, 1045, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1090 (h5 : 1090 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1090 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨6, 40, 1044, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1091 (h5 : 1091 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1091 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 12, 1077, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1092 (h5 : 1092 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1092 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 24, 1066, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1093 (h5 : 1093 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1093 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨6, 12, 1075, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1094 (h5 : 1094 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1094 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 2, 1090, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1095 (h5 : 1095 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1095 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 16, 1077, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1096 (h5 : 1096 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1096 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨6, 30, 1060, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1097 (h5 : 1097 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1097 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 24, 1071, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1098 (h5 : 1098 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1098 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 40, 1056, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1099 (h5 : 1099 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1099 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨6, 1, 1092, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1100 (h5 : 1100 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1100 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 42, 1056, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1101 (h5 : 1101 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1101 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 30, 1069, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1102 (h5 : 1102 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1102 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨6, 42, 1054, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1103 (h5 : 1103 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1103 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 24, 1077, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1104 (h5 : 1104 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1104 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 30, 1072, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1105 (h5 : 1105 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1105 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨6, 7, 1092, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1106 (h5 : 1106 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1106 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 2, 1102, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1107 (h5 : 1107 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1107 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 15, 1090, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1108 (h5 : 1108 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1108 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 2, 1104, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1109 (h5 : 1109 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1109 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 30, 1077, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1110 (h5 : 1110 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1110 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 42, 1066, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1111 (h5 : 1111 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1111 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 2, 1107, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1112 (h5 : 1112 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1112 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 66, 1044, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1113 (h5 : 1113 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1113 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 7, 1104, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1114 (h5 : 1114 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1114 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨6, 58, 1050, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1115 (h5 : 1115 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1115 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 2, 1111, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1116 (h5 : 1116 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1116 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 70, 1044, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1117 (h5 : 1117 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1117 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨6, 1, 1110, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1118 (h5 : 1118 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1118 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 96, 1020, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1119 (h5 : 1119 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1119 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 10, 1107, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1120 (h5 : 1120 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1120 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨6, 22, 1092, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1121 (h5 : 1121 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1121 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 42, 1077, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1122 (h5 : 1122 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1122 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 100, 1020, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1123 (h5 : 1123 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1123 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 2, 1119, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1124 (h5 : 1124 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1124 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 2, 1120, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1125 (h5 : 1125 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1125 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 3, 1120, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1126 (h5 : 1126 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1126 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 2, 1122, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1127 (h5 : 1127 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1127 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 84, 1041, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1128 (h5 : 1128 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1128 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 6, 1120, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1129 (h5 : 1129 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1129 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨6, 3, 1120, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1130 (h5 : 1130 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1130 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 2, 1126, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1131 (h5 : 1131 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1131 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 7, 1122, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1132 (h5 : 1132 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1132 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨6, 82, 1044, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1133 (h5 : 1133 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1133 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 66, 1065, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1134 (h5 : 1134 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1134 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 42, 1090, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1135 (h5 : 1135 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1135 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨6, 9, 1120, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1136 (h5 : 1136 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1136 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 12, 1122, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1137 (h5 : 1137 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1137 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 9, 1126, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1138 (h5 : 1138 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1138 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 2, 1134, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1139 (h5 : 1139 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1139 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 2, 1135, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1140 (h5 : 1140 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1140 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 36, 1102, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1141 (h5 : 1141 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1141 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 2, 1137, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1142 (h5 : 1142 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1142 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 6, 1134, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1143 (h5 : 1143 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1143 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 4, 1137, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1144 (h5 : 1144 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1144 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨6, 28, 1110, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1145 (h5 : 1145 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1145 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 2, 1141, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1146 (h5 : 1146 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1146 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 22, 1122, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1147 (h5 : 1147 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1147 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨6, 3, 1138, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1148 (h5 : 1148 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1148 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 2, 1144, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1149 (h5 : 1149 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1149 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 10, 1137, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1150 (h5 : 1150 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1150 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨6, 52, 1092, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1151 (h5 : 1151 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1151 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 2, 1147, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1152 (h5 : 1152 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1152 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 6, 1144, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1153 (h5 : 1153 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1153 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 2, 1149, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1154 (h5 : 1154 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1154 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 132, 1020, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1155 (h5 : 1155 > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1155 ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime :=
  ⟨2, 12, 1141, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_1006_1025 (n : ℕ) (hlo : 1006 ≤ n) (hhi : n ≤ 1025) (h5p : n > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime := by
  interval_cases n
  · exact exists_1006 h5p
  · exact exists_1007 h5p
  · exact exists_1008 h5p
  · exact exists_1009 h5p
  · exact exists_1010 h5p
  · exact exists_1011 h5p
  · exact exists_1012 h5p
  · exact exists_1013 h5p
  · exact exists_1014 h5p
  · exact exists_1015 h5p
  · exact exists_1016 h5p
  · exact exists_1017 h5p
  · exact exists_1018 h5p
  · exact exists_1019 h5p
  · exact exists_1020 h5p
  · exact exists_1021 h5p
  · exact exists_1022 h5p
  · exact exists_1023 h5p
  · exact exists_1024 h5p
  · exact exists_1025 h5p
private theorem exists_block_1026_1045 (n : ℕ) (hlo : 1026 ≤ n) (hhi : n ≤ 1045) (h5p : n > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime := by
  interval_cases n
  · exact exists_1026 h5p
  · exact exists_1027 h5p
  · exact exists_1028 h5p
  · exact exists_1029 h5p
  · exact exists_1030 h5p
  · exact exists_1031 h5p
  · exact exists_1032 h5p
  · exact exists_1033 h5p
  · exact exists_1034 h5p
  · exact exists_1035 h5p
  · exact exists_1036 h5p
  · exact exists_1037 h5p
  · exact exists_1038 h5p
  · exact exists_1039 h5p
  · exact exists_1040 h5p
  · exact exists_1041 h5p
  · exact exists_1042 h5p
  · exact exists_1043 h5p
  · exact exists_1044 h5p
  · exact exists_1045 h5p
private theorem exists_block_1046_1065 (n : ℕ) (hlo : 1046 ≤ n) (hhi : n ≤ 1065) (h5p : n > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime := by
  interval_cases n
  · exact exists_1046 h5p
  · exact exists_1047 h5p
  · exact exists_1048 h5p
  · exact exists_1049 h5p
  · exact exists_1050 h5p
  · exact exists_1051 h5p
  · exact exists_1052 h5p
  · exact exists_1053 h5p
  · exact exists_1054 h5p
  · exact exists_1055 h5p
  · exact exists_1056 h5p
  · exact exists_1057 h5p
  · exact exists_1058 h5p
  · exact exists_1059 h5p
  · exact exists_1060 h5p
  · exact exists_1061 h5p
  · exact exists_1062 h5p
  · exact exists_1063 h5p
  · exact exists_1064 h5p
  · exact exists_1065 h5p
private theorem exists_block_1066_1085 (n : ℕ) (hlo : 1066 ≤ n) (hhi : n ≤ 1085) (h5p : n > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime := by
  interval_cases n
  · exact exists_1066 h5p
  · exact exists_1067 h5p
  · exact exists_1068 h5p
  · exact exists_1069 h5p
  · exact exists_1070 h5p
  · exact exists_1071 h5p
  · exact exists_1072 h5p
  · exact exists_1073 h5p
  · exact exists_1074 h5p
  · exact exists_1075 h5p
  · exact exists_1076 h5p
  · exact exists_1077 h5p
  · exact exists_1078 h5p
  · exact exists_1079 h5p
  · exact exists_1080 h5p
  · exact exists_1081 h5p
  · exact exists_1082 h5p
  · exact exists_1083 h5p
  · exact exists_1084 h5p
  · exact exists_1085 h5p
private theorem exists_block_1086_1105 (n : ℕ) (hlo : 1086 ≤ n) (hhi : n ≤ 1105) (h5p : n > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime := by
  interval_cases n
  · exact exists_1086 h5p
  · exact exists_1087 h5p
  · exact exists_1088 h5p
  · exact exists_1089 h5p
  · exact exists_1090 h5p
  · exact exists_1091 h5p
  · exact exists_1092 h5p
  · exact exists_1093 h5p
  · exact exists_1094 h5p
  · exact exists_1095 h5p
  · exact exists_1096 h5p
  · exact exists_1097 h5p
  · exact exists_1098 h5p
  · exact exists_1099 h5p
  · exact exists_1100 h5p
  · exact exists_1101 h5p
  · exact exists_1102 h5p
  · exact exists_1103 h5p
  · exact exists_1104 h5p
  · exact exists_1105 h5p
private theorem exists_block_1106_1125 (n : ℕ) (hlo : 1106 ≤ n) (hhi : n ≤ 1125) (h5p : n > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime := by
  interval_cases n
  · exact exists_1106 h5p
  · exact exists_1107 h5p
  · exact exists_1108 h5p
  · exact exists_1109 h5p
  · exact exists_1110 h5p
  · exact exists_1111 h5p
  · exact exists_1112 h5p
  · exact exists_1113 h5p
  · exact exists_1114 h5p
  · exact exists_1115 h5p
  · exact exists_1116 h5p
  · exact exists_1117 h5p
  · exact exists_1118 h5p
  · exact exists_1119 h5p
  · exact exists_1120 h5p
  · exact exists_1121 h5p
  · exact exists_1122 h5p
  · exact exists_1123 h5p
  · exact exists_1124 h5p
  · exact exists_1125 h5p
private theorem exists_block_1126_1145 (n : ℕ) (hlo : 1126 ≤ n) (hhi : n ≤ 1145) (h5p : n > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime := by
  interval_cases n
  · exact exists_1126 h5p
  · exact exists_1127 h5p
  · exact exists_1128 h5p
  · exact exists_1129 h5p
  · exact exists_1130 h5p
  · exact exists_1131 h5p
  · exact exists_1132 h5p
  · exact exists_1133 h5p
  · exact exists_1134 h5p
  · exact exists_1135 h5p
  · exact exists_1136 h5p
  · exact exists_1137 h5p
  · exact exists_1138 h5p
  · exact exists_1139 h5p
  · exact exists_1140 h5p
  · exact exists_1141 h5p
  · exact exists_1142 h5p
  · exact exists_1143 h5p
  · exact exists_1144 h5p
  · exact exists_1145 h5p
private theorem exists_block_1146_1155 (n : ℕ) (hlo : 1146 ≤ n) (hhi : n ≤ 1155) (h5p : n > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime := by
  interval_cases n
  · exact exists_1146 h5p
  · exact exists_1147 h5p
  · exact exists_1148 h5p
  · exact exists_1149 h5p
  · exact exists_1150 h5p
  · exact exists_1151 h5p
  · exact exists_1152 h5p
  · exact exists_1153 h5p
  · exact exists_1154 h5p
  · exact exists_1155 h5p

private theorem exists_of_range (n : ℕ) (hn : 1005 < n) (hN : n ≤ 1155) (h5p : n > 5) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime := by
  rcases Nat.lt_or_ge n 1026 with h1026 | h1026
  · exact exists_block_1006_1025 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h1026) h5p
  rcases Nat.lt_or_ge n 1046 with h1046 | h1046
  · exact exists_block_1026_1045 n h1026 (Nat.lt_succ_iff.mp h1046) h5p
  rcases Nat.lt_or_ge n 1066 with h1066 | h1066
  · exact exists_block_1046_1065 n h1046 (Nat.lt_succ_iff.mp h1066) h5p
  rcases Nat.lt_or_ge n 1086 with h1086 | h1086
  · exact exists_block_1066_1085 n h1066 (Nat.lt_succ_iff.mp h1086) h5p
  rcases Nat.lt_or_ge n 1106 with h1106 | h1106
  · exact exists_block_1086_1105 n h1086 (Nat.lt_succ_iff.mp h1106) h5p
  rcases Nat.lt_or_ge n 1126 with h1126 | h1126
  · exact exists_block_1106_1125 n h1106 (Nat.lt_succ_iff.mp h1126) h5p
  rcases Nat.lt_or_ge n 1146 with h1146 | h1146
  · exact exists_block_1126_1145 n h1126 (Nat.lt_succ_iff.mp h1146) h5p
  exact exists_block_1146_1155 n h1146 hN h5p

def H1 : Prop :=
  ∀ n : ℕ, 1005 < n → n ≤ 1155 → n > 5 →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 1155 < n → n > 5 →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime

theorem H1_holds : H1 := by
  intro n hn hN h5p
  exact exists_of_range n hn hN h5p

theorem main : H1 → H2 → OMA.R_OeisA229969_conjecture_5a_R1.H2 := by
  intro h1 h2 n h5p hn
  rcases Nat.lt_or_ge 1155 n with h | h
  · exact h2 n h h5p
  · exact h1 n hn h h5p

end OMA.R_OeisA229969_conjecture_5a_R1_H2_R1
