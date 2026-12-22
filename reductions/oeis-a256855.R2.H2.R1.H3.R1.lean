import OMAReductions.R_oeis_a256855_R2_H2_R1
import Mathlib

/-
  Every n with 1000 < n ≤ 1150: n = x(3x+1)/2 + 3y(3y+1)/2 + z(3z+1)/2 with x, y ≥ 0 and z an integer.
  The leftover is every n > 1150.
-/

namespace OMA.R_oeis_a256855_R2_H2_R1_H3_R1

private theorem exists_1001 : ∃ x y : ℕ, ∃ z : ℤ, (1001 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 0, -26, by norm_num⟩
private theorem exists_1002 : ∃ x y : ℕ, ∃ z : ℤ, (1002 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 13, 12, by norm_num⟩
private theorem exists_1003 : ∃ x y : ℕ, ∃ z : ℤ, (1003 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 4, -25, by norm_num⟩
private theorem exists_1004 : ∃ x y : ℕ, ∃ z : ℤ, (1004 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨1, 13, 12, by norm_num⟩
private theorem exists_1005 : ∃ x y : ℕ, ∃ z : ℤ, (1005 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨1, 4, -25, by norm_num⟩
private theorem exists_1006 : ∃ x y : ℕ, ∃ z : ℤ, (1006 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨4, 14, 7, by norm_num⟩
private theorem exists_1007 : ∃ x y : ℕ, ∃ z : ℤ, (1007 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 1, -26, by norm_num⟩
private theorem exists_1008 : ∃ x y : ℕ, ∃ z : ℤ, (1008 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨2, 0, -26, by norm_num⟩
private theorem exists_1009 : ∃ x y : ℕ, ∃ z : ℤ, (1009 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨1, 1, -26, by norm_num⟩
private theorem exists_1010 : ∃ x y : ℕ, ∃ z : ℤ, (1010 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨2, 4, -25, by norm_num⟩
private theorem exists_1011 : ∃ x y : ℕ, ∃ z : ℤ, (1011 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 12, 15, by norm_num⟩
private theorem exists_1012 : ∃ x y : ℕ, ∃ z : ℤ, (1012 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨3, 10, -19, by norm_num⟩
private theorem exists_1013 : ∃ x y : ℕ, ∃ z : ℤ, (1013 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 7, -23, by norm_num⟩
private theorem exists_1014 : ∃ x y : ℕ, ∃ z : ℤ, (1014 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨2, 1, -26, by norm_num⟩
private theorem exists_1015 : ∃ x y : ℕ, ∃ z : ℤ, (1015 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 8, -22, by norm_num⟩
private theorem exists_1016 : ∃ x y : ℕ, ∃ z : ℤ, (1016 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 10, 19, by norm_num⟩
private theorem exists_1017 : ∃ x y : ℕ, ∃ z : ℤ, (1017 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨1, 8, -22, by norm_num⟩
private theorem exists_1018 : ∃ x y : ℕ, ∃ z : ℤ, (1018 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨1, 10, 19, by norm_num⟩
private theorem exists_1019 : ∃ x y : ℕ, ∃ z : ℤ, (1019 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨7, 10, -18, by norm_num⟩
private theorem exists_1020 : ∃ x y : ℕ, ∃ z : ℤ, (1020 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 14, -9, by norm_num⟩
private theorem exists_1021 : ∃ x y : ℕ, ∃ z : ℤ, (1021 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨4, 3, 25, by norm_num⟩
private theorem exists_1022 : ∃ x y : ℕ, ∃ z : ℤ, (1022 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 2, -26, by norm_num⟩
private theorem exists_1023 : ∃ x y : ℕ, ∃ z : ℤ, (1023 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 6, -24, by norm_num⟩
private theorem exists_1024 : ∃ x y : ℕ, ∃ z : ℤ, (1024 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨1, 2, -26, by norm_num⟩
private theorem exists_1025 : ∃ x y : ℕ, ∃ z : ℤ, (1025 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨1, 6, -24, by norm_num⟩
private theorem exists_1026 : ∃ x y : ℕ, ∃ z : ℤ, (1026 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨3, 12, 15, by norm_num⟩
private theorem exists_1027 : ∃ x y : ℕ, ∃ z : ℤ, (1027 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 0, 26, by norm_num⟩
private theorem exists_1028 : ∃ x y : ℕ, ∃ z : ℤ, (1028 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 4, 25, by norm_num⟩
private theorem exists_1029 : ∃ x y : ℕ, ∃ z : ℤ, (1029 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 9, -21, by norm_num⟩
private theorem exists_1030 : ∃ x y : ℕ, ∃ z : ℤ, (1030 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨1, 4, 25, by norm_num⟩
private theorem exists_1031 : ∃ x y : ℕ, ∃ z : ℤ, (1031 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨1, 9, -21, by norm_num⟩
private theorem exists_1032 : ∃ x y : ℕ, ∃ z : ℤ, (1032 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨9, 11, 15, by norm_num⟩
private theorem exists_1033 : ∃ x y : ℕ, ∃ z : ℤ, (1033 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 1, 26, by norm_num⟩
private theorem exists_1034 : ∃ x y : ℕ, ∃ z : ℤ, (1034 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨2, 0, 26, by norm_num⟩
private theorem exists_1035 : ∃ x y : ℕ, ∃ z : ℤ, (1035 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 15, 0, by norm_num⟩
private theorem exists_1036 : ∃ x y : ℕ, ∃ z : ℤ, (1036 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 7, 23, by norm_num⟩
private theorem exists_1037 : ∃ x y : ℕ, ∃ z : ℤ, (1037 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 8, 22, by norm_num⟩
private theorem exists_1038 : ∃ x y : ℕ, ∃ z : ℤ, (1038 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 11, -18, by norm_num⟩
private theorem exists_1039 : ∃ x y : ℕ, ∃ z : ℤ, (1039 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨1, 8, 22, by norm_num⟩
private theorem exists_1040 : ∃ x y : ℕ, ∃ z : ℤ, (1040 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 13, 13, by norm_num⟩
private theorem exists_1041 : ∃ x y : ℕ, ∃ z : ℤ, (1041 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨4, 8, -22, by norm_num⟩
private theorem exists_1042 : ∃ x y : ℕ, ∃ z : ℤ, (1042 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 12, -16, by norm_num⟩
private theorem exists_1043 : ∃ x y : ℕ, ∃ z : ℤ, (1043 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨2, 7, 23, by norm_num⟩
private theorem exists_1044 : ∃ x y : ℕ, ∃ z : ℤ, (1044 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨1, 12, -16, by norm_num⟩
private theorem exists_1045 : ∃ x y : ℕ, ∃ z : ℤ, (1045 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 5, -25, by norm_num⟩
private theorem exists_1046 : ∃ x y : ℕ, ∃ z : ℤ, (1046 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 3, -26, by norm_num⟩
private theorem exists_1047 : ∃ x y : ℕ, ∃ z : ℤ, (1047 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 6, 24, by norm_num⟩
private theorem exists_1048 : ∃ x y : ℕ, ∃ z : ℤ, (1048 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 2, 26, by norm_num⟩
private theorem exists_1049 : ∃ x y : ℕ, ∃ z : ℤ, (1049 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨1, 6, 24, by norm_num⟩
private theorem exists_1050 : ∃ x y : ℕ, ∃ z : ℤ, (1050 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 9, 21, by norm_num⟩
private theorem exists_1051 : ∃ x y : ℕ, ∃ z : ℤ, (1051 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨3, 7, 23, by norm_num⟩
private theorem exists_1052 : ∃ x y : ℕ, ∃ z : ℤ, (1052 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨1, 9, 21, by norm_num⟩
private theorem exists_1053 : ∃ x y : ℕ, ∃ z : ℤ, (1053 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨2, 3, -26, by norm_num⟩
private theorem exists_1054 : ∃ x y : ℕ, ∃ z : ℤ, (1054 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨2, 6, 24, by norm_num⟩
private theorem exists_1055 : ∃ x y : ℕ, ∃ z : ℤ, (1055 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 10, -20, by norm_num⟩
private theorem exists_1056 : ∃ x y : ℕ, ∃ z : ℤ, (1056 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 11, 18, by norm_num⟩
private theorem exists_1057 : ∃ x y : ℕ, ∃ z : ℤ, (1057 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 15, -4, by norm_num⟩
private theorem exists_1058 : ∃ x y : ℕ, ∃ z : ℤ, (1058 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 12, 16, by norm_num⟩
private theorem exists_1059 : ∃ x y : ℕ, ∃ z : ℤ, (1059 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨1, 15, -4, by norm_num⟩
private theorem exists_1060 : ∃ x y : ℕ, ∃ z : ℤ, (1060 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨1, 12, 16, by norm_num⟩
private theorem exists_1061 : ∃ x y : ℕ, ∃ z : ℤ, (1061 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 15, 4, by norm_num⟩
private theorem exists_1062 : ∃ x y : ℕ, ∃ z : ℤ, (1062 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨2, 10, -20, by norm_num⟩
private theorem exists_1063 : ∃ x y : ℕ, ∃ z : ℤ, (1063 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨1, 15, 4, by norm_num⟩
private theorem exists_1064 : ∃ x y : ℕ, ∃ z : ℤ, (1064 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨2, 15, -4, by norm_num⟩
private theorem exists_1065 : ∃ x y : ℕ, ∃ z : ℤ, (1065 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨2, 12, 16, by norm_num⟩
private theorem exists_1066 : ∃ x y : ℕ, ∃ z : ℤ, (1066 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨4, 13, 13, by norm_num⟩
private theorem exists_1067 : ∃ x y : ℕ, ∃ z : ℤ, (1067 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 13, -14, by norm_num⟩
private theorem exists_1068 : ∃ x y : ℕ, ∃ z : ℤ, (1068 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨2, 15, 4, by norm_num⟩
private theorem exists_1069 : ∃ x y : ℕ, ∃ z : ℤ, (1069 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨1, 13, -14, by norm_num⟩
private theorem exists_1070 : ∃ x y : ℕ, ∃ z : ℤ, (1070 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 5, 25, by norm_num⟩
private theorem exists_1071 : ∃ x y : ℕ, ∃ z : ℤ, (1071 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨3, 11, 18, by norm_num⟩
private theorem exists_1072 : ∃ x y : ℕ, ∃ z : ℤ, (1072 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 3, 26, by norm_num⟩
private theorem exists_1073 : ∃ x y : ℕ, ∃ z : ℤ, (1073 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨3, 12, 16, by norm_num⟩
private theorem exists_1074 : ∃ x y : ℕ, ∃ z : ℤ, (1074 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨1, 3, 26, by norm_num⟩
private theorem exists_1075 : ∃ x y : ℕ, ∃ z : ℤ, (1075 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 10, 20, by norm_num⟩
private theorem exists_1076 : ∃ x y : ℕ, ∃ z : ℤ, (1076 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨3, 15, 4, by norm_num⟩
private theorem exists_1077 : ∃ x y : ℕ, ∃ z : ℤ, (1077 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨1, 10, 20, by norm_num⟩
private theorem exists_1078 : ∃ x y : ℕ, ∃ z : ℤ, (1078 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨5, 11, -18, by norm_num⟩
private theorem exists_1079 : ∃ x y : ℕ, ∃ z : ℤ, (1079 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 4, -26, by norm_num⟩
private theorem exists_1080 : ∃ x y : ℕ, ∃ z : ℤ, (1080 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 0, -27, by norm_num⟩
private theorem exists_1081 : ∃ x y : ℕ, ∃ z : ℤ, (1081 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 13, 14, by norm_num⟩
private theorem exists_1082 : ∃ x y : ℕ, ∃ z : ℤ, (1082 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 8, -23, by norm_num⟩
private theorem exists_1083 : ∃ x y : ℕ, ∃ z : ℤ, (1083 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 7, -24, by norm_num⟩
private theorem exists_1084 : ∃ x y : ℕ, ∃ z : ℤ, (1084 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨1, 8, -23, by norm_num⟩
private theorem exists_1085 : ∃ x y : ℕ, ∃ z : ℤ, (1085 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨1, 7, -24, by norm_num⟩
private theorem exists_1086 : ∃ x y : ℕ, ∃ z : ℤ, (1086 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 1, -27, by norm_num⟩
private theorem exists_1087 : ∃ x y : ℕ, ∃ z : ℤ, (1087 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨2, 0, -27, by norm_num⟩
private theorem exists_1088 : ∃ x y : ℕ, ∃ z : ℤ, (1088 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨1, 1, -27, by norm_num⟩
private theorem exists_1089 : ∃ x y : ℕ, ∃ z : ℤ, (1089 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨2, 8, -23, by norm_num⟩
private theorem exists_1090 : ∃ x y : ℕ, ∃ z : ℤ, (1090 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 14, 11, by norm_num⟩
private theorem exists_1091 : ∃ x y : ℕ, ∃ z : ℤ, (1091 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 12, -17, by norm_num⟩
private theorem exists_1092 : ∃ x y : ℕ, ∃ z : ℤ, (1092 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 15, 6, by norm_num⟩
private theorem exists_1093 : ∃ x y : ℕ, ∃ z : ℤ, (1093 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 9, -22, by norm_num⟩
private theorem exists_1094 : ∃ x y : ℕ, ∃ z : ℤ, (1094 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨1, 15, 6, by norm_num⟩
private theorem exists_1095 : ∃ x y : ℕ, ∃ z : ℤ, (1095 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨1, 9, -22, by norm_num⟩
private theorem exists_1096 : ∃ x y : ℕ, ∃ z : ℤ, (1096 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 6, -25, by norm_num⟩
private theorem exists_1097 : ∃ x y : ℕ, ∃ z : ℤ, (1097 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨2, 14, 11, by norm_num⟩
private theorem exists_1098 : ∃ x y : ℕ, ∃ z : ℤ, (1098 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨1, 6, -25, by norm_num⟩
private theorem exists_1099 : ∃ x y : ℕ, ∃ z : ℤ, (1099 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨2, 15, 6, by norm_num⟩
private theorem exists_1100 : ∃ x y : ℕ, ∃ z : ℤ, (1100 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨2, 9, -22, by norm_num⟩
private theorem exists_1101 : ∃ x y : ℕ, ∃ z : ℤ, (1101 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 2, -27, by norm_num⟩
private theorem exists_1102 : ∃ x y : ℕ, ∃ z : ℤ, (1102 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨6, 5, -25, by norm_num⟩
private theorem exists_1103 : ∃ x y : ℕ, ∃ z : ℤ, (1103 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨1, 2, -27, by norm_num⟩
private theorem exists_1104 : ∃ x y : ℕ, ∃ z : ℤ, (1104 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨6, 6, 24, by norm_num⟩
private theorem exists_1105 : ∃ x y : ℕ, ∃ z : ℤ, (1105 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 4, 26, by norm_num⟩
private theorem exists_1106 : ∃ x y : ℕ, ∃ z : ℤ, (1106 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨3, 12, -17, by norm_num⟩
private theorem exists_1107 : ∃ x y : ℕ, ∃ z : ℤ, (1107 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 0, 27, by norm_num⟩
private theorem exists_1108 : ∃ x y : ℕ, ∃ z : ℤ, (1108 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 12, 17, by norm_num⟩
private theorem exists_1109 : ∃ x y : ℕ, ∃ z : ℤ, (1109 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨1, 0, 27, by norm_num⟩
private theorem exists_1110 : ∃ x y : ℕ, ∃ z : ℤ, (1110 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 13, -15, by norm_num⟩
private theorem exists_1111 : ∃ x y : ℕ, ∃ z : ℤ, (1111 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨3, 6, -25, by norm_num⟩
private theorem exists_1112 : ∃ x y : ℕ, ∃ z : ℤ, (1112 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 11, 19, by norm_num⟩
private theorem exists_1113 : ∃ x y : ℕ, ∃ z : ℤ, (1113 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 1, 27, by norm_num⟩
private theorem exists_1114 : ∃ x y : ℕ, ∃ z : ℤ, (1114 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨1, 11, 19, by norm_num⟩
private theorem exists_1115 : ∃ x y : ℕ, ∃ z : ℤ, (1115 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 9, 22, by norm_num⟩
private theorem exists_1116 : ∃ x y : ℕ, ∃ z : ℤ, (1116 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 10, -21, by norm_num⟩
private theorem exists_1117 : ∃ x y : ℕ, ∃ z : ℤ, (1117 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨1, 9, 22, by norm_num⟩
private theorem exists_1118 : ∃ x y : ℕ, ∃ z : ℤ, (1118 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨1, 10, -21, by norm_num⟩
private theorem exists_1119 : ∃ x y : ℕ, ∃ z : ℤ, (1119 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨2, 11, 19, by norm_num⟩
private theorem exists_1120 : ∃ x y : ℕ, ∃ z : ℤ, (1120 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨2, 1, 27, by norm_num⟩
private theorem exists_1121 : ∃ x y : ℕ, ∃ z : ℤ, (1121 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 5, -26, by norm_num⟩
private theorem exists_1122 : ∃ x y : ℕ, ∃ z : ℤ, (1122 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨2, 9, 22, by norm_num⟩
private theorem exists_1123 : ∃ x y : ℕ, ∃ z : ℤ, (1123 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨1, 5, -26, by norm_num⟩
private theorem exists_1124 : ∃ x y : ℕ, ∃ z : ℤ, (1124 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨6, 13, -14, by norm_num⟩
private theorem exists_1125 : ∃ x y : ℕ, ∃ z : ℤ, (1125 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 3, -27, by norm_num⟩
private theorem exists_1126 : ∃ x y : ℕ, ∃ z : ℤ, (1126 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨5, 1, -27, by norm_num⟩
private theorem exists_1127 : ∃ x y : ℕ, ∃ z : ℤ, (1127 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 15, -8, by norm_num⟩
private theorem exists_1128 : ∃ x y : ℕ, ∃ z : ℤ, (1128 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 2, 27, by norm_num⟩
private theorem exists_1129 : ∃ x y : ℕ, ∃ z : ℤ, (1129 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨1, 15, -8, by norm_num⟩
private theorem exists_1130 : ∃ x y : ℕ, ∃ z : ℤ, (1130 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨1, 2, 27, by norm_num⟩
private theorem exists_1131 : ∃ x y : ℕ, ∃ z : ℤ, (1131 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨3, 10, -21, by norm_num⟩
private theorem exists_1132 : ∃ x y : ℕ, ∃ z : ℤ, (1132 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨2, 3, -27, by norm_num⟩
private theorem exists_1133 : ∃ x y : ℕ, ∃ z : ℤ, (1133 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨4, 0, 27, by norm_num⟩
private theorem exists_1134 : ∃ x y : ℕ, ∃ z : ℤ, (1134 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨2, 15, -8, by norm_num⟩
private theorem exists_1135 : ∃ x y : ℕ, ∃ z : ℤ, (1135 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 15, 8, by norm_num⟩
private theorem exists_1136 : ∃ x y : ℕ, ∃ z : ℤ, (1136 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨3, 5, -26, by norm_num⟩
private theorem exists_1137 : ∃ x y : ℕ, ∃ z : ℤ, (1137 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 10, 21, by norm_num⟩
private theorem exists_1138 : ∃ x y : ℕ, ∃ z : ℤ, (1138 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨4, 11, 19, by norm_num⟩
private theorem exists_1139 : ∃ x y : ℕ, ∃ z : ℤ, (1139 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨1, 10, 21, by norm_num⟩
private theorem exists_1140 : ∃ x y : ℕ, ∃ z : ℤ, (1140 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨3, 3, -27, by norm_num⟩
private theorem exists_1141 : ∃ x y : ℕ, ∃ z : ℤ, (1141 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨4, 9, 22, by norm_num⟩
private theorem exists_1142 : ∃ x y : ℕ, ∃ z : ℤ, (1142 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨2, 15, 8, by norm_num⟩
private theorem exists_1143 : ∃ x y : ℕ, ∃ z : ℤ, (1143 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 12, -18, by norm_num⟩
private theorem exists_1144 : ∃ x y : ℕ, ∃ z : ℤ, (1144 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨2, 10, 21, by norm_num⟩
private theorem exists_1145 : ∃ x y : ℕ, ∃ z : ℤ, (1145 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨1, 12, -18, by norm_num⟩
private theorem exists_1146 : ∃ x y : ℕ, ∃ z : ℤ, (1146 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨8, 3, -26, by norm_num⟩
private theorem exists_1147 : ∃ x y : ℕ, ∃ z : ℤ, (1147 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 5, 26, by norm_num⟩
private theorem exists_1148 : ∃ x y : ℕ, ∃ z : ℤ, (1148 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨5, 12, 17, by norm_num⟩
private theorem exists_1149 : ∃ x y : ℕ, ∃ z : ℤ, (1149 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨1, 5, 26, by norm_num⟩
private theorem exists_1150 : ∃ x y : ℕ, ∃ z : ℤ, (1150 : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 :=
  ⟨0, 14, -13, by norm_num⟩
private theorem exists_block_1001_1020 (n : ℕ) (hlo : 1001 ≤ n) (hhi : n ≤ 1020) :
    ∃ x y : ℕ, ∃ z : ℤ, (n : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 := by
  interval_cases n
  · exact exists_1001
  · exact exists_1002
  · exact exists_1003
  · exact exists_1004
  · exact exists_1005
  · exact exists_1006
  · exact exists_1007
  · exact exists_1008
  · exact exists_1009
  · exact exists_1010
  · exact exists_1011
  · exact exists_1012
  · exact exists_1013
  · exact exists_1014
  · exact exists_1015
  · exact exists_1016
  · exact exists_1017
  · exact exists_1018
  · exact exists_1019
  · exact exists_1020
private theorem exists_block_1021_1040 (n : ℕ) (hlo : 1021 ≤ n) (hhi : n ≤ 1040) :
    ∃ x y : ℕ, ∃ z : ℤ, (n : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 := by
  interval_cases n
  · exact exists_1021
  · exact exists_1022
  · exact exists_1023
  · exact exists_1024
  · exact exists_1025
  · exact exists_1026
  · exact exists_1027
  · exact exists_1028
  · exact exists_1029
  · exact exists_1030
  · exact exists_1031
  · exact exists_1032
  · exact exists_1033
  · exact exists_1034
  · exact exists_1035
  · exact exists_1036
  · exact exists_1037
  · exact exists_1038
  · exact exists_1039
  · exact exists_1040
private theorem exists_block_1041_1060 (n : ℕ) (hlo : 1041 ≤ n) (hhi : n ≤ 1060) :
    ∃ x y : ℕ, ∃ z : ℤ, (n : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 := by
  interval_cases n
  · exact exists_1041
  · exact exists_1042
  · exact exists_1043
  · exact exists_1044
  · exact exists_1045
  · exact exists_1046
  · exact exists_1047
  · exact exists_1048
  · exact exists_1049
  · exact exists_1050
  · exact exists_1051
  · exact exists_1052
  · exact exists_1053
  · exact exists_1054
  · exact exists_1055
  · exact exists_1056
  · exact exists_1057
  · exact exists_1058
  · exact exists_1059
  · exact exists_1060
private theorem exists_block_1061_1080 (n : ℕ) (hlo : 1061 ≤ n) (hhi : n ≤ 1080) :
    ∃ x y : ℕ, ∃ z : ℤ, (n : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 := by
  interval_cases n
  · exact exists_1061
  · exact exists_1062
  · exact exists_1063
  · exact exists_1064
  · exact exists_1065
  · exact exists_1066
  · exact exists_1067
  · exact exists_1068
  · exact exists_1069
  · exact exists_1070
  · exact exists_1071
  · exact exists_1072
  · exact exists_1073
  · exact exists_1074
  · exact exists_1075
  · exact exists_1076
  · exact exists_1077
  · exact exists_1078
  · exact exists_1079
  · exact exists_1080
private theorem exists_block_1081_1100 (n : ℕ) (hlo : 1081 ≤ n) (hhi : n ≤ 1100) :
    ∃ x y : ℕ, ∃ z : ℤ, (n : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 := by
  interval_cases n
  · exact exists_1081
  · exact exists_1082
  · exact exists_1083
  · exact exists_1084
  · exact exists_1085
  · exact exists_1086
  · exact exists_1087
  · exact exists_1088
  · exact exists_1089
  · exact exists_1090
  · exact exists_1091
  · exact exists_1092
  · exact exists_1093
  · exact exists_1094
  · exact exists_1095
  · exact exists_1096
  · exact exists_1097
  · exact exists_1098
  · exact exists_1099
  · exact exists_1100
private theorem exists_block_1101_1120 (n : ℕ) (hlo : 1101 ≤ n) (hhi : n ≤ 1120) :
    ∃ x y : ℕ, ∃ z : ℤ, (n : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 := by
  interval_cases n
  · exact exists_1101
  · exact exists_1102
  · exact exists_1103
  · exact exists_1104
  · exact exists_1105
  · exact exists_1106
  · exact exists_1107
  · exact exists_1108
  · exact exists_1109
  · exact exists_1110
  · exact exists_1111
  · exact exists_1112
  · exact exists_1113
  · exact exists_1114
  · exact exists_1115
  · exact exists_1116
  · exact exists_1117
  · exact exists_1118
  · exact exists_1119
  · exact exists_1120
private theorem exists_block_1121_1140 (n : ℕ) (hlo : 1121 ≤ n) (hhi : n ≤ 1140) :
    ∃ x y : ℕ, ∃ z : ℤ, (n : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 := by
  interval_cases n
  · exact exists_1121
  · exact exists_1122
  · exact exists_1123
  · exact exists_1124
  · exact exists_1125
  · exact exists_1126
  · exact exists_1127
  · exact exists_1128
  · exact exists_1129
  · exact exists_1130
  · exact exists_1131
  · exact exists_1132
  · exact exists_1133
  · exact exists_1134
  · exact exists_1135
  · exact exists_1136
  · exact exists_1137
  · exact exists_1138
  · exact exists_1139
  · exact exists_1140
private theorem exists_block_1141_1150 (n : ℕ) (hlo : 1141 ≤ n) (hhi : n ≤ 1150) :
    ∃ x y : ℕ, ∃ z : ℤ, (n : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 := by
  interval_cases n
  · exact exists_1141
  · exact exists_1142
  · exact exists_1143
  · exact exists_1144
  · exact exists_1145
  · exact exists_1146
  · exact exists_1147
  · exact exists_1148
  · exact exists_1149
  · exact exists_1150

private theorem exists_of_range (n : ℕ) (hn : 1000 < n) (hN : n ≤ 1150) :
    ∃ x y : ℕ, ∃ z : ℤ, (n : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2 := by
  rcases Nat.lt_or_ge n 1021 with h1021 | h1021
  · exact exists_block_1001_1020 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h1021)
  rcases Nat.lt_or_ge n 1041 with h1041 | h1041
  · exact exists_block_1021_1040 n h1021 (Nat.lt_succ_iff.mp h1041)
  rcases Nat.lt_or_ge n 1061 with h1061 | h1061
  · exact exists_block_1041_1060 n h1041 (Nat.lt_succ_iff.mp h1061)
  rcases Nat.lt_or_ge n 1081 with h1081 | h1081
  · exact exists_block_1061_1080 n h1061 (Nat.lt_succ_iff.mp h1081)
  rcases Nat.lt_or_ge n 1101 with h1101 | h1101
  · exact exists_block_1081_1100 n h1081 (Nat.lt_succ_iff.mp h1101)
  rcases Nat.lt_or_ge n 1121 with h1121 | h1121
  · exact exists_block_1101_1120 n h1101 (Nat.lt_succ_iff.mp h1121)
  rcases Nat.lt_or_ge n 1141 with h1141 | h1141
  · exact exists_block_1121_1140 n h1121 (Nat.lt_succ_iff.mp h1141)
  exact exists_block_1141_1150 n h1141 hN

def H1 : Prop :=
  ∀ n : ℕ, 1000 < n → n ≤ 1150 → ∃ x y : ℕ, ∃ z : ℤ, (n : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2

def H2 : Prop :=
  ∀ n : ℕ, 1150 < n → ∃ x y : ℕ, ∃ z : ℤ, (n : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a256855_R2_H2_R1.H3 := by
  intro h1 h2 n hl
  rcases Nat.lt_or_ge 1150 n with h | h
  · exact h2 n h
  · exact h1 n hl h

end OMA.R_oeis_a256855_R2_H2_R1_H3_R1
