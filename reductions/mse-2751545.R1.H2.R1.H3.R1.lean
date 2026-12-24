import OMAReductions.R_mse_2751545_R1_H2_R1
import Mathlib

/-
  Every k with 1000 ≤ k ≤ 1200 and 6*k+4 not a square satisfies 12*k + 11 = p + 18*t^2.
  The leftover is every k > 1200.
-/

namespace OMA.R_mse_2751545_R1_H2_R1_H3_R1

private theorem exists_1000 (_ : ¬ ∃ b : ℤ, 6 * (1000 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1000 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨0, 12011, by norm_num, by norm_num⟩
private theorem exists_1001 (_ : ¬ ∃ b : ℤ, 6 * (1001 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1001 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨10, 10223, by norm_num, by norm_num⟩
private theorem exists_1002 (_ : ¬ ∃ b : ℤ, 6 * (1002 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1002 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨8, 10883, by norm_num, by norm_num⟩
private theorem exists_1003 (_ : ¬ ∃ b : ℤ, 6 * (1003 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1003 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨5, 11597, by norm_num, by norm_num⟩
private theorem exists_1004 (_ : ¬ ∃ b : ℤ, 6 * (1004 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1004 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨1, 12041, by norm_num, by norm_num⟩
private theorem exists_1005 (_ : ¬ ∃ b : ℤ, 6 * (1005 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1005 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨0, 12071, by norm_num, by norm_num⟩
private theorem exists_1006 (_ : ¬ ∃ b : ℤ, 6 * (1006 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1006 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨2, 12011, by norm_num, by norm_num⟩
private theorem exists_1007 (_ : ¬ ∃ b : ℤ, 6 * (1007 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1007 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨3, 11933, by norm_num, by norm_num⟩
private theorem exists_1008 (_ : ¬ ∃ b : ℤ, 6 * (1008 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1008 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨0, 12107, by norm_num, by norm_num⟩
private theorem exists_1009 (_ : ¬ ∃ b : ℤ, 6 * (1009 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1009 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨0, 12119, by norm_num, by norm_num⟩
private theorem exists_1010 (_ : ¬ ∃ b : ℤ, 6 * (1010 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1010 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨1, 12113, by norm_num, by norm_num⟩
private theorem exists_1011 (_ : ¬ ∃ b : ℤ, 6 * (1011 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1011 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨0, 12143, by norm_num, by norm_num⟩
private theorem exists_1012 (_ : ¬ ∃ b : ℤ, 6 * (1012 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1012 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨4, 11867, by norm_num, by norm_num⟩
private theorem exists_1013 (_ : ¬ ∃ b : ℤ, 6 * (1013 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1013 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨1, 12149, by norm_num, by norm_num⟩
private theorem exists_1014 (_ : ¬ ∃ b : ℤ, 6 * (1014 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1014 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨1, 12161, by norm_num, by norm_num⟩
private theorem exists_1015 (_ : ¬ ∃ b : ℤ, 6 * (1015 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1015 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨2, 12119, by norm_num, by norm_num⟩
private theorem exists_1016 (_ : ¬ ∃ b : ℤ, 6 * (1016 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1016 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨0, 12203, by norm_num, by norm_num⟩
private theorem exists_1017 (_ : ¬ ∃ b : ℤ, 6 * (1017 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1017 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨1, 12197, by norm_num, by norm_num⟩
private theorem exists_1018 (_ : ¬ ∃ b : ℤ, 6 * (1018 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1018 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨0, 12227, by norm_num, by norm_num⟩
private theorem exists_1019 (_ : ¬ ∃ b : ℤ, 6 * (1019 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1019 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨0, 12239, by norm_num, by norm_num⟩
private theorem exists_1020 (_ : ¬ ∃ b : ℤ, 6 * (1020 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1020 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨0, 12251, by norm_num, by norm_num⟩
private theorem exists_1021 (_ : ¬ ∃ b : ℤ, 6 * (1021 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1021 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨0, 12263, by norm_num, by norm_num⟩
private theorem exists_1022 (_ : ¬ ∃ b : ℤ, 6 * (1022 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1022 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨2, 12203, by norm_num, by norm_num⟩
private theorem exists_1023 (_ : ¬ ∃ b : ℤ, 6 * (1023 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1023 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨1, 12269, by norm_num, by norm_num⟩
private theorem exists_1024 (_ : ¬ ∃ b : ℤ, 6 * (1024 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1024 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨1, 12281, by norm_num, by norm_num⟩
private theorem exists_1025 (_ : ¬ ∃ b : ℤ, 6 * (1025 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1025 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨2, 12239, by norm_num, by norm_num⟩
private theorem exists_1026 (_ : ¬ ∃ b : ℤ, 6 * (1026 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1026 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨0, 12323, by norm_num, by norm_num⟩
private theorem exists_1027 (_ : ¬ ∃ b : ℤ, 6 * (1027 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1027 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨2, 12263, by norm_num, by norm_num⟩
private theorem exists_1028 (_ : ¬ ∃ b : ℤ, 6 * (1028 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1028 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨0, 12347, by norm_num, by norm_num⟩
private theorem exists_1029 (_ : ¬ ∃ b : ℤ, 6 * (1029 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1029 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨3, 12197, by norm_num, by norm_num⟩
private theorem exists_1030 (_ : ¬ ∃ b : ℤ, 6 * (1030 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1030 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨7, 11489, by norm_num, by norm_num⟩
private theorem exists_1031 (_ : ¬ ∃ b : ℤ, 6 * (1031 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1031 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨5, 11933, by norm_num, by norm_num⟩
private theorem exists_1032 (_ : ¬ ∃ b : ℤ, 6 * (1032 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1032 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨1, 12377, by norm_num, by norm_num⟩
private theorem exists_1033 (_ : ¬ ∃ b : ℤ, 6 * (1033 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1033 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨4, 12119, by norm_num, by norm_num⟩
private theorem exists_1034 (_ : ¬ ∃ b : ℤ, 6 * (1034 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1034 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨1, 12401, by norm_num, by norm_num⟩
private theorem exists_1035 (_ : ¬ ∃ b : ℤ, 6 * (1035 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1035 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨1, 12413, by norm_num, by norm_num⟩
private theorem exists_1036 (_ : ¬ ∃ b : ℤ, 6 * (1036 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1036 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨3, 12281, by norm_num, by norm_num⟩
private theorem exists_1037 (_ : ¬ ∃ b : ℤ, 6 * (1037 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1037 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨1, 12437, by norm_num, by norm_num⟩
private theorem exists_1038 (_ : ¬ ∃ b : ℤ, 6 * (1038 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1038 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨10, 10667, by norm_num, by norm_num⟩
private theorem exists_1039 (_ : ¬ ∃ b : ℤ, 6 * (1039 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1039 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨0, 12479, by norm_num, by norm_num⟩
private theorem exists_1040 (_ : ¬ ∃ b : ℤ, 6 * (1040 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1040 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨0, 12491, by norm_num, by norm_num⟩
private theorem exists_1041 (_ : ¬ ∃ b : ℤ, 6 * (1041 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1041 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨0, 12503, by norm_num, by norm_num⟩
private theorem exists_1042 (_ : ¬ ∃ b : ℤ, 6 * (1042 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1042 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨1, 12497, by norm_num, by norm_num⟩
private theorem exists_1043 (_ : ¬ ∃ b : ℤ, 6 * (1043 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1043 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨0, 12527, by norm_num, by norm_num⟩
private theorem exists_1044 (_ : ¬ ∃ b : ℤ, 6 * (1044 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1044 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨0, 12539, by norm_num, by norm_num⟩
private theorem exists_1045 (_ : ¬ ∃ b : ℤ, 6 * (1045 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1045 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨2, 12479, by norm_num, by norm_num⟩
private theorem exists_1046 (_ : ¬ ∃ b : ℤ, 6 * (1046 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1046 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨2, 12491, by norm_num, by norm_num⟩
private theorem exists_1047 (_ : ¬ ∃ b : ℤ, 6 * (1047 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1047 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨2, 12503, by norm_num, by norm_num⟩
private theorem exists_1048 (_ : ¬ ∃ b : ℤ, 6 * (1048 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1048 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨1, 12569, by norm_num, by norm_num⟩
private theorem exists_1049 (_ : ¬ ∃ b : ℤ, 6 * (1049 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1049 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨2, 12527, by norm_num, by norm_num⟩
private theorem exists_1050 (_ : ¬ ∃ b : ℤ, 6 * (1050 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1050 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨0, 12611, by norm_num, by norm_num⟩
private theorem exists_1051 (_ : ¬ ∃ b : ℤ, 6 * (1051 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1051 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨8, 11471, by norm_num, by norm_num⟩
private theorem exists_1052 (_ : ¬ ∃ b : ℤ, 6 * (1052 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1052 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨3, 12473, by norm_num, by norm_num⟩
private theorem exists_1053 (_ : ¬ ∃ b : ℤ, 6 * (1053 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1053 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨0, 12647, by norm_num, by norm_num⟩
private theorem exists_1054 (_ : ¬ ∃ b : ℤ, 6 * (1054 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1054 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨0, 12659, by norm_num, by norm_num⟩
private theorem exists_1055 (_ : ¬ ∃ b : ℤ, 6 * (1055 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1055 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨0, 12671, by norm_num, by norm_num⟩
private theorem exists_1056 (_ : ¬ ∃ b : ℤ, 6 * (1056 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1056 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨2, 12611, by norm_num, by norm_num⟩
private theorem exists_1057 (_ : ¬ ∃ b : ℤ, 6 * (1057 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1057 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨7, 11813, by norm_num, by norm_num⟩
private theorem exists_1058 (_ : ¬ ∃ b : ℤ, 6 * (1058 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1058 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨1, 12689, by norm_num, by norm_num⟩
private theorem exists_1059 (_ : ¬ ∃ b : ℤ, 6 * (1059 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1059 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨2, 12647, by norm_num, by norm_num⟩
private theorem exists_1060 (_ : ¬ ∃ b : ℤ, 6 * (1060 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1060 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨1, 12713, by norm_num, by norm_num⟩
private theorem exists_1061 (_ : ¬ ∃ b : ℤ, 6 * (1061 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1061 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨0, 12743, by norm_num, by norm_num⟩
private theorem exists_1062 (_ : ¬ ∃ b : ℤ, 6 * (1062 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1062 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨6, 12107, by norm_num, by norm_num⟩
private theorem exists_1063 (_ : ¬ ∃ b : ℤ, 6 * (1063 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1063 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨4, 12479, by norm_num, by norm_num⟩
private theorem exists_1064 (_ : ¬ ∃ b : ℤ, 6 * (1064 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1064 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨4, 12491, by norm_num, by norm_num⟩
private theorem exists_1065 (_ : ¬ ∃ b : ℤ, 6 * (1065 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1065 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨0, 12791, by norm_num, by norm_num⟩
private theorem exists_1066 (hnsq : ¬ ∃ b : ℤ, 6 * (1066 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1066 : ℤ) + 11 - 18 * t ^ 2 :=
  absurd ⟨80, by norm_num⟩ hnsq
private theorem exists_1067 (_ : ¬ ∃ b : ℤ, 6 * (1067 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1067 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨2, 12743, by norm_num, by norm_num⟩
private theorem exists_1068 (_ : ¬ ∃ b : ℤ, 6 * (1068 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1068 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨1, 12809, by norm_num, by norm_num⟩
private theorem exists_1069 (_ : ¬ ∃ b : ℤ, 6 * (1069 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1069 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨1, 12821, by norm_num, by norm_num⟩
private theorem exists_1070 (_ : ¬ ∃ b : ℤ, 6 * (1070 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1070 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨3, 12689, by norm_num, by norm_num⟩
private theorem exists_1071 (_ : ¬ ∃ b : ℤ, 6 * (1071 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1071 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨2, 12791, by norm_num, by norm_num⟩
private theorem exists_1072 (_ : ¬ ∃ b : ℤ, 6 * (1072 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1072 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨3, 12713, by norm_num, by norm_num⟩
private theorem exists_1073 (_ : ¬ ∃ b : ℤ, 6 * (1073 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1073 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨5, 12437, by norm_num, by norm_num⟩
private theorem exists_1074 (_ : ¬ ∃ b : ℤ, 6 * (1074 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1074 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨0, 12899, by norm_num, by norm_num⟩
private theorem exists_1075 (_ : ¬ ∃ b : ℤ, 6 * (1075 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1075 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨0, 12911, by norm_num, by norm_num⟩
private theorem exists_1076 (_ : ¬ ∃ b : ℤ, 6 * (1076 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1076 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨0, 12923, by norm_num, by norm_num⟩
private theorem exists_1077 (_ : ¬ ∃ b : ℤ, 6 * (1077 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1077 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨1, 12917, by norm_num, by norm_num⟩
private theorem exists_1078 (_ : ¬ ∃ b : ℤ, 6 * (1078 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1078 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨4, 12659, by norm_num, by norm_num⟩
private theorem exists_1079 (_ : ¬ ∃ b : ℤ, 6 * (1079 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1079 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨0, 12959, by norm_num, by norm_num⟩
private theorem exists_1080 (_ : ¬ ∃ b : ℤ, 6 * (1080 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1080 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨1, 12953, by norm_num, by norm_num⟩
private theorem exists_1081 (_ : ¬ ∃ b : ℤ, 6 * (1081 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1081 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨0, 12983, by norm_num, by norm_num⟩
private theorem exists_1082 (_ : ¬ ∃ b : ℤ, 6 * (1082 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1082 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨2, 12923, by norm_num, by norm_num⟩
private theorem exists_1083 (_ : ¬ ∃ b : ℤ, 6 * (1083 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1083 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨0, 13007, by norm_num, by norm_num⟩
private theorem exists_1084 (_ : ¬ ∃ b : ℤ, 6 * (1084 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1084 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨1, 13001, by norm_num, by norm_num⟩
private theorem exists_1085 (_ : ¬ ∃ b : ℤ, 6 * (1085 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1085 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨2, 12959, by norm_num, by norm_num⟩
private theorem exists_1086 (_ : ¬ ∃ b : ℤ, 6 * (1086 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1086 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨0, 13043, by norm_num, by norm_num⟩
private theorem exists_1087 (_ : ¬ ∃ b : ℤ, 6 * (1087 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1087 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨1, 13037, by norm_num, by norm_num⟩
private theorem exists_1088 (_ : ¬ ∃ b : ℤ, 6 * (1088 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1088 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨1, 13049, by norm_num, by norm_num⟩
private theorem exists_1089 (_ : ¬ ∃ b : ℤ, 6 * (1089 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1089 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨2, 13007, by norm_num, by norm_num⟩
private theorem exists_1090 (_ : ¬ ∃ b : ℤ, 6 * (1090 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1090 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨5, 12641, by norm_num, by norm_num⟩
private theorem exists_1091 (_ : ¬ ∃ b : ℤ, 6 * (1091 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1091 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨0, 13103, by norm_num, by norm_num⟩
private theorem exists_1092 (_ : ¬ ∃ b : ℤ, 6 * (1092 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1092 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨2, 13043, by norm_num, by norm_num⟩
private theorem exists_1093 (_ : ¬ ∃ b : ℤ, 6 * (1093 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1093 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨0, 13127, by norm_num, by norm_num⟩
private theorem exists_1094 (_ : ¬ ∃ b : ℤ, 6 * (1094 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1094 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨1, 13121, by norm_num, by norm_num⟩
private theorem exists_1095 (_ : ¬ ∃ b : ℤ, 6 * (1095 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1095 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨0, 13151, by norm_num, by norm_num⟩
private theorem exists_1096 (_ : ¬ ∃ b : ℤ, 6 * (1096 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1096 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨0, 13163, by norm_num, by norm_num⟩
private theorem exists_1097 (_ : ¬ ∃ b : ℤ, 6 * (1097 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1097 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨2, 13103, by norm_num, by norm_num⟩
private theorem exists_1098 (_ : ¬ ∃ b : ℤ, 6 * (1098 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1098 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨0, 13187, by norm_num, by norm_num⟩
private theorem exists_1099 (_ : ¬ ∃ b : ℤ, 6 * (1099 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1099 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨2, 13127, by norm_num, by norm_num⟩
private theorem exists_1100 (_ : ¬ ∃ b : ℤ, 6 * (1100 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1100 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨3, 13049, by norm_num, by norm_num⟩
private theorem exists_1101 (_ : ¬ ∃ b : ℤ, 6 * (1101 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1101 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨2, 13151, by norm_num, by norm_num⟩
private theorem exists_1102 (_ : ¬ ∃ b : ℤ, 6 * (1102 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1102 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨1, 13217, by norm_num, by norm_num⟩
private theorem exists_1103 (_ : ¬ ∃ b : ℤ, 6 * (1103 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1103 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨1, 13229, by norm_num, by norm_num⟩
private theorem exists_1104 (_ : ¬ ∃ b : ℤ, 6 * (1104 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1104 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨0, 13259, by norm_num, by norm_num⟩
private theorem exists_1105 (_ : ¬ ∃ b : ℤ, 6 * (1105 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1105 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨3, 13109, by norm_num, by norm_num⟩
private theorem exists_1106 (_ : ¬ ∃ b : ℤ, 6 * (1106 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1106 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨3, 13121, by norm_num, by norm_num⟩
private theorem exists_1107 (_ : ¬ ∃ b : ℤ, 6 * (1107 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1107 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨4, 13007, by norm_num, by norm_num⟩
private theorem exists_1108 (_ : ¬ ∃ b : ℤ, 6 * (1108 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1108 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨6, 12659, by norm_num, by norm_num⟩
private theorem exists_1109 (_ : ¬ ∃ b : ℤ, 6 * (1109 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1109 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨6, 12671, by norm_num, by norm_num⟩
private theorem exists_1110 (_ : ¬ ∃ b : ℤ, 6 * (1110 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1110 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨0, 13331, by norm_num, by norm_num⟩
private theorem exists_1111 (_ : ¬ ∃ b : ℤ, 6 * (1111 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1111 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨5, 12893, by norm_num, by norm_num⟩
private theorem exists_1112 (_ : ¬ ∃ b : ℤ, 6 * (1112 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1112 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨1, 13337, by norm_num, by norm_num⟩
private theorem exists_1113 (_ : ¬ ∃ b : ℤ, 6 * (1113 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1113 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨0, 13367, by norm_num, by norm_num⟩
private theorem exists_1114 (_ : ¬ ∃ b : ℤ, 6 * (1114 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1114 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨3, 13217, by norm_num, by norm_num⟩
private theorem exists_1115 (_ : ¬ ∃ b : ℤ, 6 * (1115 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1115 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨3, 13229, by norm_num, by norm_num⟩
private theorem exists_1116 (_ : ¬ ∃ b : ℤ, 6 * (1116 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1116 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨2, 13331, by norm_num, by norm_num⟩
private theorem exists_1117 (_ : ¬ ∃ b : ℤ, 6 * (1117 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1117 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨1, 13397, by norm_num, by norm_num⟩
private theorem exists_1118 (_ : ¬ ∃ b : ℤ, 6 * (1118 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1118 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨9, 11969, by norm_num, by norm_num⟩
private theorem exists_1119 (_ : ¬ ∃ b : ℤ, 6 * (1119 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1119 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨1, 13421, by norm_num, by norm_num⟩
private theorem exists_1120 (hnsq : ¬ ∃ b : ℤ, 6 * (1120 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1120 : ℤ) + 11 - 18 * t ^ 2 :=
  absurd ⟨82, by norm_num⟩ hnsq
private theorem exists_1121 (_ : ¬ ∃ b : ℤ, 6 * (1121 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1121 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨0, 13463, by norm_num, by norm_num⟩
private theorem exists_1122 (_ : ¬ ∃ b : ℤ, 6 * (1122 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1122 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨1, 13457, by norm_num, by norm_num⟩
private theorem exists_1123 (_ : ¬ ∃ b : ℤ, 6 * (1123 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1123 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨0, 13487, by norm_num, by norm_num⟩
private theorem exists_1124 (_ : ¬ ∃ b : ℤ, 6 * (1124 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1124 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨0, 13499, by norm_num, by norm_num⟩
private theorem exists_1125 (_ : ¬ ∃ b : ℤ, 6 * (1125 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1125 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨15, 9461, by norm_num, by norm_num⟩
private theorem exists_1126 (_ : ¬ ∃ b : ℤ, 6 * (1126 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1126 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨0, 13523, by norm_num, by norm_num⟩
private theorem exists_1127 (_ : ¬ ∃ b : ℤ, 6 * (1127 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1127 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨2, 13463, by norm_num, by norm_num⟩
private theorem exists_1128 (_ : ¬ ∃ b : ℤ, 6 * (1128 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1128 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨4, 13259, by norm_num, by norm_num⟩
private theorem exists_1129 (_ : ¬ ∃ b : ℤ, 6 * (1129 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1129 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨2, 13487, by norm_num, by norm_num⟩
private theorem exists_1130 (_ : ¬ ∃ b : ℤ, 6 * (1130 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1130 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨1, 13553, by norm_num, by norm_num⟩
private theorem exists_1131 (_ : ¬ ∃ b : ℤ, 6 * (1131 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1131 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨3, 13421, by norm_num, by norm_num⟩
private theorem exists_1132 (_ : ¬ ∃ b : ℤ, 6 * (1132 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1132 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨1, 13577, by norm_num, by norm_num⟩
private theorem exists_1133 (_ : ¬ ∃ b : ℤ, 6 * (1133 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1133 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨6, 12959, by norm_num, by norm_num⟩
private theorem exists_1134 (_ : ¬ ∃ b : ℤ, 6 * (1134 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1134 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨0, 13619, by norm_num, by norm_num⟩
private theorem exists_1135 (_ : ¬ ∃ b : ℤ, 6 * (1135 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1135 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨1, 13613, by norm_num, by norm_num⟩
private theorem exists_1136 (_ : ¬ ∃ b : ℤ, 6 * (1136 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1136 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨8, 12491, by norm_num, by norm_num⟩
private theorem exists_1137 (_ : ¬ ∃ b : ℤ, 6 * (1137 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1137 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨4, 13367, by norm_num, by norm_num⟩
private theorem exists_1138 (_ : ¬ ∃ b : ℤ, 6 * (1138 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1138 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨1, 13649, by norm_num, by norm_num⟩
private theorem exists_1139 (_ : ¬ ∃ b : ℤ, 6 * (1139 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1139 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨0, 13679, by norm_num, by norm_num⟩
private theorem exists_1140 (_ : ¬ ∃ b : ℤ, 6 * (1140 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1140 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨0, 13691, by norm_num, by norm_num⟩
private theorem exists_1141 (_ : ¬ ∃ b : ℤ, 6 * (1141 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1141 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨7, 12821, by norm_num, by norm_num⟩
private theorem exists_1142 (_ : ¬ ∃ b : ℤ, 6 * (1142 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1142 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨1, 13697, by norm_num, by norm_num⟩
private theorem exists_1143 (_ : ¬ ∃ b : ℤ, 6 * (1143 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1143 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨1, 13709, by norm_num, by norm_num⟩
private theorem exists_1144 (_ : ¬ ∃ b : ℤ, 6 * (1144 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1144 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨1, 13721, by norm_num, by norm_num⟩
private theorem exists_1145 (_ : ¬ ∃ b : ℤ, 6 * (1145 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1145 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨0, 13751, by norm_num, by norm_num⟩
private theorem exists_1146 (_ : ¬ ∃ b : ℤ, 6 * (1146 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1146 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨0, 13763, by norm_num, by norm_num⟩
private theorem exists_1147 (_ : ¬ ∃ b : ℤ, 6 * (1147 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1147 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨1, 13757, by norm_num, by norm_num⟩
private theorem exists_1148 (_ : ¬ ∃ b : ℤ, 6 * (1148 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1148 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨4, 13499, by norm_num, by norm_num⟩
private theorem exists_1149 (_ : ¬ ∃ b : ℤ, 6 * (1149 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1149 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨0, 13799, by norm_num, by norm_num⟩
private theorem exists_1150 (_ : ¬ ∃ b : ℤ, 6 * (1150 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1150 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨3, 13649, by norm_num, by norm_num⟩
private theorem exists_1151 (_ : ¬ ∃ b : ℤ, 6 * (1151 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1151 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨2, 13751, by norm_num, by norm_num⟩
private theorem exists_1152 (_ : ¬ ∃ b : ℤ, 6 * (1152 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1152 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨2, 13763, by norm_num, by norm_num⟩
private theorem exists_1153 (_ : ¬ ∃ b : ℤ, 6 * (1153 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1153 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨1, 13829, by norm_num, by norm_num⟩
private theorem exists_1154 (_ : ¬ ∃ b : ℤ, 6 * (1154 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1154 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨0, 13859, by norm_num, by norm_num⟩
private theorem exists_1155 (_ : ¬ ∃ b : ℤ, 6 * (1155 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1155 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨2, 13799, by norm_num, by norm_num⟩
private theorem exists_1156 (_ : ¬ ∃ b : ℤ, 6 * (1156 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1156 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨0, 13883, by norm_num, by norm_num⟩
private theorem exists_1157 (_ : ¬ ∃ b : ℤ, 6 * (1157 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1157 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨1, 13877, by norm_num, by norm_num⟩
private theorem exists_1158 (_ : ¬ ∃ b : ℤ, 6 * (1158 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1158 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨0, 13907, by norm_num, by norm_num⟩
private theorem exists_1159 (_ : ¬ ∃ b : ℤ, 6 * (1159 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1159 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨1, 13901, by norm_num, by norm_num⟩
private theorem exists_1160 (_ : ¬ ∃ b : ℤ, 6 * (1160 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1160 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨0, 13931, by norm_num, by norm_num⟩
private theorem exists_1161 (_ : ¬ ∃ b : ℤ, 6 * (1161 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1161 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨3, 13781, by norm_num, by norm_num⟩
private theorem exists_1162 (_ : ¬ ∃ b : ℤ, 6 * (1162 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1162 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨2, 13883, by norm_num, by norm_num⟩
private theorem exists_1163 (_ : ¬ ∃ b : ℤ, 6 * (1163 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1163 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨0, 13967, by norm_num, by norm_num⟩
private theorem exists_1164 (_ : ¬ ∃ b : ℤ, 6 * (1164 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1164 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨2, 13907, by norm_num, by norm_num⟩
private theorem exists_1165 (_ : ¬ ∃ b : ℤ, 6 * (1165 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1165 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨3, 13829, by norm_num, by norm_num⟩
private theorem exists_1166 (_ : ¬ ∃ b : ℤ, 6 * (1166 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1166 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨2, 13931, by norm_num, by norm_num⟩
private theorem exists_1167 (_ : ¬ ∃ b : ℤ, 6 * (1167 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1167 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨1, 13997, by norm_num, by norm_num⟩
private theorem exists_1168 (_ : ¬ ∃ b : ℤ, 6 * (1168 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1168 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨1, 14009, by norm_num, by norm_num⟩
private theorem exists_1169 (_ : ¬ ∃ b : ℤ, 6 * (1169 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1169 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨2, 13967, by norm_num, by norm_num⟩
private theorem exists_1170 (_ : ¬ ∃ b : ℤ, 6 * (1170 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1170 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨0, 14051, by norm_num, by norm_num⟩
private theorem exists_1171 (_ : ¬ ∃ b : ℤ, 6 * (1171 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1171 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨3, 13901, by norm_num, by norm_num⟩
private theorem exists_1172 (_ : ¬ ∃ b : ℤ, 6 * (1172 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1172 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨1, 14057, by norm_num, by norm_num⟩
private theorem exists_1173 (_ : ¬ ∃ b : ℤ, 6 * (1173 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1173 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨0, 14087, by norm_num, by norm_num⟩
private theorem exists_1174 (_ : ¬ ∃ b : ℤ, 6 * (1174 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1174 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨1, 14081, by norm_num, by norm_num⟩
private theorem exists_1175 (_ : ¬ ∃ b : ℤ, 6 * (1175 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1175 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨6, 13463, by norm_num, by norm_num⟩
private theorem exists_1176 (_ : ¬ ∃ b : ℤ, 6 * (1176 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1176 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨2, 14051, by norm_num, by norm_num⟩
private theorem exists_1177 (_ : ¬ ∃ b : ℤ, 6 * (1177 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1177 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨6, 13487, by norm_num, by norm_num⟩
private theorem exists_1178 (_ : ¬ ∃ b : ℤ, 6 * (1178 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1178 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨4, 13859, by norm_num, by norm_num⟩
private theorem exists_1179 (_ : ¬ ∃ b : ℤ, 6 * (1179 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1179 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨0, 14159, by norm_num, by norm_num⟩
private theorem exists_1180 (_ : ¬ ∃ b : ℤ, 6 * (1180 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1180 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨1, 14153, by norm_num, by norm_num⟩
private theorem exists_1181 (_ : ¬ ∃ b : ℤ, 6 * (1181 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1181 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨15, 10133, by norm_num, by norm_num⟩
private theorem exists_1182 (_ : ¬ ∃ b : ℤ, 6 * (1182 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1182 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨1, 14177, by norm_num, by norm_num⟩
private theorem exists_1183 (_ : ¬ ∃ b : ℤ, 6 * (1183 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1183 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨0, 14207, by norm_num, by norm_num⟩
private theorem exists_1184 (_ : ¬ ∃ b : ℤ, 6 * (1184 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1184 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨3, 14057, by norm_num, by norm_num⟩
private theorem exists_1185 (_ : ¬ ∃ b : ℤ, 6 * (1185 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1185 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨2, 14159, by norm_num, by norm_num⟩
private theorem exists_1186 (_ : ¬ ∃ b : ℤ, 6 * (1186 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1186 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨0, 14243, by norm_num, by norm_num⟩
private theorem exists_1187 (_ : ¬ ∃ b : ℤ, 6 * (1187 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1187 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨4, 13967, by norm_num, by norm_num⟩
private theorem exists_1188 (_ : ¬ ∃ b : ℤ, 6 * (1188 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1188 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨1, 14249, by norm_num, by norm_num⟩
private theorem exists_1189 (_ : ¬ ∃ b : ℤ, 6 * (1189 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1189 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨2, 14207, by norm_num, by norm_num⟩
private theorem exists_1190 (_ : ¬ ∃ b : ℤ, 6 * (1190 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1190 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨5, 13841, by norm_num, by norm_num⟩
private theorem exists_1191 (_ : ¬ ∃ b : ℤ, 6 * (1191 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1191 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨0, 14303, by norm_num, by norm_num⟩
private theorem exists_1192 (_ : ¬ ∃ b : ℤ, 6 * (1192 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1192 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨2, 14243, by norm_num, by norm_num⟩
private theorem exists_1193 (_ : ¬ ∃ b : ℤ, 6 * (1193 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1193 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨0, 14327, by norm_num, by norm_num⟩
private theorem exists_1194 (_ : ¬ ∃ b : ℤ, 6 * (1194 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1194 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨1, 14321, by norm_num, by norm_num⟩
private theorem exists_1195 (_ : ¬ ∃ b : ℤ, 6 * (1195 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1195 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨5, 13901, by norm_num, by norm_num⟩
private theorem exists_1196 (_ : ¬ ∃ b : ℤ, 6 * (1196 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1196 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨5, 13913, by norm_num, by norm_num⟩
private theorem exists_1197 (_ : ¬ ∃ b : ℤ, 6 * (1197 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1197 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨2, 14303, by norm_num, by norm_num⟩
private theorem exists_1198 (_ : ¬ ∃ b : ℤ, 6 * (1198 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1198 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨0, 14387, by norm_num, by norm_num⟩
private theorem exists_1199 (_ : ¬ ∃ b : ℤ, 6 * (1199 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1199 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨2, 14327, by norm_num, by norm_num⟩
private theorem exists_1200 (_ : ¬ ∃ b : ℤ, 6 * (1200 : ℤ) + 4 = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1200 : ℤ) + 11 - 18 * t ^ 2 :=
  ⟨0, 14411, by norm_num, by norm_num⟩
private theorem exists_block_1000_1019 (k : ℕ) (hlo : 1000 ≤ k) (hhi : k ≤ 1019) (hnsq : ¬ ∃ b : ℤ, 6 * (k : ℤ) + 4 = b ^ 2) :
    ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (k : ℤ) + 11 - 18 * t ^ 2 := by
  interval_cases k
  · exact exists_1000 hnsq
  · exact exists_1001 hnsq
  · exact exists_1002 hnsq
  · exact exists_1003 hnsq
  · exact exists_1004 hnsq
  · exact exists_1005 hnsq
  · exact exists_1006 hnsq
  · exact exists_1007 hnsq
  · exact exists_1008 hnsq
  · exact exists_1009 hnsq
  · exact exists_1010 hnsq
  · exact exists_1011 hnsq
  · exact exists_1012 hnsq
  · exact exists_1013 hnsq
  · exact exists_1014 hnsq
  · exact exists_1015 hnsq
  · exact exists_1016 hnsq
  · exact exists_1017 hnsq
  · exact exists_1018 hnsq
  · exact exists_1019 hnsq
private theorem exists_block_1020_1039 (k : ℕ) (hlo : 1020 ≤ k) (hhi : k ≤ 1039) (hnsq : ¬ ∃ b : ℤ, 6 * (k : ℤ) + 4 = b ^ 2) :
    ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (k : ℤ) + 11 - 18 * t ^ 2 := by
  interval_cases k
  · exact exists_1020 hnsq
  · exact exists_1021 hnsq
  · exact exists_1022 hnsq
  · exact exists_1023 hnsq
  · exact exists_1024 hnsq
  · exact exists_1025 hnsq
  · exact exists_1026 hnsq
  · exact exists_1027 hnsq
  · exact exists_1028 hnsq
  · exact exists_1029 hnsq
  · exact exists_1030 hnsq
  · exact exists_1031 hnsq
  · exact exists_1032 hnsq
  · exact exists_1033 hnsq
  · exact exists_1034 hnsq
  · exact exists_1035 hnsq
  · exact exists_1036 hnsq
  · exact exists_1037 hnsq
  · exact exists_1038 hnsq
  · exact exists_1039 hnsq
private theorem exists_block_1040_1059 (k : ℕ) (hlo : 1040 ≤ k) (hhi : k ≤ 1059) (hnsq : ¬ ∃ b : ℤ, 6 * (k : ℤ) + 4 = b ^ 2) :
    ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (k : ℤ) + 11 - 18 * t ^ 2 := by
  interval_cases k
  · exact exists_1040 hnsq
  · exact exists_1041 hnsq
  · exact exists_1042 hnsq
  · exact exists_1043 hnsq
  · exact exists_1044 hnsq
  · exact exists_1045 hnsq
  · exact exists_1046 hnsq
  · exact exists_1047 hnsq
  · exact exists_1048 hnsq
  · exact exists_1049 hnsq
  · exact exists_1050 hnsq
  · exact exists_1051 hnsq
  · exact exists_1052 hnsq
  · exact exists_1053 hnsq
  · exact exists_1054 hnsq
  · exact exists_1055 hnsq
  · exact exists_1056 hnsq
  · exact exists_1057 hnsq
  · exact exists_1058 hnsq
  · exact exists_1059 hnsq
private theorem exists_block_1060_1079 (k : ℕ) (hlo : 1060 ≤ k) (hhi : k ≤ 1079) (hnsq : ¬ ∃ b : ℤ, 6 * (k : ℤ) + 4 = b ^ 2) :
    ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (k : ℤ) + 11 - 18 * t ^ 2 := by
  interval_cases k
  · exact exists_1060 hnsq
  · exact exists_1061 hnsq
  · exact exists_1062 hnsq
  · exact exists_1063 hnsq
  · exact exists_1064 hnsq
  · exact exists_1065 hnsq
  · exact exists_1066 hnsq
  · exact exists_1067 hnsq
  · exact exists_1068 hnsq
  · exact exists_1069 hnsq
  · exact exists_1070 hnsq
  · exact exists_1071 hnsq
  · exact exists_1072 hnsq
  · exact exists_1073 hnsq
  · exact exists_1074 hnsq
  · exact exists_1075 hnsq
  · exact exists_1076 hnsq
  · exact exists_1077 hnsq
  · exact exists_1078 hnsq
  · exact exists_1079 hnsq
private theorem exists_block_1080_1099 (k : ℕ) (hlo : 1080 ≤ k) (hhi : k ≤ 1099) (hnsq : ¬ ∃ b : ℤ, 6 * (k : ℤ) + 4 = b ^ 2) :
    ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (k : ℤ) + 11 - 18 * t ^ 2 := by
  interval_cases k
  · exact exists_1080 hnsq
  · exact exists_1081 hnsq
  · exact exists_1082 hnsq
  · exact exists_1083 hnsq
  · exact exists_1084 hnsq
  · exact exists_1085 hnsq
  · exact exists_1086 hnsq
  · exact exists_1087 hnsq
  · exact exists_1088 hnsq
  · exact exists_1089 hnsq
  · exact exists_1090 hnsq
  · exact exists_1091 hnsq
  · exact exists_1092 hnsq
  · exact exists_1093 hnsq
  · exact exists_1094 hnsq
  · exact exists_1095 hnsq
  · exact exists_1096 hnsq
  · exact exists_1097 hnsq
  · exact exists_1098 hnsq
  · exact exists_1099 hnsq
private theorem exists_block_1100_1119 (k : ℕ) (hlo : 1100 ≤ k) (hhi : k ≤ 1119) (hnsq : ¬ ∃ b : ℤ, 6 * (k : ℤ) + 4 = b ^ 2) :
    ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (k : ℤ) + 11 - 18 * t ^ 2 := by
  interval_cases k
  · exact exists_1100 hnsq
  · exact exists_1101 hnsq
  · exact exists_1102 hnsq
  · exact exists_1103 hnsq
  · exact exists_1104 hnsq
  · exact exists_1105 hnsq
  · exact exists_1106 hnsq
  · exact exists_1107 hnsq
  · exact exists_1108 hnsq
  · exact exists_1109 hnsq
  · exact exists_1110 hnsq
  · exact exists_1111 hnsq
  · exact exists_1112 hnsq
  · exact exists_1113 hnsq
  · exact exists_1114 hnsq
  · exact exists_1115 hnsq
  · exact exists_1116 hnsq
  · exact exists_1117 hnsq
  · exact exists_1118 hnsq
  · exact exists_1119 hnsq
private theorem exists_block_1120_1139 (k : ℕ) (hlo : 1120 ≤ k) (hhi : k ≤ 1139) (hnsq : ¬ ∃ b : ℤ, 6 * (k : ℤ) + 4 = b ^ 2) :
    ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (k : ℤ) + 11 - 18 * t ^ 2 := by
  interval_cases k
  · exact exists_1120 hnsq
  · exact exists_1121 hnsq
  · exact exists_1122 hnsq
  · exact exists_1123 hnsq
  · exact exists_1124 hnsq
  · exact exists_1125 hnsq
  · exact exists_1126 hnsq
  · exact exists_1127 hnsq
  · exact exists_1128 hnsq
  · exact exists_1129 hnsq
  · exact exists_1130 hnsq
  · exact exists_1131 hnsq
  · exact exists_1132 hnsq
  · exact exists_1133 hnsq
  · exact exists_1134 hnsq
  · exact exists_1135 hnsq
  · exact exists_1136 hnsq
  · exact exists_1137 hnsq
  · exact exists_1138 hnsq
  · exact exists_1139 hnsq
private theorem exists_block_1140_1159 (k : ℕ) (hlo : 1140 ≤ k) (hhi : k ≤ 1159) (hnsq : ¬ ∃ b : ℤ, 6 * (k : ℤ) + 4 = b ^ 2) :
    ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (k : ℤ) + 11 - 18 * t ^ 2 := by
  interval_cases k
  · exact exists_1140 hnsq
  · exact exists_1141 hnsq
  · exact exists_1142 hnsq
  · exact exists_1143 hnsq
  · exact exists_1144 hnsq
  · exact exists_1145 hnsq
  · exact exists_1146 hnsq
  · exact exists_1147 hnsq
  · exact exists_1148 hnsq
  · exact exists_1149 hnsq
  · exact exists_1150 hnsq
  · exact exists_1151 hnsq
  · exact exists_1152 hnsq
  · exact exists_1153 hnsq
  · exact exists_1154 hnsq
  · exact exists_1155 hnsq
  · exact exists_1156 hnsq
  · exact exists_1157 hnsq
  · exact exists_1158 hnsq
  · exact exists_1159 hnsq
private theorem exists_block_1160_1179 (k : ℕ) (hlo : 1160 ≤ k) (hhi : k ≤ 1179) (hnsq : ¬ ∃ b : ℤ, 6 * (k : ℤ) + 4 = b ^ 2) :
    ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (k : ℤ) + 11 - 18 * t ^ 2 := by
  interval_cases k
  · exact exists_1160 hnsq
  · exact exists_1161 hnsq
  · exact exists_1162 hnsq
  · exact exists_1163 hnsq
  · exact exists_1164 hnsq
  · exact exists_1165 hnsq
  · exact exists_1166 hnsq
  · exact exists_1167 hnsq
  · exact exists_1168 hnsq
  · exact exists_1169 hnsq
  · exact exists_1170 hnsq
  · exact exists_1171 hnsq
  · exact exists_1172 hnsq
  · exact exists_1173 hnsq
  · exact exists_1174 hnsq
  · exact exists_1175 hnsq
  · exact exists_1176 hnsq
  · exact exists_1177 hnsq
  · exact exists_1178 hnsq
  · exact exists_1179 hnsq
private theorem exists_block_1180_1199 (k : ℕ) (hlo : 1180 ≤ k) (hhi : k ≤ 1199) (hnsq : ¬ ∃ b : ℤ, 6 * (k : ℤ) + 4 = b ^ 2) :
    ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (k : ℤ) + 11 - 18 * t ^ 2 := by
  interval_cases k
  · exact exists_1180 hnsq
  · exact exists_1181 hnsq
  · exact exists_1182 hnsq
  · exact exists_1183 hnsq
  · exact exists_1184 hnsq
  · exact exists_1185 hnsq
  · exact exists_1186 hnsq
  · exact exists_1187 hnsq
  · exact exists_1188 hnsq
  · exact exists_1189 hnsq
  · exact exists_1190 hnsq
  · exact exists_1191 hnsq
  · exact exists_1192 hnsq
  · exact exists_1193 hnsq
  · exact exists_1194 hnsq
  · exact exists_1195 hnsq
  · exact exists_1196 hnsq
  · exact exists_1197 hnsq
  · exact exists_1198 hnsq
  · exact exists_1199 hnsq
private theorem exists_block_1200_1200 (k : ℕ) (hlo : 1200 ≤ k) (hhi : k ≤ 1200) (hnsq : ¬ ∃ b : ℤ, 6 * (k : ℤ) + 4 = b ^ 2) :
    ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (k : ℤ) + 11 - 18 * t ^ 2 := by
  interval_cases k
  · exact exists_1200 hnsq

private theorem exists_of_range (k : ℕ) (hn : 999 < k) (hN : k ≤ 1200) (hnsq : ¬ ∃ b : ℤ, 6 * (k : ℤ) + 4 = b ^ 2) :
    ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (k : ℤ) + 11 - 18 * t ^ 2 := by
  rcases Nat.lt_or_ge k 1020 with h1020 | h1020
  · exact exists_block_1000_1019 k (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h1020) hnsq
  rcases Nat.lt_or_ge k 1040 with h1040 | h1040
  · exact exists_block_1020_1039 k h1020 (Nat.lt_succ_iff.mp h1040) hnsq
  rcases Nat.lt_or_ge k 1060 with h1060 | h1060
  · exact exists_block_1040_1059 k h1040 (Nat.lt_succ_iff.mp h1060) hnsq
  rcases Nat.lt_or_ge k 1080 with h1080 | h1080
  · exact exists_block_1060_1079 k h1060 (Nat.lt_succ_iff.mp h1080) hnsq
  rcases Nat.lt_or_ge k 1100 with h1100 | h1100
  · exact exists_block_1080_1099 k h1080 (Nat.lt_succ_iff.mp h1100) hnsq
  rcases Nat.lt_or_ge k 1120 with h1120 | h1120
  · exact exists_block_1100_1119 k h1100 (Nat.lt_succ_iff.mp h1120) hnsq
  rcases Nat.lt_or_ge k 1140 with h1140 | h1140
  · exact exists_block_1120_1139 k h1120 (Nat.lt_succ_iff.mp h1140) hnsq
  rcases Nat.lt_or_ge k 1160 with h1160 | h1160
  · exact exists_block_1140_1159 k h1140 (Nat.lt_succ_iff.mp h1160) hnsq
  rcases Nat.lt_or_ge k 1180 with h1180 | h1180
  · exact exists_block_1160_1179 k h1160 (Nat.lt_succ_iff.mp h1180) hnsq
  rcases Nat.lt_or_ge k 1200 with h1200 | h1200
  · exact exists_block_1180_1199 k h1180 (Nat.lt_succ_iff.mp h1200) hnsq
  exact exists_block_1200_1200 k h1200 hN hnsq

def H1 : Prop :=
  ∀ k : ℕ, 999 < k → k ≤ 1200 → (¬ ∃ b : ℤ, 6 * (k : ℤ) + 4 = b ^ 2) → ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (k : ℤ) + 11 - 18 * t ^ 2

def H2 : Prop :=
  ∀ k : ℕ, 1200 < k → (¬ ∃ b : ℤ, 6 * (k : ℤ) + 4 = b ^ 2) → ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (k : ℤ) + 11 - 18 * t ^ 2

theorem H1_holds : H1 := by
  intro k hk hN hnsq
  exact exists_of_range k hk hN hnsq

theorem main : H1 → H2 → OMA.R_mse_2751545_R1_H2_R1.H3 := by
  intro h1 h2 k hk hnsq
  rcases Nat.lt_or_ge 1200 k with h | h
  · exact h2 k h hnsq
  · exact h1 k (by omega) h hnsq

end OMA.R_mse_2751545_R1_H2_R1_H3_R1
