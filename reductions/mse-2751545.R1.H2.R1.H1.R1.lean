import OMAReductions.R_mse_2751545_R1_H2_R1
import Mathlib

/-
  Every k with 1000 < k ≤ 1200 and 6*k not a square satisfies 12*k + 3 = p + 2*(3*t + 1)^2.
  The leftover is every k > 1200.
-/

namespace OMA.R_mse_2751545_R1_H2_R1_H1_R1

private theorem exists_1001 (_ : ¬ ∃ b : ℤ, 6 * (1001 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1001 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨-1, 12007, by norm_num, by norm_num⟩
private theorem exists_1002 (_ : ¬ ∃ b : ℤ, 6 * (1002 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1002 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨3, 11827, by norm_num, by norm_num⟩
private theorem exists_1003 (_ : ¬ ∃ b : ℤ, 6 * (1003 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1003 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨0, 12037, by norm_num, by norm_num⟩
private theorem exists_1004 (_ : ¬ ∃ b : ℤ, 6 * (1004 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1004 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨0, 12049, by norm_num, by norm_num⟩
private theorem exists_1005 (_ : ¬ ∃ b : ℤ, 6 * (1005 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1005 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨3, 11863, by norm_num, by norm_num⟩
private theorem exists_1006 (_ : ¬ ∃ b : ℤ, 6 * (1006 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1006 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨0, 12073, by norm_num, by norm_num⟩
private theorem exists_1007 (_ : ¬ ∃ b : ℤ, 6 * (1007 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1007 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨-2, 12037, by norm_num, by norm_num⟩
private theorem exists_1008 (_ : ¬ ∃ b : ℤ, 6 * (1008 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1008 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨0, 12097, by norm_num, by norm_num⟩
private theorem exists_1009 (_ : ¬ ∃ b : ℤ, 6 * (1009 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1009 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨0, 12109, by norm_num, by norm_num⟩
private theorem exists_1010 (_ : ¬ ∃ b : ℤ, 6 * (1010 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1010 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨-2, 12073, by norm_num, by norm_num⟩
private theorem exists_1011 (_ : ¬ ∃ b : ℤ, 6 * (1011 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1011 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨2, 12037, by norm_num, by norm_num⟩
private theorem exists_1012 (_ : ¬ ∃ b : ℤ, 6 * (1012 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1012 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨2, 12049, by norm_num, by norm_num⟩
private theorem exists_1013 (_ : ¬ ∃ b : ℤ, 6 * (1013 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1013 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨0, 12157, by norm_num, by norm_num⟩
private theorem exists_1014 (hnsq : ¬ ∃ b : ℤ, 6 * (1014 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1014 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  absurd ⟨78, by norm_num⟩ hnsq
private theorem exists_1015 (_ : ¬ ∃ b : ℤ, 6 * (1015 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1015 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨-4, 11941, by norm_num, by norm_num⟩
private theorem exists_1016 (_ : ¬ ∃ b : ℤ, 6 * (1016 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1016 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨1, 12163, by norm_num, by norm_num⟩
private theorem exists_1017 (_ : ¬ ∃ b : ℤ, 6 * (1017 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1017 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨2, 12109, by norm_num, by norm_num⟩
private theorem exists_1018 (_ : ¬ ∃ b : ℤ, 6 * (1018 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1018 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨-1, 12211, by norm_num, by norm_num⟩
private theorem exists_1019 (_ : ¬ ∃ b : ℤ, 6 * (1019 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1019 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨5, 11719, by norm_num, by norm_num⟩
private theorem exists_1020 (_ : ¬ ∃ b : ℤ, 6 * (1020 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1020 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨0, 12241, by norm_num, by norm_num⟩
private theorem exists_1021 (_ : ¬ ∃ b : ℤ, 6 * (1021 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1021 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨0, 12253, by norm_num, by norm_num⟩
private theorem exists_1022 (_ : ¬ ∃ b : ℤ, 6 * (1022 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1022 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨-6, 11689, by norm_num, by norm_num⟩
private theorem exists_1023 (_ : ¬ ∃ b : ℤ, 6 * (1023 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1023 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨0, 12277, by norm_num, by norm_num⟩
private theorem exists_1024 (_ : ¬ ∃ b : ℤ, 6 * (1024 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1024 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨0, 12289, by norm_num, by norm_num⟩
private theorem exists_1025 (_ : ¬ ∃ b : ℤ, 6 * (1025 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1025 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨0, 12301, by norm_num, by norm_num⟩
private theorem exists_1026 (_ : ¬ ∃ b : ℤ, 6 * (1026 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1026 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨-4, 12073, by norm_num, by norm_num⟩
private theorem exists_1027 (_ : ¬ ∃ b : ℤ, 6 * (1027 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1027 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨-2, 12277, by norm_num, by norm_num⟩
private theorem exists_1028 (_ : ¬ ∃ b : ℤ, 6 * (1028 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1028 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨2, 12241, by norm_num, by norm_num⟩
private theorem exists_1029 (_ : ¬ ∃ b : ℤ, 6 * (1029 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1029 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨-1, 12343, by norm_num, by norm_num⟩
private theorem exists_1030 (_ : ¬ ∃ b : ℤ, 6 * (1030 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1030 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨3, 12163, by norm_num, by norm_num⟩
private theorem exists_1031 (_ : ¬ ∃ b : ℤ, 6 * (1031 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1031 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨0, 12373, by norm_num, by norm_num⟩
private theorem exists_1032 (_ : ¬ ∃ b : ℤ, 6 * (1032 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1032 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨-1, 12379, by norm_num, by norm_num⟩
private theorem exists_1033 (_ : ¬ ∃ b : ℤ, 6 * (1033 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1033 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨-1, 12391, by norm_num, by norm_num⟩
private theorem exists_1034 (_ : ¬ ∃ b : ℤ, 6 * (1034 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1034 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨0, 12409, by norm_num, by norm_num⟩
private theorem exists_1035 (_ : ¬ ∃ b : ℤ, 6 * (1035 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1035 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨0, 12421, by norm_num, by norm_num⟩
private theorem exists_1036 (_ : ¬ ∃ b : ℤ, 6 * (1036 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1036 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨0, 12433, by norm_num, by norm_num⟩
private theorem exists_1037 (_ : ¬ ∃ b : ℤ, 6 * (1037 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1037 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨4, 12109, by norm_num, by norm_num⟩
private theorem exists_1038 (_ : ¬ ∃ b : ℤ, 6 * (1038 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1038 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨0, 12457, by norm_num, by norm_num⟩
private theorem exists_1039 (_ : ¬ ∃ b : ℤ, 6 * (1039 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1039 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨2, 12373, by norm_num, by norm_num⟩
private theorem exists_1040 (_ : ¬ ∃ b : ℤ, 6 * (1040 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1040 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨1, 12451, by norm_num, by norm_num⟩
private theorem exists_1041 (_ : ¬ ∃ b : ℤ, 6 * (1041 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1041 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨-1, 12487, by norm_num, by norm_num⟩
private theorem exists_1042 (_ : ¬ ∃ b : ℤ, 6 * (1042 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1042 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨2, 12409, by norm_num, by norm_num⟩
private theorem exists_1043 (_ : ¬ ∃ b : ℤ, 6 * (1043 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1043 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨0, 12517, by norm_num, by norm_num⟩
private theorem exists_1044 (_ : ¬ ∃ b : ℤ, 6 * (1044 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1044 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨2, 12433, by norm_num, by norm_num⟩
private theorem exists_1045 (_ : ¬ ∃ b : ℤ, 6 * (1045 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1045 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨0, 12541, by norm_num, by norm_num⟩
private theorem exists_1046 (_ : ¬ ∃ b : ℤ, 6 * (1046 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1046 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨0, 12553, by norm_num, by norm_num⟩
private theorem exists_1047 (_ : ¬ ∃ b : ℤ, 6 * (1047 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1047 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨-2, 12517, by norm_num, by norm_num⟩
private theorem exists_1048 (_ : ¬ ∃ b : ℤ, 6 * (1048 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1048 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨0, 12577, by norm_num, by norm_num⟩
private theorem exists_1049 (_ : ¬ ∃ b : ℤ, 6 * (1049 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1049 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨0, 12589, by norm_num, by norm_num⟩
private theorem exists_1050 (_ : ¬ ∃ b : ℤ, 6 * (1050 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1050 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨0, 12601, by norm_num, by norm_num⟩
private theorem exists_1051 (_ : ¬ ∃ b : ℤ, 6 * (1051 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1051 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨0, 12613, by norm_num, by norm_num⟩
private theorem exists_1052 (_ : ¬ ∃ b : ℤ, 6 * (1052 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1052 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨-1, 12619, by norm_num, by norm_num⟩
private theorem exists_1053 (_ : ¬ ∃ b : ℤ, 6 * (1053 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1053 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨0, 12637, by norm_num, by norm_num⟩
private theorem exists_1054 (_ : ¬ ∃ b : ℤ, 6 * (1054 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1054 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨1, 12619, by norm_num, by norm_num⟩
private theorem exists_1055 (_ : ¬ ∃ b : ℤ, 6 * (1055 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1055 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨-2, 12613, by norm_num, by norm_num⟩
private theorem exists_1056 (_ : ¬ ∃ b : ℤ, 6 * (1056 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1056 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨2, 12577, by norm_num, by norm_num⟩
private theorem exists_1057 (_ : ¬ ∃ b : ℤ, 6 * (1057 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1057 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨2, 12589, by norm_num, by norm_num⟩
private theorem exists_1058 (_ : ¬ ∃ b : ℤ, 6 * (1058 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1058 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨0, 12697, by norm_num, by norm_num⟩
private theorem exists_1059 (_ : ¬ ∃ b : ℤ, 6 * (1059 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1059 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨-1, 12703, by norm_num, by norm_num⟩
private theorem exists_1060 (_ : ¬ ∃ b : ℤ, 6 * (1060 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1060 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨0, 12721, by norm_num, by norm_num⟩
private theorem exists_1061 (_ : ¬ ∃ b : ℤ, 6 * (1061 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1061 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨1, 12703, by norm_num, by norm_num⟩
private theorem exists_1062 (_ : ¬ ∃ b : ℤ, 6 * (1062 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1062 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨-1, 12739, by norm_num, by norm_num⟩
private theorem exists_1063 (_ : ¬ ∃ b : ℤ, 6 * (1063 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1063 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨0, 12757, by norm_num, by norm_num⟩
private theorem exists_1064 (_ : ¬ ∃ b : ℤ, 6 * (1064 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1064 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨1, 12739, by norm_num, by norm_num⟩
private theorem exists_1065 (_ : ¬ ∃ b : ℤ, 6 * (1065 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1065 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨0, 12781, by norm_num, by norm_num⟩
private theorem exists_1066 (_ : ¬ ∃ b : ℤ, 6 * (1066 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1066 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨1, 12763, by norm_num, by norm_num⟩
private theorem exists_1067 (_ : ¬ ∃ b : ℤ, 6 * (1067 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1067 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨-1, 12799, by norm_num, by norm_num⟩
private theorem exists_1068 (_ : ¬ ∃ b : ℤ, 6 * (1068 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1068 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨2, 12721, by norm_num, by norm_num⟩
private theorem exists_1069 (_ : ¬ ∃ b : ℤ, 6 * (1069 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1069 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨0, 12829, by norm_num, by norm_num⟩
private theorem exists_1070 (_ : ¬ ∃ b : ℤ, 6 * (1070 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1070 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨0, 12841, by norm_num, by norm_num⟩
private theorem exists_1071 (_ : ¬ ∃ b : ℤ, 6 * (1071 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1071 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨0, 12853, by norm_num, by norm_num⟩
private theorem exists_1072 (_ : ¬ ∃ b : ℤ, 6 * (1072 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1072 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨-3, 12739, by norm_num, by norm_num⟩
private theorem exists_1073 (_ : ¬ ∃ b : ℤ, 6 * (1073 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1073 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨2, 12781, by norm_num, by norm_num⟩
private theorem exists_1074 (_ : ¬ ∃ b : ℤ, 6 * (1074 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1074 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨0, 12889, by norm_num, by norm_num⟩
private theorem exists_1075 (_ : ¬ ∃ b : ℤ, 6 * (1075 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1075 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨-2, 12853, by norm_num, by norm_num⟩
private theorem exists_1076 (_ : ¬ ∃ b : ℤ, 6 * (1076 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1076 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨-1, 12907, by norm_num, by norm_num⟩
private theorem exists_1077 (_ : ¬ ∃ b : ℤ, 6 * (1077 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1077 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨-1, 12919, by norm_num, by norm_num⟩
private theorem exists_1078 (_ : ¬ ∃ b : ℤ, 6 * (1078 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1078 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨1, 12907, by norm_num, by norm_num⟩
private theorem exists_1079 (_ : ¬ ∃ b : ℤ, 6 * (1079 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1079 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨1, 12919, by norm_num, by norm_num⟩
private theorem exists_1080 (_ : ¬ ∃ b : ℤ, 6 * (1080 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1080 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨3, 12763, by norm_num, by norm_num⟩
private theorem exists_1081 (_ : ¬ ∃ b : ℤ, 6 * (1081 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1081 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨0, 12973, by norm_num, by norm_num⟩
private theorem exists_1082 (_ : ¬ ∃ b : ℤ, 6 * (1082 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1082 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨-1, 12979, by norm_num, by norm_num⟩
private theorem exists_1083 (_ : ¬ ∃ b : ℤ, 6 * (1083 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1083 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨1, 12967, by norm_num, by norm_num⟩
private theorem exists_1084 (_ : ¬ ∃ b : ℤ, 6 * (1084 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1084 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨0, 13009, by norm_num, by norm_num⟩
private theorem exists_1085 (_ : ¬ ∃ b : ℤ, 6 * (1085 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1085 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨-2, 12973, by norm_num, by norm_num⟩
private theorem exists_1086 (_ : ¬ ∃ b : ℤ, 6 * (1086 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1086 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨0, 13033, by norm_num, by norm_num⟩
private theorem exists_1087 (_ : ¬ ∃ b : ℤ, 6 * (1087 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1087 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨-3, 12919, by norm_num, by norm_num⟩
private theorem exists_1088 (_ : ¬ ∃ b : ℤ, 6 * (1088 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1088 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨-2, 13009, by norm_num, by norm_num⟩
private theorem exists_1089 (_ : ¬ ∃ b : ℤ, 6 * (1089 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1089 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨-1, 13063, by norm_num, by norm_num⟩
private theorem exists_1090 (_ : ¬ ∃ b : ℤ, 6 * (1090 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1090 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨-2, 13033, by norm_num, by norm_num⟩
private theorem exists_1091 (_ : ¬ ∃ b : ℤ, 6 * (1091 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1091 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨0, 13093, by norm_num, by norm_num⟩
private theorem exists_1092 (_ : ¬ ∃ b : ℤ, 6 * (1092 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1092 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨-1, 13099, by norm_num, by norm_num⟩
private theorem exists_1093 (_ : ¬ ∃ b : ℤ, 6 * (1093 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1093 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨3, 12919, by norm_num, by norm_num⟩
private theorem exists_1094 (_ : ¬ ∃ b : ℤ, 6 * (1094 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1094 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨1, 13099, by norm_num, by norm_num⟩
private theorem exists_1095 (_ : ¬ ∃ b : ℤ, 6 * (1095 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1095 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨-2, 13093, by norm_num, by norm_num⟩
private theorem exists_1096 (_ : ¬ ∃ b : ℤ, 6 * (1096 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1096 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨-1, 13147, by norm_num, by norm_num⟩
private theorem exists_1097 (_ : ¬ ∃ b : ℤ, 6 * (1097 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1097 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨-1, 13159, by norm_num, by norm_num⟩
private theorem exists_1098 (_ : ¬ ∃ b : ℤ, 6 * (1098 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1098 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨0, 13177, by norm_num, by norm_num⟩
private theorem exists_1099 (_ : ¬ ∃ b : ℤ, 6 * (1099 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1099 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨1, 13159, by norm_num, by norm_num⟩
private theorem exists_1100 (_ : ¬ ∃ b : ℤ, 6 * (1100 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1100 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨1, 13171, by norm_num, by norm_num⟩
private theorem exists_1101 (_ : ¬ ∃ b : ℤ, 6 * (1101 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1101 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨1, 13183, by norm_num, by norm_num⟩
private theorem exists_1102 (_ : ¬ ∃ b : ℤ, 6 * (1102 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1102 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨-1, 13219, by norm_num, by norm_num⟩
private theorem exists_1103 (_ : ¬ ∃ b : ℤ, 6 * (1103 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1103 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨6, 12517, by norm_num, by norm_num⟩
private theorem exists_1104 (_ : ¬ ∃ b : ℤ, 6 * (1104 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1104 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨0, 13249, by norm_num, by norm_num⟩
private theorem exists_1105 (_ : ¬ ∃ b : ℤ, 6 * (1105 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1105 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨3, 13063, by norm_num, by norm_num⟩
private theorem exists_1106 (_ : ¬ ∃ b : ℤ, 6 * (1106 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1106 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨-1, 13267, by norm_num, by norm_num⟩
private theorem exists_1107 (_ : ¬ ∃ b : ℤ, 6 * (1107 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1107 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨-3, 13159, by norm_num, by norm_num⟩
private theorem exists_1108 (_ : ¬ ∃ b : ℤ, 6 * (1108 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1108 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨0, 13297, by norm_num, by norm_num⟩
private theorem exists_1109 (_ : ¬ ∃ b : ℤ, 6 * (1109 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1109 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨0, 13309, by norm_num, by norm_num⟩
private theorem exists_1110 (_ : ¬ ∃ b : ℤ, 6 * (1110 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1110 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨1, 13291, by norm_num, by norm_num⟩
private theorem exists_1111 (_ : ¬ ∃ b : ℤ, 6 * (1111 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1111 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨-1, 13327, by norm_num, by norm_num⟩
private theorem exists_1112 (_ : ¬ ∃ b : ℤ, 6 * (1112 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1112 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨-1, 13339, by norm_num, by norm_num⟩
private theorem exists_1113 (_ : ¬ ∃ b : ℤ, 6 * (1113 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1113 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨1, 13327, by norm_num, by norm_num⟩
private theorem exists_1114 (_ : ¬ ∃ b : ℤ, 6 * (1114 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1114 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨1, 13339, by norm_num, by norm_num⟩
private theorem exists_1115 (_ : ¬ ∃ b : ℤ, 6 * (1115 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1115 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨0, 13381, by norm_num, by norm_num⟩
private theorem exists_1116 (_ : ¬ ∃ b : ℤ, 6 * (1116 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1116 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨2, 13297, by norm_num, by norm_num⟩
private theorem exists_1117 (_ : ¬ ∃ b : ℤ, 6 * (1117 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1117 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨-1, 13399, by norm_num, by norm_num⟩
private theorem exists_1118 (_ : ¬ ∃ b : ℤ, 6 * (1118 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1118 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨0, 13417, by norm_num, by norm_num⟩
private theorem exists_1119 (_ : ¬ ∃ b : ℤ, 6 * (1119 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1119 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨1, 13399, by norm_num, by norm_num⟩
private theorem exists_1120 (_ : ¬ ∃ b : ℤ, 6 * (1120 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1120 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨0, 13441, by norm_num, by norm_num⟩
private theorem exists_1121 (_ : ¬ ∃ b : ℤ, 6 * (1121 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1121 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨-3, 13327, by norm_num, by norm_num⟩
private theorem exists_1122 (_ : ¬ ∃ b : ℤ, 6 * (1122 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1122 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨-2, 13417, by norm_num, by norm_num⟩
private theorem exists_1123 (_ : ¬ ∃ b : ℤ, 6 * (1123 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1123 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨0, 13477, by norm_num, by norm_num⟩
private theorem exists_1124 (_ : ¬ ∃ b : ℤ, 6 * (1124 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1124 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨-2, 13441, by norm_num, by norm_num⟩
private theorem exists_1125 (_ : ¬ ∃ b : ℤ, 6 * (1125 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1125 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨6, 12781, by norm_num, by norm_num⟩
private theorem exists_1126 (_ : ¬ ∃ b : ℤ, 6 * (1126 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1126 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨0, 13513, by norm_num, by norm_num⟩
private theorem exists_1127 (_ : ¬ ∃ b : ℤ, 6 * (1127 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1127 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨-2, 13477, by norm_num, by norm_num⟩
private theorem exists_1128 (_ : ¬ ∃ b : ℤ, 6 * (1128 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1128 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨0, 13537, by norm_num, by norm_num⟩
private theorem exists_1129 (_ : ¬ ∃ b : ℤ, 6 * (1129 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1129 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨-4, 13309, by norm_num, by norm_num⟩
private theorem exists_1130 (_ : ¬ ∃ b : ℤ, 6 * (1130 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1130 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨-2, 13513, by norm_num, by norm_num⟩
private theorem exists_1131 (_ : ¬ ∃ b : ℤ, 6 * (1131 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1131 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨-1, 13567, by norm_num, by norm_num⟩
private theorem exists_1132 (_ : ¬ ∃ b : ℤ, 6 * (1132 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1132 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨-2, 13537, by norm_num, by norm_num⟩
private theorem exists_1133 (_ : ¬ ∃ b : ℤ, 6 * (1133 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1133 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨0, 13597, by norm_num, by norm_num⟩
private theorem exists_1134 (_ : ¬ ∃ b : ℤ, 6 * (1134 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1134 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨2, 13513, by norm_num, by norm_num⟩
private theorem exists_1135 (_ : ¬ ∃ b : ℤ, 6 * (1135 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1135 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨1, 13591, by norm_num, by norm_num⟩
private theorem exists_1136 (_ : ¬ ∃ b : ℤ, 6 * (1136 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1136 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨0, 13633, by norm_num, by norm_num⟩
private theorem exists_1137 (_ : ¬ ∃ b : ℤ, 6 * (1137 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1137 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨-2, 13597, by norm_num, by norm_num⟩
private theorem exists_1138 (_ : ¬ ∃ b : ℤ, 6 * (1138 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1138 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨1, 13627, by norm_num, by norm_num⟩
private theorem exists_1139 (_ : ¬ ∃ b : ℤ, 6 * (1139 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1139 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨0, 13669, by norm_num, by norm_num⟩
private theorem exists_1140 (_ : ¬ ∃ b : ℤ, 6 * (1140 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1140 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨0, 13681, by norm_num, by norm_num⟩
private theorem exists_1141 (_ : ¬ ∃ b : ℤ, 6 * (1141 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1141 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨0, 13693, by norm_num, by norm_num⟩
private theorem exists_1142 (_ : ¬ ∃ b : ℤ, 6 * (1142 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1142 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨7, 12739, by norm_num, by norm_num⟩
private theorem exists_1143 (_ : ¬ ∃ b : ℤ, 6 * (1143 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1143 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨1, 13687, by norm_num, by norm_num⟩
private theorem exists_1144 (_ : ¬ ∃ b : ℤ, 6 * (1144 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1144 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨0, 13729, by norm_num, by norm_num⟩
private theorem exists_1145 (_ : ¬ ∃ b : ℤ, 6 * (1145 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1145 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨1, 13711, by norm_num, by norm_num⟩
private theorem exists_1146 (_ : ¬ ∃ b : ℤ, 6 * (1146 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1146 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨1, 13723, by norm_num, by norm_num⟩
private theorem exists_1147 (_ : ¬ ∃ b : ℤ, 6 * (1147 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1147 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨-1, 13759, by norm_num, by norm_num⟩
private theorem exists_1148 (_ : ¬ ∃ b : ℤ, 6 * (1148 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1148 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨2, 13681, by norm_num, by norm_num⟩
private theorem exists_1149 (_ : ¬ ∃ b : ℤ, 6 * (1149 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1149 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨0, 13789, by norm_num, by norm_num⟩
private theorem exists_1150 (_ : ¬ ∃ b : ℤ, 6 * (1150 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1150 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨5, 13291, by norm_num, by norm_num⟩
private theorem exists_1151 (_ : ¬ ∃ b : ℤ, 6 * (1151 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1151 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨-1, 13807, by norm_num, by norm_num⟩
private theorem exists_1152 (_ : ¬ ∃ b : ℤ, 6 * (1152 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1152 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨2, 13729, by norm_num, by norm_num⟩
private theorem exists_1153 (_ : ¬ ∃ b : ℤ, 6 * (1153 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1153 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨1, 13807, by norm_num, by norm_num⟩
private theorem exists_1154 (_ : ¬ ∃ b : ℤ, 6 * (1154 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1154 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨-3, 13723, by norm_num, by norm_num⟩
private theorem exists_1155 (_ : ¬ ∃ b : ℤ, 6 * (1155 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1155 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨1, 13831, by norm_num, by norm_num⟩
private theorem exists_1156 (_ : ¬ ∃ b : ℤ, 6 * (1156 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1156 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨0, 13873, by norm_num, by norm_num⟩
private theorem exists_1157 (_ : ¬ ∃ b : ℤ, 6 * (1157 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1157 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨-1, 13879, by norm_num, by norm_num⟩
private theorem exists_1158 (_ : ¬ ∃ b : ℤ, 6 * (1158 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1158 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨6, 13177, by norm_num, by norm_num⟩
private theorem exists_1159 (_ : ¬ ∃ b : ℤ, 6 * (1159 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1159 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨1, 13879, by norm_num, by norm_num⟩
private theorem exists_1160 (_ : ¬ ∃ b : ℤ, 6 * (1160 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1160 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨0, 13921, by norm_num, by norm_num⟩
private theorem exists_1161 (_ : ¬ ∃ b : ℤ, 6 * (1161 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1161 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨0, 13933, by norm_num, by norm_num⟩
private theorem exists_1162 (_ : ¬ ∃ b : ℤ, 6 * (1162 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1162 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨7, 12979, by norm_num, by norm_num⟩
private theorem exists_1163 (_ : ¬ ∃ b : ℤ, 6 * (1163 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1163 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨3, 13759, by norm_num, by norm_num⟩
private theorem exists_1164 (_ : ¬ ∃ b : ℤ, 6 * (1164 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1164 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨-1, 13963, by norm_num, by norm_num⟩
private theorem exists_1165 (_ : ¬ ∃ b : ℤ, 6 * (1165 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1165 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨-2, 13933, by norm_num, by norm_num⟩
private theorem exists_1166 (_ : ¬ ∃ b : ℤ, 6 * (1166 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1166 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨1, 13963, by norm_num, by norm_num⟩
private theorem exists_1167 (_ : ¬ ∃ b : ℤ, 6 * (1167 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1167 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨-1, 13999, by norm_num, by norm_num⟩
private theorem exists_1168 (_ : ¬ ∃ b : ℤ, 6 * (1168 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1168 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨-1, 14011, by norm_num, by norm_num⟩
private theorem exists_1169 (_ : ¬ ∃ b : ℤ, 6 * (1169 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1169 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨0, 14029, by norm_num, by norm_num⟩
private theorem exists_1170 (_ : ¬ ∃ b : ℤ, 6 * (1170 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1170 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨1, 14011, by norm_num, by norm_num⟩
private theorem exists_1171 (_ : ¬ ∃ b : ℤ, 6 * (1171 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1171 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨-6, 13477, by norm_num, by norm_num⟩
private theorem exists_1172 (_ : ¬ ∃ b : ℤ, 6 * (1172 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1172 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨4, 13729, by norm_num, by norm_num⟩
private theorem exists_1173 (_ : ¬ ∃ b : ℤ, 6 * (1173 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1173 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨-1, 14071, by norm_num, by norm_num⟩
private theorem exists_1174 (_ : ¬ ∃ b : ℤ, 6 * (1174 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1174 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨-1, 14083, by norm_num, by norm_num⟩
private theorem exists_1175 (_ : ¬ ∃ b : ℤ, 6 * (1175 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1175 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨1, 14071, by norm_num, by norm_num⟩
private theorem exists_1176 (hnsq : ¬ ∃ b : ℤ, 6 * (1176 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1176 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  absurd ⟨84, by norm_num⟩ hnsq
private theorem exists_1177 (_ : ¬ ∃ b : ℤ, 6 * (1177 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1177 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨2, 14029, by norm_num, by norm_num⟩
private theorem exists_1178 (_ : ¬ ∃ b : ℤ, 6 * (1178 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1178 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨1, 14107, by norm_num, by norm_num⟩
private theorem exists_1179 (_ : ¬ ∃ b : ℤ, 6 * (1179 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1179 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨0, 14149, by norm_num, by norm_num⟩
private theorem exists_1180 (_ : ¬ ∃ b : ℤ, 6 * (1180 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1180 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨3, 13963, by norm_num, by norm_num⟩
private theorem exists_1181 (_ : ¬ ∃ b : ℤ, 6 * (1181 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1181 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨0, 14173, by norm_num, by norm_num⟩
private theorem exists_1182 (_ : ¬ ∃ b : ℤ, 6 * (1182 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1182 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨7, 13219, by norm_num, by norm_num⟩
private theorem exists_1183 (_ : ¬ ∃ b : ℤ, 6 * (1183 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1183 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨0, 14197, by norm_num, by norm_num⟩
private theorem exists_1184 (_ : ¬ ∃ b : ℤ, 6 * (1184 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1184 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨3, 14011, by norm_num, by norm_num⟩
private theorem exists_1185 (_ : ¬ ∃ b : ℤ, 6 * (1185 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1185 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨0, 14221, by norm_num, by norm_num⟩
private theorem exists_1186 (_ : ¬ ∃ b : ℤ, 6 * (1186 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1186 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨-3, 14107, by norm_num, by norm_num⟩
private theorem exists_1187 (_ : ¬ ∃ b : ℤ, 6 * (1187 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1187 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨2, 14149, by norm_num, by norm_num⟩
private theorem exists_1188 (_ : ¬ ∃ b : ℤ, 6 * (1188 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1188 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨-1, 14251, by norm_num, by norm_num⟩
private theorem exists_1189 (_ : ¬ ∃ b : ℤ, 6 * (1189 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1189 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨2, 14173, by norm_num, by norm_num⟩
private theorem exists_1190 (_ : ¬ ∃ b : ℤ, 6 * (1190 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1190 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨0, 14281, by norm_num, by norm_num⟩
private theorem exists_1191 (_ : ¬ ∃ b : ℤ, 6 * (1191 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1191 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨0, 14293, by norm_num, by norm_num⟩
private theorem exists_1192 (_ : ¬ ∃ b : ℤ, 6 * (1192 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1192 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨3, 14107, by norm_num, by norm_num⟩
private theorem exists_1193 (_ : ¬ ∃ b : ℤ, 6 * (1193 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1193 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨2, 14221, by norm_num, by norm_num⟩
private theorem exists_1194 (_ : ¬ ∃ b : ℤ, 6 * (1194 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1194 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨-1, 14323, by norm_num, by norm_num⟩
private theorem exists_1195 (_ : ¬ ∃ b : ℤ, 6 * (1195 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1195 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨0, 14341, by norm_num, by norm_num⟩
private theorem exists_1196 (_ : ¬ ∃ b : ℤ, 6 * (1196 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1196 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨1, 14323, by norm_num, by norm_num⟩
private theorem exists_1197 (_ : ¬ ∃ b : ℤ, 6 * (1197 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1197 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨4, 14029, by norm_num, by norm_num⟩
private theorem exists_1198 (_ : ¬ ∃ b : ℤ, 6 * (1198 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1198 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨1, 14347, by norm_num, by norm_num⟩
private theorem exists_1199 (_ : ¬ ∃ b : ℤ, 6 * (1199 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1199 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨0, 14389, by norm_num, by norm_num⟩
private theorem exists_1200 (_ : ¬ ∃ b : ℤ, 6 * (1200 : ℤ) = b ^ 2) : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (1200 : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 :=
  ⟨0, 14401, by norm_num, by norm_num⟩
private theorem exists_block_1001_1020 (k : ℕ) (hlo : 1001 ≤ k) (hhi : k ≤ 1020) (hnsq : ¬ ∃ b : ℤ, 6 * (k : ℤ) = b ^ 2) :
    ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (k : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 := by
  interval_cases k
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
  · exact exists_1020 hnsq
private theorem exists_block_1021_1040 (k : ℕ) (hlo : 1021 ≤ k) (hhi : k ≤ 1040) (hnsq : ¬ ∃ b : ℤ, 6 * (k : ℤ) = b ^ 2) :
    ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (k : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 := by
  interval_cases k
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
  · exact exists_1040 hnsq
private theorem exists_block_1041_1060 (k : ℕ) (hlo : 1041 ≤ k) (hhi : k ≤ 1060) (hnsq : ¬ ∃ b : ℤ, 6 * (k : ℤ) = b ^ 2) :
    ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (k : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 := by
  interval_cases k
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
  · exact exists_1060 hnsq
private theorem exists_block_1061_1080 (k : ℕ) (hlo : 1061 ≤ k) (hhi : k ≤ 1080) (hnsq : ¬ ∃ b : ℤ, 6 * (k : ℤ) = b ^ 2) :
    ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (k : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 := by
  interval_cases k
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
  · exact exists_1080 hnsq
private theorem exists_block_1081_1100 (k : ℕ) (hlo : 1081 ≤ k) (hhi : k ≤ 1100) (hnsq : ¬ ∃ b : ℤ, 6 * (k : ℤ) = b ^ 2) :
    ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (k : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 := by
  interval_cases k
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
  · exact exists_1100 hnsq
private theorem exists_block_1101_1120 (k : ℕ) (hlo : 1101 ≤ k) (hhi : k ≤ 1120) (hnsq : ¬ ∃ b : ℤ, 6 * (k : ℤ) = b ^ 2) :
    ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (k : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 := by
  interval_cases k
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
  · exact exists_1120 hnsq
private theorem exists_block_1121_1140 (k : ℕ) (hlo : 1121 ≤ k) (hhi : k ≤ 1140) (hnsq : ¬ ∃ b : ℤ, 6 * (k : ℤ) = b ^ 2) :
    ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (k : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 := by
  interval_cases k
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
  · exact exists_1140 hnsq
private theorem exists_block_1141_1160 (k : ℕ) (hlo : 1141 ≤ k) (hhi : k ≤ 1160) (hnsq : ¬ ∃ b : ℤ, 6 * (k : ℤ) = b ^ 2) :
    ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (k : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 := by
  interval_cases k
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
  · exact exists_1160 hnsq
private theorem exists_block_1161_1180 (k : ℕ) (hlo : 1161 ≤ k) (hhi : k ≤ 1180) (hnsq : ¬ ∃ b : ℤ, 6 * (k : ℤ) = b ^ 2) :
    ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (k : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 := by
  interval_cases k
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
  · exact exists_1180 hnsq
private theorem exists_block_1181_1200 (k : ℕ) (hlo : 1181 ≤ k) (hhi : k ≤ 1200) (hnsq : ¬ ∃ b : ℤ, 6 * (k : ℤ) = b ^ 2) :
    ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (k : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 := by
  interval_cases k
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
  · exact exists_1200 hnsq

private theorem exists_of_range (k : ℕ) (hn : 1000 < k) (hN : k ≤ 1200) (hnsq : ¬ ∃ b : ℤ, 6 * (k : ℤ) = b ^ 2) :
    ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (k : ℤ) + 3 - 2 * (3 * t + 1) ^ 2 := by
  rcases Nat.lt_or_ge k 1021 with h1021 | h1021
  · exact exists_block_1001_1020 k (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h1021) hnsq
  rcases Nat.lt_or_ge k 1041 with h1041 | h1041
  · exact exists_block_1021_1040 k h1021 (Nat.lt_succ_iff.mp h1041) hnsq
  rcases Nat.lt_or_ge k 1061 with h1061 | h1061
  · exact exists_block_1041_1060 k h1041 (Nat.lt_succ_iff.mp h1061) hnsq
  rcases Nat.lt_or_ge k 1081 with h1081 | h1081
  · exact exists_block_1061_1080 k h1061 (Nat.lt_succ_iff.mp h1081) hnsq
  rcases Nat.lt_or_ge k 1101 with h1101 | h1101
  · exact exists_block_1081_1100 k h1081 (Nat.lt_succ_iff.mp h1101) hnsq
  rcases Nat.lt_or_ge k 1121 with h1121 | h1121
  · exact exists_block_1101_1120 k h1101 (Nat.lt_succ_iff.mp h1121) hnsq
  rcases Nat.lt_or_ge k 1141 with h1141 | h1141
  · exact exists_block_1121_1140 k h1121 (Nat.lt_succ_iff.mp h1141) hnsq
  rcases Nat.lt_or_ge k 1161 with h1161 | h1161
  · exact exists_block_1141_1160 k h1141 (Nat.lt_succ_iff.mp h1161) hnsq
  rcases Nat.lt_or_ge k 1181 with h1181 | h1181
  · exact exists_block_1161_1180 k h1161 (Nat.lt_succ_iff.mp h1181) hnsq
  exact exists_block_1181_1200 k h1181 hN hnsq

def H1 : Prop :=
  ∀ k : ℕ, 1000 < k → k ≤ 1200 → (¬ ∃ b : ℤ, 6 * (k : ℤ) = b ^ 2) → ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (k : ℤ) + 3 - 2 * (3 * t + 1) ^ 2

def H2 : Prop :=
  ∀ k : ℕ, 1200 < k → (¬ ∃ b : ℤ, 6 * (k : ℤ) = b ^ 2) → ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (k : ℤ) + 3 - 2 * (3 * t + 1) ^ 2

theorem H1_holds : H1 := by
  intro k hk hN hnsq
  exact exists_of_range k hk hN hnsq

theorem main : H1 → H2 → OMA.R_mse_2751545_R1_H2_R1.H1 := by
  intro h1 h2 k hk hnsq
  rcases Nat.lt_or_ge 1200 k with h | h
  · exact h2 k h hnsq
  · exact h1 k hk h hnsq

end OMA.R_mse_2751545_R1_H2_R1_H1_R1
