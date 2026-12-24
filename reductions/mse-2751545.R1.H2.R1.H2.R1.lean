import OMAReductions.R_mse_2751545_R1_H2_R1
import Mathlib

/-
  Every k with 1000 ≤ k ≤ 1149 has an integer t with 12k + 7 - 18t^2 or 12k + 7 - 2(3t+1)^2 prime.
  The leftover is every k > 1149.
-/

namespace OMA.R_mse_2751545_R1_H2_R1_H2_R1

private theorem exists_1000 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1000 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1000 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨0, 12007, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1001 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1001 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1001 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨1, 11987, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_1002 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1002 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1002 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨2, 11959, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1003 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1003 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1003 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨0, 12043, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1004 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1004 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1004 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨1, 12037, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1005 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1005 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1005 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨1, 12049, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1006 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1006 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1006 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨2, 12007, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1007 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1007 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1007 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨1, 12073, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1008 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1008 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1008 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨0, 12101, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_1009 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1009 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1009 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨0, 12113, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_1010 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1010 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1010 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨1, 12109, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1011 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1011 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1011 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨1, 12107, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_1012 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1012 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1012 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨0, 12149, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_1013 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1013 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1013 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨0, 12163, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1014 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1014 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1014 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨1, 12157, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1015 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1015 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1015 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨3, 11987, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_1016 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1016 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1016 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨0, 12197, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_1017 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1017 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1017 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨0, 12211, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1018 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1018 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1018 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨8, 11071, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1019 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1019 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1019 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨1, 12203, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_1020 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1020 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1020 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨2, 12149, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_1021 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1021 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1021 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨1, 12241, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1022 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1022 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1022 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨0, 12269, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_1023 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1023 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1023 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨0, 12281, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_1024 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1024 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1024 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨1, 12277, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1025 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1025 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1025 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨1, 12289, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1026 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1026 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1026 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨1, 12301, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1027 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1027 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1027 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨0, 12329, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_1028 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1028 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1028 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨0, 12343, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1029 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1029 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1029 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨1, 12323, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_1030 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1030 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1030 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨2, 12269, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_1031 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1031 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1031 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨0, 12379, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1032 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1032 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1032 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨0, 12391, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1033 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1033 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1033 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨0, 12401, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_1034 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1034 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1034 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨0, 12413, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_1035 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1035 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1035 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨1, 12409, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1036 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1036 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1036 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨0, 12437, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_1037 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1037 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1037 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨0, 12451, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1038 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1038 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1038 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨2, 12391, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1039 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1039 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1039 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨0, 12473, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_1040 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1040 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1040 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨0, 12487, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1041 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1041 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1041 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨0, 12497, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_1042 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1042 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1042 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨0, 12511, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1043 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1043 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1043 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨1, 12491, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_1044 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1044 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1044 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨1, 12517, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1045 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1045 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1045 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨0, 12547, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1046 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1046 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1046 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨1, 12541, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1047 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1047 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1047 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨0, 12569, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_1048 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1048 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1048 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨0, 12583, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1049 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1049 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1049 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨1, 12577, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1050 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1050 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1050 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨1, 12589, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1051 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1051 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1051 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨0, 12619, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1052 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1052 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1052 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨1, 12613, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1053 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1053 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1053 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨0, 12641, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_1054 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1054 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1054 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨0, 12653, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_1055 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1055 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1055 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨2, 12569, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_1056 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1056 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1056 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨1, 12647, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_1057 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1057 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1057 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨0, 12689, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_1058 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1058 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1058 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨0, 12703, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1059 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1059 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1059 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨0, 12713, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_1060 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1060 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1060 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨3, 12527, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_1061 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1061 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1061 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨0, 12739, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1062 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1062 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1062 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨2, 12653, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_1063 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1063 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1063 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨0, 12763, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1064 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1064 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1064 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨1, 12757, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1065 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1065 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1065 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨2, 12689, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_1066 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1066 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1066 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨0, 12799, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1067 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1067 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1067 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨0, 12809, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_1068 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1068 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1068 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨0, 12823, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1069 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1069 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1069 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨2, 12763, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1070 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1070 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1070 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨1, 12829, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1071 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1071 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1071 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨1, 12841, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1072 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1072 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1072 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨1, 12853, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1073 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1073 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1073 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨3, 12721, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1074 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1074 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1074 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨0, 12893, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_1075 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1075 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1075 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨0, 12907, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1076 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1076 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1076 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨0, 12919, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1077 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1077 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1077 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨1, 12899, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_1078 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1078 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1078 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨0, 12941, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_1079 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1079 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1079 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨0, 12953, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_1080 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1080 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1080 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨0, 12967, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1081 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1081 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1081 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨0, 12979, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1082 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1082 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1082 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨1, 12973, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1083 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1083 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1083 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨0, 13003, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1084 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1084 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1084 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨1, 12983, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_1085 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1085 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1085 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨1, 13009, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1086 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1086 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1086 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨0, 13037, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_1087 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1087 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1087 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨0, 13049, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_1088 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1088 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1088 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨0, 13063, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1089 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1089 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1089 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨1, 13043, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_1090 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1090 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1090 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨4, 12799, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1091 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1091 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1091 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨0, 13099, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1092 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1092 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1092 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨0, 13109, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_1093 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1093 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1093 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨0, 13121, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_1094 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1094 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1094 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨1, 13103, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_1095 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1095 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1095 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨0, 13147, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1096 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1096 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1096 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨0, 13159, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1097 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1097 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1097 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨0, 13171, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1098 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1098 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1098 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨0, 13183, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1099 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1099 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1099 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨1, 13177, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1100 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1100 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1100 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨2, 13109, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_1101 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1101 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1101 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨0, 13219, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1102 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1102 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1102 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨0, 13229, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_1103 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1103 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1103 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨0, 13241, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_1104 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1104 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1104 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨2, 13183, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1105 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1105 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1105 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨0, 13267, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1106 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1106 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1106 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨4, 12941, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_1107 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1107 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1107 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨0, 13291, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1108 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1108 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1108 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨3, 13103, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_1109 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1109 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1109 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨0, 13313, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_1110 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1110 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1110 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨0, 13327, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1111 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1111 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1111 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨0, 13339, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1112 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1112 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1112 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨3, 13151, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_1113 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1113 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1113 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨1, 13331, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_1114 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1114 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1114 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨4, 13037, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_1115 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1115 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1115 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨3, 13187, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_1116 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1116 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1116 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨0, 13399, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1117 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1117 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1117 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨0, 13411, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1118 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1118 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1118 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨0, 13421, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_1119 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1119 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1119 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨1, 13417, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1120 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1120 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1120 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨4, 13159, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1121 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1121 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1121 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨0, 13457, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_1122 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1122 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1122 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨0, 13469, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_1123 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1123 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1123 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨1, 13451, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_1124 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1124 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1124 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨1, 13477, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1125 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1125 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1125 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨4, 13219, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1126 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1126 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1126 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨1, 13487, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_1127 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1127 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1127 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨1, 13513, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1128 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1128 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1128 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨3, 13381, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1129 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1129 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1129 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨0, 13553, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_1130 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1130 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1130 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨0, 13567, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1131 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1131 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1131 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨0, 13577, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_1132 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1132 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1132 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨0, 13591, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1133 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1133 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1133 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨3, 13441, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1134 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1134 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1134 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨0, 13613, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_1135 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1135 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1135 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨0, 13627, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1136 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1136 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1136 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨2, 13567, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1137 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1137 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1137 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨0, 13649, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_1138 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1138 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1138 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨2, 13591, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1139 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1139 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1139 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨2, 13577, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_1140 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1140 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1140 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨0, 13687, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1141 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1141 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1141 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨0, 13697, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_1142 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1142 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1142 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨0, 13711, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1143 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1143 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1143 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨0, 13723, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1144 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1144 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1144 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨4, 13397, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_1145 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1145 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1145 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨1, 13729, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1146 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1146 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1146 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨0, 13759, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1147 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1147 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1147 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨5, 13259, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_1148 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1148 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1148 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨0, 13781, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_1149 : ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (1149 : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (1149 : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) :=
  ⟨1, 13763, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_block_1000_1019 (k : ℕ) (hlo : 1000 ≤ k) (hhi : k ≤ 1019) :
    ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (k : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (k : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) := by
  interval_cases k
  · exact exists_1000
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
private theorem exists_block_1020_1039 (k : ℕ) (hlo : 1020 ≤ k) (hhi : k ≤ 1039) :
    ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (k : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (k : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) := by
  interval_cases k
  · exact exists_1020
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
private theorem exists_block_1040_1059 (k : ℕ) (hlo : 1040 ≤ k) (hhi : k ≤ 1059) :
    ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (k : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (k : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) := by
  interval_cases k
  · exact exists_1040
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
private theorem exists_block_1060_1079 (k : ℕ) (hlo : 1060 ≤ k) (hhi : k ≤ 1079) :
    ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (k : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (k : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) := by
  interval_cases k
  · exact exists_1060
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
private theorem exists_block_1080_1099 (k : ℕ) (hlo : 1080 ≤ k) (hhi : k ≤ 1099) :
    ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (k : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (k : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) := by
  interval_cases k
  · exact exists_1080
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
private theorem exists_block_1100_1119 (k : ℕ) (hlo : 1100 ≤ k) (hhi : k ≤ 1119) :
    ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (k : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (k : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) := by
  interval_cases k
  · exact exists_1100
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
private theorem exists_block_1120_1139 (k : ℕ) (hlo : 1120 ≤ k) (hhi : k ≤ 1139) :
    ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (k : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (k : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) := by
  interval_cases k
  · exact exists_1120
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
private theorem exists_block_1140_1149 (k : ℕ) (hlo : 1140 ≤ k) (hhi : k ≤ 1149) :
    ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (k : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (k : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) := by
  interval_cases k
  · exact exists_1140
  · exact exists_1141
  · exact exists_1142
  · exact exists_1143
  · exact exists_1144
  · exact exists_1145
  · exact exists_1146
  · exact exists_1147
  · exact exists_1148
  · exact exists_1149

private theorem exists_of_range (k : ℕ) (hn : 999 < k) (hN : k ≤ 1149) :
    ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (k : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (k : ℤ) + 7 - 2 * (3 * t + 1) ^ 2) := by
  rcases Nat.lt_or_ge k 1020 with h1020 | h1020
  · exact exists_block_1000_1019 k (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h1020)
  rcases Nat.lt_or_ge k 1040 with h1040 | h1040
  · exact exists_block_1020_1039 k h1020 (Nat.lt_succ_iff.mp h1040)
  rcases Nat.lt_or_ge k 1060 with h1060 | h1060
  · exact exists_block_1040_1059 k h1040 (Nat.lt_succ_iff.mp h1060)
  rcases Nat.lt_or_ge k 1080 with h1080 | h1080
  · exact exists_block_1060_1079 k h1060 (Nat.lt_succ_iff.mp h1080)
  rcases Nat.lt_or_ge k 1100 with h1100 | h1100
  · exact exists_block_1080_1099 k h1080 (Nat.lt_succ_iff.mp h1100)
  rcases Nat.lt_or_ge k 1120 with h1120 | h1120
  · exact exists_block_1100_1119 k h1100 (Nat.lt_succ_iff.mp h1120)
  rcases Nat.lt_or_ge k 1140 with h1140 | h1140
  · exact exists_block_1120_1139 k h1120 (Nat.lt_succ_iff.mp h1140)
  exact exists_block_1140_1149 k h1140 hN

def H1 : Prop :=
  ∀ k : ℕ, 1000 ≤ k → k ≤ 1149 → ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (k : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (k : ℤ) + 7 - 2 * (3 * t + 1) ^ 2)

def H2 : Prop :=
  ∀ k : ℕ, 1149 < k → ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (k : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (k : ℤ) + 7 - 2 * (3 * t + 1) ^ 2)

theorem H1_holds : H1 := by
  intro k hn hN
  exact exists_of_range k hn hN

theorem main : H1 → H2 → OMA.R_mse_2751545_R1_H2_R1.H2 := by
  intro h1 h2 k hl
  rcases Nat.lt_or_ge 1149 k with h | h
  · exact h2 k h
  · exact h1 k hl h

end OMA.R_mse_2751545_R1_H2_R1_H2_R1
