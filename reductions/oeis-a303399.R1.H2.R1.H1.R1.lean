import OMAReductions.R_oeis_a303399_R1_H2_R1
import Mathlib

/-
  Every n with 1000 < n ≤ 1150 satisfying the residue and nonsquare side conditions of claim H1 of oeis-a303399.R1.H2.R1, by explicit witnesses.
  The leftover is every such n > 1150.
-/

namespace OMA.R_oeis_a303399_R1_H2_R1_H1_R1

private theorem exists_1001 (hp1 : (1001 % 5 = 0 ∨ 1001 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1001 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1001 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact hp1.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
private theorem exists_1002 (hp1 : (1002 % 5 = 0 ∨ 1002 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1002 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1002 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact absurd ⟨40, 49, by norm_num⟩ hp2
private theorem exists_1003 (hp1 : (1003 % 5 = 0 ∨ 1003 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1003 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1003 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact hp1.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
private theorem exists_1004 (hp1 : (1004 % 5 = 0 ∨ 1004 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1004 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1004 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact hp1.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
private theorem exists_1005 (hp1 : (1005 % 5 = 0 ∨ 1005 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1005 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1005 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact absurd ⟨13, 62, by norm_num⟩ hp2
private theorem exists_1006 (hp1 : (1006 % 5 = 0 ∨ 1006 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1006 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1006 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact hp1.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
private theorem exists_1007 (hp1 : (1007 % 5 = 0 ∨ 1007 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1007 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1007 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact absurd ⟨39, 50, by norm_num⟩ hp2
private theorem exists_1008 (hp1 : (1008 % 5 = 0 ∨ 1008 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1008 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1008 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact hp1.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
private theorem exists_1009 (hp1 : (1009 % 5 = 0 ∨ 1009 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1009 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1009 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact hp1.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
private theorem exists_1010 (hp1 : (1010 % 5 = 0 ∨ 1010 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1010 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1010 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact absurd ⟨8, 63, by norm_num⟩ hp2
private theorem exists_1011 (hp1 : (1011 % 5 = 0 ∨ 1011 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1011 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1011 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact hp1.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
private theorem exists_1012 (hp1 : (1012 % 5 = 0 ∨ 1012 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1012 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1012 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact absurd ⟨21, 60, by norm_num⟩ hp2
private theorem exists_1013 (hp1 : (1013 % 5 = 0 ∨ 1013 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1013 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1013 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact hp1.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
private theorem exists_1014 (hp1 : (1014 % 5 = 0 ∨ 1014 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1014 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1014 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact hp1.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
private theorem exists_1015 (hp1 : (1015 % 5 = 0 ∨ 1015 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1015 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1015 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact ⟨0, 3, 889, 34, 49, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1016 (hp1 : (1016 % 5 = 0 ∨ 1016 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1016 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1016 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact hp1.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
private theorem exists_1017 (hp1 : (1017 % 5 = 0 ∨ 1017 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1017 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1017 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact ⟨0, 1, 1011, 18, 61, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1018 (hp1 : (1018 % 5 = 0 ∨ 1018 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1018 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1018 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact hp1.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
private theorem exists_1019 (hp1 : (1019 % 5 = 0 ∨ 1019 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1019 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1019 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact hp1.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
private theorem exists_1020 (hp1 : (1020 % 5 = 0 ∨ 1020 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1020 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1020 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact absurd ⟨37, 52, by norm_num⟩ hp2
private theorem exists_1021 (hp1 : (1021 % 5 = 0 ∨ 1021 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1021 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1021 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact hp1.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
private theorem exists_1022 (hp1 : (1022 % 5 = 0 ∨ 1022 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1022 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1022 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact ⟨0, 2, 996, 4, 63, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1023 (hp1 : (1023 % 5 = 0 ∨ 1023 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1023 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1023 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact hp1.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
private theorem exists_1024 (hp1 : (1024 % 5 = 0 ∨ 1024 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1024 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1024 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact hp1.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
private theorem exists_1025 (hp1 : (1025 % 5 = 0 ∨ 1025 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1025 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1025 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact absurd ⟨27, 58, by norm_num⟩ hp2
private theorem exists_1026 (hp1 : (1026 % 5 = 0 ∨ 1026 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1026 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1026 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact hp1.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
private theorem exists_1027 (hp1 : (1027 % 5 = 0 ∨ 1027 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1027 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1027 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact ⟨0, 2, 1001, 6, 63, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1028 (hp1 : (1028 % 5 = 0 ∨ 1028 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1028 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1028 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact hp1.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
private theorem exists_1029 (hp1 : (1029 % 5 = 0 ∨ 1029 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1029 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1029 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact hp1.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
private theorem exists_1030 (hp1 : (1030 % 5 = 0 ∨ 1030 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1030 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1030 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact absurd ⟨12, 63, by norm_num⟩ hp2
private theorem exists_1031 (hp1 : (1031 % 5 = 0 ∨ 1031 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1031 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1031 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact hp1.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
private theorem exists_1032 (hp1 : (1032 % 5 = 0 ∨ 1032 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1032 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1032 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact absurd ⟨5, 64, by norm_num⟩ hp2
private theorem exists_1033 (hp1 : (1033 % 5 = 0 ∨ 1033 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1033 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1033 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact hp1.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
private theorem exists_1034 (hp1 : (1034 % 5 = 0 ∨ 1034 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1034 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1034 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact hp1.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
private theorem exists_1035 (hp1 : (1035 % 5 = 0 ∨ 1035 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1035 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1035 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact absurd ⟨17, 62, by norm_num⟩ hp2
private theorem exists_1036 (hp1 : (1036 % 5 = 0 ∨ 1036 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1036 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1036 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact hp1.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
private theorem exists_1037 (hp1 : (1037 % 5 = 0 ∨ 1037 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1037 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1037 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact absurd ⟨35, 54, by norm_num⟩ hp2
private theorem exists_1038 (hp1 : (1038 % 5 = 0 ∨ 1038 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1038 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1038 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact hp1.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
private theorem exists_1039 (hp1 : (1039 % 5 = 0 ∨ 1039 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1039 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1039 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact hp1.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
private theorem exists_1040 (hp1 : (1040 % 5 = 0 ∨ 1040 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1040 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1040 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact absurd ⟨43, 48, by norm_num⟩ hp2
private theorem exists_1041 (hp1 : (1041 % 5 = 0 ∨ 1041 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1041 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1041 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact hp1.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
private theorem exists_1042 (hp1 : (1042 % 5 = 0 ∨ 1042 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1042 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1042 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact ⟨0, 1, 1036, 7, 64, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1043 (hp1 : (1043 % 5 = 0 ∨ 1043 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1043 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1043 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact hp1.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
private theorem exists_1044 (hp1 : (1044 % 5 = 0 ∨ 1044 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1044 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1044 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact hp1.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
private theorem exists_1045 (hp1 : (1045 % 5 = 0 ∨ 1045 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1045 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1045 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact ⟨0, 1, 1039, 26, 59, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1046 (hp1 : (1046 % 5 = 0 ∨ 1046 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1046 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1046 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact hp1.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
private theorem exists_1047 (hp1 : (1047 % 5 = 0 ∨ 1047 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1047 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1047 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact absurd ⟨34, 55, by norm_num⟩ hp2
private theorem exists_1048 (hp1 : (1048 % 5 = 0 ∨ 1048 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1048 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1048 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact hp1.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
private theorem exists_1049 (hp1 : (1049 % 5 = 0 ∨ 1049 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1049 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1049 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact hp1.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
private theorem exists_1050 (hp1 : (1050 % 5 = 0 ∨ 1050 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1050 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1050 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact ⟨0, 1, 1044, 9, 64, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1051 (hp1 : (1051 % 5 = 0 ∨ 1051 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1051 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1051 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact hp1.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
private theorem exists_1052 (hp1 : (1052 % 5 = 0 ∨ 1052 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1052 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1052 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact absurd ⟨40, 51, by norm_num⟩ hp2
private theorem exists_1053 (hp1 : (1053 % 5 = 0 ∨ 1053 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1053 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1053 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact hp1.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
private theorem exists_1054 (hp1 : (1054 % 5 = 0 ∨ 1054 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1054 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1054 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact hp1.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
private theorem exists_1055 (hp1 : (1055 % 5 = 0 ∨ 1055 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1055 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1055 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact ⟨0, 4, 429, 6, 41, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1056 (hp1 : (1056 % 5 = 0 ∨ 1056 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1056 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1056 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact hp1.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
private theorem exists_1057 (hp1 : (1057 % 5 = 0 ∨ 1057 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1057 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1057 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact ⟨0, 1, 1051, 19, 62, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1058 (hp1 : (1058 % 5 = 0 ∨ 1058 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1058 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1058 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact hp1.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
private theorem exists_1059 (hp1 : (1059 % 5 = 0 ∨ 1059 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1059 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1059 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact hp1.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
private theorem exists_1060 (hp1 : (1060 % 5 = 0 ∨ 1060 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1060 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1060 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact ⟨0, 1, 1054, 11, 64, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1061 (hp1 : (1061 % 5 = 0 ∨ 1061 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1061 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1061 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact hp1.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
private theorem exists_1062 (hp1 : (1062 % 5 = 0 ∨ 1062 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1062 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1062 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact absurd ⟨4, 65, by norm_num⟩ hp2
private theorem exists_1063 (hp1 : (1063 % 5 = 0 ∨ 1063 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1063 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1063 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact hp1.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
private theorem exists_1064 (hp1 : (1064 % 5 = 0 ∨ 1064 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1064 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1064 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact hp1.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
private theorem exists_1065 (hp1 : (1065 % 5 = 0 ∨ 1065 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1065 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1065 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact absurd ⟨38, 53, by norm_num⟩ hp2
private theorem exists_1066 (hp1 : (1066 % 5 = 0 ∨ 1066 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1066 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1066 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact hp1.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
private theorem exists_1067 (hp1 : (1067 % 5 = 0 ∨ 1067 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1067 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1067 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact absurd ⟨6, 65, by norm_num⟩ hp2
private theorem exists_1068 (hp1 : (1068 % 5 = 0 ∨ 1068 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1068 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1068 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact hp1.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
private theorem exists_1069 (hp1 : (1069 % 5 = 0 ∨ 1069 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1069 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1069 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact hp1.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
private theorem exists_1070 (hp1 : (1070 % 5 = 0 ∨ 1070 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1070 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1070 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact absurd ⟨32, 57, by norm_num⟩ hp2
private theorem exists_1071 (hp1 : (1071 % 5 = 0 ∨ 1071 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1071 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1071 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact hp1.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
private theorem exists_1072 (hp1 : (1072 % 5 = 0 ∨ 1072 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1072 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1072 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact ⟨0, 1, 1066, 13, 64, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1073 (hp1 : (1073 % 5 = 0 ∨ 1073 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1073 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1073 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact hp1.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
private theorem exists_1074 (hp1 : (1074 % 5 = 0 ∨ 1074 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1074 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1074 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact hp1.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
private theorem exists_1075 (hp1 : (1075 % 5 = 0 ∨ 1075 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1075 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1075 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact absurd ⟨18, 63, by norm_num⟩ hp2
private theorem exists_1076 (hp1 : (1076 % 5 = 0 ∨ 1076 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1076 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1076 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact hp1.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
private theorem exists_1077 (hp1 : (1077 % 5 = 0 ∨ 1077 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1077 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1077 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact ⟨0, 1, 1071, 21, 62, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1078 (hp1 : (1078 % 5 = 0 ∨ 1078 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1078 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1078 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact hp1.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
private theorem exists_1079 (hp1 : (1079 % 5 = 0 ∨ 1079 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1079 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1079 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact hp1.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
private theorem exists_1080 (hp1 : (1080 % 5 = 0 ∨ 1080 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1080 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1080 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact ⟨0, 1, 1074, 24, 61, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1081 (hp1 : (1081 % 5 = 0 ∨ 1081 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1081 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1081 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact hp1.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
private theorem exists_1082 (hp1 : (1082 % 5 = 0 ∨ 1082 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1082 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1082 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact absurd ⟨15, 64, by norm_num⟩ hp2
private theorem exists_1083 (hp1 : (1083 % 5 = 0 ∨ 1083 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1083 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1083 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact hp1.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
private theorem exists_1084 (hp1 : (1084 % 5 = 0 ∨ 1084 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1084 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1084 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact hp1.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
private theorem exists_1085 (hp1 : (1085 % 5 = 0 ∨ 1085 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1085 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1085 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact ⟨1, 3, 955, 10, 61, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1086 (hp1 : (1086 % 5 = 0 ∨ 1086 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1086 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1086 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact hp1.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
private theorem exists_1087 (hp1 : (1087 % 5 = 0 ∨ 1087 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1087 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1087 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact ⟨0, 1, 1081, 10, 65, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1088 (hp1 : (1088 % 5 = 0 ∨ 1088 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1088 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1088 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact hp1.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
private theorem exists_1089 (hp1 : (1089 % 5 = 0 ∨ 1089 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1089 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1089 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact hp1.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
private theorem exists_1090 (hp1 : (1090 % 5 = 0 ∨ 1090 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1090 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1090 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact ⟨0, 1, 1084, 44, 49, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1091 (hp1 : (1091 % 5 = 0 ∨ 1091 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1091 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1091 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact hp1.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
private theorem exists_1092 (hp1 : (1092 % 5 = 0 ∨ 1092 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1092 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1092 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact absurd ⟨35, 56, by norm_num⟩ hp2
private theorem exists_1093 (hp1 : (1093 % 5 = 0 ∨ 1093 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1093 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1093 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact hp1.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
private theorem exists_1094 (hp1 : (1094 % 5 = 0 ∨ 1094 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1094 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1094 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact hp1.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
private theorem exists_1095 (hp1 : (1095 % 5 = 0 ∨ 1095 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1095 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1095 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact absurd ⟨23, 62, by norm_num⟩ hp2
private theorem exists_1096 (hp1 : (1096 % 5 = 0 ∨ 1096 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1096 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1096 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact hp1.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
private theorem exists_1097 (hp1 : (1097 % 5 = 0 ∨ 1097 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1097 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1097 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact absurd ⟨5, 66, by norm_num⟩ hp2
private theorem exists_1098 (hp1 : (1098 % 5 = 0 ∨ 1098 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1098 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1098 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact hp1.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
private theorem exists_1099 (hp1 : (1099 % 5 = 0 ∨ 1099 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1099 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1099 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact hp1.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
private theorem exists_1100 (hp1 : (1100 % 5 = 0 ∨ 1100 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1100 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1100 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact ⟨0, 2, 1074, 24, 61, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1101 (hp1 : (1101 % 5 = 0 ∨ 1101 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1101 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1101 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact hp1.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
private theorem exists_1102 (hp1 : (1102 % 5 = 0 ∨ 1102 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1102 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1102 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact ⟨0, 1, 1096, 17, 64, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1103 (hp1 : (1103 % 5 = 0 ∨ 1103 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1103 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1103 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact hp1.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
private theorem exists_1104 (hp1 : (1104 % 5 = 0 ∨ 1104 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1104 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1104 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact hp1.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
private theorem exists_1105 (hp1 : (1105 % 5 = 0 ∨ 1105 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1105 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1105 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact ⟨0, 1, 1099, 26, 61, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1106 (hp1 : (1106 % 5 = 0 ∨ 1106 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1106 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1106 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact hp1.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
private theorem exists_1107 (hp1 : (1107 % 5 = 0 ∨ 1107 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1107 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1107 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact absurd ⟨14, 65, by norm_num⟩ hp2
private theorem exists_1108 (hp1 : (1108 % 5 = 0 ∨ 1108 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1108 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1108 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact hp1.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
private theorem exists_1109 (hp1 : (1109 % 5 = 0 ∨ 1109 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1109 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1109 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact hp1.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
private theorem exists_1110 (hp1 : (1110 % 5 = 0 ∨ 1110 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1110 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1110 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact ⟨0, 2, 1084, 44, 49, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1111 (hp1 : (1111 % 5 = 0 ∨ 1111 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1111 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1111 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact hp1.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
private theorem exists_1112 (hp1 : (1112 % 5 = 0 ∨ 1112 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1112 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1112 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact absurd ⟨29, 60, by norm_num⟩ hp2
private theorem exists_1113 (hp1 : (1113 % 5 = 0 ∨ 1113 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1113 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1113 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact hp1.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
private theorem exists_1114 (hp1 : (1114 % 5 = 0 ∨ 1114 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1114 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1114 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact hp1.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
private theorem exists_1115 (hp1 : (1115 % 5 = 0 ∨ 1115 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1115 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1115 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact absurd ⟨22, 63, by norm_num⟩ hp2
private theorem exists_1116 (hp1 : (1116 % 5 = 0 ∨ 1116 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1116 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1116 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact hp1.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
private theorem exists_1117 (hp1 : (1117 % 5 = 0 ∨ 1117 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1117 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1117 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact ⟨0, 2, 1091, 3, 66, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1118 (hp1 : (1118 % 5 = 0 ∨ 1118 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1118 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1118 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact hp1.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
private theorem exists_1119 (hp1 : (1119 % 5 = 0 ∨ 1119 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1119 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1119 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact hp1.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
private theorem exists_1120 (hp1 : (1120 % 5 = 0 ∨ 1120 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1120 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1120 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact ⟨0, 1, 1114, 19, 64, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1121 (hp1 : (1121 % 5 = 0 ∨ 1121 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1121 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1121 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact hp1.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
private theorem exists_1122 (hp1 : (1122 % 5 = 0 ∨ 1122 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1122 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1122 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact absurd ⟨16, 65, by norm_num⟩ hp2
private theorem exists_1123 (hp1 : (1123 % 5 = 0 ∨ 1123 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1123 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1123 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact hp1.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
private theorem exists_1124 (hp1 : (1124 % 5 = 0 ∨ 1124 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1124 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1124 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact hp1.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
private theorem exists_1125 (hp1 : (1125 % 5 = 0 ∨ 1125 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1125 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1125 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact absurd ⟨2, 67, by norm_num⟩ hp2
private theorem exists_1126 (hp1 : (1126 % 5 = 0 ∨ 1126 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1126 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1126 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact hp1.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
private theorem exists_1127 (hp1 : (1127 % 5 = 0 ∨ 1127 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1127 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1127 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact ⟨0, 2, 1101, 7, 66, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1128 (hp1 : (1128 % 5 = 0 ∨ 1128 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1128 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1128 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact hp1.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
private theorem exists_1129 (hp1 : (1129 % 5 = 0 ∨ 1129 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1129 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1129 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact hp1.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
private theorem exists_1130 (hp1 : (1130 % 5 = 0 ∨ 1130 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1130 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1130 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact absurd ⟨47, 48, by norm_num⟩ hp2
private theorem exists_1131 (hp1 : (1131 % 5 = 0 ∨ 1131 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1131 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1131 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact hp1.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
private theorem exists_1132 (hp1 : (1132 % 5 = 0 ∨ 1132 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1132 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1132 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact ⟨0, 1, 1126, 4, 67, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1133 (hp1 : (1133 % 5 = 0 ∨ 1133 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1133 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1133 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact hp1.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
private theorem exists_1134 (hp1 : (1134 % 5 = 0 ∨ 1134 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1134 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1134 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact hp1.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
private theorem exists_1135 (hp1 : (1135 % 5 = 0 ∨ 1135 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1135 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1135 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact ⟨0, 1, 1129, 46, 49, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1136 (hp1 : (1136 % 5 = 0 ∨ 1136 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1136 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1136 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact hp1.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
private theorem exists_1137 (hp1 : (1137 % 5 = 0 ∨ 1137 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1137 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1137 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact ⟨0, 1, 1131, 6, 67, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1138 (hp1 : (1138 % 5 = 0 ∨ 1138 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1138 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1138 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact hp1.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
private theorem exists_1139 (hp1 : (1139 % 5 = 0 ∨ 1139 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1139 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1139 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact hp1.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
private theorem exists_1140 (hp1 : (1140 % 5 = 0 ∨ 1140 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1140 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1140 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact absurd ⟨8, 67, by norm_num⟩ hp2
private theorem exists_1141 (hp1 : (1141 % 5 = 0 ∨ 1141 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1141 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1141 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact hp1.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
private theorem exists_1142 (hp1 : (1142 % 5 = 0 ∨ 1142 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1142 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1142 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact absurd ⟨31, 60, by norm_num⟩ hp2
private theorem exists_1143 (hp1 : (1143 % 5 = 0 ∨ 1143 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1143 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1143 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact hp1.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
private theorem exists_1144 (hp1 : (1144 % 5 = 0 ∨ 1144 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1144 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1144 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact hp1.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
private theorem exists_1145 (hp1 : (1145 % 5 = 0 ∨ 1145 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1145 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1145 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact absurd ⟨27, 62, by norm_num⟩ hp2
private theorem exists_1146 (hp1 : (1146 % 5 = 0 ∨ 1146 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1146 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1146 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact hp1.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
private theorem exists_1147 (hp1 : (1147 % 5 = 0 ∨ 1147 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1147 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1147 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact absurd ⟨15, 66, by norm_num⟩ hp2
private theorem exists_1148 (hp1 : (1148 % 5 = 0 ∨ 1148 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1148 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1148 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact hp1.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
private theorem exists_1149 (hp1 : (1149 % 5 = 0 ∨ 1149 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1149 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1149 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact hp1.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
private theorem exists_1150 (hp1 : (1150 % 5 = 0 ∨ 1150 % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (1150 - 2) + 1 = x * x + y * y)) : ∃ a b t x y : Nat, a ≤ b ∧ 1150 = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y :=
  by exact ⟨0, 3, 1024, 1, 64, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_1001_1020 (n : ℕ) (hlo : 1001 ≤ n) (hhi : n ≤ 1020) (hp1 : (n % 5 = 0 ∨ n % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (n - 2) + 1 = x * x + y * y)) :
    ∃ a b t x y : Nat, a ≤ b ∧ n = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y := by
  interval_cases n
  · exact exists_1001 hp1 hp2
  · exact exists_1002 hp1 hp2
  · exact exists_1003 hp1 hp2
  · exact exists_1004 hp1 hp2
  · exact exists_1005 hp1 hp2
  · exact exists_1006 hp1 hp2
  · exact exists_1007 hp1 hp2
  · exact exists_1008 hp1 hp2
  · exact exists_1009 hp1 hp2
  · exact exists_1010 hp1 hp2
  · exact exists_1011 hp1 hp2
  · exact exists_1012 hp1 hp2
  · exact exists_1013 hp1 hp2
  · exact exists_1014 hp1 hp2
  · exact exists_1015 hp1 hp2
  · exact exists_1016 hp1 hp2
  · exact exists_1017 hp1 hp2
  · exact exists_1018 hp1 hp2
  · exact exists_1019 hp1 hp2
  · exact exists_1020 hp1 hp2
private theorem exists_block_1021_1040 (n : ℕ) (hlo : 1021 ≤ n) (hhi : n ≤ 1040) (hp1 : (n % 5 = 0 ∨ n % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (n - 2) + 1 = x * x + y * y)) :
    ∃ a b t x y : Nat, a ≤ b ∧ n = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y := by
  interval_cases n
  · exact exists_1021 hp1 hp2
  · exact exists_1022 hp1 hp2
  · exact exists_1023 hp1 hp2
  · exact exists_1024 hp1 hp2
  · exact exists_1025 hp1 hp2
  · exact exists_1026 hp1 hp2
  · exact exists_1027 hp1 hp2
  · exact exists_1028 hp1 hp2
  · exact exists_1029 hp1 hp2
  · exact exists_1030 hp1 hp2
  · exact exists_1031 hp1 hp2
  · exact exists_1032 hp1 hp2
  · exact exists_1033 hp1 hp2
  · exact exists_1034 hp1 hp2
  · exact exists_1035 hp1 hp2
  · exact exists_1036 hp1 hp2
  · exact exists_1037 hp1 hp2
  · exact exists_1038 hp1 hp2
  · exact exists_1039 hp1 hp2
  · exact exists_1040 hp1 hp2
private theorem exists_block_1041_1060 (n : ℕ) (hlo : 1041 ≤ n) (hhi : n ≤ 1060) (hp1 : (n % 5 = 0 ∨ n % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (n - 2) + 1 = x * x + y * y)) :
    ∃ a b t x y : Nat, a ≤ b ∧ n = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y := by
  interval_cases n
  · exact exists_1041 hp1 hp2
  · exact exists_1042 hp1 hp2
  · exact exists_1043 hp1 hp2
  · exact exists_1044 hp1 hp2
  · exact exists_1045 hp1 hp2
  · exact exists_1046 hp1 hp2
  · exact exists_1047 hp1 hp2
  · exact exists_1048 hp1 hp2
  · exact exists_1049 hp1 hp2
  · exact exists_1050 hp1 hp2
  · exact exists_1051 hp1 hp2
  · exact exists_1052 hp1 hp2
  · exact exists_1053 hp1 hp2
  · exact exists_1054 hp1 hp2
  · exact exists_1055 hp1 hp2
  · exact exists_1056 hp1 hp2
  · exact exists_1057 hp1 hp2
  · exact exists_1058 hp1 hp2
  · exact exists_1059 hp1 hp2
  · exact exists_1060 hp1 hp2
private theorem exists_block_1061_1080 (n : ℕ) (hlo : 1061 ≤ n) (hhi : n ≤ 1080) (hp1 : (n % 5 = 0 ∨ n % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (n - 2) + 1 = x * x + y * y)) :
    ∃ a b t x y : Nat, a ≤ b ∧ n = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y := by
  interval_cases n
  · exact exists_1061 hp1 hp2
  · exact exists_1062 hp1 hp2
  · exact exists_1063 hp1 hp2
  · exact exists_1064 hp1 hp2
  · exact exists_1065 hp1 hp2
  · exact exists_1066 hp1 hp2
  · exact exists_1067 hp1 hp2
  · exact exists_1068 hp1 hp2
  · exact exists_1069 hp1 hp2
  · exact exists_1070 hp1 hp2
  · exact exists_1071 hp1 hp2
  · exact exists_1072 hp1 hp2
  · exact exists_1073 hp1 hp2
  · exact exists_1074 hp1 hp2
  · exact exists_1075 hp1 hp2
  · exact exists_1076 hp1 hp2
  · exact exists_1077 hp1 hp2
  · exact exists_1078 hp1 hp2
  · exact exists_1079 hp1 hp2
  · exact exists_1080 hp1 hp2
private theorem exists_block_1081_1100 (n : ℕ) (hlo : 1081 ≤ n) (hhi : n ≤ 1100) (hp1 : (n % 5 = 0 ∨ n % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (n - 2) + 1 = x * x + y * y)) :
    ∃ a b t x y : Nat, a ≤ b ∧ n = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y := by
  interval_cases n
  · exact exists_1081 hp1 hp2
  · exact exists_1082 hp1 hp2
  · exact exists_1083 hp1 hp2
  · exact exists_1084 hp1 hp2
  · exact exists_1085 hp1 hp2
  · exact exists_1086 hp1 hp2
  · exact exists_1087 hp1 hp2
  · exact exists_1088 hp1 hp2
  · exact exists_1089 hp1 hp2
  · exact exists_1090 hp1 hp2
  · exact exists_1091 hp1 hp2
  · exact exists_1092 hp1 hp2
  · exact exists_1093 hp1 hp2
  · exact exists_1094 hp1 hp2
  · exact exists_1095 hp1 hp2
  · exact exists_1096 hp1 hp2
  · exact exists_1097 hp1 hp2
  · exact exists_1098 hp1 hp2
  · exact exists_1099 hp1 hp2
  · exact exists_1100 hp1 hp2
private theorem exists_block_1101_1120 (n : ℕ) (hlo : 1101 ≤ n) (hhi : n ≤ 1120) (hp1 : (n % 5 = 0 ∨ n % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (n - 2) + 1 = x * x + y * y)) :
    ∃ a b t x y : Nat, a ≤ b ∧ n = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y := by
  interval_cases n
  · exact exists_1101 hp1 hp2
  · exact exists_1102 hp1 hp2
  · exact exists_1103 hp1 hp2
  · exact exists_1104 hp1 hp2
  · exact exists_1105 hp1 hp2
  · exact exists_1106 hp1 hp2
  · exact exists_1107 hp1 hp2
  · exact exists_1108 hp1 hp2
  · exact exists_1109 hp1 hp2
  · exact exists_1110 hp1 hp2
  · exact exists_1111 hp1 hp2
  · exact exists_1112 hp1 hp2
  · exact exists_1113 hp1 hp2
  · exact exists_1114 hp1 hp2
  · exact exists_1115 hp1 hp2
  · exact exists_1116 hp1 hp2
  · exact exists_1117 hp1 hp2
  · exact exists_1118 hp1 hp2
  · exact exists_1119 hp1 hp2
  · exact exists_1120 hp1 hp2
private theorem exists_block_1121_1140 (n : ℕ) (hlo : 1121 ≤ n) (hhi : n ≤ 1140) (hp1 : (n % 5 = 0 ∨ n % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (n - 2) + 1 = x * x + y * y)) :
    ∃ a b t x y : Nat, a ≤ b ∧ n = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y := by
  interval_cases n
  · exact exists_1121 hp1 hp2
  · exact exists_1122 hp1 hp2
  · exact exists_1123 hp1 hp2
  · exact exists_1124 hp1 hp2
  · exact exists_1125 hp1 hp2
  · exact exists_1126 hp1 hp2
  · exact exists_1127 hp1 hp2
  · exact exists_1128 hp1 hp2
  · exact exists_1129 hp1 hp2
  · exact exists_1130 hp1 hp2
  · exact exists_1131 hp1 hp2
  · exact exists_1132 hp1 hp2
  · exact exists_1133 hp1 hp2
  · exact exists_1134 hp1 hp2
  · exact exists_1135 hp1 hp2
  · exact exists_1136 hp1 hp2
  · exact exists_1137 hp1 hp2
  · exact exists_1138 hp1 hp2
  · exact exists_1139 hp1 hp2
  · exact exists_1140 hp1 hp2
private theorem exists_block_1141_1150 (n : ℕ) (hlo : 1141 ≤ n) (hhi : n ≤ 1150) (hp1 : (n % 5 = 0 ∨ n % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (n - 2) + 1 = x * x + y * y)) :
    ∃ a b t x y : Nat, a ≤ b ∧ n = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y := by
  interval_cases n
  · exact exists_1141 hp1 hp2
  · exact exists_1142 hp1 hp2
  · exact exists_1143 hp1 hp2
  · exact exists_1144 hp1 hp2
  · exact exists_1145 hp1 hp2
  · exact exists_1146 hp1 hp2
  · exact exists_1147 hp1 hp2
  · exact exists_1148 hp1 hp2
  · exact exists_1149 hp1 hp2
  · exact exists_1150 hp1 hp2

private theorem exists_of_range (n : ℕ) (hn : 1000 < n) (hN : n ≤ 1150) (hp1 : (n % 5 = 0 ∨ n % 5 = 2)) (hp2 : (¬ ∃ x y : Nat, 4 * (n - 2) + 1 = x * x + y * y)) :
    ∃ a b t x y : Nat, a ≤ b ∧ n = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y := by
  rcases Nat.lt_or_ge n 1021 with h1021 | h1021
  · exact exists_block_1001_1020 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h1021) hp1 hp2
  rcases Nat.lt_or_ge n 1041 with h1041 | h1041
  · exact exists_block_1021_1040 n h1021 (Nat.lt_succ_iff.mp h1041) hp1 hp2
  rcases Nat.lt_or_ge n 1061 with h1061 | h1061
  · exact exists_block_1041_1060 n h1041 (Nat.lt_succ_iff.mp h1061) hp1 hp2
  rcases Nat.lt_or_ge n 1081 with h1081 | h1081
  · exact exists_block_1061_1080 n h1061 (Nat.lt_succ_iff.mp h1081) hp1 hp2
  rcases Nat.lt_or_ge n 1101 with h1101 | h1101
  · exact exists_block_1081_1100 n h1081 (Nat.lt_succ_iff.mp h1101) hp1 hp2
  rcases Nat.lt_or_ge n 1121 with h1121 | h1121
  · exact exists_block_1101_1120 n h1101 (Nat.lt_succ_iff.mp h1121) hp1 hp2
  rcases Nat.lt_or_ge n 1141 with h1141 | h1141
  · exact exists_block_1121_1140 n h1121 (Nat.lt_succ_iff.mp h1141) hp1 hp2
  exact exists_block_1141_1150 n h1141 hN hp1 hp2

def H1 : Prop :=
  ∀ n : ℕ, 1000 < n → n ≤ 1150 → (n % 5 = 0 ∨ n % 5 = 2) → (¬ ∃ x y : Nat, 4 * (n - 2) + 1 = x * x + y * y) → ∃ a b t x y : Nat, a ≤ b ∧ n = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y

def H2 : Prop :=
  ∀ n : ℕ, 1150 < n → (n % 5 = 0 ∨ n % 5 = 2) → (¬ ∃ x y : Nat, 4 * (n - 2) + 1 = x * x + y * y) → ∃ a b t x y : Nat, a ≤ b ∧ n = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y

theorem H1_holds : H1 := by
  intro n hn hN hp1 hp2
  exact exists_of_range n hn hN hp1 hp2

theorem main : H1 → H2 → OMA.R_oeis_a303399_R1_H2_R1.H1 := by
  intro h1 h2 n hn hp1 hp2
  rcases Nat.lt_or_ge 1150 n with h | h
  · exact h2 n h hp1 hp2
  · exact h1 n hn h hp1 hp2

end OMA.R_oeis_a303399_R1_H2_R1_H1_R1
