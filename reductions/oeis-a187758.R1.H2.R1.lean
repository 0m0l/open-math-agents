import OMAReductions.R_oeis_a187758_R1
import Mathlib

/-
  Every n with 1004 < n ≤ 1154 is x + y with x,y > 0 and 2x-3, 2x+3, 6y+1, 6y+5 all prime.
  The leftover is the same claim for every n > 1154.
-/

namespace OMA.R_oeis_a187758_R1_H2_R1

private theorem exists_1005 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1005 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨4, 1001, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1006 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1006 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨5, 1001, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1007 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1007 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨20, 987, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1008 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1008 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨7, 1001, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1009 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1009 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨8, 1001, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1010 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1010 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨97, 913, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1011 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1011 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨4, 1007, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1012 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1012 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨5, 1007, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1013 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1013 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨50, 963, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1014 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1014 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨7, 1007, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1015 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1015 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨8, 1007, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1016 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1016 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨43, 973, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1017 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1017 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨10, 1007, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1018 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1018 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨17, 1001, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1019 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1019 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨32, 987, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1020 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1020 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨13, 1007, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1021 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1021 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨20, 1001, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1022 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1022 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨35, 987, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1023 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1023 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨22, 1001, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1024 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1024 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨17, 1007, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1025 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1025 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨38, 987, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1026 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1026 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨25, 1001, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1027 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1027 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨20, 1007, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1028 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1028 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨52, 976, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1029 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1029 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨22, 1007, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1030 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1030 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨43, 987, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1031 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1031 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨55, 976, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1032 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1032 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨25, 1007, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1033 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1033 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨32, 1001, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1034 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1034 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨113, 921, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1035 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1035 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨28, 1007, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1036 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1036 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨35, 1001, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1037 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1037 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨4, 1033, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1038 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1038 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨5, 1033, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1039 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1039 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨32, 1007, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1040 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1040 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨4, 1036, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1041 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1041 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨5, 1036, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1042 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1042 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨35, 1007, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1043 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1043 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨7, 1036, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1044 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1044 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨8, 1036, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1045 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1045 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨38, 1007, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1046 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1046 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨10, 1036, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1047 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1047 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨130, 917, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1048 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1048 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨85, 963, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1049 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1049 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨13, 1036, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1050 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1050 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨17, 1033, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1051 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1051 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨50, 1001, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1052 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1052 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨230, 822, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1053 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1053 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨17, 1036, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1054 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1054 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨53, 1001, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1055 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1055 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨22, 1033, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1056 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1056 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨20, 1036, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1057 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1057 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨50, 1007, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1058 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1058 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨22, 1036, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1059 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1059 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨52, 1007, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1060 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1060 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨53, 1007, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1061 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1061 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨25, 1036, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1062 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1062 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨55, 1007, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1063 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1063 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨115, 948, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1064 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1064 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨28, 1036, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1065 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1065 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨32, 1033, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1066 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1066 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨118, 948, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1067 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1067 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨80, 987, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1068 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1068 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨32, 1036, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1069 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1069 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨113, 956, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1070 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1070 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨97, 973, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1071 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1071 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨35, 1036, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1072 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1072 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨85, 987, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1073 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1073 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨97, 976, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1074 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1074 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨38, 1036, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1075 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1075 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨88, 987, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1076 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1076 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨43, 1033, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1077 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1077 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨175, 902, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1078 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1078 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨77, 1001, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1079 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1079 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨43, 1036, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1080 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1080 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨167, 913, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1081 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1081 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨80, 1001, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1082 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1082 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨4, 1078, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1083 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1083 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨5, 1078, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1084 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1084 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨77, 1007, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1085 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1085 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨7, 1078, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1086 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1086 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨8, 1078, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1087 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1087 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨80, 1007, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1088 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1088 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨10, 1078, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1089 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1089 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨53, 1036, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1090 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1090 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨127, 963, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1091 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1091 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨13, 1078, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1092 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1092 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨85, 1007, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1093 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1093 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨130, 963, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1094 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1094 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨118, 976, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1095 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1095 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨4, 1091, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1096 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1096 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨5, 1091, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1097 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1097 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨155, 942, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1098 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1098 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨7, 1091, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1099 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1099 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨8, 1091, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1100 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1100 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨4, 1096, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1101 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1101 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨5, 1096, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1102 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1102 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨115, 987, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1103 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1103 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨7, 1096, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1104 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1104 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨8, 1096, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1105 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1105 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨98, 1007, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1106 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1106 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨10, 1096, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1107 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1107 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨305, 802, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1108 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1108 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨17, 1091, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1109 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1109 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨13, 1096, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1110 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1110 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨32, 1078, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1111 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1111 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨20, 1091, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1112 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1112 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨640, 472, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1113 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1113 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨17, 1096, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1114 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1114 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨113, 1001, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1115 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1115 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨167, 948, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1116 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1116 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨20, 1096, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1117 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1117 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨130, 987, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1118 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1118 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨22, 1096, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1119 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1119 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨28, 1091, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1120 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1120 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨113, 1007, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1121 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1121 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨25, 1096, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1122 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1122 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨115, 1007, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1123 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1123 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨32, 1091, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1124 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1124 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨28, 1096, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1125 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1125 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨118, 1007, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1126 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1126 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨4, 1122, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1127 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1127 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨5, 1122, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1128 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1128 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨32, 1096, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1129 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1129 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨7, 1122, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1130 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1130 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨8, 1122, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1131 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1131 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨35, 1096, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1132 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1132 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨10, 1122, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1133 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1133 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨55, 1078, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1134 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1134 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨38, 1096, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1135 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1135 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨13, 1122, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1136 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1136 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨188, 948, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1137 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1137 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨130, 1007, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1138 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1138 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨137, 1001, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1139 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1139 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨17, 1122, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1140 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1140 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨133, 1007, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1141 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1141 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨4, 1137, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1142 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1142 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨4, 1138, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1143 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1143 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨5, 1138, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1144 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1144 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨7, 1137, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1145 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1145 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨7, 1138, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1146 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1146 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨8, 1138, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1147 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1147 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨10, 1137, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1148 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1148 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨10, 1138, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1149 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1149 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨53, 1096, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1150 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1150 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨13, 1137, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1151 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1151 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨13, 1138, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1152 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1152 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨280, 872, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1153 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1153 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨232, 921, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1154 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1154 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  refine ⟨17, 1137, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem exists_block_1005_1024 (n : ℕ) (hlo : 1005 ≤ n) (hhi : n ≤ 1024) (h4 : 4 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  interval_cases n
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
  · exact exists_1021
  · exact exists_1022
  · exact exists_1023
  · exact exists_1024
private theorem exists_block_1025_1044 (n : ℕ) (hlo : 1025 ≤ n) (hhi : n ≤ 1044) (h4 : 4 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  interval_cases n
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
  · exact exists_1041
  · exact exists_1042
  · exact exists_1043
  · exact exists_1044
private theorem exists_block_1045_1064 (n : ℕ) (hlo : 1045 ≤ n) (hhi : n ≤ 1064) (h4 : 4 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  interval_cases n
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
  · exact exists_1061
  · exact exists_1062
  · exact exists_1063
  · exact exists_1064
private theorem exists_block_1065_1084 (n : ℕ) (hlo : 1065 ≤ n) (hhi : n ≤ 1084) (h4 : 4 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  interval_cases n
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
  · exact exists_1081
  · exact exists_1082
  · exact exists_1083
  · exact exists_1084
private theorem exists_block_1085_1104 (n : ℕ) (hlo : 1085 ≤ n) (hhi : n ≤ 1104) (h4 : 4 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  interval_cases n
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
  · exact exists_1101
  · exact exists_1102
  · exact exists_1103
  · exact exists_1104
private theorem exists_block_1105_1124 (n : ℕ) (hlo : 1105 ≤ n) (hhi : n ≤ 1124) (h4 : 4 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  interval_cases n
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
  · exact exists_1121
  · exact exists_1122
  · exact exists_1123
  · exact exists_1124
private theorem exists_block_1125_1144 (n : ℕ) (hlo : 1125 ≤ n) (hhi : n ≤ 1144) (h4 : 4 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  interval_cases n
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
  · exact exists_1141
  · exact exists_1142
  · exact exists_1143
  · exact exists_1144
private theorem exists_block_1145_1154 (n : ℕ) (hlo : 1145 ≤ n) (hhi : n ≤ 1154) (h4 : 4 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  interval_cases n
  · exact exists_1145
  · exact exists_1146
  · exact exists_1147
  · exact exists_1148
  · exact exists_1149
  · exact exists_1150
  · exact exists_1151
  · exact exists_1152
  · exact exists_1153
  · exact exists_1154

private theorem exists_of_range (n : ℕ) (hn : 1004 < n) (hN : n ≤ 1154) (h4 : 4 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  have hlo : 1005 ≤ n := Nat.succ_le_of_lt hn
  have hhi : n ≤ 1154 := hN
  rcases Nat.lt_or_ge n 1025 with hcut1025 | hcut1025
  · exact exists_block_1005_1024 n hlo (Nat.lt_succ_iff.mp hcut1025) h4
  rcases Nat.lt_or_ge n 1045 with hcut1045 | hcut1045
  · exact exists_block_1025_1044 n hcut1025 (Nat.lt_succ_iff.mp hcut1045) h4
  rcases Nat.lt_or_ge n 1065 with hcut1065 | hcut1065
  · exact exists_block_1045_1064 n hcut1045 (Nat.lt_succ_iff.mp hcut1065) h4
  rcases Nat.lt_or_ge n 1085 with hcut1085 | hcut1085
  · exact exists_block_1065_1084 n hcut1065 (Nat.lt_succ_iff.mp hcut1085) h4
  rcases Nat.lt_or_ge n 1105 with hcut1105 | hcut1105
  · exact exists_block_1085_1104 n hcut1085 (Nat.lt_succ_iff.mp hcut1105) h4
  rcases Nat.lt_or_ge n 1125 with hcut1125 | hcut1125
  · exact exists_block_1105_1124 n hcut1105 (Nat.lt_succ_iff.mp hcut1125) h4
  rcases Nat.lt_or_ge n 1145 with hcut1145 | hcut1145
  · exact exists_block_1125_1144 n hcut1125 (Nat.lt_succ_iff.mp hcut1145) h4
  exact exists_block_1145_1154 n hcut1145 hhi h4

def H1 : Prop :=
  ∀ n : ℕ, 4 < n → 1004 < n → n ≤ 1154 →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧
    (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime

def H2 : Prop :=
  ∀ n : ℕ, 4 < n → 1154 < n →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧
    (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime

theorem H1_holds : H1 := by
  intro n h4 hn hN
  exact exists_of_range n hn hN h4

theorem main : H1 → H2 → OMA.R_oeis_a187758_R1.H2 := by
  intro h1 h2 n h4 hn
  rcases Nat.lt_or_ge 1154 n with h | h
  · exact h2 n h4 h
  · exact h1 n h4 hn h

end OMA.R_oeis_a187758_R1_H2_R1
