import OMAReductions.R_oeis_a237184_R1
import Mathlib

/-
  Every n with 1023 < n ≤ 1173 satisfies the leftover claim H2 of oeis-a237184.R1, by explicit witnesses.
  The leftover is every n > 1173.
-/

namespace OMA.R_oeis_a237184_R1_H2_R1

private theorem exists_1024 (_h23 : 23 < 1024) (_h : 1023 < 1024) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1024 = (1 + 1024 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨41, 983, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1025 (_h23 : 23 < 1025) (_h : 1023 < 1025) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1025 = (1 + 1025 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨17, 991, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1026 (_h23 : 23 < 1026) (_h : 1023 < 1026) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1026 = (1 + 1026 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨7, 1019, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1027 (_h23 : 23 < 1027) (_h : 1023 < 1027) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1027 = (1 + 1027 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨163, 701, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1028 (_h23 : 23 < 1028) (_h : 1023 < 1028) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1028 = (1 + 1028 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨7, 1021, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1029 (_h23 : 23 < 1029) (_h : 1023 < 1029) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1029 = (1 + 1029 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨19, 991, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1030 (_h23 : 23 < 1030) (_h : 1023 < 1030) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1030 = (1 + 1030 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨11, 1019, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1031 (_h23 : 23 < 1031) (_h : 1023 < 1031) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1031 = (1 + 1031 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨89, 853, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1032 (_h23 : 23 < 1032) (_h : 1023 < 1032) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1032 = (1 + 1032 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨11, 1021, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1033 (_h23 : 23 < 1033) (_h : 1023 < 1033) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1033 = (1 + 1033 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨7, 1019, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1034 (_h23 : 23 < 1034) (_h : 1023 < 1034) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1034 = (1 + 1034 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨13, 1021, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1035 (_h23 : 23 < 1035) (_h : 1023 < 1035) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1035 = (1 + 1035 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨7, 1021, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1036 (_h23 : 23 < 1036) (_h : 1023 < 1036) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1036 = (1 + 1036 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨17, 1019, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1037 (_h23 : 23 < 1037) (_h : 1023 < 1037) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1037 = (1 + 1037 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨23, 991, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1038 (_h23 : 23 < 1038) (_h : 1023 < 1038) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1038 = (1 + 1038 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨7, 1031, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1039 (_h23 : 23 < 1039) (_h : 1023 < 1039) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1039 = (1 + 1039 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨181, 677, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1040 (_h23 : 23 < 1040) (_h : 1023 < 1040) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1040 = (1 + 1040 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨7, 1033, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1041 (_h23 : 23 < 1041) (_h : 1023 < 1041) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1041 = (1 + 1041 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨11, 1019, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1042 (_h23 : 23 < 1042) (_h : 1023 < 1042) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1042 = (1 + 1042 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨11, 1031, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1043 (_h23 : 23 < 1043) (_h : 1023 < 1043) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1043 = (1 + 1043 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨11, 1021, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1044 (_h23 : 23 < 1044) (_h : 1023 < 1044) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1044 = (1 + 1044 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨11, 1033, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1045 (_h23 : 23 < 1045) (_h : 1023 < 1045) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1045 = (1 + 1045 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨7, 1031, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1046 (_h23 : 23 < 1046) (_h : 1023 < 1046) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1046 = (1 + 1046 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨13, 1033, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1047 (_h23 : 23 < 1047) (_h : 1023 < 1047) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1047 = (1 + 1047 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨7, 1033, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1048 (_h23 : 23 < 1048) (_h : 1023 < 1048) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1048 = (1 + 1048 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨17, 1031, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1049 (_h23 : 23 < 1049) (_h : 1023 < 1049) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1049 = (1 + 1049 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨29, 991, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1050 (_h23 : 23 < 1050) (_h : 1023 < 1050) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1050 = (1 + 1050 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨17, 1033, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1051 (_h23 : 23 < 1051) (_h : 1023 < 1051) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1051 = (1 + 1051 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨61, 929, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1052 (_h23 : 23 < 1052) (_h : 1023 < 1052) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1052 = (1 + 1052 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨19, 1033, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1053 (_h23 : 23 < 1053) (_h : 1023 < 1053) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1053 = (1 + 1053 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨11, 1031, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1054 (_h23 : 23 < 1054) (_h : 1023 < 1054) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1054 = (1 + 1054 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨23, 1031, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1055 (_h23 : 23 < 1055) (_h : 1023 < 1055) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1055 = (1 + 1055 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨11, 1033, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1056 (_h23 : 23 < 1056) (_h : 1023 < 1056) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1056 = (1 + 1056 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨7, 1049, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1057 (_h23 : 23 < 1057) (_h : 1023 < 1057) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1057 = (1 + 1057 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨13, 1031, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1058 (_h23 : 23 < 1058) (_h : 1023 < 1058) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1058 = (1 + 1058 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨7, 1051, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1059 (_h23 : 23 < 1059) (_h : 1023 < 1059) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1059 = (1 + 1059 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨13, 1033, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1060 (_h23 : 23 < 1060) (_h : 1023 < 1060) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1060 = (1 + 1060 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨11, 1049, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1061 (_h23 : 23 < 1061) (_h : 1023 < 1061) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1061 = (1 + 1061 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨101, 859, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1062 (_h23 : 23 < 1062) (_h : 1023 < 1062) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1062 = (1 + 1062 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨11, 1051, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1063 (_h23 : 23 < 1063) (_h : 1023 < 1063) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1063 = (1 + 1063 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨7, 1049, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1064 (_h23 : 23 < 1064) (_h : 1023 < 1064) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1064 = (1 + 1064 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨13, 1051, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1065 (_h23 : 23 < 1065) (_h : 1023 < 1065) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1065 = (1 + 1065 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨7, 1051, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1066 (_h23 : 23 < 1066) (_h : 1023 < 1066) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1066 = (1 + 1066 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨17, 1049, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1067 (_h23 : 23 < 1067) (_h : 1023 < 1067) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1067 = (1 + 1067 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨17, 1033, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1068 (_h23 : 23 < 1068) (_h : 1023 < 1068) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1068 = (1 + 1068 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨17, 1051, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1069 (_h23 : 23 < 1069) (_h : 1023 < 1069) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1069 = (1 + 1069 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨19, 1031, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1070 (_h23 : 23 < 1070) (_h : 1023 < 1070) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1070 = (1 + 1070 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨7, 1063, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1071 (_h23 : 23 < 1071) (_h : 1023 < 1071) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1071 = (1 + 1071 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨11, 1049, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1072 (_h23 : 23 < 1072) (_h : 1023 < 1072) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1072 = (1 + 1072 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨23, 1049, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1073 (_h23 : 23 < 1073) (_h : 1023 < 1073) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1073 = (1 + 1073 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨11, 1051, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1074 (_h23 : 23 < 1074) (_h : 1023 < 1074) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1074 = (1 + 1074 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨11, 1063, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1075 (_h23 : 23 < 1075) (_h : 1023 < 1075) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1075 = (1 + 1075 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨13, 1049, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1076 (_h23 : 23 < 1076) (_h : 1023 < 1076) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1076 = (1 + 1076 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨7, 1069, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1077 (_h23 : 23 < 1077) (_h : 1023 < 1077) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1077 = (1 + 1077 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨7, 1063, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1078 (_h23 : 23 < 1078) (_h : 1023 < 1078) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1078 = (1 + 1078 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨29, 1049, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1079 (_h23 : 23 < 1079) (_h : 1023 < 1079) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1079 = (1 + 1079 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨23, 1033, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1080 (_h23 : 23 < 1080) (_h : 1023 < 1080) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1080 = (1 + 1080 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨11, 1069, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1081 (_h23 : 23 < 1081) (_h : 1023 < 1081) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1081 = (1 + 1081 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨67, 947, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1082 (_h23 : 23 < 1082) (_h : 1023 < 1082) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1082 = (1 + 1082 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨13, 1069, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1083 (_h23 : 23 < 1083) (_h : 1023 < 1083) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1083 = (1 + 1083 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨7, 1069, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1084 (_h23 : 23 < 1084) (_h : 1023 < 1084) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1084 = (1 + 1084 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨53, 1031, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1085 (_h23 : 23 < 1085) (_h : 1023 < 1085) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1085 = (1 + 1085 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨11, 1063, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1086 (_h23 : 23 < 1086) (_h : 1023 < 1086) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1086 = (1 + 1086 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨17, 1069, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1087 (_h23 : 23 < 1087) (_h : 1023 < 1087) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1087 = (1 + 1087 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨19, 1049, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1088 (_h23 : 23 < 1088) (_h : 1023 < 1088) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1088 = (1 + 1088 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨19, 1069, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1089 (_h23 : 23 < 1089) (_h : 1023 < 1089) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1089 = (1 + 1089 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨13, 1063, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1090 (_h23 : 23 < 1090) (_h : 1023 < 1090) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1090 = (1 + 1090 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨41, 1049, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1091 (_h23 : 23 < 1091) (_h : 1023 < 1091) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1091 = (1 + 1091 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨11, 1069, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1092 (_h23 : 23 < 1092) (_h : 1023 < 1092) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1092 = (1 + 1092 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨23, 1069, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1093 (_h23 : 23 < 1093) (_h : 1023 < 1093) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1093 = (1 + 1093 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨37, 1019, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1094 (_h23 : 23 < 1094) (_h : 1023 < 1094) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1094 = (1 + 1094 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨43, 1051, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1095 (_h23 : 23 < 1095) (_h : 1023 < 1095) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1095 = (1 + 1095 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨13, 1069, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1096 (_h23 : 23 < 1096) (_h : 1023 < 1096) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1096 = (1 + 1096 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨167, 929, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1097 (_h23 : 23 < 1097) (_h : 1023 < 1097) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1097 = (1 + 1097 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨17, 1063, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1098 (_h23 : 23 < 1098) (_h : 1023 < 1098) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1098 = (1 + 1098 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨7, 1091, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1099 (_h23 : 23 < 1099) (_h : 1023 < 1099) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1099 = (1 + 1099 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨151, 797, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1100 (_h23 : 23 < 1100) (_h : 1023 < 1100) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1100 = (1 + 1100 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨37, 1063, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1101 (_h23 : 23 < 1101) (_h : 1023 < 1101) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1101 = (1 + 1101 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨19, 1063, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1102 (_h23 : 23 < 1102) (_h : 1023 < 1102) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1102 = (1 + 1102 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨11, 1091, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1103 (_h23 : 23 < 1103) (_h : 1023 < 1103) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1103 = (1 + 1103 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨17, 1069, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1104 (_h23 : 23 < 1104) (_h : 1023 < 1104) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1104 = (1 + 1104 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨13, 1091, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1105 (_h23 : 23 < 1105) (_h : 1023 < 1105) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1105 = (1 + 1105 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨7, 1091, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1106 (_h23 : 23 < 1106) (_h : 1023 < 1106) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1106 = (1 + 1106 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨37, 1069, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1107 (_h23 : 23 < 1107) (_h : 1023 < 1107) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1107 = (1 + 1107 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨19, 1069, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1108 (_h23 : 23 < 1108) (_h : 1023 < 1108) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1108 = (1 + 1108 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨17, 1091, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1109 (_h23 : 23 < 1109) (_h : 1023 < 1109) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1109 = (1 + 1109 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨23, 1063, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1110 (_h23 : 23 < 1110) (_h : 1023 < 1110) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1110 = (1 + 1110 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨19, 1091, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1111 (_h23 : 23 < 1111) (_h : 1023 < 1111) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1111 = (1 + 1111 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨151, 809, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1112 (_h23 : 23 < 1112) (_h : 1023 < 1112) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1112 = (1 + 1112 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨43, 1069, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1113 (_h23 : 23 < 1113) (_h : 1023 < 1113) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1113 = (1 + 1113 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨11, 1091, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1114 (_h23 : 23 < 1114) (_h : 1023 < 1114) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1114 = (1 + 1114 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨23, 1091, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1115 (_h23 : 23 < 1115) (_h : 1023 < 1115) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1115 = (1 + 1115 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨23, 1069, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1116 (_h23 : 23 < 1116) (_h : 1023 < 1116) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1116 = (1 + 1116 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨53, 1063, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1117 (_h23 : 23 < 1117) (_h : 1023 < 1117) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1117 = (1 + 1117 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨13, 1091, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1118 (_h23 : 23 < 1118) (_h : 1023 < 1118) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1118 = (1 + 1118 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨67, 1051, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1119 (_h23 : 23 < 1119) (_h : 1023 < 1119) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1119 = (1 + 1119 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨43, 1033, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1120 (_h23 : 23 < 1120) (_h : 1023 < 1120) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1120 = (1 + 1120 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨29, 1091, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1121 (_h23 : 23 < 1121) (_h : 1023 < 1121) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1121 = (1 + 1121 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨29, 1063, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1122 (_h23 : 23 < 1122) (_h : 1023 < 1122) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1122 = (1 + 1122 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨53, 1069, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1123 (_h23 : 23 < 1123) (_h : 1023 < 1123) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1123 = (1 + 1123 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨37, 1049, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1124 (_h23 : 23 < 1124) (_h : 1023 < 1124) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1124 = (1 + 1124 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨61, 1063, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1125 (_h23 : 23 < 1125) (_h : 1023 < 1125) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1125 = (1 + 1125 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨17, 1091, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1126 (_h23 : 23 < 1126) (_h : 1023 < 1126) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1126 = (1 + 1126 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨179, 947, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1127 (_h23 : 23 < 1127) (_h : 1023 < 1127) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1127 = (1 + 1127 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨29, 1069, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1128 (_h23 : 23 < 1128) (_h : 1023 < 1128) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1128 = (1 + 1128 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨37, 1091, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1129 (_h23 : 23 < 1129) (_h : 1023 < 1129) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1129 = (1 + 1129 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨19, 1091, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1130 (_h23 : 23 < 1130) (_h : 1023 < 1130) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1130 = (1 + 1130 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨61, 1069, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1131 (_h23 : 23 < 1131) (_h : 1023 < 1131) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1131 = (1 + 1131 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨41, 1049, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1132 (_h23 : 23 < 1132) (_h : 1023 < 1132) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1132 = (1 + 1132 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨41, 1091, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1133 (_h23 : 23 < 1133) (_h : 1023 < 1133) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1133 = (1 + 1133 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨41, 1051, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1134 (_h23 : 23 < 1134) (_h : 1023 < 1134) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1134 = (1 + 1134 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨43, 1091, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1135 (_h23 : 23 < 1135) (_h : 1023 < 1135) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1135 = (1 + 1135 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨43, 1049, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1136 (_h23 : 23 < 1136) (_h : 1023 < 1136) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1136 = (1 + 1136 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨67, 1069, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1137 (_h23 : 23 < 1137) (_h : 1023 < 1137) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1137 = (1 + 1137 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨23, 1091, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1138 (_h23 : 23 < 1138) (_h : 1023 < 1138) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1138 = (1 + 1138 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨89, 1049, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1139 (_h23 : 23 < 1139) (_h : 1023 < 1139) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1139 = (1 + 1139 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨53, 1033, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1140 (_h23 : 23 < 1140) (_h : 1023 < 1140) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1140 = (1 + 1140 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨71, 1069, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1141 (_h23 : 23 < 1141) (_h : 1023 < 1141) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1141 = (1 + 1141 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨61, 1019, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1142 (_h23 : 23 < 1142) (_h : 1023 < 1142) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1142 = (1 + 1142 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨79, 1063, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1143 (_h23 : 23 < 1143) (_h : 1023 < 1143) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1143 = (1 + 1143 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨37, 1069, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1144 (_h23 : 23 < 1144) (_h : 1023 < 1144) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1144 = (1 + 1144 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨53, 1091, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1145 (_h23 : 23 < 1145) (_h : 1023 < 1145) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1145 = (1 + 1145 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨41, 1063, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1146 (_h23 : 23 < 1146) (_h : 1023 < 1146) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1146 = (1 + 1146 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨83, 1063, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1147 (_h23 : 23 < 1147) (_h : 1023 < 1147) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1147 = (1 + 1147 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨433, 281, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1148 (_h23 : 23 < 1148) (_h : 1023 < 1148) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1148 = (1 + 1148 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨79, 1069, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1149 (_h23 : 23 < 1149) (_h : 1023 < 1149) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1149 = (1 + 1149 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨29, 1091, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1150 (_h23 : 23 < 1150) (_h : 1023 < 1150) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1150 = (1 + 1150 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨101, 1049, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1151 (_h23 : 23 < 1151) (_h : 1023 < 1151) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1151 = (1 + 1151 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨41, 1069, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1152 (_h23 : 23 < 1152) (_h : 1023 < 1152) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1152 = (1 + 1152 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨61, 1091, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1153 (_h23 : 23 < 1153) (_h : 1023 < 1153) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1153 = (1 + 1153 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨61, 1031, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1154 (_h23 : 23 < 1154) (_h : 1023 < 1154) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1154 = (1 + 1154 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨103, 1051, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1155 (_h23 : 23 < 1155) (_h : 1023 < 1155) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1155 = (1 + 1155 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨43, 1069, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1156 (_h23 : 23 < 1156) (_h : 1023 < 1156) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1156 = (1 + 1156 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨137, 1019, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1157 (_h23 : 23 < 1157) (_h : 1023 < 1157) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1157 = (1 + 1157 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨53, 1051, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1158 (_h23 : 23 < 1158) (_h : 1023 < 1158) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1158 = (1 + 1158 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨67, 1091, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1159 (_h23 : 23 < 1159) (_h : 1023 < 1159) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1159 = (1 + 1159 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨181, 797, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1160 (_h23 : 23 < 1160) (_h : 1023 < 1160) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1160 = (1 + 1160 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨97, 1063, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1161 (_h23 : 23 < 1161) (_h : 1023 < 1161) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1161 = (1 + 1161 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨71, 1019, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1162 (_h23 : 23 < 1162) (_h : 1023 < 1162) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1162 = (1 + 1162 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨71, 1091, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1163 (_h23 : 23 < 1163) (_h : 1023 < 1163) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1163 = (1 + 1163 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨71, 1021, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1164 (_h23 : 23 < 1164) (_h : 1023 < 1164) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1164 = (1 + 1164 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨101, 1063, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1165 (_h23 : 23 < 1165) (_h : 1023 < 1165) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1165 = (1 + 1165 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨37, 1091, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1166 (_h23 : 23 < 1166) (_h : 1023 < 1166) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1166 = (1 + 1166 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨97, 1069, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1167 (_h23 : 23 < 1167) (_h : 1023 < 1167) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1167 = (1 + 1167 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨67, 1033, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1168 (_h23 : 23 < 1168) (_h : 1023 < 1168) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1168 = (1 + 1168 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨137, 1031, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1169 (_h23 : 23 < 1169) (_h : 1023 < 1169) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1169 = (1 + 1169 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨53, 1063, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1170 (_h23 : 23 < 1170) (_h : 1023 < 1170) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1170 = (1 + 1170 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨79, 1091, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1171 (_h23 : 23 < 1171) (_h : 1023 < 1171) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1171 = (1 + 1171 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨61, 1049, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1172 (_h23 : 23 < 1172) (_h : 1023 < 1172) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1172 = (1 + 1172 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨103, 1069, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1173 (_h23 : 23 < 1173) (_h : 1023 < 1173) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1173 = (1 + 1173 % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime :=
  ⟨41, 1091, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_block_1024_1043 (n : ℕ) (hlo : 1024 ≤ n) (hhi : n ≤ 1043) (_h23 : 23 < n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = (1 + n % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime := by
  interval_cases n
  · exact exists_1024 _h23 (by omega)
  · exact exists_1025 _h23 (by omega)
  · exact exists_1026 _h23 (by omega)
  · exact exists_1027 _h23 (by omega)
  · exact exists_1028 _h23 (by omega)
  · exact exists_1029 _h23 (by omega)
  · exact exists_1030 _h23 (by omega)
  · exact exists_1031 _h23 (by omega)
  · exact exists_1032 _h23 (by omega)
  · exact exists_1033 _h23 (by omega)
  · exact exists_1034 _h23 (by omega)
  · exact exists_1035 _h23 (by omega)
  · exact exists_1036 _h23 (by omega)
  · exact exists_1037 _h23 (by omega)
  · exact exists_1038 _h23 (by omega)
  · exact exists_1039 _h23 (by omega)
  · exact exists_1040 _h23 (by omega)
  · exact exists_1041 _h23 (by omega)
  · exact exists_1042 _h23 (by omega)
  · exact exists_1043 _h23 (by omega)
private theorem exists_block_1044_1063 (n : ℕ) (hlo : 1044 ≤ n) (hhi : n ≤ 1063) (_h23 : 23 < n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = (1 + n % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime := by
  interval_cases n
  · exact exists_1044 _h23 (by omega)
  · exact exists_1045 _h23 (by omega)
  · exact exists_1046 _h23 (by omega)
  · exact exists_1047 _h23 (by omega)
  · exact exists_1048 _h23 (by omega)
  · exact exists_1049 _h23 (by omega)
  · exact exists_1050 _h23 (by omega)
  · exact exists_1051 _h23 (by omega)
  · exact exists_1052 _h23 (by omega)
  · exact exists_1053 _h23 (by omega)
  · exact exists_1054 _h23 (by omega)
  · exact exists_1055 _h23 (by omega)
  · exact exists_1056 _h23 (by omega)
  · exact exists_1057 _h23 (by omega)
  · exact exists_1058 _h23 (by omega)
  · exact exists_1059 _h23 (by omega)
  · exact exists_1060 _h23 (by omega)
  · exact exists_1061 _h23 (by omega)
  · exact exists_1062 _h23 (by omega)
  · exact exists_1063 _h23 (by omega)
private theorem exists_block_1064_1083 (n : ℕ) (hlo : 1064 ≤ n) (hhi : n ≤ 1083) (_h23 : 23 < n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = (1 + n % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime := by
  interval_cases n
  · exact exists_1064 _h23 (by omega)
  · exact exists_1065 _h23 (by omega)
  · exact exists_1066 _h23 (by omega)
  · exact exists_1067 _h23 (by omega)
  · exact exists_1068 _h23 (by omega)
  · exact exists_1069 _h23 (by omega)
  · exact exists_1070 _h23 (by omega)
  · exact exists_1071 _h23 (by omega)
  · exact exists_1072 _h23 (by omega)
  · exact exists_1073 _h23 (by omega)
  · exact exists_1074 _h23 (by omega)
  · exact exists_1075 _h23 (by omega)
  · exact exists_1076 _h23 (by omega)
  · exact exists_1077 _h23 (by omega)
  · exact exists_1078 _h23 (by omega)
  · exact exists_1079 _h23 (by omega)
  · exact exists_1080 _h23 (by omega)
  · exact exists_1081 _h23 (by omega)
  · exact exists_1082 _h23 (by omega)
  · exact exists_1083 _h23 (by omega)
private theorem exists_block_1084_1103 (n : ℕ) (hlo : 1084 ≤ n) (hhi : n ≤ 1103) (_h23 : 23 < n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = (1 + n % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime := by
  interval_cases n
  · exact exists_1084 _h23 (by omega)
  · exact exists_1085 _h23 (by omega)
  · exact exists_1086 _h23 (by omega)
  · exact exists_1087 _h23 (by omega)
  · exact exists_1088 _h23 (by omega)
  · exact exists_1089 _h23 (by omega)
  · exact exists_1090 _h23 (by omega)
  · exact exists_1091 _h23 (by omega)
  · exact exists_1092 _h23 (by omega)
  · exact exists_1093 _h23 (by omega)
  · exact exists_1094 _h23 (by omega)
  · exact exists_1095 _h23 (by omega)
  · exact exists_1096 _h23 (by omega)
  · exact exists_1097 _h23 (by omega)
  · exact exists_1098 _h23 (by omega)
  · exact exists_1099 _h23 (by omega)
  · exact exists_1100 _h23 (by omega)
  · exact exists_1101 _h23 (by omega)
  · exact exists_1102 _h23 (by omega)
  · exact exists_1103 _h23 (by omega)
private theorem exists_block_1104_1123 (n : ℕ) (hlo : 1104 ≤ n) (hhi : n ≤ 1123) (_h23 : 23 < n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = (1 + n % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime := by
  interval_cases n
  · exact exists_1104 _h23 (by omega)
  · exact exists_1105 _h23 (by omega)
  · exact exists_1106 _h23 (by omega)
  · exact exists_1107 _h23 (by omega)
  · exact exists_1108 _h23 (by omega)
  · exact exists_1109 _h23 (by omega)
  · exact exists_1110 _h23 (by omega)
  · exact exists_1111 _h23 (by omega)
  · exact exists_1112 _h23 (by omega)
  · exact exists_1113 _h23 (by omega)
  · exact exists_1114 _h23 (by omega)
  · exact exists_1115 _h23 (by omega)
  · exact exists_1116 _h23 (by omega)
  · exact exists_1117 _h23 (by omega)
  · exact exists_1118 _h23 (by omega)
  · exact exists_1119 _h23 (by omega)
  · exact exists_1120 _h23 (by omega)
  · exact exists_1121 _h23 (by omega)
  · exact exists_1122 _h23 (by omega)
  · exact exists_1123 _h23 (by omega)
private theorem exists_block_1124_1143 (n : ℕ) (hlo : 1124 ≤ n) (hhi : n ≤ 1143) (_h23 : 23 < n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = (1 + n % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime := by
  interval_cases n
  · exact exists_1124 _h23 (by omega)
  · exact exists_1125 _h23 (by omega)
  · exact exists_1126 _h23 (by omega)
  · exact exists_1127 _h23 (by omega)
  · exact exists_1128 _h23 (by omega)
  · exact exists_1129 _h23 (by omega)
  · exact exists_1130 _h23 (by omega)
  · exact exists_1131 _h23 (by omega)
  · exact exists_1132 _h23 (by omega)
  · exact exists_1133 _h23 (by omega)
  · exact exists_1134 _h23 (by omega)
  · exact exists_1135 _h23 (by omega)
  · exact exists_1136 _h23 (by omega)
  · exact exists_1137 _h23 (by omega)
  · exact exists_1138 _h23 (by omega)
  · exact exists_1139 _h23 (by omega)
  · exact exists_1140 _h23 (by omega)
  · exact exists_1141 _h23 (by omega)
  · exact exists_1142 _h23 (by omega)
  · exact exists_1143 _h23 (by omega)
private theorem exists_block_1144_1163 (n : ℕ) (hlo : 1144 ≤ n) (hhi : n ≤ 1163) (_h23 : 23 < n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = (1 + n % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime := by
  interval_cases n
  · exact exists_1144 _h23 (by omega)
  · exact exists_1145 _h23 (by omega)
  · exact exists_1146 _h23 (by omega)
  · exact exists_1147 _h23 (by omega)
  · exact exists_1148 _h23 (by omega)
  · exact exists_1149 _h23 (by omega)
  · exact exists_1150 _h23 (by omega)
  · exact exists_1151 _h23 (by omega)
  · exact exists_1152 _h23 (by omega)
  · exact exists_1153 _h23 (by omega)
  · exact exists_1154 _h23 (by omega)
  · exact exists_1155 _h23 (by omega)
  · exact exists_1156 _h23 (by omega)
  · exact exists_1157 _h23 (by omega)
  · exact exists_1158 _h23 (by omega)
  · exact exists_1159 _h23 (by omega)
  · exact exists_1160 _h23 (by omega)
  · exact exists_1161 _h23 (by omega)
  · exact exists_1162 _h23 (by omega)
  · exact exists_1163 _h23 (by omega)
private theorem exists_block_1164_1173 (n : ℕ) (hlo : 1164 ≤ n) (hhi : n ≤ 1173) (_h23 : 23 < n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = (1 + n % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime := by
  interval_cases n
  · exact exists_1164 _h23 (by omega)
  · exact exists_1165 _h23 (by omega)
  · exact exists_1166 _h23 (by omega)
  · exact exists_1167 _h23 (by omega)
  · exact exists_1168 _h23 (by omega)
  · exact exists_1169 _h23 (by omega)
  · exact exists_1170 _h23 (by omega)
  · exact exists_1171 _h23 (by omega)
  · exact exists_1172 _h23 (by omega)
  · exact exists_1173 _h23 (by omega)

private theorem exists_of_range (n : ℕ) (hn : 1023 < n) (hN : n ≤ 1173) (_h23 : 23 < n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = (1 + n % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime := by
  rcases Nat.lt_or_ge n 1044 with h1044 | h1044
  · exact exists_block_1024_1043 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h1044) _h23
  rcases Nat.lt_or_ge n 1064 with h1064 | h1064
  · exact exists_block_1044_1063 n h1044 (Nat.lt_succ_iff.mp h1064) _h23
  rcases Nat.lt_or_ge n 1084 with h1084 | h1084
  · exact exists_block_1064_1083 n h1064 (Nat.lt_succ_iff.mp h1084) _h23
  rcases Nat.lt_or_ge n 1104 with h1104 | h1104
  · exact exists_block_1084_1103 n h1084 (Nat.lt_succ_iff.mp h1104) _h23
  rcases Nat.lt_or_ge n 1124 with h1124 | h1124
  · exact exists_block_1104_1123 n h1104 (Nat.lt_succ_iff.mp h1124) _h23
  rcases Nat.lt_or_ge n 1144 with h1144 | h1144
  · exact exists_block_1124_1143 n h1124 (Nat.lt_succ_iff.mp h1144) _h23
  rcases Nat.lt_or_ge n 1164 with h1164 | h1164
  · exact exists_block_1144_1163 n h1144 (Nat.lt_succ_iff.mp h1164) _h23
  exact exists_block_1164_1173 n h1164 hN _h23

def H1 : Prop :=
  ∀ n : ℕ, 1023 < n → n ≤ 1173 → 23 < n → 1023 < n →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = (1 + n % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 1173 < n → 23 < n → 1023 < n →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = (1 + n % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime

theorem H1_holds : H1 := by
  intro n hn hN _h23 _hlast
  exact exists_of_range n hn hN _h23

theorem main : H1 → H2 → OMA.R_oeis_a237184_R1.H2 := by
  intro h1 h2 n h23 hn
  rcases Nat.lt_or_ge 1173 n with h | h
  · exact h2 n h h23 (by omega)
  · exact h1 n hn h h23 hn

end OMA.R_oeis_a237184_R1_H2_R1
