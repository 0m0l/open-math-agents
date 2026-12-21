import OMAReductions.R_oeis_a071636_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-
  Every k with 9000 < k ≤ 9150: there is a ≤ k with 24a + 1 and 24(k - a) + 13 prime.
  The leftover is every k > 9150.
-/

namespace OMA.R_oeis_a071636_R1_H2_R1_H2_R1_H2_R1_H4_R1

private theorem exists_9001 : ∃ a ≤ 9001, (24 * a + 1).Prime ∧ (24 * (9001 - a) + 13).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9002 : ∃ a ≤ 9002, (24 * a + 1).Prime ∧ (24 * (9002 - a) + 13).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9003 : ∃ a ≤ 9003, (24 * a + 1).Prime ∧ (24 * (9003 - a) + 13).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9004 : ∃ a ≤ 9004, (24 * a + 1).Prime ∧ (24 * (9004 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9005 : ∃ a ≤ 9005, (24 * a + 1).Prime ∧ (24 * (9005 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9006 : ∃ a ≤ 9006, (24 * a + 1).Prime ∧ (24 * (9006 - a) + 13).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9007 : ∃ a ≤ 9007, (24 * a + 1).Prime ∧ (24 * (9007 - a) + 13).Prime :=
  ⟨75, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9008 : ∃ a ≤ 9008, (24 * a + 1).Prime ∧ (24 * (9008 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9009 : ∃ a ≤ 9009, (24 * a + 1).Prime ∧ (24 * (9009 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9010 : ∃ a ≤ 9010, (24 * a + 1).Prime ∧ (24 * (9010 - a) + 13).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9011 : ∃ a ≤ 9011, (24 * a + 1).Prime ∧ (24 * (9011 - a) + 13).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9012 : ∃ a ≤ 9012, (24 * a + 1).Prime ∧ (24 * (9012 - a) + 13).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9013 : ∃ a ≤ 9013, (24 * a + 1).Prime ∧ (24 * (9013 - a) + 13).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9014 : ∃ a ≤ 9014, (24 * a + 1).Prime ∧ (24 * (9014 - a) + 13).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9015 : ∃ a ≤ 9015, (24 * a + 1).Prime ∧ (24 * (9015 - a) + 13).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9016 : ∃ a ≤ 9016, (24 * a + 1).Prime ∧ (24 * (9016 - a) + 13).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9017 : ∃ a ≤ 9017, (24 * a + 1).Prime ∧ (24 * (9017 - a) + 13).Prime :=
  ⟨32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9018 : ∃ a ≤ 9018, (24 * a + 1).Prime ∧ (24 * (9018 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9019 : ∃ a ≤ 9019, (24 * a + 1).Prime ∧ (24 * (9019 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9020 : ∃ a ≤ 9020, (24 * a + 1).Prime ∧ (24 * (9020 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9021 : ∃ a ≤ 9021, (24 * a + 1).Prime ∧ (24 * (9021 - a) + 13).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9022 : ∃ a ≤ 9022, (24 * a + 1).Prime ∧ (24 * (9022 - a) + 13).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9023 : ∃ a ≤ 9023, (24 * a + 1).Prime ∧ (24 * (9023 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9024 : ∃ a ≤ 9024, (24 * a + 1).Prime ∧ (24 * (9024 - a) + 13).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9025 : ∃ a ≤ 9025, (24 * a + 1).Prime ∧ (24 * (9025 - a) + 13).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9026 : ∃ a ≤ 9026, (24 * a + 1).Prime ∧ (24 * (9026 - a) + 13).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9027 : ∃ a ≤ 9027, (24 * a + 1).Prime ∧ (24 * (9027 - a) + 13).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9028 : ∃ a ≤ 9028, (24 * a + 1).Prime ∧ (24 * (9028 - a) + 13).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9029 : ∃ a ≤ 9029, (24 * a + 1).Prime ∧ (24 * (9029 - a) + 13).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9030 : ∃ a ≤ 9030, (24 * a + 1).Prime ∧ (24 * (9030 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9031 : ∃ a ≤ 9031, (24 * a + 1).Prime ∧ (24 * (9031 - a) + 13).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9032 : ∃ a ≤ 9032, (24 * a + 1).Prime ∧ (24 * (9032 - a) + 13).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9033 : ∃ a ≤ 9033, (24 * a + 1).Prime ∧ (24 * (9033 - a) + 13).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9034 : ∃ a ≤ 9034, (24 * a + 1).Prime ∧ (24 * (9034 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9035 : ∃ a ≤ 9035, (24 * a + 1).Prime ∧ (24 * (9035 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9036 : ∃ a ≤ 9036, (24 * a + 1).Prime ∧ (24 * (9036 - a) + 13).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9037 : ∃ a ≤ 9037, (24 * a + 1).Prime ∧ (24 * (9037 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9038 : ∃ a ≤ 9038, (24 * a + 1).Prime ∧ (24 * (9038 - a) + 13).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9039 : ∃ a ≤ 9039, (24 * a + 1).Prime ∧ (24 * (9039 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9040 : ∃ a ≤ 9040, (24 * a + 1).Prime ∧ (24 * (9040 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9041 : ∃ a ≤ 9041, (24 * a + 1).Prime ∧ (24 * (9041 - a) + 13).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9042 : ∃ a ≤ 9042, (24 * a + 1).Prime ∧ (24 * (9042 - a) + 13).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9043 : ∃ a ≤ 9043, (24 * a + 1).Prime ∧ (24 * (9043 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9044 : ∃ a ≤ 9044, (24 * a + 1).Prime ∧ (24 * (9044 - a) + 13).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9045 : ∃ a ≤ 9045, (24 * a + 1).Prime ∧ (24 * (9045 - a) + 13).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9046 : ∃ a ≤ 9046, (24 * a + 1).Prime ∧ (24 * (9046 - a) + 13).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9047 : ∃ a ≤ 9047, (24 * a + 1).Prime ∧ (24 * (9047 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9048 : ∃ a ≤ 9048, (24 * a + 1).Prime ∧ (24 * (9048 - a) + 13).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9049 : ∃ a ≤ 9049, (24 * a + 1).Prime ∧ (24 * (9049 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9050 : ∃ a ≤ 9050, (24 * a + 1).Prime ∧ (24 * (9050 - a) + 13).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9051 : ∃ a ≤ 9051, (24 * a + 1).Prime ∧ (24 * (9051 - a) + 13).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9052 : ∃ a ≤ 9052, (24 * a + 1).Prime ∧ (24 * (9052 - a) + 13).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9053 : ∃ a ≤ 9053, (24 * a + 1).Prime ∧ (24 * (9053 - a) + 13).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9054 : ∃ a ≤ 9054, (24 * a + 1).Prime ∧ (24 * (9054 - a) + 13).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9055 : ∃ a ≤ 9055, (24 * a + 1).Prime ∧ (24 * (9055 - a) + 13).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9056 : ∃ a ≤ 9056, (24 * a + 1).Prime ∧ (24 * (9056 - a) + 13).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9057 : ∃ a ≤ 9057, (24 * a + 1).Prime ∧ (24 * (9057 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9058 : ∃ a ≤ 9058, (24 * a + 1).Prime ∧ (24 * (9058 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9059 : ∃ a ≤ 9059, (24 * a + 1).Prime ∧ (24 * (9059 - a) + 13).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9060 : ∃ a ≤ 9060, (24 * a + 1).Prime ∧ (24 * (9060 - a) + 13).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9061 : ∃ a ≤ 9061, (24 * a + 1).Prime ∧ (24 * (9061 - a) + 13).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9062 : ∃ a ≤ 9062, (24 * a + 1).Prime ∧ (24 * (9062 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9063 : ∃ a ≤ 9063, (24 * a + 1).Prime ∧ (24 * (9063 - a) + 13).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9064 : ∃ a ≤ 9064, (24 * a + 1).Prime ∧ (24 * (9064 - a) + 13).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9065 : ∃ a ≤ 9065, (24 * a + 1).Prime ∧ (24 * (9065 - a) + 13).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9066 : ∃ a ≤ 9066, (24 * a + 1).Prime ∧ (24 * (9066 - a) + 13).Prime :=
  ⟨32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9067 : ∃ a ≤ 9067, (24 * a + 1).Prime ∧ (24 * (9067 - a) + 13).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9068 : ∃ a ≤ 9068, (24 * a + 1).Prime ∧ (24 * (9068 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9069 : ∃ a ≤ 9069, (24 * a + 1).Prime ∧ (24 * (9069 - a) + 13).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9070 : ∃ a ≤ 9070, (24 * a + 1).Prime ∧ (24 * (9070 - a) + 13).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9071 : ∃ a ≤ 9071, (24 * a + 1).Prime ∧ (24 * (9071 - a) + 13).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9072 : ∃ a ≤ 9072, (24 * a + 1).Prime ∧ (24 * (9072 - a) + 13).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9073 : ∃ a ≤ 9073, (24 * a + 1).Prime ∧ (24 * (9073 - a) + 13).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9074 : ∃ a ≤ 9074, (24 * a + 1).Prime ∧ (24 * (9074 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9075 : ∃ a ≤ 9075, (24 * a + 1).Prime ∧ (24 * (9075 - a) + 13).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9076 : ∃ a ≤ 9076, (24 * a + 1).Prime ∧ (24 * (9076 - a) + 13).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9077 : ∃ a ≤ 9077, (24 * a + 1).Prime ∧ (24 * (9077 - a) + 13).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9078 : ∃ a ≤ 9078, (24 * a + 1).Prime ∧ (24 * (9078 - a) + 13).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9079 : ∃ a ≤ 9079, (24 * a + 1).Prime ∧ (24 * (9079 - a) + 13).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9080 : ∃ a ≤ 9080, (24 * a + 1).Prime ∧ (24 * (9080 - a) + 13).Prime :=
  ⟨25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9081 : ∃ a ≤ 9081, (24 * a + 1).Prime ∧ (24 * (9081 - a) + 13).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9082 : ∃ a ≤ 9082, (24 * a + 1).Prime ∧ (24 * (9082 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9083 : ∃ a ≤ 9083, (24 * a + 1).Prime ∧ (24 * (9083 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9084 : ∃ a ≤ 9084, (24 * a + 1).Prime ∧ (24 * (9084 - a) + 13).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9085 : ∃ a ≤ 9085, (24 * a + 1).Prime ∧ (24 * (9085 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9086 : ∃ a ≤ 9086, (24 * a + 1).Prime ∧ (24 * (9086 - a) + 13).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9087 : ∃ a ≤ 9087, (24 * a + 1).Prime ∧ (24 * (9087 - a) + 13).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9088 : ∃ a ≤ 9088, (24 * a + 1).Prime ∧ (24 * (9088 - a) + 13).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9089 : ∃ a ≤ 9089, (24 * a + 1).Prime ∧ (24 * (9089 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9090 : ∃ a ≤ 9090, (24 * a + 1).Prime ∧ (24 * (9090 - a) + 13).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9091 : ∃ a ≤ 9091, (24 * a + 1).Prime ∧ (24 * (9091 - a) + 13).Prime :=
  ⟨32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9092 : ∃ a ≤ 9092, (24 * a + 1).Prime ∧ (24 * (9092 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9093 : ∃ a ≤ 9093, (24 * a + 1).Prime ∧ (24 * (9093 - a) + 13).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9094 : ∃ a ≤ 9094, (24 * a + 1).Prime ∧ (24 * (9094 - a) + 13).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9095 : ∃ a ≤ 9095, (24 * a + 1).Prime ∧ (24 * (9095 - a) + 13).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9096 : ∃ a ≤ 9096, (24 * a + 1).Prime ∧ (24 * (9096 - a) + 13).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9097 : ∃ a ≤ 9097, (24 * a + 1).Prime ∧ (24 * (9097 - a) + 13).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9098 : ∃ a ≤ 9098, (24 * a + 1).Prime ∧ (24 * (9098 - a) + 13).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9099 : ∃ a ≤ 9099, (24 * a + 1).Prime ∧ (24 * (9099 - a) + 13).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9100 : ∃ a ≤ 9100, (24 * a + 1).Prime ∧ (24 * (9100 - a) + 13).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9101 : ∃ a ≤ 9101, (24 * a + 1).Prime ∧ (24 * (9101 - a) + 13).Prime :=
  ⟨19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9102 : ∃ a ≤ 9102, (24 * a + 1).Prime ∧ (24 * (9102 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9103 : ∃ a ≤ 9103, (24 * a + 1).Prime ∧ (24 * (9103 - a) + 13).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9104 : ∃ a ≤ 9104, (24 * a + 1).Prime ∧ (24 * (9104 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9105 : ∃ a ≤ 9105, (24 * a + 1).Prime ∧ (24 * (9105 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9106 : ∃ a ≤ 9106, (24 * a + 1).Prime ∧ (24 * (9106 - a) + 13).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9107 : ∃ a ≤ 9107, (24 * a + 1).Prime ∧ (24 * (9107 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9108 : ∃ a ≤ 9108, (24 * a + 1).Prime ∧ (24 * (9108 - a) + 13).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9109 : ∃ a ≤ 9109, (24 * a + 1).Prime ∧ (24 * (9109 - a) + 13).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9110 : ∃ a ≤ 9110, (24 * a + 1).Prime ∧ (24 * (9110 - a) + 13).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9111 : ∃ a ≤ 9111, (24 * a + 1).Prime ∧ (24 * (9111 - a) + 13).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9112 : ∃ a ≤ 9112, (24 * a + 1).Prime ∧ (24 * (9112 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9113 : ∃ a ≤ 9113, (24 * a + 1).Prime ∧ (24 * (9113 - a) + 13).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9114 : ∃ a ≤ 9114, (24 * a + 1).Prime ∧ (24 * (9114 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9115 : ∃ a ≤ 9115, (24 * a + 1).Prime ∧ (24 * (9115 - a) + 13).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9116 : ∃ a ≤ 9116, (24 * a + 1).Prime ∧ (24 * (9116 - a) + 13).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9117 : ∃ a ≤ 9117, (24 * a + 1).Prime ∧ (24 * (9117 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9118 : ∃ a ≤ 9118, (24 * a + 1).Prime ∧ (24 * (9118 - a) + 13).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9119 : ∃ a ≤ 9119, (24 * a + 1).Prime ∧ (24 * (9119 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9120 : ∃ a ≤ 9120, (24 * a + 1).Prime ∧ (24 * (9120 - a) + 13).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9121 : ∃ a ≤ 9121, (24 * a + 1).Prime ∧ (24 * (9121 - a) + 13).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9122 : ∃ a ≤ 9122, (24 * a + 1).Prime ∧ (24 * (9122 - a) + 13).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9123 : ∃ a ≤ 9123, (24 * a + 1).Prime ∧ (24 * (9123 - a) + 13).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9124 : ∃ a ≤ 9124, (24 * a + 1).Prime ∧ (24 * (9124 - a) + 13).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9125 : ∃ a ≤ 9125, (24 * a + 1).Prime ∧ (24 * (9125 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9126 : ∃ a ≤ 9126, (24 * a + 1).Prime ∧ (24 * (9126 - a) + 13).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9127 : ∃ a ≤ 9127, (24 * a + 1).Prime ∧ (24 * (9127 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9128 : ∃ a ≤ 9128, (24 * a + 1).Prime ∧ (24 * (9128 - a) + 13).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9129 : ∃ a ≤ 9129, (24 * a + 1).Prime ∧ (24 * (9129 - a) + 13).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9130 : ∃ a ≤ 9130, (24 * a + 1).Prime ∧ (24 * (9130 - a) + 13).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9131 : ∃ a ≤ 9131, (24 * a + 1).Prime ∧ (24 * (9131 - a) + 13).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9132 : ∃ a ≤ 9132, (24 * a + 1).Prime ∧ (24 * (9132 - a) + 13).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9133 : ∃ a ≤ 9133, (24 * a + 1).Prime ∧ (24 * (9133 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9134 : ∃ a ≤ 9134, (24 * a + 1).Prime ∧ (24 * (9134 - a) + 13).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9135 : ∃ a ≤ 9135, (24 * a + 1).Prime ∧ (24 * (9135 - a) + 13).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9136 : ∃ a ≤ 9136, (24 * a + 1).Prime ∧ (24 * (9136 - a) + 13).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9137 : ∃ a ≤ 9137, (24 * a + 1).Prime ∧ (24 * (9137 - a) + 13).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9138 : ∃ a ≤ 9138, (24 * a + 1).Prime ∧ (24 * (9138 - a) + 13).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9139 : ∃ a ≤ 9139, (24 * a + 1).Prime ∧ (24 * (9139 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9140 : ∃ a ≤ 9140, (24 * a + 1).Prime ∧ (24 * (9140 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9141 : ∃ a ≤ 9141, (24 * a + 1).Prime ∧ (24 * (9141 - a) + 13).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9142 : ∃ a ≤ 9142, (24 * a + 1).Prime ∧ (24 * (9142 - a) + 13).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9143 : ∃ a ≤ 9143, (24 * a + 1).Prime ∧ (24 * (9143 - a) + 13).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9144 : ∃ a ≤ 9144, (24 * a + 1).Prime ∧ (24 * (9144 - a) + 13).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9145 : ∃ a ≤ 9145, (24 * a + 1).Prime ∧ (24 * (9145 - a) + 13).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9146 : ∃ a ≤ 9146, (24 * a + 1).Prime ∧ (24 * (9146 - a) + 13).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9147 : ∃ a ≤ 9147, (24 * a + 1).Prime ∧ (24 * (9147 - a) + 13).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9148 : ∃ a ≤ 9148, (24 * a + 1).Prime ∧ (24 * (9148 - a) + 13).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9149 : ∃ a ≤ 9149, (24 * a + 1).Prime ∧ (24 * (9149 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9150 : ∃ a ≤ 9150, (24 * a + 1).Prime ∧ (24 * (9150 - a) + 13).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_9001_9020 (k : ℕ) (hlo : 9001 ≤ k) (hhi : k ≤ 9020) :
    ∃ a ≤ k, (24 * a + 1).Prime ∧ (24 * (k - a) + 13).Prime := by
  interval_cases k
  · exact exists_9001
  · exact exists_9002
  · exact exists_9003
  · exact exists_9004
  · exact exists_9005
  · exact exists_9006
  · exact exists_9007
  · exact exists_9008
  · exact exists_9009
  · exact exists_9010
  · exact exists_9011
  · exact exists_9012
  · exact exists_9013
  · exact exists_9014
  · exact exists_9015
  · exact exists_9016
  · exact exists_9017
  · exact exists_9018
  · exact exists_9019
  · exact exists_9020
private theorem exists_block_9021_9040 (k : ℕ) (hlo : 9021 ≤ k) (hhi : k ≤ 9040) :
    ∃ a ≤ k, (24 * a + 1).Prime ∧ (24 * (k - a) + 13).Prime := by
  interval_cases k
  · exact exists_9021
  · exact exists_9022
  · exact exists_9023
  · exact exists_9024
  · exact exists_9025
  · exact exists_9026
  · exact exists_9027
  · exact exists_9028
  · exact exists_9029
  · exact exists_9030
  · exact exists_9031
  · exact exists_9032
  · exact exists_9033
  · exact exists_9034
  · exact exists_9035
  · exact exists_9036
  · exact exists_9037
  · exact exists_9038
  · exact exists_9039
  · exact exists_9040
private theorem exists_block_9041_9060 (k : ℕ) (hlo : 9041 ≤ k) (hhi : k ≤ 9060) :
    ∃ a ≤ k, (24 * a + 1).Prime ∧ (24 * (k - a) + 13).Prime := by
  interval_cases k
  · exact exists_9041
  · exact exists_9042
  · exact exists_9043
  · exact exists_9044
  · exact exists_9045
  · exact exists_9046
  · exact exists_9047
  · exact exists_9048
  · exact exists_9049
  · exact exists_9050
  · exact exists_9051
  · exact exists_9052
  · exact exists_9053
  · exact exists_9054
  · exact exists_9055
  · exact exists_9056
  · exact exists_9057
  · exact exists_9058
  · exact exists_9059
  · exact exists_9060
private theorem exists_block_9061_9080 (k : ℕ) (hlo : 9061 ≤ k) (hhi : k ≤ 9080) :
    ∃ a ≤ k, (24 * a + 1).Prime ∧ (24 * (k - a) + 13).Prime := by
  interval_cases k
  · exact exists_9061
  · exact exists_9062
  · exact exists_9063
  · exact exists_9064
  · exact exists_9065
  · exact exists_9066
  · exact exists_9067
  · exact exists_9068
  · exact exists_9069
  · exact exists_9070
  · exact exists_9071
  · exact exists_9072
  · exact exists_9073
  · exact exists_9074
  · exact exists_9075
  · exact exists_9076
  · exact exists_9077
  · exact exists_9078
  · exact exists_9079
  · exact exists_9080
private theorem exists_block_9081_9100 (k : ℕ) (hlo : 9081 ≤ k) (hhi : k ≤ 9100) :
    ∃ a ≤ k, (24 * a + 1).Prime ∧ (24 * (k - a) + 13).Prime := by
  interval_cases k
  · exact exists_9081
  · exact exists_9082
  · exact exists_9083
  · exact exists_9084
  · exact exists_9085
  · exact exists_9086
  · exact exists_9087
  · exact exists_9088
  · exact exists_9089
  · exact exists_9090
  · exact exists_9091
  · exact exists_9092
  · exact exists_9093
  · exact exists_9094
  · exact exists_9095
  · exact exists_9096
  · exact exists_9097
  · exact exists_9098
  · exact exists_9099
  · exact exists_9100
private theorem exists_block_9101_9120 (k : ℕ) (hlo : 9101 ≤ k) (hhi : k ≤ 9120) :
    ∃ a ≤ k, (24 * a + 1).Prime ∧ (24 * (k - a) + 13).Prime := by
  interval_cases k
  · exact exists_9101
  · exact exists_9102
  · exact exists_9103
  · exact exists_9104
  · exact exists_9105
  · exact exists_9106
  · exact exists_9107
  · exact exists_9108
  · exact exists_9109
  · exact exists_9110
  · exact exists_9111
  · exact exists_9112
  · exact exists_9113
  · exact exists_9114
  · exact exists_9115
  · exact exists_9116
  · exact exists_9117
  · exact exists_9118
  · exact exists_9119
  · exact exists_9120
private theorem exists_block_9121_9140 (k : ℕ) (hlo : 9121 ≤ k) (hhi : k ≤ 9140) :
    ∃ a ≤ k, (24 * a + 1).Prime ∧ (24 * (k - a) + 13).Prime := by
  interval_cases k
  · exact exists_9121
  · exact exists_9122
  · exact exists_9123
  · exact exists_9124
  · exact exists_9125
  · exact exists_9126
  · exact exists_9127
  · exact exists_9128
  · exact exists_9129
  · exact exists_9130
  · exact exists_9131
  · exact exists_9132
  · exact exists_9133
  · exact exists_9134
  · exact exists_9135
  · exact exists_9136
  · exact exists_9137
  · exact exists_9138
  · exact exists_9139
  · exact exists_9140
private theorem exists_block_9141_9150 (k : ℕ) (hlo : 9141 ≤ k) (hhi : k ≤ 9150) :
    ∃ a ≤ k, (24 * a + 1).Prime ∧ (24 * (k - a) + 13).Prime := by
  interval_cases k
  · exact exists_9141
  · exact exists_9142
  · exact exists_9143
  · exact exists_9144
  · exact exists_9145
  · exact exists_9146
  · exact exists_9147
  · exact exists_9148
  · exact exists_9149
  · exact exists_9150

private theorem exists_of_range (k : ℕ) (hn : 9000 < k) (hN : k ≤ 9150) :
    ∃ a ≤ k, (24 * a + 1).Prime ∧ (24 * (k - a) + 13).Prime := by
  rcases Nat.lt_or_ge k 9021 with h9021 | h9021
  · exact exists_block_9001_9020 k (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h9021)
  rcases Nat.lt_or_ge k 9041 with h9041 | h9041
  · exact exists_block_9021_9040 k h9021 (Nat.lt_succ_iff.mp h9041)
  rcases Nat.lt_or_ge k 9061 with h9061 | h9061
  · exact exists_block_9041_9060 k h9041 (Nat.lt_succ_iff.mp h9061)
  rcases Nat.lt_or_ge k 9081 with h9081 | h9081
  · exact exists_block_9061_9080 k h9061 (Nat.lt_succ_iff.mp h9081)
  rcases Nat.lt_or_ge k 9101 with h9101 | h9101
  · exact exists_block_9081_9100 k h9081 (Nat.lt_succ_iff.mp h9101)
  rcases Nat.lt_or_ge k 9121 with h9121 | h9121
  · exact exists_block_9101_9120 k h9101 (Nat.lt_succ_iff.mp h9121)
  rcases Nat.lt_or_ge k 9141 with h9141 | h9141
  · exact exists_block_9121_9140 k h9121 (Nat.lt_succ_iff.mp h9141)
  exact exists_block_9141_9150 k h9141 hN

def H1 : Prop :=
  ∀ k : ℕ, 9000 < k → k ≤ 9150 → ∃ a ≤ k, (24 * a + 1).Prime ∧ (24 * (k - a) + 13).Prime

def H2 : Prop :=
  ∀ k : ℕ, 9150 < k → ∃ a ≤ k, (24 * a + 1).Prime ∧ (24 * (k - a) + 13).Prime

theorem H1_holds : H1 := by
  intro k hn hN
  exact exists_of_range k hn hN

theorem main : H1 → H2 → OMA.R_oeis_a071636_R1_H2_R1_H2_R1_H2_R1.H4 := by
  intro h1 h2 k hl
  rcases Nat.lt_or_ge 9150 k with h | h
  · exact h2 k h
  · exact h1 k hl h

end OMA.R_oeis_a071636_R1_H2_R1_H2_R1_H2_R1_H4_R1
