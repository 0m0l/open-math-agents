import OMAReductions.R_oeis_a325142_R1_H2_R1_H2_R1
import Mathlib

/-
  Every n with 9000 < n ≤ 9150 has k with n - k and n + k prime.
  The leftover is every n > 9150.
-/

namespace OMA.R_oeis_a325142_R1_H2_R1_H2_R1_H4_R1

private theorem exists_9001 : ∃ k : ℕ, (9001 - k).Prime ∧ (9001 + k).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_9002 : ∃ k : ℕ, (9002 - k).Prime ∧ (9002 + k).Prime :=
  ⟨39, by norm_num, by norm_num⟩
private theorem exists_9003 : ∃ k : ℕ, (9003 - k).Prime ∧ (9003 + k).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_9004 : ∃ k : ℕ, (9004 - k).Prime ∧ (9004 + k).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_9005 : ∃ k : ℕ, (9005 - k).Prime ∧ (9005 + k).Prime :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_9006 : ∃ k : ℕ, (9006 - k).Prime ∧ (9006 + k).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_9007 : ∃ k : ℕ, (9007 - k).Prime ∧ (9007 + k).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_9008 : ∃ k : ℕ, (9008 - k).Prime ∧ (9008 + k).Prime :=
  ⟨201, by norm_num, by norm_num⟩
private theorem exists_9009 : ∃ k : ℕ, (9009 - k).Prime ∧ (9009 + k).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_9010 : ∃ k : ℕ, (9010 - k).Prime ∧ (9010 + k).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_9011 : ∃ k : ℕ, (9011 - k).Prime ∧ (9011 + k).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_9012 : ∃ k : ℕ, (9012 - k).Prime ∧ (9012 + k).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_9013 : ∃ k : ℕ, (9013 - k).Prime ∧ (9013 + k).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_9014 : ∃ k : ℕ, (9014 - k).Prime ∧ (9014 + k).Prime :=
  ⟨15, by norm_num, by norm_num⟩
private theorem exists_9015 : ∃ k : ℕ, (9015 - k).Prime ∧ (9015 + k).Prime :=
  ⟨14, by norm_num, by norm_num⟩
private theorem exists_9016 : ∃ k : ℕ, (9016 - k).Prime ∧ (9016 + k).Prime :=
  ⟨75, by norm_num, by norm_num⟩
private theorem exists_9017 : ∃ k : ℕ, (9017 - k).Prime ∧ (9017 + k).Prime :=
  ⟨156, by norm_num, by norm_num⟩
private theorem exists_9018 : ∃ k : ℕ, (9018 - k).Prime ∧ (9018 + k).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_9019 : ∃ k : ℕ, (9019 - k).Prime ∧ (9019 + k).Prime :=
  ⟨48, by norm_num, by norm_num⟩
private theorem exists_9020 : ∃ k : ℕ, (9020 - k).Prime ∧ (9020 + k).Prime :=
  ⟨9, by norm_num, by norm_num⟩
private theorem exists_9021 : ∃ k : ℕ, (9021 - k).Prime ∧ (9021 + k).Prime :=
  ⟨8, by norm_num, by norm_num⟩
private theorem exists_9022 : ∃ k : ℕ, (9022 - k).Prime ∧ (9022 + k).Prime :=
  ⟨21, by norm_num, by norm_num⟩
private theorem exists_9023 : ∃ k : ℕ, (9023 - k).Prime ∧ (9023 + k).Prime :=
  ⟨186, by norm_num, by norm_num⟩
private theorem exists_9024 : ∃ k : ℕ, (9024 - k).Prime ∧ (9024 + k).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_9025 : ∃ k : ℕ, (9025 - k).Prime ∧ (9025 + k).Prime :=
  ⟨18, by norm_num, by norm_num⟩
private theorem exists_9026 : ∃ k : ℕ, (9026 - k).Prime ∧ (9026 + k).Prime :=
  ⟨15, by norm_num, by norm_num⟩
private theorem exists_9027 : ∃ k : ℕ, (9027 - k).Prime ∧ (9027 + k).Prime :=
  ⟨14, by norm_num, by norm_num⟩
private theorem exists_9028 : ∃ k : ℕ, (9028 - k).Prime ∧ (9028 + k).Prime :=
  ⟨15, by norm_num, by norm_num⟩
private theorem exists_9029 : ∃ k : ℕ, (9029 - k).Prime ∧ (9029 + k).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_9030 : ∃ k : ℕ, (9030 - k).Prime ∧ (9030 + k).Prime :=
  ⟨19, by norm_num, by norm_num⟩
private theorem exists_9031 : ∃ k : ℕ, (9031 - k).Prime ∧ (9031 + k).Prime :=
  ⟨18, by norm_num, by norm_num⟩
private theorem exists_9032 : ∃ k : ℕ, (9032 - k).Prime ∧ (9032 + k).Prime :=
  ⟨171, by norm_num, by norm_num⟩
private theorem exists_9033 : ∃ k : ℕ, (9033 - k).Prime ∧ (9033 + k).Prime :=
  ⟨26, by norm_num, by norm_num⟩
private theorem exists_9034 : ∃ k : ℕ, (9034 - k).Prime ∧ (9034 + k).Prime :=
  ⟨33, by norm_num, by norm_num⟩
private theorem exists_9035 : ∃ k : ℕ, (9035 - k).Prime ∧ (9035 + k).Prime :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_9036 : ∃ k : ℕ, (9036 - k).Prime ∧ (9036 + k).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_9037 : ∃ k : ℕ, (9037 - k).Prime ∧ (9037 + k).Prime :=
  ⟨30, by norm_num, by norm_num⟩
private theorem exists_9038 : ∃ k : ℕ, (9038 - k).Prime ∧ (9038 + k).Prime :=
  ⟨171, by norm_num, by norm_num⟩
private theorem exists_9039 : ∃ k : ℕ, (9039 - k).Prime ∧ (9039 + k).Prime :=
  ⟨10, by norm_num, by norm_num⟩
private theorem exists_9040 : ∃ k : ℕ, (9040 - k).Prime ∧ (9040 + k).Prime :=
  ⟨27, by norm_num, by norm_num⟩
private theorem exists_9041 : ∃ k : ℕ, (9041 - k).Prime ∧ (9041 + k).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_9042 : ∃ k : ℕ, (9042 - k).Prime ∧ (9042 + k).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_9043 : ∃ k : ℕ, (9043 - k).Prime ∧ (9043 + k).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_9044 : ∃ k : ℕ, (9044 - k).Prime ∧ (9044 + k).Prime :=
  ⟨15, by norm_num, by norm_num⟩
private theorem exists_9045 : ∃ k : ℕ, (9045 - k).Prime ∧ (9045 + k).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_9046 : ∃ k : ℕ, (9046 - k).Prime ∧ (9046 + k).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_9047 : ∃ k : ℕ, (9047 - k).Prime ∧ (9047 + k).Prime :=
  ⟨114, by norm_num, by norm_num⟩
private theorem exists_9048 : ∃ k : ℕ, (9048 - k).Prime ∧ (9048 + k).Prime :=
  ⟨19, by norm_num, by norm_num⟩
private theorem exists_9049 : ∃ k : ℕ, (9049 - k).Prime ∧ (9049 + k).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_9050 : ∃ k : ℕ, (9050 - k).Prime ∧ (9050 + k).Prime :=
  ⟨9, by norm_num, by norm_num⟩
private theorem exists_9051 : ∃ k : ℕ, (9051 - k).Prime ∧ (9051 + k).Prime :=
  ⟨8, by norm_num, by norm_num⟩
private theorem exists_9052 : ∃ k : ℕ, (9052 - k).Prime ∧ (9052 + k).Prime :=
  ⟨39, by norm_num, by norm_num⟩
private theorem exists_9053 : ∃ k : ℕ, (9053 - k).Prime ∧ (9053 + k).Prime :=
  ⟨84, by norm_num, by norm_num⟩
private theorem exists_9054 : ∃ k : ℕ, (9054 - k).Prime ∧ (9054 + k).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_9055 : ∃ k : ℕ, (9055 - k).Prime ∧ (9055 + k).Prime :=
  ⟨12, by norm_num, by norm_num⟩
private theorem exists_9056 : ∃ k : ℕ, (9056 - k).Prime ∧ (9056 + k).Prime :=
  ⟨105, by norm_num, by norm_num⟩
private theorem exists_9057 : ∃ k : ℕ, (9057 - k).Prime ∧ (9057 + k).Prime :=
  ⟨46, by norm_num, by norm_num⟩
private theorem exists_9058 : ∃ k : ℕ, (9058 - k).Prime ∧ (9058 + k).Prime :=
  ⟨9, by norm_num, by norm_num⟩
private theorem exists_9059 : ∃ k : ℕ, (9059 - k).Prime ∧ (9059 + k).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_9060 : ∃ k : ℕ, (9060 - k).Prime ∧ (9060 + k).Prime :=
  ⟨31, by norm_num, by norm_num⟩
private theorem exists_9061 : ∃ k : ℕ, (9061 - k).Prime ∧ (9061 + k).Prime :=
  ⟨48, by norm_num, by norm_num⟩
private theorem exists_9062 : ∃ k : ℕ, (9062 - k).Prime ∧ (9062 + k).Prime :=
  ⟨99, by norm_num, by norm_num⟩
private theorem exists_9063 : ∃ k : ℕ, (9063 - k).Prime ∧ (9063 + k).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_9064 : ∃ k : ℕ, (9064 - k).Prime ∧ (9064 + k).Prime :=
  ⟨63, by norm_num, by norm_num⟩
private theorem exists_9065 : ∃ k : ℕ, (9065 - k).Prime ∧ (9065 + k).Prime :=
  ⟨96, by norm_num, by norm_num⟩
private theorem exists_9066 : ∃ k : ℕ, (9066 - k).Prime ∧ (9066 + k).Prime :=
  ⟨25, by norm_num, by norm_num⟩
private theorem exists_9067 : ∃ k : ℕ, (9067 - k).Prime ∧ (9067 + k).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_9068 : ∃ k : ℕ, (9068 - k).Prime ∧ (9068 + k).Prime :=
  ⟨69, by norm_num, by norm_num⟩
private theorem exists_9069 : ∃ k : ℕ, (9069 - k).Prime ∧ (9069 + k).Prime :=
  ⟨40, by norm_num, by norm_num⟩
private theorem exists_9070 : ∃ k : ℕ, (9070 - k).Prime ∧ (9070 + k).Prime :=
  ⟨21, by norm_num, by norm_num⟩
private theorem exists_9071 : ∃ k : ℕ, (9071 - k).Prime ∧ (9071 + k).Prime :=
  ⟨102, by norm_num, by norm_num⟩
private theorem exists_9072 : ∃ k : ℕ, (9072 - k).Prime ∧ (9072 + k).Prime :=
  ⟨31, by norm_num, by norm_num⟩
private theorem exists_9073 : ∃ k : ℕ, (9073 - k).Prime ∧ (9073 + k).Prime :=
  ⟨30, by norm_num, by norm_num⟩
private theorem exists_9074 : ∃ k : ℕ, (9074 - k).Prime ∧ (9074 + k).Prime :=
  ⟨63, by norm_num, by norm_num⟩
private theorem exists_9075 : ∃ k : ℕ, (9075 - k).Prime ∧ (9075 + k).Prime :=
  ⟨16, by norm_num, by norm_num⟩
private theorem exists_9076 : ∃ k : ℕ, (9076 - k).Prime ∧ (9076 + k).Prime :=
  ⟨27, by norm_num, by norm_num⟩
private theorem exists_9077 : ∃ k : ℕ, (9077 - k).Prime ∧ (9077 + k).Prime :=
  ⟨126, by norm_num, by norm_num⟩
private theorem exists_9078 : ∃ k : ℕ, (9078 - k).Prime ∧ (9078 + k).Prime :=
  ⟨49, by norm_num, by norm_num⟩
private theorem exists_9079 : ∃ k : ℕ, (9079 - k).Prime ∧ (9079 + k).Prime :=
  ⟨12, by norm_num, by norm_num⟩
private theorem exists_9080 : ∃ k : ℕ, (9080 - k).Prime ∧ (9080 + k).Prime :=
  ⟨81, by norm_num, by norm_num⟩
private theorem exists_9081 : ∃ k : ℕ, (9081 - k).Prime ∧ (9081 + k).Prime :=
  ⟨22, by norm_num, by norm_num⟩
private theorem exists_9082 : ∃ k : ℕ, (9082 - k).Prime ∧ (9082 + k).Prime :=
  ⟨69, by norm_num, by norm_num⟩
private theorem exists_9083 : ∃ k : ℕ, (9083 - k).Prime ∧ (9083 + k).Prime :=
  ⟨54, by norm_num, by norm_num⟩
private theorem exists_9084 : ∃ k : ℕ, (9084 - k).Prime ∧ (9084 + k).Prime :=
  ⟨25, by norm_num, by norm_num⟩
private theorem exists_9085 : ∃ k : ℕ, (9085 - k).Prime ∧ (9085 + k).Prime :=
  ⟨18, by norm_num, by norm_num⟩
private theorem exists_9086 : ∃ k : ℕ, (9086 - k).Prime ∧ (9086 + k).Prime :=
  ⟨75, by norm_num, by norm_num⟩
private theorem exists_9087 : ∃ k : ℕ, (9087 - k).Prime ∧ (9087 + k).Prime :=
  ⟨46, by norm_num, by norm_num⟩
private theorem exists_9088 : ∃ k : ℕ, (9088 - k).Prime ∧ (9088 + k).Prime :=
  ⟨21, by norm_num, by norm_num⟩
private theorem exists_9089 : ∃ k : ℕ, (9089 - k).Prime ∧ (9089 + k).Prime :=
  ⟨48, by norm_num, by norm_num⟩
private theorem exists_9090 : ∃ k : ℕ, (9090 - k).Prime ∧ (9090 + k).Prime :=
  ⟨47, by norm_num, by norm_num⟩
private theorem exists_9091 : ∃ k : ℕ, (9091 - k).Prime ∧ (9091 + k).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_9092 : ∃ k : ℕ, (9092 - k).Prime ∧ (9092 + k).Prime :=
  ⟨81, by norm_num, by norm_num⟩
private theorem exists_9093 : ∃ k : ℕ, (9093 - k).Prime ∧ (9093 + k).Prime :=
  ⟨34, by norm_num, by norm_num⟩
private theorem exists_9094 : ∃ k : ℕ, (9094 - k).Prime ∧ (9094 + k).Prime :=
  ⟨87, by norm_num, by norm_num⟩
private theorem exists_9095 : ∃ k : ℕ, (9095 - k).Prime ∧ (9095 + k).Prime :=
  ⟨66, by norm_num, by norm_num⟩
private theorem exists_9096 : ∃ k : ℕ, (9096 - k).Prime ∧ (9096 + k).Prime :=
  ⟨37, by norm_num, by norm_num⟩
private theorem exists_9097 : ∃ k : ℕ, (9097 - k).Prime ∧ (9097 + k).Prime :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_9098 : ∃ k : ℕ, (9098 - k).Prime ∧ (9098 + k).Prime :=
  ⟨39, by norm_num, by norm_num⟩
private theorem exists_9099 : ∃ k : ℕ, (9099 - k).Prime ∧ (9099 + k).Prime :=
  ⟨58, by norm_num, by norm_num⟩
private theorem exists_9100 : ∃ k : ℕ, (9100 - k).Prime ∧ (9100 + k).Prime :=
  ⟨9, by norm_num, by norm_num⟩
private theorem exists_9101 : ∃ k : ℕ, (9101 - k).Prime ∧ (9101 + k).Prime :=
  ⟨60, by norm_num, by norm_num⟩
private theorem exists_9102 : ∃ k : ℕ, (9102 - k).Prime ∧ (9102 + k).Prime :=
  ⟨35, by norm_num, by norm_num⟩
private theorem exists_9103 : ∃ k : ℕ, (9103 - k).Prime ∧ (9103 + k).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_9104 : ∃ k : ℕ, (9104 - k).Prime ∧ (9104 + k).Prime :=
  ⟨105, by norm_num, by norm_num⟩
private theorem exists_9105 : ∃ k : ℕ, (9105 - k).Prime ∧ (9105 + k).Prime :=
  ⟨46, by norm_num, by norm_num⟩
private theorem exists_9106 : ∃ k : ℕ, (9106 - k).Prime ∧ (9106 + k).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_9107 : ∃ k : ℕ, (9107 - k).Prime ∧ (9107 + k).Prime :=
  ⟨66, by norm_num, by norm_num⟩
private theorem exists_9108 : ∃ k : ℕ, (9108 - k).Prime ∧ (9108 + k).Prime :=
  ⟨49, by norm_num, by norm_num⟩
private theorem exists_9109 : ∃ k : ℕ, (9109 - k).Prime ∧ (9109 + k).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_9110 : ∃ k : ℕ, (9110 - k).Prime ∧ (9110 + k).Prime :=
  ⟨51, by norm_num, by norm_num⟩
private theorem exists_9111 : ∃ k : ℕ, (9111 - k).Prime ∧ (9111 + k).Prime :=
  ⟨62, by norm_num, by norm_num⟩
private theorem exists_9112 : ∃ k : ℕ, (9112 - k).Prime ∧ (9112 + k).Prime :=
  ⟨21, by norm_num, by norm_num⟩
private theorem exists_9113 : ∃ k : ℕ, (9113 - k).Prime ∧ (9113 + k).Prime :=
  ⟨114, by norm_num, by norm_num⟩
private theorem exists_9114 : ∃ k : ℕ, (9114 - k).Prime ∧ (9114 + k).Prime :=
  ⟨23, by norm_num, by norm_num⟩
private theorem exists_9115 : ∃ k : ℕ, (9115 - k).Prime ∧ (9115 + k).Prime :=
  ⟨12, by norm_num, by norm_num⟩
private theorem exists_9116 : ∃ k : ℕ, (9116 - k).Prime ∧ (9116 + k).Prime :=
  ⟨57, by norm_num, by norm_num⟩
private theorem exists_9117 : ∃ k : ℕ, (9117 - k).Prime ∧ (9117 + k).Prime :=
  ⟨104, by norm_num, by norm_num⟩
private theorem exists_9118 : ∃ k : ℕ, (9118 - k).Prime ∧ (9118 + k).Prime :=
  ⟨9, by norm_num, by norm_num⟩
private theorem exists_9119 : ∃ k : ℕ, (9119 - k).Prime ∧ (9119 + k).Prime :=
  ⟨90, by norm_num, by norm_num⟩
private theorem exists_9120 : ∃ k : ℕ, (9120 - k).Prime ∧ (9120 + k).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_9121 : ∃ k : ℕ, (9121 - k).Prime ∧ (9121 + k).Prime :=
  ⟨12, by norm_num, by norm_num⟩
private theorem exists_9122 : ∃ k : ℕ, (9122 - k).Prime ∧ (9122 + k).Prime :=
  ⟨81, by norm_num, by norm_num⟩
private theorem exists_9123 : ∃ k : ℕ, (9123 - k).Prime ∧ (9123 + k).Prime :=
  ⟨14, by norm_num, by norm_num⟩
private theorem exists_9124 : ∃ k : ℕ, (9124 - k).Prime ∧ (9124 + k).Prime :=
  ⟨33, by norm_num, by norm_num⟩
private theorem exists_9125 : ∃ k : ℕ, (9125 - k).Prime ∧ (9125 + k).Prime :=
  ⟨84, by norm_num, by norm_num⟩
private theorem exists_9126 : ∃ k : ℕ, (9126 - k).Prime ∧ (9126 + k).Prime :=
  ⟨35, by norm_num, by norm_num⟩
private theorem exists_9127 : ∃ k : ℕ, (9127 - k).Prime ∧ (9127 + k).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_9128 : ∃ k : ℕ, (9128 - k).Prime ∧ (9128 + k).Prime :=
  ⟨99, by norm_num, by norm_num⟩
private theorem exists_9129 : ∃ k : ℕ, (9129 - k).Prime ∧ (9129 + k).Prime :=
  ⟨70, by norm_num, by norm_num⟩
private theorem exists_9130 : ∃ k : ℕ, (9130 - k).Prime ∧ (9130 + k).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_9131 : ∃ k : ℕ, (9131 - k).Prime ∧ (9131 + k).Prime :=
  ⟨72, by norm_num, by norm_num⟩
private theorem exists_9132 : ∃ k : ℕ, (9132 - k).Prime ∧ (9132 + k).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_9133 : ∃ k : ℕ, (9133 - k).Prime ∧ (9133 + k).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_9134 : ∃ k : ℕ, (9134 - k).Prime ∧ (9134 + k).Prime :=
  ⟨75, by norm_num, by norm_num⟩
private theorem exists_9135 : ∃ k : ℕ, (9135 - k).Prime ∧ (9135 + k).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_9136 : ∃ k : ℕ, (9136 - k).Prime ∧ (9136 + k).Prime :=
  ⟨45, by norm_num, by norm_num⟩
private theorem exists_9137 : ∃ k : ℕ, (9137 - k).Prime ∧ (9137 + k).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_9138 : ∃ k : ℕ, (9138 - k).Prime ∧ (9138 + k).Prime :=
  ⟨35, by norm_num, by norm_num⟩
private theorem exists_9139 : ∃ k : ℕ, (9139 - k).Prime ∧ (9139 + k).Prime :=
  ⟨12, by norm_num, by norm_num⟩
private theorem exists_9140 : ∃ k : ℕ, (9140 - k).Prime ∧ (9140 + k).Prime :=
  ⟨81, by norm_num, by norm_num⟩
private theorem exists_9141 : ∃ k : ℕ, (9141 - k).Prime ∧ (9141 + k).Prime :=
  ⟨32, by norm_num, by norm_num⟩
private theorem exists_9142 : ∃ k : ℕ, (9142 - k).Prime ∧ (9142 + k).Prime :=
  ⟨9, by norm_num, by norm_num⟩
private theorem exists_9143 : ∃ k : ℕ, (9143 - k).Prime ∧ (9143 + k).Prime :=
  ⟨84, by norm_num, by norm_num⟩
private theorem exists_9144 : ∃ k : ℕ, (9144 - k).Prime ∧ (9144 + k).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_9145 : ∃ k : ℕ, (9145 - k).Prime ∧ (9145 + k).Prime :=
  ⟨12, by norm_num, by norm_num⟩
private theorem exists_9146 : ∃ k : ℕ, (9146 - k).Prime ∧ (9146 + k).Prime :=
  ⟨135, by norm_num, by norm_num⟩
private theorem exists_9147 : ∃ k : ℕ, (9147 - k).Prime ∧ (9147 + k).Prime :=
  ⟨10, by norm_num, by norm_num⟩
private theorem exists_9148 : ∃ k : ℕ, (9148 - k).Prime ∧ (9148 + k).Prime :=
  ⟨39, by norm_num, by norm_num⟩
private theorem exists_9149 : ∃ k : ℕ, (9149 - k).Prime ∧ (9149 + k).Prime :=
  ⟨12, by norm_num, by norm_num⟩
private theorem exists_9150 : ∃ k : ℕ, (9150 - k).Prime ∧ (9150 + k).Prime :=
  ⟨23, by norm_num, by norm_num⟩
private theorem exists_block_9001_9020 (n : ℕ) (hlo : 9001 ≤ n) (hhi : n ≤ 9020) :
    ∃ k : ℕ, (n - k).Prime ∧ (n + k).Prime := by
  interval_cases n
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
private theorem exists_block_9021_9040 (n : ℕ) (hlo : 9021 ≤ n) (hhi : n ≤ 9040) :
    ∃ k : ℕ, (n - k).Prime ∧ (n + k).Prime := by
  interval_cases n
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
private theorem exists_block_9041_9060 (n : ℕ) (hlo : 9041 ≤ n) (hhi : n ≤ 9060) :
    ∃ k : ℕ, (n - k).Prime ∧ (n + k).Prime := by
  interval_cases n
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
private theorem exists_block_9061_9080 (n : ℕ) (hlo : 9061 ≤ n) (hhi : n ≤ 9080) :
    ∃ k : ℕ, (n - k).Prime ∧ (n + k).Prime := by
  interval_cases n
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
private theorem exists_block_9081_9100 (n : ℕ) (hlo : 9081 ≤ n) (hhi : n ≤ 9100) :
    ∃ k : ℕ, (n - k).Prime ∧ (n + k).Prime := by
  interval_cases n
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
private theorem exists_block_9101_9120 (n : ℕ) (hlo : 9101 ≤ n) (hhi : n ≤ 9120) :
    ∃ k : ℕ, (n - k).Prime ∧ (n + k).Prime := by
  interval_cases n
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
private theorem exists_block_9121_9140 (n : ℕ) (hlo : 9121 ≤ n) (hhi : n ≤ 9140) :
    ∃ k : ℕ, (n - k).Prime ∧ (n + k).Prime := by
  interval_cases n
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
private theorem exists_block_9141_9150 (n : ℕ) (hlo : 9141 ≤ n) (hhi : n ≤ 9150) :
    ∃ k : ℕ, (n - k).Prime ∧ (n + k).Prime := by
  interval_cases n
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

private theorem exists_of_range (n : ℕ) (hn : 9000 < n) (hN : n ≤ 9150) :
    ∃ k : ℕ, (n - k).Prime ∧ (n + k).Prime := by
  rcases Nat.lt_or_ge n 9021 with h9021 | h9021
  · exact exists_block_9001_9020 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h9021)
  rcases Nat.lt_or_ge n 9041 with h9041 | h9041
  · exact exists_block_9021_9040 n h9021 (Nat.lt_succ_iff.mp h9041)
  rcases Nat.lt_or_ge n 9061 with h9061 | h9061
  · exact exists_block_9041_9060 n h9041 (Nat.lt_succ_iff.mp h9061)
  rcases Nat.lt_or_ge n 9081 with h9081 | h9081
  · exact exists_block_9061_9080 n h9061 (Nat.lt_succ_iff.mp h9081)
  rcases Nat.lt_or_ge n 9101 with h9101 | h9101
  · exact exists_block_9081_9100 n h9081 (Nat.lt_succ_iff.mp h9101)
  rcases Nat.lt_or_ge n 9121 with h9121 | h9121
  · exact exists_block_9101_9120 n h9101 (Nat.lt_succ_iff.mp h9121)
  rcases Nat.lt_or_ge n 9141 with h9141 | h9141
  · exact exists_block_9121_9140 n h9121 (Nat.lt_succ_iff.mp h9141)
  exact exists_block_9141_9150 n h9141 hN

def H1 : Prop :=
  ∀ n : ℕ, 9000 < n → n ≤ 9150 → ∃ k : ℕ, (n - k).Prime ∧ (n + k).Prime

def H2 : Prop :=
  ∀ n : ℕ, 9150 < n → 2 ≤ n → ∃ k : ℕ, (n - k).Prime ∧ (n + k).Prime

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a325142_R1_H2_R1_H2_R1.H4 := by
  intro h1 h2 n hl h2n
  rcases Nat.lt_or_ge 9150 n with h | h
  · exact h2 n h h2n
  · exact h1 n hl h

end OMA.R_oeis_a325142_R1_H2_R1_H2_R1_H4_R1
