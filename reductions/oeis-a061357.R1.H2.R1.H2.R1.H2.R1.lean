import OMAReductions.R_oeis_a061357_R1_H2_R1_H2_R1
import Mathlib

/-
  Every n with 6020 < n ≤ 6170: there is 0 < k < n with n - k and n + k prime.
  The leftover is every n > 6170.
-/

namespace OMA.R_oeis_a061357_R1_H2_R1_H2_R1_H2_R1

private theorem exists_6021 : ∃ k : ℕ, 0 < k ∧ k < 6021 ∧ (6021 - k).Prime ∧ (6021 + k).Prime :=
  ⟨68, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6022 : ∃ k : ℕ, 0 < k ∧ k < 6022 ∧ (6022 - k).Prime ∧ (6022 + k).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6023 : ∃ k : ℕ, 0 < k ∧ k < 6023 ∧ (6023 - k).Prime ∧ (6023 + k).Prime :=
  ⟨120, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6024 : ∃ k : ℕ, 0 < k ∧ k < 6024 ∧ (6024 - k).Prime ∧ (6024 + k).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6025 : ∃ k : ℕ, 0 < k ∧ k < 6025 ∧ (6025 - k).Prime ∧ (6025 + k).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6026 : ∃ k : ℕ, 0 < k ∧ k < 6026 ∧ (6026 - k).Prime ∧ (6026 + k).Prime :=
  ⟨87, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6027 : ∃ k : ℕ, 0 < k ∧ k < 6027 ∧ (6027 - k).Prime ∧ (6027 + k).Prime :=
  ⟨16, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6028 : ∃ k : ℕ, 0 < k ∧ k < 6028 ∧ (6028 - k).Prime ∧ (6028 + k).Prime :=
  ⟨105, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6029 : ∃ k : ℕ, 0 < k ∧ k < 6029 ∧ (6029 - k).Prime ∧ (6029 + k).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6030 : ∃ k : ℕ, 0 < k ∧ k < 6030 ∧ (6030 - k).Prime ∧ (6030 + k).Prime :=
  ⟨23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6031 : ∃ k : ℕ, 0 < k ∧ k < 6031 ∧ (6031 - k).Prime ∧ (6031 + k).Prime :=
  ⟨180, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6032 : ∃ k : ℕ, 0 < k ∧ k < 6032 ∧ (6032 - k).Prime ∧ (6032 + k).Prime :=
  ⟨21, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6033 : ∃ k : ℕ, 0 < k ∧ k < 6033 ∧ (6033 - k).Prime ∧ (6033 + k).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6034 : ∃ k : ℕ, 0 < k ∧ k < 6034 ∧ (6034 - k).Prime ∧ (6034 + k).Prime :=
  ⟨165, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6035 : ∃ k : ℕ, 0 < k ∧ k < 6035 ∧ (6035 - k).Prime ∧ (6035 + k).Prime :=
  ⟨54, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6036 : ∃ k : ℕ, 0 < k ∧ k < 6036 ∧ (6036 - k).Prime ∧ (6036 + k).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6037 : ∃ k : ℕ, 0 < k ∧ k < 6037 ∧ (6037 - k).Prime ∧ (6037 + k).Prime :=
  ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6038 : ∃ k : ℕ, 0 < k ∧ k < 6038 ∧ (6038 - k).Prime ∧ (6038 + k).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6039 : ∃ k : ℕ, 0 < k ∧ k < 6039 ∧ (6039 - k).Prime ∧ (6039 + k).Prime :=
  ⟨28, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6040 : ∃ k : ℕ, 0 < k ∧ k < 6040 ∧ (6040 - k).Prime ∧ (6040 + k).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6041 : ∃ k : ℕ, 0 < k ∧ k < 6041 ∧ (6041 - k).Prime ∧ (6041 + k).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6042 : ∃ k : ℕ, 0 < k ∧ k < 6042 ∧ (6042 - k).Prime ∧ (6042 + k).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6043 : ∃ k : ℕ, 0 < k ∧ k < 6043 ∧ (6043 - k).Prime ∧ (6043 + k).Prime :=
  ⟨36, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6044 : ∃ k : ℕ, 0 < k ∧ k < 6044 ∧ (6044 - k).Prime ∧ (6044 + k).Prime :=
  ⟨57, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6045 : ∃ k : ℕ, 0 < k ∧ k < 6045 ∧ (6045 - k).Prime ∧ (6045 + k).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6046 : ∃ k : ℕ, 0 < k ∧ k < 6046 ∧ (6046 - k).Prime ∧ (6046 + k).Prime :=
  ⟨165, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6047 : ∃ k : ℕ, 0 < k ∧ k < 6047 ∧ (6047 - k).Prime ∧ (6047 + k).Prime :=
  ⟨66, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6048 : ∃ k : ℕ, 0 < k ∧ k < 6048 ∧ (6048 - k).Prime ∧ (6048 + k).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6049 : ∃ k : ℕ, 0 < k ∧ k < 6049 ∧ (6049 - k).Prime ∧ (6049 + k).Prime :=
  ⟨42, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6050 : ∃ k : ℕ, 0 < k ∧ k < 6050 ∧ (6050 - k).Prime ∧ (6050 + k).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6051 : ∃ k : ℕ, 0 < k ∧ k < 6051 ∧ (6051 - k).Prime ∧ (6051 + k).Prime :=
  ⟨22, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6052 : ∃ k : ℕ, 0 < k ∧ k < 6052 ∧ (6052 - k).Prime ∧ (6052 + k).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6053 : ∃ k : ℕ, 0 < k ∧ k < 6053 ∧ (6053 - k).Prime ∧ (6053 + k).Prime :=
  ⟨150, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6054 : ∃ k : ℕ, 0 < k ∧ k < 6054 ∧ (6054 - k).Prime ∧ (6054 + k).Prime :=
  ⟨25, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6055 : ∃ k : ℕ, 0 < k ∧ k < 6055 ∧ (6055 - k).Prime ∧ (6055 + k).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6056 : ∃ k : ℕ, 0 < k ∧ k < 6056 ∧ (6056 - k).Prime ∧ (6056 + k).Prime :=
  ⟨45, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6057 : ∃ k : ℕ, 0 < k ∧ k < 6057 ∧ (6057 - k).Prime ∧ (6057 + k).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6058 : ∃ k : ℕ, 0 < k ∧ k < 6058 ∧ (6058 - k).Prime ∧ (6058 + k).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6059 : ∃ k : ℕ, 0 < k ∧ k < 6059 ∧ (6059 - k).Prime ∧ (6059 + k).Prime :=
  ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6060 : ∃ k : ℕ, 0 < k ∧ k < 6060 ∧ (6060 - k).Prime ∧ (6060 + k).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6061 : ∃ k : ℕ, 0 < k ∧ k < 6061 ∧ (6061 - k).Prime ∧ (6061 + k).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6062 : ∃ k : ℕ, 0 < k ∧ k < 6062 ∧ (6062 - k).Prime ∧ (6062 + k).Prime :=
  ⟨51, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6063 : ∃ k : ℕ, 0 < k ∧ k < 6063 ∧ (6063 - k).Prime ∧ (6063 + k).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6064 : ∃ k : ℕ, 0 < k ∧ k < 6064 ∧ (6064 - k).Prime ∧ (6064 + k).Prime :=
  ⟨27, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6065 : ∃ k : ℕ, 0 < k ∧ k < 6065 ∧ (6065 - k).Prime ∧ (6065 + k).Prime :=
  ⟨36, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6066 : ∃ k : ℕ, 0 < k ∧ k < 6066 ∧ (6066 - k).Prime ∧ (6066 + k).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6067 : ∃ k : ℕ, 0 < k ∧ k < 6067 ∧ (6067 - k).Prime ∧ (6067 + k).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6068 : ∃ k : ℕ, 0 < k ∧ k < 6068 ∧ (6068 - k).Prime ∧ (6068 + k).Prime :=
  ⟨21, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6069 : ∃ k : ℕ, 0 < k ∧ k < 6069 ∧ (6069 - k).Prime ∧ (6069 + k).Prime :=
  ⟨22, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6070 : ∃ k : ℕ, 0 < k ∧ k < 6070 ∧ (6070 - k).Prime ∧ (6070 + k).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6071 : ∃ k : ℕ, 0 < k ∧ k < 6071 ∧ (6071 - k).Prime ∧ (6071 + k).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6072 : ∃ k : ℕ, 0 < k ∧ k < 6072 ∧ (6072 - k).Prime ∧ (6072 + k).Prime :=
  ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6073 : ∃ k : ℕ, 0 < k ∧ k < 6073 ∧ (6073 - k).Prime ∧ (6073 + k).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6074 : ∃ k : ℕ, 0 < k ∧ k < 6074 ∧ (6074 - k).Prime ∧ (6074 + k).Prime :=
  ⟨27, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6075 : ∃ k : ℕ, 0 < k ∧ k < 6075 ∧ (6075 - k).Prime ∧ (6075 + k).Prime :=
  ⟨38, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6076 : ∃ k : ℕ, 0 < k ∧ k < 6076 ∧ (6076 - k).Prime ∧ (6076 + k).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6077 : ∃ k : ℕ, 0 < k ∧ k < 6077 ∧ (6077 - k).Prime ∧ (6077 + k).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6078 : ∃ k : ℕ, 0 < k ∧ k < 6078 ∧ (6078 - k).Prime ∧ (6078 + k).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6079 : ∃ k : ℕ, 0 < k ∧ k < 6079 ∧ (6079 - k).Prime ∧ (6079 + k).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6080 : ∃ k : ℕ, 0 < k ∧ k < 6080 ∧ (6080 - k).Prime ∧ (6080 + k).Prime :=
  ⟨33, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6081 : ∃ k : ℕ, 0 < k ∧ k < 6081 ∧ (6081 - k).Prime ∧ (6081 + k).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6082 : ∃ k : ℕ, 0 < k ∧ k < 6082 ∧ (6082 - k).Prime ∧ (6082 + k).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6083 : ∃ k : ℕ, 0 < k ∧ k < 6083 ∧ (6083 - k).Prime ∧ (6083 + k).Prime :=
  ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6084 : ∃ k : ℕ, 0 < k ∧ k < 6084 ∧ (6084 - k).Prime ∧ (6084 + k).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6085 : ∃ k : ℕ, 0 < k ∧ k < 6085 ∧ (6085 - k).Prime ∧ (6085 + k).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6086 : ∃ k : ℕ, 0 < k ∧ k < 6086 ∧ (6086 - k).Prime ∧ (6086 + k).Prime :=
  ⟨57, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6087 : ∃ k : ℕ, 0 < k ∧ k < 6087 ∧ (6087 - k).Prime ∧ (6087 + k).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6088 : ∃ k : ℕ, 0 < k ∧ k < 6088 ∧ (6088 - k).Prime ∧ (6088 + k).Prime :=
  ⟨45, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6089 : ∃ k : ℕ, 0 < k ∧ k < 6089 ∧ (6089 - k).Prime ∧ (6089 + k).Prime :=
  ⟨42, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6090 : ∃ k : ℕ, 0 < k ∧ k < 6090 ∧ (6090 - k).Prime ∧ (6090 + k).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6091 : ∃ k : ℕ, 0 < k ∧ k < 6091 ∧ (6091 - k).Prime ∧ (6091 + k).Prime :=
  ⟨138, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6092 : ∃ k : ℕ, 0 < k ∧ k < 6092 ∧ (6092 - k).Prime ∧ (6092 + k).Prime :=
  ⟨39, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6093 : ∃ k : ℕ, 0 < k ∧ k < 6093 ∧ (6093 - k).Prime ∧ (6093 + k).Prime :=
  ⟨20, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6094 : ∃ k : ℕ, 0 < k ∧ k < 6094 ∧ (6094 - k).Prime ∧ (6094 + k).Prime :=
  ⟨27, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6095 : ∃ k : ℕ, 0 < k ∧ k < 6095 ∧ (6095 - k).Prime ∧ (6095 + k).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6096 : ∃ k : ℕ, 0 < k ∧ k < 6096 ∧ (6096 - k).Prime ∧ (6096 + k).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6097 : ∃ k : ℕ, 0 < k ∧ k < 6097 ∧ (6097 - k).Prime ∧ (6097 + k).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6098 : ∃ k : ℕ, 0 < k ∧ k < 6098 ∧ (6098 - k).Prime ∧ (6098 + k).Prime :=
  ⟨45, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6099 : ∃ k : ℕ, 0 < k ∧ k < 6099 ∧ (6099 - k).Prime ∧ (6099 + k).Prime :=
  ⟨32, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6100 : ∃ k : ℕ, 0 < k ∧ k < 6100 ∧ (6100 - k).Prime ∧ (6100 + k).Prime :=
  ⟨21, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6101 : ∃ k : ℕ, 0 < k ∧ k < 6101 ∧ (6101 - k).Prime ∧ (6101 + k).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6102 : ∃ k : ℕ, 0 < k ∧ k < 6102 ∧ (6102 - k).Prime ∧ (6102 + k).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6103 : ∃ k : ℕ, 0 < k ∧ k < 6103 ∧ (6103 - k).Prime ∧ (6103 + k).Prime :=
  ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6104 : ∃ k : ℕ, 0 < k ∧ k < 6104 ∧ (6104 - k).Prime ∧ (6104 + k).Prime :=
  ⟨93, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6105 : ∃ k : ℕ, 0 < k ∧ k < 6105 ∧ (6105 - k).Prime ∧ (6105 + k).Prime :=
  ⟨16, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6106 : ∃ k : ℕ, 0 < k ∧ k < 6106 ∧ (6106 - k).Prime ∧ (6106 + k).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6107 : ∃ k : ℕ, 0 < k ∧ k < 6107 ∧ (6107 - k).Prime ∧ (6107 + k).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6108 : ∃ k : ℕ, 0 < k ∧ k < 6108 ∧ (6108 - k).Prime ∧ (6108 + k).Prime :=
  ⟨35, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6109 : ∃ k : ℕ, 0 < k ∧ k < 6109 ∧ (6109 - k).Prime ∧ (6109 + k).Prime :=
  ⟨42, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6110 : ∃ k : ℕ, 0 < k ∧ k < 6110 ∧ (6110 - k).Prime ∧ (6110 + k).Prime :=
  ⟨21, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6111 : ∃ k : ℕ, 0 < k ∧ k < 6111 ∧ (6111 - k).Prime ∧ (6111 + k).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6112 : ∃ k : ℕ, 0 < k ∧ k < 6112 ∧ (6112 - k).Prime ∧ (6112 + k).Prime :=
  ⟨21, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6113 : ∃ k : ℕ, 0 < k ∧ k < 6113 ∧ (6113 - k).Prime ∧ (6113 + k).Prime :=
  ⟨60, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6114 : ∃ k : ℕ, 0 < k ∧ k < 6114 ∧ (6114 - k).Prime ∧ (6114 + k).Prime :=
  ⟨85, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6115 : ∃ k : ℕ, 0 < k ∧ k < 6115 ∧ (6115 - k).Prime ∧ (6115 + k).Prime :=
  ⟨36, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6116 : ∃ k : ℕ, 0 < k ∧ k < 6116 ∧ (6116 - k).Prime ∧ (6116 + k).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6117 : ∃ k : ℕ, 0 < k ∧ k < 6117 ∧ (6117 - k).Prime ∧ (6117 + k).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6118 : ∃ k : ℕ, 0 < k ∧ k < 6118 ∧ (6118 - k).Prime ∧ (6118 + k).Prime :=
  ⟨45, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6119 : ∃ k : ℕ, 0 < k ∧ k < 6119 ∧ (6119 - k).Prime ∧ (6119 + k).Prime :=
  ⟨138, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6120 : ∃ k : ℕ, 0 < k ∧ k < 6120 ∧ (6120 - k).Prime ∧ (6120 + k).Prime :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6121 : ∃ k : ℕ, 0 < k ∧ k < 6121 ∧ (6121 - k).Prime ∧ (6121 + k).Prime :=
  ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6122 : ∃ k : ℕ, 0 < k ∧ k < 6122 ∧ (6122 - k).Prime ∧ (6122 + k).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6123 : ∃ k : ℕ, 0 < k ∧ k < 6123 ∧ (6123 - k).Prime ∧ (6123 + k).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6124 : ∃ k : ℕ, 0 < k ∧ k < 6124 ∧ (6124 - k).Prime ∧ (6124 + k).Prime :=
  ⟨87, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6125 : ∃ k : ℕ, 0 < k ∧ k < 6125 ∧ (6125 - k).Prime ∧ (6125 + k).Prime :=
  ⟨72, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6126 : ∃ k : ℕ, 0 < k ∧ k < 6126 ∧ (6126 - k).Prime ∧ (6126 + k).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6127 : ∃ k : ℕ, 0 < k ∧ k < 6127 ∧ (6127 - k).Prime ∧ (6127 + k).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6128 : ∃ k : ℕ, 0 < k ∧ k < 6128 ∧ (6128 - k).Prime ∧ (6128 + k).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6129 : ∃ k : ℕ, 0 < k ∧ k < 6129 ∧ (6129 - k).Prime ∧ (6129 + k).Prime :=
  ⟨82, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6130 : ∃ k : ℕ, 0 < k ∧ k < 6130 ∧ (6130 - k).Prime ∧ (6130 + k).Prime :=
  ⟨87, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6131 : ∃ k : ℕ, 0 < k ∧ k < 6131 ∧ (6131 - k).Prime ∧ (6131 + k).Prime :=
  ⟨42, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6132 : ∃ k : ℕ, 0 < k ∧ k < 6132 ∧ (6132 - k).Prime ∧ (6132 + k).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6133 : ∃ k : ℕ, 0 < k ∧ k < 6133 ∧ (6133 - k).Prime ∧ (6133 + k).Prime :=
  ⟨66, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6134 : ∃ k : ℕ, 0 < k ∧ k < 6134 ∧ (6134 - k).Prime ∧ (6134 + k).Prime :=
  ⟨87, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6135 : ∃ k : ℕ, 0 < k ∧ k < 6135 ∧ (6135 - k).Prime ∧ (6135 + k).Prime :=
  ⟨62, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6136 : ∃ k : ℕ, 0 < k ∧ k < 6136 ∧ (6136 - k).Prime ∧ (6136 + k).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6137 : ∃ k : ℕ, 0 < k ∧ k < 6137 ∧ (6137 - k).Prime ∧ (6137 + k).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6138 : ∃ k : ℕ, 0 < k ∧ k < 6138 ∧ (6138 - k).Prime ∧ (6138 + k).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6139 : ∃ k : ℕ, 0 < k ∧ k < 6139 ∧ (6139 - k).Prime ∧ (6139 + k).Prime :=
  ⟨60, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6140 : ∃ k : ℕ, 0 < k ∧ k < 6140 ∧ (6140 - k).Prime ∧ (6140 + k).Prime :=
  ⟨129, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6141 : ∃ k : ℕ, 0 < k ∧ k < 6141 ∧ (6141 - k).Prime ∧ (6141 + k).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6142 : ∃ k : ℕ, 0 < k ∧ k < 6142 ∧ (6142 - k).Prime ∧ (6142 + k).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6143 : ∃ k : ℕ, 0 < k ∧ k < 6143 ∧ (6143 - k).Prime ∧ (6143 + k).Prime :=
  ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6144 : ∃ k : ℕ, 0 < k ∧ k < 6144 ∧ (6144 - k).Prime ∧ (6144 + k).Prime :=
  ⟨53, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6145 : ∃ k : ℕ, 0 < k ∧ k < 6145 ∧ (6145 - k).Prime ∧ (6145 + k).Prime :=
  ⟨54, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6146 : ∃ k : ℕ, 0 < k ∧ k < 6146 ∧ (6146 - k).Prime ∧ (6146 + k).Prime :=
  ⟨57, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6147 : ∃ k : ℕ, 0 < k ∧ k < 6147 ∧ (6147 - k).Prime ∧ (6147 + k).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6148 : ∃ k : ℕ, 0 < k ∧ k < 6148 ∧ (6148 - k).Prime ∧ (6148 + k).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6149 : ∃ k : ℕ, 0 < k ∧ k < 6149 ∧ (6149 - k).Prime ∧ (6149 + k).Prime :=
  ⟨48, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6150 : ∃ k : ℕ, 0 < k ∧ k < 6150 ∧ (6150 - k).Prime ∧ (6150 + k).Prime :=
  ⟨49, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6151 : ∃ k : ℕ, 0 < k ∧ k < 6151 ∧ (6151 - k).Prime ∧ (6151 + k).Prime :=
  ⟨60, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6152 : ∃ k : ℕ, 0 < k ∧ k < 6152 ∧ (6152 - k).Prime ∧ (6152 + k).Prime :=
  ⟨21, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6153 : ∃ k : ℕ, 0 < k ∧ k < 6153 ∧ (6153 - k).Prime ∧ (6153 + k).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6154 : ∃ k : ℕ, 0 < k ∧ k < 6154 ∧ (6154 - k).Prime ∧ (6154 + k).Prime :=
  ⟨63, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6155 : ∃ k : ℕ, 0 < k ∧ k < 6155 ∧ (6155 - k).Prime ∧ (6155 + k).Prime :=
  ⟨42, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6156 : ∃ k : ℕ, 0 < k ∧ k < 6156 ∧ (6156 - k).Prime ∧ (6156 + k).Prime :=
  ⟨43, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6157 : ∃ k : ℕ, 0 < k ∧ k < 6157 ∧ (6157 - k).Prime ∧ (6157 + k).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6158 : ∃ k : ℕ, 0 < k ∧ k < 6158 ∧ (6158 - k).Prime ∧ (6158 + k).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6159 : ∃ k : ℕ, 0 < k ∧ k < 6159 ∧ (6159 - k).Prime ∧ (6159 + k).Prime :=
  ⟨38, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6160 : ∃ k : ℕ, 0 < k ∧ k < 6160 ∧ (6160 - k).Prime ∧ (6160 + k).Prime :=
  ⟨39, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6161 : ∃ k : ℕ, 0 < k ∧ k < 6161 ∧ (6161 - k).Prime ∧ (6161 + k).Prime :=
  ⟨60, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6162 : ∃ k : ℕ, 0 < k ∧ k < 6162 ∧ (6162 - k).Prime ∧ (6162 + k).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6163 : ∃ k : ℕ, 0 < k ∧ k < 6163 ∧ (6163 - k).Prime ∧ (6163 + k).Prime :=
  ⟨84, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6164 : ∃ k : ℕ, 0 < k ∧ k < 6164 ∧ (6164 - k).Prime ∧ (6164 + k).Prime :=
  ⟨33, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6165 : ∃ k : ℕ, 0 < k ∧ k < 6165 ∧ (6165 - k).Prime ∧ (6165 + k).Prime :=
  ⟨32, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6166 : ∃ k : ℕ, 0 < k ∧ k < 6166 ∧ (6166 - k).Prime ∧ (6166 + k).Prime :=
  ⟨33, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6167 : ∃ k : ℕ, 0 < k ∧ k < 6167 ∧ (6167 - k).Prime ∧ (6167 + k).Prime :=
  ⟨36, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6168 : ∃ k : ℕ, 0 < k ∧ k < 6168 ∧ (6168 - k).Prime ∧ (6168 + k).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6169 : ∃ k : ℕ, 0 < k ∧ k < 6169 ∧ (6169 - k).Prime ∧ (6169 + k).Prime :=
  ⟨48, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6170 : ∃ k : ℕ, 0 < k ∧ k < 6170 ∧ (6170 - k).Prime ∧ (6170 + k).Prime :=
  ⟨27, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_6021_6040 (n : ℕ) (hlo : 6021 ≤ n) (hhi : n ≤ 6040) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ (n - k).Prime ∧ (n + k).Prime := by
  interval_cases n
  · exact exists_6021
  · exact exists_6022
  · exact exists_6023
  · exact exists_6024
  · exact exists_6025
  · exact exists_6026
  · exact exists_6027
  · exact exists_6028
  · exact exists_6029
  · exact exists_6030
  · exact exists_6031
  · exact exists_6032
  · exact exists_6033
  · exact exists_6034
  · exact exists_6035
  · exact exists_6036
  · exact exists_6037
  · exact exists_6038
  · exact exists_6039
  · exact exists_6040
private theorem exists_block_6041_6060 (n : ℕ) (hlo : 6041 ≤ n) (hhi : n ≤ 6060) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ (n - k).Prime ∧ (n + k).Prime := by
  interval_cases n
  · exact exists_6041
  · exact exists_6042
  · exact exists_6043
  · exact exists_6044
  · exact exists_6045
  · exact exists_6046
  · exact exists_6047
  · exact exists_6048
  · exact exists_6049
  · exact exists_6050
  · exact exists_6051
  · exact exists_6052
  · exact exists_6053
  · exact exists_6054
  · exact exists_6055
  · exact exists_6056
  · exact exists_6057
  · exact exists_6058
  · exact exists_6059
  · exact exists_6060
private theorem exists_block_6061_6080 (n : ℕ) (hlo : 6061 ≤ n) (hhi : n ≤ 6080) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ (n - k).Prime ∧ (n + k).Prime := by
  interval_cases n
  · exact exists_6061
  · exact exists_6062
  · exact exists_6063
  · exact exists_6064
  · exact exists_6065
  · exact exists_6066
  · exact exists_6067
  · exact exists_6068
  · exact exists_6069
  · exact exists_6070
  · exact exists_6071
  · exact exists_6072
  · exact exists_6073
  · exact exists_6074
  · exact exists_6075
  · exact exists_6076
  · exact exists_6077
  · exact exists_6078
  · exact exists_6079
  · exact exists_6080
private theorem exists_block_6081_6100 (n : ℕ) (hlo : 6081 ≤ n) (hhi : n ≤ 6100) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ (n - k).Prime ∧ (n + k).Prime := by
  interval_cases n
  · exact exists_6081
  · exact exists_6082
  · exact exists_6083
  · exact exists_6084
  · exact exists_6085
  · exact exists_6086
  · exact exists_6087
  · exact exists_6088
  · exact exists_6089
  · exact exists_6090
  · exact exists_6091
  · exact exists_6092
  · exact exists_6093
  · exact exists_6094
  · exact exists_6095
  · exact exists_6096
  · exact exists_6097
  · exact exists_6098
  · exact exists_6099
  · exact exists_6100
private theorem exists_block_6101_6120 (n : ℕ) (hlo : 6101 ≤ n) (hhi : n ≤ 6120) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ (n - k).Prime ∧ (n + k).Prime := by
  interval_cases n
  · exact exists_6101
  · exact exists_6102
  · exact exists_6103
  · exact exists_6104
  · exact exists_6105
  · exact exists_6106
  · exact exists_6107
  · exact exists_6108
  · exact exists_6109
  · exact exists_6110
  · exact exists_6111
  · exact exists_6112
  · exact exists_6113
  · exact exists_6114
  · exact exists_6115
  · exact exists_6116
  · exact exists_6117
  · exact exists_6118
  · exact exists_6119
  · exact exists_6120
private theorem exists_block_6121_6140 (n : ℕ) (hlo : 6121 ≤ n) (hhi : n ≤ 6140) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ (n - k).Prime ∧ (n + k).Prime := by
  interval_cases n
  · exact exists_6121
  · exact exists_6122
  · exact exists_6123
  · exact exists_6124
  · exact exists_6125
  · exact exists_6126
  · exact exists_6127
  · exact exists_6128
  · exact exists_6129
  · exact exists_6130
  · exact exists_6131
  · exact exists_6132
  · exact exists_6133
  · exact exists_6134
  · exact exists_6135
  · exact exists_6136
  · exact exists_6137
  · exact exists_6138
  · exact exists_6139
  · exact exists_6140
private theorem exists_block_6141_6160 (n : ℕ) (hlo : 6141 ≤ n) (hhi : n ≤ 6160) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ (n - k).Prime ∧ (n + k).Prime := by
  interval_cases n
  · exact exists_6141
  · exact exists_6142
  · exact exists_6143
  · exact exists_6144
  · exact exists_6145
  · exact exists_6146
  · exact exists_6147
  · exact exists_6148
  · exact exists_6149
  · exact exists_6150
  · exact exists_6151
  · exact exists_6152
  · exact exists_6153
  · exact exists_6154
  · exact exists_6155
  · exact exists_6156
  · exact exists_6157
  · exact exists_6158
  · exact exists_6159
  · exact exists_6160
private theorem exists_block_6161_6170 (n : ℕ) (hlo : 6161 ≤ n) (hhi : n ≤ 6170) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ (n - k).Prime ∧ (n + k).Prime := by
  interval_cases n
  · exact exists_6161
  · exact exists_6162
  · exact exists_6163
  · exact exists_6164
  · exact exists_6165
  · exact exists_6166
  · exact exists_6167
  · exact exists_6168
  · exact exists_6169
  · exact exists_6170

private theorem exists_of_range (n : ℕ) (hn : 6020 < n) (hN : n ≤ 6170) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ (n - k).Prime ∧ (n + k).Prime := by
  rcases Nat.lt_or_ge n 6041 with h6041 | h6041
  · exact exists_block_6021_6040 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h6041)
  rcases Nat.lt_or_ge n 6061 with h6061 | h6061
  · exact exists_block_6041_6060 n h6041 (Nat.lt_succ_iff.mp h6061)
  rcases Nat.lt_or_ge n 6081 with h6081 | h6081
  · exact exists_block_6061_6080 n h6061 (Nat.lt_succ_iff.mp h6081)
  rcases Nat.lt_or_ge n 6101 with h6101 | h6101
  · exact exists_block_6081_6100 n h6081 (Nat.lt_succ_iff.mp h6101)
  rcases Nat.lt_or_ge n 6121 with h6121 | h6121
  · exact exists_block_6101_6120 n h6101 (Nat.lt_succ_iff.mp h6121)
  rcases Nat.lt_or_ge n 6141 with h6141 | h6141
  · exact exists_block_6121_6140 n h6121 (Nat.lt_succ_iff.mp h6141)
  rcases Nat.lt_or_ge n 6161 with h6161 | h6161
  · exact exists_block_6141_6160 n h6141 (Nat.lt_succ_iff.mp h6161)
  exact exists_block_6161_6170 n h6161 hN

def H1 : Prop :=
  ∀ n : ℕ, 6020 < n → n ≤ 6170 → ∃ k : ℕ, 0 < k ∧ k < n ∧ (n - k).Prime ∧ (n + k).Prime

def H2 : Prop :=
  ∀ n : ℕ, 6170 < n → 4 ≤ n → ∃ k : ℕ, 0 < k ∧ k < n ∧ (n - k).Prime ∧ (n + k).Prime

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a061357_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n h4n hl
  rcases Nat.lt_or_ge 6170 n with h | h
  · exact h2 n h h4n
  · exact h1 n hl h

end OMA.R_oeis_a061357_R1_H2_R1_H2_R1_H2_R1
