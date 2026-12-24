import OMAReductions.R_oeis_a103274_R1_H2_R1_H2_R1
import Mathlib

/-
  Every p with 9001 ≤ p ≤ 9150: if p is prime, p = 2q + r with q, r prime.
  The leftover is every p > 9150.
-/

namespace OMA.R_oeis_a103274_R1_H2_R1_H2_R1_H4_R1

private theorem exists_9001 (hp : Nat.Prime 9001) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9001 = 2 * q + r :=
  ⟨19, 8963, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9002 (hp : Nat.Prime 9002) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9002 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9003 (hp : Nat.Prime 9003) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9003 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9004 (hp : Nat.Prime 9004) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9004 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9005 (hp : Nat.Prime 9005) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9005 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9006 (hp : Nat.Prime 9006) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9006 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9007 (hp : Nat.Prime 9007) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9007 = 2 * q + r :=
  ⟨3, 9001, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9008 (hp : Nat.Prime 9008) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9008 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9009 (hp : Nat.Prime 9009) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9009 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9010 (hp : Nat.Prime 9010) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9010 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9011 (hp : Nat.Prime 9011) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9011 = 2 * q + r :=
  ⟨2, 9007, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9012 (hp : Nat.Prime 9012) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9012 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9013 (hp : Nat.Prime 9013) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9013 = 2 * q + r :=
  ⟨3, 9007, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9014 (hp : Nat.Prime 9014) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9014 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9015 (hp : Nat.Prime 9015) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9015 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9016 (hp : Nat.Prime 9016) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9016 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9017 (hp : Nat.Prime 9017) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9017 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9018 (hp : Nat.Prime 9018) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9018 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9019 (hp : Nat.Prime 9019) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9019 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9020 (hp : Nat.Prime 9020) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9020 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9021 (hp : Nat.Prime 9021) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9021 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9022 (hp : Nat.Prime 9022) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9022 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9023 (hp : Nat.Prime 9023) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9023 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9024 (hp : Nat.Prime 9024) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9024 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9025 (hp : Nat.Prime 9025) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9025 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9026 (hp : Nat.Prime 9026) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9026 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9027 (hp : Nat.Prime 9027) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9027 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9028 (hp : Nat.Prime 9028) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9028 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9029 (hp : Nat.Prime 9029) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9029 = 2 * q + r :=
  ⟨11, 9007, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9030 (hp : Nat.Prime 9030) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9030 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9031 (hp : Nat.Prime 9031) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9031 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9032 (hp : Nat.Prime 9032) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9032 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9033 (hp : Nat.Prime 9033) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9033 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9034 (hp : Nat.Prime 9034) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9034 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9035 (hp : Nat.Prime 9035) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9035 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9036 (hp : Nat.Prime 9036) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9036 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9037 (hp : Nat.Prime 9037) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9037 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9038 (hp : Nat.Prime 9038) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9038 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9039 (hp : Nat.Prime 9039) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9039 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9040 (hp : Nat.Prime 9040) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9040 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9041 (hp : Nat.Prime 9041) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9041 = 2 * q + r :=
  ⟨17, 9007, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9042 (hp : Nat.Prime 9042) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9042 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9043 (hp : Nat.Prime 9043) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9043 = 2 * q + r :=
  ⟨7, 9029, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9044 (hp : Nat.Prime 9044) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9044 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9045 (hp : Nat.Prime 9045) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9045 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9046 (hp : Nat.Prime 9046) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9046 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9047 (hp : Nat.Prime 9047) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9047 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9048 (hp : Nat.Prime 9048) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9048 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9049 (hp : Nat.Prime 9049) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9049 = 2 * q + r :=
  ⟨3, 9043, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9050 (hp : Nat.Prime 9050) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9050 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9051 (hp : Nat.Prime 9051) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9051 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9052 (hp : Nat.Prime 9052) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9052 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9053 (hp : Nat.Prime 9053) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9053 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9054 (hp : Nat.Prime 9054) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9054 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9055 (hp : Nat.Prime 9055) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9055 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9056 (hp : Nat.Prime 9056) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9056 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9057 (hp : Nat.Prime 9057) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9057 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9058 (hp : Nat.Prime 9058) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9058 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9059 (hp : Nat.Prime 9059) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9059 = 2 * q + r :=
  ⟨5, 9049, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9060 (hp : Nat.Prime 9060) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9060 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9061 (hp : Nat.Prime 9061) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9061 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9062 (hp : Nat.Prime 9062) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9062 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9063 (hp : Nat.Prime 9063) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9063 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9064 (hp : Nat.Prime 9064) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9064 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9065 (hp : Nat.Prime 9065) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9065 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9066 (hp : Nat.Prime 9066) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9066 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9067 (hp : Nat.Prime 9067) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9067 = 2 * q + r :=
  ⟨13, 9041, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9068 (hp : Nat.Prime 9068) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9068 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9069 (hp : Nat.Prime 9069) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9069 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9070 (hp : Nat.Prime 9070) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9070 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9071 (hp : Nat.Prime 9071) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9071 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9072 (hp : Nat.Prime 9072) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9072 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9073 (hp : Nat.Prime 9073) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9073 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9074 (hp : Nat.Prime 9074) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9074 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9075 (hp : Nat.Prime 9075) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9075 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9076 (hp : Nat.Prime 9076) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9076 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9077 (hp : Nat.Prime 9077) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9077 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9078 (hp : Nat.Prime 9078) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9078 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9079 (hp : Nat.Prime 9079) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9079 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9080 (hp : Nat.Prime 9080) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9080 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9081 (hp : Nat.Prime 9081) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9081 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9082 (hp : Nat.Prime 9082) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9082 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9083 (hp : Nat.Prime 9083) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9083 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9084 (hp : Nat.Prime 9084) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9084 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9085 (hp : Nat.Prime 9085) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9085 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9086 (hp : Nat.Prime 9086) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9086 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9087 (hp : Nat.Prime 9087) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9087 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9088 (hp : Nat.Prime 9088) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9088 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9089 (hp : Nat.Prime 9089) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9089 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9090 (hp : Nat.Prime 9090) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9090 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9091 (hp : Nat.Prime 9091) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9091 = 2 * q + r :=
  ⟨31, 9029, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9092 (hp : Nat.Prime 9092) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9092 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9093 (hp : Nat.Prime 9093) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9093 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9094 (hp : Nat.Prime 9094) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9094 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9095 (hp : Nat.Prime 9095) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9095 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9096 (hp : Nat.Prime 9096) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9096 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9097 (hp : Nat.Prime 9097) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9097 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9098 (hp : Nat.Prime 9098) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9098 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9099 (hp : Nat.Prime 9099) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9099 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9100 (hp : Nat.Prime 9100) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9100 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9101 (hp : Nat.Prime 9101) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9101 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9102 (hp : Nat.Prime 9102) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9102 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9103 (hp : Nat.Prime 9103) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9103 = 2 * q + r :=
  ⟨31, 9041, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9104 (hp : Nat.Prime 9104) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9104 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9105 (hp : Nat.Prime 9105) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9105 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9106 (hp : Nat.Prime 9106) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9106 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9107 (hp : Nat.Prime 9107) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9107 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9108 (hp : Nat.Prime 9108) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9108 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9109 (hp : Nat.Prime 9109) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9109 = 2 * q + r :=
  ⟨3, 9103, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9110 (hp : Nat.Prime 9110) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9110 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9111 (hp : Nat.Prime 9111) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9111 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9112 (hp : Nat.Prime 9112) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9112 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9113 (hp : Nat.Prime 9113) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9113 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9114 (hp : Nat.Prime 9114) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9114 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9115 (hp : Nat.Prime 9115) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9115 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9116 (hp : Nat.Prime 9116) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9116 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9117 (hp : Nat.Prime 9117) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9117 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9118 (hp : Nat.Prime 9118) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9118 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9119 (hp : Nat.Prime 9119) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9119 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9120 (hp : Nat.Prime 9120) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9120 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9121 (hp : Nat.Prime 9121) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9121 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9122 (hp : Nat.Prime 9122) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9122 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9123 (hp : Nat.Prime 9123) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9123 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9124 (hp : Nat.Prime 9124) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9124 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9125 (hp : Nat.Prime 9125) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9125 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9126 (hp : Nat.Prime 9126) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9126 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9127 (hp : Nat.Prime 9127) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9127 = 2 * q + r :=
  ⟨43, 9041, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9128 (hp : Nat.Prime 9128) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9128 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9129 (hp : Nat.Prime 9129) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9129 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9130 (hp : Nat.Prime 9130) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9130 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9131 (hp : Nat.Prime 9131) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9131 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9132 (hp : Nat.Prime 9132) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9132 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9133 (hp : Nat.Prime 9133) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9133 = 2 * q + r :=
  ⟨3, 9127, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9134 (hp : Nat.Prime 9134) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9134 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9135 (hp : Nat.Prime 9135) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9135 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9136 (hp : Nat.Prime 9136) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9136 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9137 (hp : Nat.Prime 9137) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9137 = 2 * q + r :=
  ⟨2, 9133, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9138 (hp : Nat.Prime 9138) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9138 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9139 (hp : Nat.Prime 9139) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9139 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9140 (hp : Nat.Prime 9140) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9140 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9141 (hp : Nat.Prime 9141) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9141 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9142 (hp : Nat.Prime 9142) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9142 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9143 (hp : Nat.Prime 9143) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9143 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9144 (hp : Nat.Prime 9144) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9144 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9145 (hp : Nat.Prime 9145) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9145 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9146 (hp : Nat.Prime 9146) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9146 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9147 (hp : Nat.Prime 9147) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9147 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9148 (hp : Nat.Prime 9148) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9148 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9149 (hp : Nat.Prime 9149) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9149 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_9150 (hp : Nat.Prime 9150) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 9150 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_block_9001_9020 (p : ℕ) (hlo : 9001 ≤ p) (hhi : p ≤ 9020) (hp : p.Prime) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ p = 2 * q + r := by
  interval_cases p
  · exact exists_9001 hp
  · exact exists_9002 hp
  · exact exists_9003 hp
  · exact exists_9004 hp
  · exact exists_9005 hp
  · exact exists_9006 hp
  · exact exists_9007 hp
  · exact exists_9008 hp
  · exact exists_9009 hp
  · exact exists_9010 hp
  · exact exists_9011 hp
  · exact exists_9012 hp
  · exact exists_9013 hp
  · exact exists_9014 hp
  · exact exists_9015 hp
  · exact exists_9016 hp
  · exact exists_9017 hp
  · exact exists_9018 hp
  · exact exists_9019 hp
  · exact exists_9020 hp
private theorem exists_block_9021_9040 (p : ℕ) (hlo : 9021 ≤ p) (hhi : p ≤ 9040) (hp : p.Prime) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ p = 2 * q + r := by
  interval_cases p
  · exact exists_9021 hp
  · exact exists_9022 hp
  · exact exists_9023 hp
  · exact exists_9024 hp
  · exact exists_9025 hp
  · exact exists_9026 hp
  · exact exists_9027 hp
  · exact exists_9028 hp
  · exact exists_9029 hp
  · exact exists_9030 hp
  · exact exists_9031 hp
  · exact exists_9032 hp
  · exact exists_9033 hp
  · exact exists_9034 hp
  · exact exists_9035 hp
  · exact exists_9036 hp
  · exact exists_9037 hp
  · exact exists_9038 hp
  · exact exists_9039 hp
  · exact exists_9040 hp
private theorem exists_block_9041_9060 (p : ℕ) (hlo : 9041 ≤ p) (hhi : p ≤ 9060) (hp : p.Prime) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ p = 2 * q + r := by
  interval_cases p
  · exact exists_9041 hp
  · exact exists_9042 hp
  · exact exists_9043 hp
  · exact exists_9044 hp
  · exact exists_9045 hp
  · exact exists_9046 hp
  · exact exists_9047 hp
  · exact exists_9048 hp
  · exact exists_9049 hp
  · exact exists_9050 hp
  · exact exists_9051 hp
  · exact exists_9052 hp
  · exact exists_9053 hp
  · exact exists_9054 hp
  · exact exists_9055 hp
  · exact exists_9056 hp
  · exact exists_9057 hp
  · exact exists_9058 hp
  · exact exists_9059 hp
  · exact exists_9060 hp
private theorem exists_block_9061_9080 (p : ℕ) (hlo : 9061 ≤ p) (hhi : p ≤ 9080) (hp : p.Prime) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ p = 2 * q + r := by
  interval_cases p
  · exact exists_9061 hp
  · exact exists_9062 hp
  · exact exists_9063 hp
  · exact exists_9064 hp
  · exact exists_9065 hp
  · exact exists_9066 hp
  · exact exists_9067 hp
  · exact exists_9068 hp
  · exact exists_9069 hp
  · exact exists_9070 hp
  · exact exists_9071 hp
  · exact exists_9072 hp
  · exact exists_9073 hp
  · exact exists_9074 hp
  · exact exists_9075 hp
  · exact exists_9076 hp
  · exact exists_9077 hp
  · exact exists_9078 hp
  · exact exists_9079 hp
  · exact exists_9080 hp
private theorem exists_block_9081_9100 (p : ℕ) (hlo : 9081 ≤ p) (hhi : p ≤ 9100) (hp : p.Prime) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ p = 2 * q + r := by
  interval_cases p
  · exact exists_9081 hp
  · exact exists_9082 hp
  · exact exists_9083 hp
  · exact exists_9084 hp
  · exact exists_9085 hp
  · exact exists_9086 hp
  · exact exists_9087 hp
  · exact exists_9088 hp
  · exact exists_9089 hp
  · exact exists_9090 hp
  · exact exists_9091 hp
  · exact exists_9092 hp
  · exact exists_9093 hp
  · exact exists_9094 hp
  · exact exists_9095 hp
  · exact exists_9096 hp
  · exact exists_9097 hp
  · exact exists_9098 hp
  · exact exists_9099 hp
  · exact exists_9100 hp
private theorem exists_block_9101_9120 (p : ℕ) (hlo : 9101 ≤ p) (hhi : p ≤ 9120) (hp : p.Prime) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ p = 2 * q + r := by
  interval_cases p
  · exact exists_9101 hp
  · exact exists_9102 hp
  · exact exists_9103 hp
  · exact exists_9104 hp
  · exact exists_9105 hp
  · exact exists_9106 hp
  · exact exists_9107 hp
  · exact exists_9108 hp
  · exact exists_9109 hp
  · exact exists_9110 hp
  · exact exists_9111 hp
  · exact exists_9112 hp
  · exact exists_9113 hp
  · exact exists_9114 hp
  · exact exists_9115 hp
  · exact exists_9116 hp
  · exact exists_9117 hp
  · exact exists_9118 hp
  · exact exists_9119 hp
  · exact exists_9120 hp
private theorem exists_block_9121_9140 (p : ℕ) (hlo : 9121 ≤ p) (hhi : p ≤ 9140) (hp : p.Prime) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ p = 2 * q + r := by
  interval_cases p
  · exact exists_9121 hp
  · exact exists_9122 hp
  · exact exists_9123 hp
  · exact exists_9124 hp
  · exact exists_9125 hp
  · exact exists_9126 hp
  · exact exists_9127 hp
  · exact exists_9128 hp
  · exact exists_9129 hp
  · exact exists_9130 hp
  · exact exists_9131 hp
  · exact exists_9132 hp
  · exact exists_9133 hp
  · exact exists_9134 hp
  · exact exists_9135 hp
  · exact exists_9136 hp
  · exact exists_9137 hp
  · exact exists_9138 hp
  · exact exists_9139 hp
  · exact exists_9140 hp
private theorem exists_block_9141_9150 (p : ℕ) (hlo : 9141 ≤ p) (hhi : p ≤ 9150) (hp : p.Prime) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ p = 2 * q + r := by
  interval_cases p
  · exact exists_9141 hp
  · exact exists_9142 hp
  · exact exists_9143 hp
  · exact exists_9144 hp
  · exact exists_9145 hp
  · exact exists_9146 hp
  · exact exists_9147 hp
  · exact exists_9148 hp
  · exact exists_9149 hp
  · exact exists_9150 hp

private theorem exists_of_range (p : ℕ) (hn : 9000 < p) (hN : p ≤ 9150) (hp : p.Prime) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ p = 2 * q + r := by
  rcases Nat.lt_or_ge p 9021 with h9021 | h9021
  · exact exists_block_9001_9020 p (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h9021) hp
  rcases Nat.lt_or_ge p 9041 with h9041 | h9041
  · exact exists_block_9021_9040 p h9021 (Nat.lt_succ_iff.mp h9041) hp
  rcases Nat.lt_or_ge p 9061 with h9061 | h9061
  · exact exists_block_9041_9060 p h9041 (Nat.lt_succ_iff.mp h9061) hp
  rcases Nat.lt_or_ge p 9081 with h9081 | h9081
  · exact exists_block_9061_9080 p h9061 (Nat.lt_succ_iff.mp h9081) hp
  rcases Nat.lt_or_ge p 9101 with h9101 | h9101
  · exact exists_block_9081_9100 p h9081 (Nat.lt_succ_iff.mp h9101) hp
  rcases Nat.lt_or_ge p 9121 with h9121 | h9121
  · exact exists_block_9101_9120 p h9101 (Nat.lt_succ_iff.mp h9121) hp
  rcases Nat.lt_or_ge p 9141 with h9141 | h9141
  · exact exists_block_9121_9140 p h9121 (Nat.lt_succ_iff.mp h9141) hp
  exact exists_block_9141_9150 p h9141 hN hp

def H1 : Prop :=
  ∀ p : ℕ, 9000 < p → p ≤ 9150 → p.Prime → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ p = 2 * q + r

def H2 : Prop :=
  ∀ p : ℕ, 9150 < p → p.Prime → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ p = 2 * q + r

theorem H1_holds : H1 := by
  intro p hn hN hp
  exact exists_of_range p hn hN hp

theorem main : H1 → H2 → OMA.R_oeis_a103274_R1_H2_R1_H2_R1.H4 := by
  intro h1 h2 p hl hp
  rcases Nat.lt_or_ge 9150 p with h | h
  · exact h2 p h hp
  · exact h1 p hl h hp

end OMA.R_oeis_a103274_R1_H2_R1_H2_R1_H4_R1
