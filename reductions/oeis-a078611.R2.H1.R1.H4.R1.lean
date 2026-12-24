import OMAReductions.R_oeis_a078611_R2_H1_R1
import Mathlib

/-
  Every prime p ≡ 1 mod 4 with 9000 < p ≤ 9150 has 0 < k < p with p - k and p + k prime.
  The leftover is every such p > 9150.
-/

namespace OMA.R_oeis_a078611_R2_H1_R1_H4_R1

private theorem exists_9001 (hm : 9001 % 4 = 1) (hp : Nat.Prime 9001) : ∃ k : ℕ, 0 < k ∧ k < 9001 ∧ (9001 - k).Prime ∧ (9001 + k).Prime :=
  ⟨108, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9002 (hm : 9002 % 4 = 1) (hp : Nat.Prime 9002) : ∃ k : ℕ, 0 < k ∧ k < 9002 ∧ (9002 - k).Prime ∧ (9002 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9003 (hm : 9003 % 4 = 1) (hp : Nat.Prime 9003) : ∃ k : ℕ, 0 < k ∧ k < 9003 ∧ (9003 - k).Prime ∧ (9003 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9004 (hm : 9004 % 4 = 1) (hp : Nat.Prime 9004) : ∃ k : ℕ, 0 < k ∧ k < 9004 ∧ (9004 - k).Prime ∧ (9004 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9005 (hm : 9005 % 4 = 1) (hp : Nat.Prime 9005) : ∃ k : ℕ, 0 < k ∧ k < 9005 ∧ (9005 - k).Prime ∧ (9005 + k).Prime :=
  absurd hp (by norm_num)
private theorem exists_9006 (hm : 9006 % 4 = 1) (hp : Nat.Prime 9006) : ∃ k : ℕ, 0 < k ∧ k < 9006 ∧ (9006 - k).Prime ∧ (9006 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9007 (hm : 9007 % 4 = 1) (hp : Nat.Prime 9007) : ∃ k : ℕ, 0 < k ∧ k < 9007 ∧ (9007 - k).Prime ∧ (9007 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9008 (hm : 9008 % 4 = 1) (hp : Nat.Prime 9008) : ∃ k : ℕ, 0 < k ∧ k < 9008 ∧ (9008 - k).Prime ∧ (9008 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9009 (hm : 9009 % 4 = 1) (hp : Nat.Prime 9009) : ∃ k : ℕ, 0 < k ∧ k < 9009 ∧ (9009 - k).Prime ∧ (9009 + k).Prime :=
  absurd hp (by norm_num)
private theorem exists_9010 (hm : 9010 % 4 = 1) (hp : Nat.Prime 9010) : ∃ k : ℕ, 0 < k ∧ k < 9010 ∧ (9010 - k).Prime ∧ (9010 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9011 (hm : 9011 % 4 = 1) (hp : Nat.Prime 9011) : ∃ k : ℕ, 0 < k ∧ k < 9011 ∧ (9011 - k).Prime ∧ (9011 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9012 (hm : 9012 % 4 = 1) (hp : Nat.Prime 9012) : ∃ k : ℕ, 0 < k ∧ k < 9012 ∧ (9012 - k).Prime ∧ (9012 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9013 (hm : 9013 % 4 = 1) (hp : Nat.Prime 9013) : ∃ k : ℕ, 0 < k ∧ k < 9013 ∧ (9013 - k).Prime ∧ (9013 + k).Prime :=
  ⟨90, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9014 (hm : 9014 % 4 = 1) (hp : Nat.Prime 9014) : ∃ k : ℕ, 0 < k ∧ k < 9014 ∧ (9014 - k).Prime ∧ (9014 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9015 (hm : 9015 % 4 = 1) (hp : Nat.Prime 9015) : ∃ k : ℕ, 0 < k ∧ k < 9015 ∧ (9015 - k).Prime ∧ (9015 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9016 (hm : 9016 % 4 = 1) (hp : Nat.Prime 9016) : ∃ k : ℕ, 0 < k ∧ k < 9016 ∧ (9016 - k).Prime ∧ (9016 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9017 (hm : 9017 % 4 = 1) (hp : Nat.Prime 9017) : ∃ k : ℕ, 0 < k ∧ k < 9017 ∧ (9017 - k).Prime ∧ (9017 + k).Prime :=
  absurd hp (by norm_num)
private theorem exists_9018 (hm : 9018 % 4 = 1) (hp : Nat.Prime 9018) : ∃ k : ℕ, 0 < k ∧ k < 9018 ∧ (9018 - k).Prime ∧ (9018 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9019 (hm : 9019 % 4 = 1) (hp : Nat.Prime 9019) : ∃ k : ℕ, 0 < k ∧ k < 9019 ∧ (9019 - k).Prime ∧ (9019 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9020 (hm : 9020 % 4 = 1) (hp : Nat.Prime 9020) : ∃ k : ℕ, 0 < k ∧ k < 9020 ∧ (9020 - k).Prime ∧ (9020 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9021 (hm : 9021 % 4 = 1) (hp : Nat.Prime 9021) : ∃ k : ℕ, 0 < k ∧ k < 9021 ∧ (9021 - k).Prime ∧ (9021 + k).Prime :=
  absurd hp (by norm_num)
private theorem exists_9022 (hm : 9022 % 4 = 1) (hp : Nat.Prime 9022) : ∃ k : ℕ, 0 < k ∧ k < 9022 ∧ (9022 - k).Prime ∧ (9022 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9023 (hm : 9023 % 4 = 1) (hp : Nat.Prime 9023) : ∃ k : ℕ, 0 < k ∧ k < 9023 ∧ (9023 - k).Prime ∧ (9023 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9024 (hm : 9024 % 4 = 1) (hp : Nat.Prime 9024) : ∃ k : ℕ, 0 < k ∧ k < 9024 ∧ (9024 - k).Prime ∧ (9024 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9025 (hm : 9025 % 4 = 1) (hp : Nat.Prime 9025) : ∃ k : ℕ, 0 < k ∧ k < 9025 ∧ (9025 - k).Prime ∧ (9025 + k).Prime :=
  absurd hp (by norm_num)
private theorem exists_9026 (hm : 9026 % 4 = 1) (hp : Nat.Prime 9026) : ∃ k : ℕ, 0 < k ∧ k < 9026 ∧ (9026 - k).Prime ∧ (9026 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9027 (hm : 9027 % 4 = 1) (hp : Nat.Prime 9027) : ∃ k : ℕ, 0 < k ∧ k < 9027 ∧ (9027 - k).Prime ∧ (9027 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9028 (hm : 9028 % 4 = 1) (hp : Nat.Prime 9028) : ∃ k : ℕ, 0 < k ∧ k < 9028 ∧ (9028 - k).Prime ∧ (9028 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9029 (hm : 9029 % 4 = 1) (hp : Nat.Prime 9029) : ∃ k : ℕ, 0 < k ∧ k < 9029 ∧ (9029 - k).Prime ∧ (9029 + k).Prime :=
  ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9030 (hm : 9030 % 4 = 1) (hp : Nat.Prime 9030) : ∃ k : ℕ, 0 < k ∧ k < 9030 ∧ (9030 - k).Prime ∧ (9030 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9031 (hm : 9031 % 4 = 1) (hp : Nat.Prime 9031) : ∃ k : ℕ, 0 < k ∧ k < 9031 ∧ (9031 - k).Prime ∧ (9031 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9032 (hm : 9032 % 4 = 1) (hp : Nat.Prime 9032) : ∃ k : ℕ, 0 < k ∧ k < 9032 ∧ (9032 - k).Prime ∧ (9032 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9033 (hm : 9033 % 4 = 1) (hp : Nat.Prime 9033) : ∃ k : ℕ, 0 < k ∧ k < 9033 ∧ (9033 - k).Prime ∧ (9033 + k).Prime :=
  absurd hp (by norm_num)
private theorem exists_9034 (hm : 9034 % 4 = 1) (hp : Nat.Prime 9034) : ∃ k : ℕ, 0 < k ∧ k < 9034 ∧ (9034 - k).Prime ∧ (9034 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9035 (hm : 9035 % 4 = 1) (hp : Nat.Prime 9035) : ∃ k : ℕ, 0 < k ∧ k < 9035 ∧ (9035 - k).Prime ∧ (9035 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9036 (hm : 9036 % 4 = 1) (hp : Nat.Prime 9036) : ∃ k : ℕ, 0 < k ∧ k < 9036 ∧ (9036 - k).Prime ∧ (9036 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9037 (hm : 9037 % 4 = 1) (hp : Nat.Prime 9037) : ∃ k : ℕ, 0 < k ∧ k < 9037 ∧ (9037 - k).Prime ∧ (9037 + k).Prime :=
  absurd hp (by norm_num)
private theorem exists_9038 (hm : 9038 % 4 = 1) (hp : Nat.Prime 9038) : ∃ k : ℕ, 0 < k ∧ k < 9038 ∧ (9038 - k).Prime ∧ (9038 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9039 (hm : 9039 % 4 = 1) (hp : Nat.Prime 9039) : ∃ k : ℕ, 0 < k ∧ k < 9039 ∧ (9039 - k).Prime ∧ (9039 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9040 (hm : 9040 % 4 = 1) (hp : Nat.Prime 9040) : ∃ k : ℕ, 0 < k ∧ k < 9040 ∧ (9040 - k).Prime ∧ (9040 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9041 (hm : 9041 % 4 = 1) (hp : Nat.Prime 9041) : ∃ k : ℕ, 0 < k ∧ k < 9041 ∧ (9041 - k).Prime ∧ (9041 + k).Prime :=
  ⟨180, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9042 (hm : 9042 % 4 = 1) (hp : Nat.Prime 9042) : ∃ k : ℕ, 0 < k ∧ k < 9042 ∧ (9042 - k).Prime ∧ (9042 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9043 (hm : 9043 % 4 = 1) (hp : Nat.Prime 9043) : ∃ k : ℕ, 0 < k ∧ k < 9043 ∧ (9043 - k).Prime ∧ (9043 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9044 (hm : 9044 % 4 = 1) (hp : Nat.Prime 9044) : ∃ k : ℕ, 0 < k ∧ k < 9044 ∧ (9044 - k).Prime ∧ (9044 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9045 (hm : 9045 % 4 = 1) (hp : Nat.Prime 9045) : ∃ k : ℕ, 0 < k ∧ k < 9045 ∧ (9045 - k).Prime ∧ (9045 + k).Prime :=
  absurd hp (by norm_num)
private theorem exists_9046 (hm : 9046 % 4 = 1) (hp : Nat.Prime 9046) : ∃ k : ℕ, 0 < k ∧ k < 9046 ∧ (9046 - k).Prime ∧ (9046 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9047 (hm : 9047 % 4 = 1) (hp : Nat.Prime 9047) : ∃ k : ℕ, 0 < k ∧ k < 9047 ∧ (9047 - k).Prime ∧ (9047 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9048 (hm : 9048 % 4 = 1) (hp : Nat.Prime 9048) : ∃ k : ℕ, 0 < k ∧ k < 9048 ∧ (9048 - k).Prime ∧ (9048 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9049 (hm : 9049 % 4 = 1) (hp : Nat.Prime 9049) : ∃ k : ℕ, 0 < k ∧ k < 9049 ∧ (9049 - k).Prime ∧ (9049 + k).Prime :=
  ⟨42, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9050 (hm : 9050 % 4 = 1) (hp : Nat.Prime 9050) : ∃ k : ℕ, 0 < k ∧ k < 9050 ∧ (9050 - k).Prime ∧ (9050 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9051 (hm : 9051 % 4 = 1) (hp : Nat.Prime 9051) : ∃ k : ℕ, 0 < k ∧ k < 9051 ∧ (9051 - k).Prime ∧ (9051 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9052 (hm : 9052 % 4 = 1) (hp : Nat.Prime 9052) : ∃ k : ℕ, 0 < k ∧ k < 9052 ∧ (9052 - k).Prime ∧ (9052 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9053 (hm : 9053 % 4 = 1) (hp : Nat.Prime 9053) : ∃ k : ℕ, 0 < k ∧ k < 9053 ∧ (9053 - k).Prime ∧ (9053 + k).Prime :=
  absurd hp (by norm_num)
private theorem exists_9054 (hm : 9054 % 4 = 1) (hp : Nat.Prime 9054) : ∃ k : ℕ, 0 < k ∧ k < 9054 ∧ (9054 - k).Prime ∧ (9054 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9055 (hm : 9055 % 4 = 1) (hp : Nat.Prime 9055) : ∃ k : ℕ, 0 < k ∧ k < 9055 ∧ (9055 - k).Prime ∧ (9055 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9056 (hm : 9056 % 4 = 1) (hp : Nat.Prime 9056) : ∃ k : ℕ, 0 < k ∧ k < 9056 ∧ (9056 - k).Prime ∧ (9056 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9057 (hm : 9057 % 4 = 1) (hp : Nat.Prime 9057) : ∃ k : ℕ, 0 < k ∧ k < 9057 ∧ (9057 - k).Prime ∧ (9057 + k).Prime :=
  absurd hp (by norm_num)
private theorem exists_9058 (hm : 9058 % 4 = 1) (hp : Nat.Prime 9058) : ∃ k : ℕ, 0 < k ∧ k < 9058 ∧ (9058 - k).Prime ∧ (9058 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9059 (hm : 9059 % 4 = 1) (hp : Nat.Prime 9059) : ∃ k : ℕ, 0 < k ∧ k < 9059 ∧ (9059 - k).Prime ∧ (9059 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9060 (hm : 9060 % 4 = 1) (hp : Nat.Prime 9060) : ∃ k : ℕ, 0 < k ∧ k < 9060 ∧ (9060 - k).Prime ∧ (9060 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9061 (hm : 9061 % 4 = 1) (hp : Nat.Prime 9061) : ∃ k : ℕ, 0 < k ∧ k < 9061 ∧ (9061 - k).Prime ∧ (9061 + k).Prime :=
  absurd hp (by norm_num)
private theorem exists_9062 (hm : 9062 % 4 = 1) (hp : Nat.Prime 9062) : ∃ k : ℕ, 0 < k ∧ k < 9062 ∧ (9062 - k).Prime ∧ (9062 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9063 (hm : 9063 % 4 = 1) (hp : Nat.Prime 9063) : ∃ k : ℕ, 0 < k ∧ k < 9063 ∧ (9063 - k).Prime ∧ (9063 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9064 (hm : 9064 % 4 = 1) (hp : Nat.Prime 9064) : ∃ k : ℕ, 0 < k ∧ k < 9064 ∧ (9064 - k).Prime ∧ (9064 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9065 (hm : 9065 % 4 = 1) (hp : Nat.Prime 9065) : ∃ k : ℕ, 0 < k ∧ k < 9065 ∧ (9065 - k).Prime ∧ (9065 + k).Prime :=
  absurd hp (by norm_num)
private theorem exists_9066 (hm : 9066 % 4 = 1) (hp : Nat.Prime 9066) : ∃ k : ℕ, 0 < k ∧ k < 9066 ∧ (9066 - k).Prime ∧ (9066 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9067 (hm : 9067 % 4 = 1) (hp : Nat.Prime 9067) : ∃ k : ℕ, 0 < k ∧ k < 9067 ∧ (9067 - k).Prime ∧ (9067 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9068 (hm : 9068 % 4 = 1) (hp : Nat.Prime 9068) : ∃ k : ℕ, 0 < k ∧ k < 9068 ∧ (9068 - k).Prime ∧ (9068 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9069 (hm : 9069 % 4 = 1) (hp : Nat.Prime 9069) : ∃ k : ℕ, 0 < k ∧ k < 9069 ∧ (9069 - k).Prime ∧ (9069 + k).Prime :=
  absurd hp (by norm_num)
private theorem exists_9070 (hm : 9070 % 4 = 1) (hp : Nat.Prime 9070) : ∃ k : ℕ, 0 < k ∧ k < 9070 ∧ (9070 - k).Prime ∧ (9070 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9071 (hm : 9071 % 4 = 1) (hp : Nat.Prime 9071) : ∃ k : ℕ, 0 < k ∧ k < 9071 ∧ (9071 - k).Prime ∧ (9071 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9072 (hm : 9072 % 4 = 1) (hp : Nat.Prime 9072) : ∃ k : ℕ, 0 < k ∧ k < 9072 ∧ (9072 - k).Prime ∧ (9072 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9073 (hm : 9073 % 4 = 1) (hp : Nat.Prime 9073) : ∃ k : ℕ, 0 < k ∧ k < 9073 ∧ (9073 - k).Prime ∧ (9073 + k).Prime :=
  absurd hp (by norm_num)
private theorem exists_9074 (hm : 9074 % 4 = 1) (hp : Nat.Prime 9074) : ∃ k : ℕ, 0 < k ∧ k < 9074 ∧ (9074 - k).Prime ∧ (9074 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9075 (hm : 9075 % 4 = 1) (hp : Nat.Prime 9075) : ∃ k : ℕ, 0 < k ∧ k < 9075 ∧ (9075 - k).Prime ∧ (9075 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9076 (hm : 9076 % 4 = 1) (hp : Nat.Prime 9076) : ∃ k : ℕ, 0 < k ∧ k < 9076 ∧ (9076 - k).Prime ∧ (9076 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9077 (hm : 9077 % 4 = 1) (hp : Nat.Prime 9077) : ∃ k : ℕ, 0 < k ∧ k < 9077 ∧ (9077 - k).Prime ∧ (9077 + k).Prime :=
  absurd hp (by norm_num)
private theorem exists_9078 (hm : 9078 % 4 = 1) (hp : Nat.Prime 9078) : ∃ k : ℕ, 0 < k ∧ k < 9078 ∧ (9078 - k).Prime ∧ (9078 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9079 (hm : 9079 % 4 = 1) (hp : Nat.Prime 9079) : ∃ k : ℕ, 0 < k ∧ k < 9079 ∧ (9079 - k).Prime ∧ (9079 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9080 (hm : 9080 % 4 = 1) (hp : Nat.Prime 9080) : ∃ k : ℕ, 0 < k ∧ k < 9080 ∧ (9080 - k).Prime ∧ (9080 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9081 (hm : 9081 % 4 = 1) (hp : Nat.Prime 9081) : ∃ k : ℕ, 0 < k ∧ k < 9081 ∧ (9081 - k).Prime ∧ (9081 + k).Prime :=
  absurd hp (by norm_num)
private theorem exists_9082 (hm : 9082 % 4 = 1) (hp : Nat.Prime 9082) : ∃ k : ℕ, 0 < k ∧ k < 9082 ∧ (9082 - k).Prime ∧ (9082 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9083 (hm : 9083 % 4 = 1) (hp : Nat.Prime 9083) : ∃ k : ℕ, 0 < k ∧ k < 9083 ∧ (9083 - k).Prime ∧ (9083 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9084 (hm : 9084 % 4 = 1) (hp : Nat.Prime 9084) : ∃ k : ℕ, 0 < k ∧ k < 9084 ∧ (9084 - k).Prime ∧ (9084 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9085 (hm : 9085 % 4 = 1) (hp : Nat.Prime 9085) : ∃ k : ℕ, 0 < k ∧ k < 9085 ∧ (9085 - k).Prime ∧ (9085 + k).Prime :=
  absurd hp (by norm_num)
private theorem exists_9086 (hm : 9086 % 4 = 1) (hp : Nat.Prime 9086) : ∃ k : ℕ, 0 < k ∧ k < 9086 ∧ (9086 - k).Prime ∧ (9086 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9087 (hm : 9087 % 4 = 1) (hp : Nat.Prime 9087) : ∃ k : ℕ, 0 < k ∧ k < 9087 ∧ (9087 - k).Prime ∧ (9087 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9088 (hm : 9088 % 4 = 1) (hp : Nat.Prime 9088) : ∃ k : ℕ, 0 < k ∧ k < 9088 ∧ (9088 - k).Prime ∧ (9088 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9089 (hm : 9089 % 4 = 1) (hp : Nat.Prime 9089) : ∃ k : ℕ, 0 < k ∧ k < 9089 ∧ (9089 - k).Prime ∧ (9089 + k).Prime :=
  absurd hp (by norm_num)
private theorem exists_9090 (hm : 9090 % 4 = 1) (hp : Nat.Prime 9090) : ∃ k : ℕ, 0 < k ∧ k < 9090 ∧ (9090 - k).Prime ∧ (9090 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9091 (hm : 9091 % 4 = 1) (hp : Nat.Prime 9091) : ∃ k : ℕ, 0 < k ∧ k < 9091 ∧ (9091 - k).Prime ∧ (9091 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9092 (hm : 9092 % 4 = 1) (hp : Nat.Prime 9092) : ∃ k : ℕ, 0 < k ∧ k < 9092 ∧ (9092 - k).Prime ∧ (9092 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9093 (hm : 9093 % 4 = 1) (hp : Nat.Prime 9093) : ∃ k : ℕ, 0 < k ∧ k < 9093 ∧ (9093 - k).Prime ∧ (9093 + k).Prime :=
  absurd hp (by norm_num)
private theorem exists_9094 (hm : 9094 % 4 = 1) (hp : Nat.Prime 9094) : ∃ k : ℕ, 0 < k ∧ k < 9094 ∧ (9094 - k).Prime ∧ (9094 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9095 (hm : 9095 % 4 = 1) (hp : Nat.Prime 9095) : ∃ k : ℕ, 0 < k ∧ k < 9095 ∧ (9095 - k).Prime ∧ (9095 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9096 (hm : 9096 % 4 = 1) (hp : Nat.Prime 9096) : ∃ k : ℕ, 0 < k ∧ k < 9096 ∧ (9096 - k).Prime ∧ (9096 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9097 (hm : 9097 % 4 = 1) (hp : Nat.Prime 9097) : ∃ k : ℕ, 0 < k ∧ k < 9097 ∧ (9097 - k).Prime ∧ (9097 + k).Prime :=
  absurd hp (by norm_num)
private theorem exists_9098 (hm : 9098 % 4 = 1) (hp : Nat.Prime 9098) : ∃ k : ℕ, 0 < k ∧ k < 9098 ∧ (9098 - k).Prime ∧ (9098 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9099 (hm : 9099 % 4 = 1) (hp : Nat.Prime 9099) : ∃ k : ℕ, 0 < k ∧ k < 9099 ∧ (9099 - k).Prime ∧ (9099 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9100 (hm : 9100 % 4 = 1) (hp : Nat.Prime 9100) : ∃ k : ℕ, 0 < k ∧ k < 9100 ∧ (9100 - k).Prime ∧ (9100 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9101 (hm : 9101 % 4 = 1) (hp : Nat.Prime 9101) : ∃ k : ℕ, 0 < k ∧ k < 9101 ∧ (9101 - k).Prime ∧ (9101 + k).Prime :=
  absurd hp (by norm_num)
private theorem exists_9102 (hm : 9102 % 4 = 1) (hp : Nat.Prime 9102) : ∃ k : ℕ, 0 < k ∧ k < 9102 ∧ (9102 - k).Prime ∧ (9102 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9103 (hm : 9103 % 4 = 1) (hp : Nat.Prime 9103) : ∃ k : ℕ, 0 < k ∧ k < 9103 ∧ (9103 - k).Prime ∧ (9103 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9104 (hm : 9104 % 4 = 1) (hp : Nat.Prime 9104) : ∃ k : ℕ, 0 < k ∧ k < 9104 ∧ (9104 - k).Prime ∧ (9104 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9105 (hm : 9105 % 4 = 1) (hp : Nat.Prime 9105) : ∃ k : ℕ, 0 < k ∧ k < 9105 ∧ (9105 - k).Prime ∧ (9105 + k).Prime :=
  absurd hp (by norm_num)
private theorem exists_9106 (hm : 9106 % 4 = 1) (hp : Nat.Prime 9106) : ∃ k : ℕ, 0 < k ∧ k < 9106 ∧ (9106 - k).Prime ∧ (9106 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9107 (hm : 9107 % 4 = 1) (hp : Nat.Prime 9107) : ∃ k : ℕ, 0 < k ∧ k < 9107 ∧ (9107 - k).Prime ∧ (9107 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9108 (hm : 9108 % 4 = 1) (hp : Nat.Prime 9108) : ∃ k : ℕ, 0 < k ∧ k < 9108 ∧ (9108 - k).Prime ∧ (9108 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9109 (hm : 9109 % 4 = 1) (hp : Nat.Prime 9109) : ∃ k : ℕ, 0 < k ∧ k < 9109 ∧ (9109 - k).Prime ∧ (9109 + k).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9110 (hm : 9110 % 4 = 1) (hp : Nat.Prime 9110) : ∃ k : ℕ, 0 < k ∧ k < 9110 ∧ (9110 - k).Prime ∧ (9110 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9111 (hm : 9111 % 4 = 1) (hp : Nat.Prime 9111) : ∃ k : ℕ, 0 < k ∧ k < 9111 ∧ (9111 - k).Prime ∧ (9111 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9112 (hm : 9112 % 4 = 1) (hp : Nat.Prime 9112) : ∃ k : ℕ, 0 < k ∧ k < 9112 ∧ (9112 - k).Prime ∧ (9112 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9113 (hm : 9113 % 4 = 1) (hp : Nat.Prime 9113) : ∃ k : ℕ, 0 < k ∧ k < 9113 ∧ (9113 - k).Prime ∧ (9113 + k).Prime :=
  absurd hp (by norm_num)
private theorem exists_9114 (hm : 9114 % 4 = 1) (hp : Nat.Prime 9114) : ∃ k : ℕ, 0 < k ∧ k < 9114 ∧ (9114 - k).Prime ∧ (9114 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9115 (hm : 9115 % 4 = 1) (hp : Nat.Prime 9115) : ∃ k : ℕ, 0 < k ∧ k < 9115 ∧ (9115 - k).Prime ∧ (9115 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9116 (hm : 9116 % 4 = 1) (hp : Nat.Prime 9116) : ∃ k : ℕ, 0 < k ∧ k < 9116 ∧ (9116 - k).Prime ∧ (9116 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9117 (hm : 9117 % 4 = 1) (hp : Nat.Prime 9117) : ∃ k : ℕ, 0 < k ∧ k < 9117 ∧ (9117 - k).Prime ∧ (9117 + k).Prime :=
  absurd hp (by norm_num)
private theorem exists_9118 (hm : 9118 % 4 = 1) (hp : Nat.Prime 9118) : ∃ k : ℕ, 0 < k ∧ k < 9118 ∧ (9118 - k).Prime ∧ (9118 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9119 (hm : 9119 % 4 = 1) (hp : Nat.Prime 9119) : ∃ k : ℕ, 0 < k ∧ k < 9119 ∧ (9119 - k).Prime ∧ (9119 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9120 (hm : 9120 % 4 = 1) (hp : Nat.Prime 9120) : ∃ k : ℕ, 0 < k ∧ k < 9120 ∧ (9120 - k).Prime ∧ (9120 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9121 (hm : 9121 % 4 = 1) (hp : Nat.Prime 9121) : ∃ k : ℕ, 0 < k ∧ k < 9121 ∧ (9121 - k).Prime ∧ (9121 + k).Prime :=
  absurd hp (by norm_num)
private theorem exists_9122 (hm : 9122 % 4 = 1) (hp : Nat.Prime 9122) : ∃ k : ℕ, 0 < k ∧ k < 9122 ∧ (9122 - k).Prime ∧ (9122 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9123 (hm : 9123 % 4 = 1) (hp : Nat.Prime 9123) : ∃ k : ℕ, 0 < k ∧ k < 9123 ∧ (9123 - k).Prime ∧ (9123 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9124 (hm : 9124 % 4 = 1) (hp : Nat.Prime 9124) : ∃ k : ℕ, 0 < k ∧ k < 9124 ∧ (9124 - k).Prime ∧ (9124 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9125 (hm : 9125 % 4 = 1) (hp : Nat.Prime 9125) : ∃ k : ℕ, 0 < k ∧ k < 9125 ∧ (9125 - k).Prime ∧ (9125 + k).Prime :=
  absurd hp (by norm_num)
private theorem exists_9126 (hm : 9126 % 4 = 1) (hp : Nat.Prime 9126) : ∃ k : ℕ, 0 < k ∧ k < 9126 ∧ (9126 - k).Prime ∧ (9126 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9127 (hm : 9127 % 4 = 1) (hp : Nat.Prime 9127) : ∃ k : ℕ, 0 < k ∧ k < 9127 ∧ (9127 - k).Prime ∧ (9127 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9128 (hm : 9128 % 4 = 1) (hp : Nat.Prime 9128) : ∃ k : ℕ, 0 < k ∧ k < 9128 ∧ (9128 - k).Prime ∧ (9128 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9129 (hm : 9129 % 4 = 1) (hp : Nat.Prime 9129) : ∃ k : ℕ, 0 < k ∧ k < 9129 ∧ (9129 - k).Prime ∧ (9129 + k).Prime :=
  absurd hp (by norm_num)
private theorem exists_9130 (hm : 9130 % 4 = 1) (hp : Nat.Prime 9130) : ∃ k : ℕ, 0 < k ∧ k < 9130 ∧ (9130 - k).Prime ∧ (9130 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9131 (hm : 9131 % 4 = 1) (hp : Nat.Prime 9131) : ∃ k : ℕ, 0 < k ∧ k < 9131 ∧ (9131 - k).Prime ∧ (9131 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9132 (hm : 9132 % 4 = 1) (hp : Nat.Prime 9132) : ∃ k : ℕ, 0 < k ∧ k < 9132 ∧ (9132 - k).Prime ∧ (9132 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9133 (hm : 9133 % 4 = 1) (hp : Nat.Prime 9133) : ∃ k : ℕ, 0 < k ∧ k < 9133 ∧ (9133 - k).Prime ∧ (9133 + k).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9134 (hm : 9134 % 4 = 1) (hp : Nat.Prime 9134) : ∃ k : ℕ, 0 < k ∧ k < 9134 ∧ (9134 - k).Prime ∧ (9134 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9135 (hm : 9135 % 4 = 1) (hp : Nat.Prime 9135) : ∃ k : ℕ, 0 < k ∧ k < 9135 ∧ (9135 - k).Prime ∧ (9135 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9136 (hm : 9136 % 4 = 1) (hp : Nat.Prime 9136) : ∃ k : ℕ, 0 < k ∧ k < 9136 ∧ (9136 - k).Prime ∧ (9136 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9137 (hm : 9137 % 4 = 1) (hp : Nat.Prime 9137) : ∃ k : ℕ, 0 < k ∧ k < 9137 ∧ (9137 - k).Prime ∧ (9137 + k).Prime :=
  ⟨174, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9138 (hm : 9138 % 4 = 1) (hp : Nat.Prime 9138) : ∃ k : ℕ, 0 < k ∧ k < 9138 ∧ (9138 - k).Prime ∧ (9138 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9139 (hm : 9139 % 4 = 1) (hp : Nat.Prime 9139) : ∃ k : ℕ, 0 < k ∧ k < 9139 ∧ (9139 - k).Prime ∧ (9139 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9140 (hm : 9140 % 4 = 1) (hp : Nat.Prime 9140) : ∃ k : ℕ, 0 < k ∧ k < 9140 ∧ (9140 - k).Prime ∧ (9140 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9141 (hm : 9141 % 4 = 1) (hp : Nat.Prime 9141) : ∃ k : ℕ, 0 < k ∧ k < 9141 ∧ (9141 - k).Prime ∧ (9141 + k).Prime :=
  absurd hp (by norm_num)
private theorem exists_9142 (hm : 9142 % 4 = 1) (hp : Nat.Prime 9142) : ∃ k : ℕ, 0 < k ∧ k < 9142 ∧ (9142 - k).Prime ∧ (9142 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9143 (hm : 9143 % 4 = 1) (hp : Nat.Prime 9143) : ∃ k : ℕ, 0 < k ∧ k < 9143 ∧ (9143 - k).Prime ∧ (9143 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9144 (hm : 9144 % 4 = 1) (hp : Nat.Prime 9144) : ∃ k : ℕ, 0 < k ∧ k < 9144 ∧ (9144 - k).Prime ∧ (9144 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9145 (hm : 9145 % 4 = 1) (hp : Nat.Prime 9145) : ∃ k : ℕ, 0 < k ∧ k < 9145 ∧ (9145 - k).Prime ∧ (9145 + k).Prime :=
  absurd hp (by norm_num)
private theorem exists_9146 (hm : 9146 % 4 = 1) (hp : Nat.Prime 9146) : ∃ k : ℕ, 0 < k ∧ k < 9146 ∧ (9146 - k).Prime ∧ (9146 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9147 (hm : 9147 % 4 = 1) (hp : Nat.Prime 9147) : ∃ k : ℕ, 0 < k ∧ k < 9147 ∧ (9147 - k).Prime ∧ (9147 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9148 (hm : 9148 % 4 = 1) (hp : Nat.Prime 9148) : ∃ k : ℕ, 0 < k ∧ k < 9148 ∧ (9148 - k).Prime ∧ (9148 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_9149 (hm : 9149 % 4 = 1) (hp : Nat.Prime 9149) : ∃ k : ℕ, 0 < k ∧ k < 9149 ∧ (9149 - k).Prime ∧ (9149 + k).Prime :=
  absurd hp (by norm_num)
private theorem exists_9150 (hm : 9150 % 4 = 1) (hp : Nat.Prime 9150) : ∃ k : ℕ, 0 < k ∧ k < 9150 ∧ (9150 - k).Prime ∧ (9150 + k).Prime :=
  absurd hm (by norm_num)
private theorem exists_block_9001_9020 (p : ℕ) (hlo : 9001 ≤ p) (hhi : p ≤ 9020) (hm : p % 4 = 1) (hp : p.Prime) :
    ∃ k : ℕ, 0 < k ∧ k < p ∧ (p - k).Prime ∧ (p + k).Prime := by
  interval_cases p
  · exact exists_9001 hm hp
  · exact exists_9002 hm hp
  · exact exists_9003 hm hp
  · exact exists_9004 hm hp
  · exact exists_9005 hm hp
  · exact exists_9006 hm hp
  · exact exists_9007 hm hp
  · exact exists_9008 hm hp
  · exact exists_9009 hm hp
  · exact exists_9010 hm hp
  · exact exists_9011 hm hp
  · exact exists_9012 hm hp
  · exact exists_9013 hm hp
  · exact exists_9014 hm hp
  · exact exists_9015 hm hp
  · exact exists_9016 hm hp
  · exact exists_9017 hm hp
  · exact exists_9018 hm hp
  · exact exists_9019 hm hp
  · exact exists_9020 hm hp
private theorem exists_block_9021_9040 (p : ℕ) (hlo : 9021 ≤ p) (hhi : p ≤ 9040) (hm : p % 4 = 1) (hp : p.Prime) :
    ∃ k : ℕ, 0 < k ∧ k < p ∧ (p - k).Prime ∧ (p + k).Prime := by
  interval_cases p
  · exact exists_9021 hm hp
  · exact exists_9022 hm hp
  · exact exists_9023 hm hp
  · exact exists_9024 hm hp
  · exact exists_9025 hm hp
  · exact exists_9026 hm hp
  · exact exists_9027 hm hp
  · exact exists_9028 hm hp
  · exact exists_9029 hm hp
  · exact exists_9030 hm hp
  · exact exists_9031 hm hp
  · exact exists_9032 hm hp
  · exact exists_9033 hm hp
  · exact exists_9034 hm hp
  · exact exists_9035 hm hp
  · exact exists_9036 hm hp
  · exact exists_9037 hm hp
  · exact exists_9038 hm hp
  · exact exists_9039 hm hp
  · exact exists_9040 hm hp
private theorem exists_block_9041_9060 (p : ℕ) (hlo : 9041 ≤ p) (hhi : p ≤ 9060) (hm : p % 4 = 1) (hp : p.Prime) :
    ∃ k : ℕ, 0 < k ∧ k < p ∧ (p - k).Prime ∧ (p + k).Prime := by
  interval_cases p
  · exact exists_9041 hm hp
  · exact exists_9042 hm hp
  · exact exists_9043 hm hp
  · exact exists_9044 hm hp
  · exact exists_9045 hm hp
  · exact exists_9046 hm hp
  · exact exists_9047 hm hp
  · exact exists_9048 hm hp
  · exact exists_9049 hm hp
  · exact exists_9050 hm hp
  · exact exists_9051 hm hp
  · exact exists_9052 hm hp
  · exact exists_9053 hm hp
  · exact exists_9054 hm hp
  · exact exists_9055 hm hp
  · exact exists_9056 hm hp
  · exact exists_9057 hm hp
  · exact exists_9058 hm hp
  · exact exists_9059 hm hp
  · exact exists_9060 hm hp
private theorem exists_block_9061_9080 (p : ℕ) (hlo : 9061 ≤ p) (hhi : p ≤ 9080) (hm : p % 4 = 1) (hp : p.Prime) :
    ∃ k : ℕ, 0 < k ∧ k < p ∧ (p - k).Prime ∧ (p + k).Prime := by
  interval_cases p
  · exact exists_9061 hm hp
  · exact exists_9062 hm hp
  · exact exists_9063 hm hp
  · exact exists_9064 hm hp
  · exact exists_9065 hm hp
  · exact exists_9066 hm hp
  · exact exists_9067 hm hp
  · exact exists_9068 hm hp
  · exact exists_9069 hm hp
  · exact exists_9070 hm hp
  · exact exists_9071 hm hp
  · exact exists_9072 hm hp
  · exact exists_9073 hm hp
  · exact exists_9074 hm hp
  · exact exists_9075 hm hp
  · exact exists_9076 hm hp
  · exact exists_9077 hm hp
  · exact exists_9078 hm hp
  · exact exists_9079 hm hp
  · exact exists_9080 hm hp
private theorem exists_block_9081_9100 (p : ℕ) (hlo : 9081 ≤ p) (hhi : p ≤ 9100) (hm : p % 4 = 1) (hp : p.Prime) :
    ∃ k : ℕ, 0 < k ∧ k < p ∧ (p - k).Prime ∧ (p + k).Prime := by
  interval_cases p
  · exact exists_9081 hm hp
  · exact exists_9082 hm hp
  · exact exists_9083 hm hp
  · exact exists_9084 hm hp
  · exact exists_9085 hm hp
  · exact exists_9086 hm hp
  · exact exists_9087 hm hp
  · exact exists_9088 hm hp
  · exact exists_9089 hm hp
  · exact exists_9090 hm hp
  · exact exists_9091 hm hp
  · exact exists_9092 hm hp
  · exact exists_9093 hm hp
  · exact exists_9094 hm hp
  · exact exists_9095 hm hp
  · exact exists_9096 hm hp
  · exact exists_9097 hm hp
  · exact exists_9098 hm hp
  · exact exists_9099 hm hp
  · exact exists_9100 hm hp
private theorem exists_block_9101_9120 (p : ℕ) (hlo : 9101 ≤ p) (hhi : p ≤ 9120) (hm : p % 4 = 1) (hp : p.Prime) :
    ∃ k : ℕ, 0 < k ∧ k < p ∧ (p - k).Prime ∧ (p + k).Prime := by
  interval_cases p
  · exact exists_9101 hm hp
  · exact exists_9102 hm hp
  · exact exists_9103 hm hp
  · exact exists_9104 hm hp
  · exact exists_9105 hm hp
  · exact exists_9106 hm hp
  · exact exists_9107 hm hp
  · exact exists_9108 hm hp
  · exact exists_9109 hm hp
  · exact exists_9110 hm hp
  · exact exists_9111 hm hp
  · exact exists_9112 hm hp
  · exact exists_9113 hm hp
  · exact exists_9114 hm hp
  · exact exists_9115 hm hp
  · exact exists_9116 hm hp
  · exact exists_9117 hm hp
  · exact exists_9118 hm hp
  · exact exists_9119 hm hp
  · exact exists_9120 hm hp
private theorem exists_block_9121_9140 (p : ℕ) (hlo : 9121 ≤ p) (hhi : p ≤ 9140) (hm : p % 4 = 1) (hp : p.Prime) :
    ∃ k : ℕ, 0 < k ∧ k < p ∧ (p - k).Prime ∧ (p + k).Prime := by
  interval_cases p
  · exact exists_9121 hm hp
  · exact exists_9122 hm hp
  · exact exists_9123 hm hp
  · exact exists_9124 hm hp
  · exact exists_9125 hm hp
  · exact exists_9126 hm hp
  · exact exists_9127 hm hp
  · exact exists_9128 hm hp
  · exact exists_9129 hm hp
  · exact exists_9130 hm hp
  · exact exists_9131 hm hp
  · exact exists_9132 hm hp
  · exact exists_9133 hm hp
  · exact exists_9134 hm hp
  · exact exists_9135 hm hp
  · exact exists_9136 hm hp
  · exact exists_9137 hm hp
  · exact exists_9138 hm hp
  · exact exists_9139 hm hp
  · exact exists_9140 hm hp
private theorem exists_block_9141_9150 (p : ℕ) (hlo : 9141 ≤ p) (hhi : p ≤ 9150) (hm : p % 4 = 1) (hp : p.Prime) :
    ∃ k : ℕ, 0 < k ∧ k < p ∧ (p - k).Prime ∧ (p + k).Prime := by
  interval_cases p
  · exact exists_9141 hm hp
  · exact exists_9142 hm hp
  · exact exists_9143 hm hp
  · exact exists_9144 hm hp
  · exact exists_9145 hm hp
  · exact exists_9146 hm hp
  · exact exists_9147 hm hp
  · exact exists_9148 hm hp
  · exact exists_9149 hm hp
  · exact exists_9150 hm hp

private theorem exists_of_range (p : ℕ) (hn : 9000 < p) (hN : p ≤ 9150) (hm : p % 4 = 1) (hp : p.Prime) :
    ∃ k : ℕ, 0 < k ∧ k < p ∧ (p - k).Prime ∧ (p + k).Prime := by
  rcases Nat.lt_or_ge p 9021 with h9021 | h9021
  · exact exists_block_9001_9020 p (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h9021) hm hp
  rcases Nat.lt_or_ge p 9041 with h9041 | h9041
  · exact exists_block_9021_9040 p h9021 (Nat.lt_succ_iff.mp h9041) hm hp
  rcases Nat.lt_or_ge p 9061 with h9061 | h9061
  · exact exists_block_9041_9060 p h9041 (Nat.lt_succ_iff.mp h9061) hm hp
  rcases Nat.lt_or_ge p 9081 with h9081 | h9081
  · exact exists_block_9061_9080 p h9061 (Nat.lt_succ_iff.mp h9081) hm hp
  rcases Nat.lt_or_ge p 9101 with h9101 | h9101
  · exact exists_block_9081_9100 p h9081 (Nat.lt_succ_iff.mp h9101) hm hp
  rcases Nat.lt_or_ge p 9121 with h9121 | h9121
  · exact exists_block_9101_9120 p h9101 (Nat.lt_succ_iff.mp h9121) hm hp
  rcases Nat.lt_or_ge p 9141 with h9141 | h9141
  · exact exists_block_9121_9140 p h9121 (Nat.lt_succ_iff.mp h9141) hm hp
  exact exists_block_9141_9150 p h9141 hN hm hp

def H1 : Prop :=
  ∀ p : ℕ, 9000 < p → p ≤ 9150 → p % 4 = 1 → p.Prime → ∃ k : ℕ, 0 < k ∧ k < p ∧ (p - k).Prime ∧ (p + k).Prime

def H2 : Prop :=
  ∀ p : ℕ, 9150 < p → p % 4 = 1 → p.Prime → 3 < p → ∃ k : ℕ, 0 < k ∧ k < p ∧ (p - k).Prime ∧ (p + k).Prime

theorem H1_holds : H1 := by
  intro p hn hN hm hp
  exact exists_of_range p hn hN hm hp

theorem main : H1 → H2 → OMA.R_oeis_a078611_R2_H1_R1.H4 := by
  intro h1 h2 p hl hm hp h3
  rcases Nat.lt_or_ge 9150 p with h | h
  · exact h2 p h hm hp h3
  · exact h1 p hl h hm hp

end OMA.R_oeis_a078611_R2_H1_R1_H4_R1
