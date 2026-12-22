import OMAReductions.R_oeis_a240232_R1_H2_R1_H1_R1
import Mathlib

/-
  Every p with 9000 < p ≤ 9150: if p is a prime ≡ 1 mod 4 there is a > 0 with p + a and p + a^2 prime.
  The leftover is every p > 9150.
-/

namespace OMA.R_oeis_a240232_R1_H2_R1_H1_R1_H4_R1

private theorem exists_9001 (hp : Nat.Prime 9001) (hm : 9001 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9001 + a) ∧ Nat.Prime (9001 + a ^ 2) :=
  ⟨40, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9002 (hp : Nat.Prime 9002) (hm : 9002 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9002 + a) ∧ Nat.Prime (9002 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9003 (hp : Nat.Prime 9003) (hm : 9003 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9003 + a) ∧ Nat.Prime (9003 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9004 (hp : Nat.Prime 9004) (hm : 9004 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9004 + a) ∧ Nat.Prime (9004 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9005 (hp : Nat.Prime 9005) (hm : 9005 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9005 + a) ∧ Nat.Prime (9005 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9006 (hp : Nat.Prime 9006) (hm : 9006 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9006 + a) ∧ Nat.Prime (9006 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9007 (hp : Nat.Prime 9007) (hm : 9007 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9007 + a) ∧ Nat.Prime (9007 + a ^ 2) :=
  absurd hm (by decide)
private theorem exists_9008 (hp : Nat.Prime 9008) (hm : 9008 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9008 + a) ∧ Nat.Prime (9008 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9009 (hp : Nat.Prime 9009) (hm : 9009 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9009 + a) ∧ Nat.Prime (9009 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9010 (hp : Nat.Prime 9010) (hm : 9010 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9010 + a) ∧ Nat.Prime (9010 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9011 (hp : Nat.Prime 9011) (hm : 9011 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9011 + a) ∧ Nat.Prime (9011 + a ^ 2) :=
  absurd hm (by decide)
private theorem exists_9012 (hp : Nat.Prime 9012) (hm : 9012 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9012 + a) ∧ Nat.Prime (9012 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9013 (hp : Nat.Prime 9013) (hm : 9013 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9013 + a) ∧ Nat.Prime (9013 + a ^ 2) :=
  ⟨96, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9014 (hp : Nat.Prime 9014) (hm : 9014 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9014 + a) ∧ Nat.Prime (9014 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9015 (hp : Nat.Prime 9015) (hm : 9015 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9015 + a) ∧ Nat.Prime (9015 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9016 (hp : Nat.Prime 9016) (hm : 9016 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9016 + a) ∧ Nat.Prime (9016 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9017 (hp : Nat.Prime 9017) (hm : 9017 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9017 + a) ∧ Nat.Prime (9017 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9018 (hp : Nat.Prime 9018) (hm : 9018 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9018 + a) ∧ Nat.Prime (9018 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9019 (hp : Nat.Prime 9019) (hm : 9019 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9019 + a) ∧ Nat.Prime (9019 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9020 (hp : Nat.Prime 9020) (hm : 9020 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9020 + a) ∧ Nat.Prime (9020 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9021 (hp : Nat.Prime 9021) (hm : 9021 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9021 + a) ∧ Nat.Prime (9021 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9022 (hp : Nat.Prime 9022) (hm : 9022 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9022 + a) ∧ Nat.Prime (9022 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9023 (hp : Nat.Prime 9023) (hm : 9023 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9023 + a) ∧ Nat.Prime (9023 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9024 (hp : Nat.Prime 9024) (hm : 9024 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9024 + a) ∧ Nat.Prime (9024 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9025 (hp : Nat.Prime 9025) (hm : 9025 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9025 + a) ∧ Nat.Prime (9025 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9026 (hp : Nat.Prime 9026) (hm : 9026 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9026 + a) ∧ Nat.Prime (9026 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9027 (hp : Nat.Prime 9027) (hm : 9027 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9027 + a) ∧ Nat.Prime (9027 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9028 (hp : Nat.Prime 9028) (hm : 9028 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9028 + a) ∧ Nat.Prime (9028 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9029 (hp : Nat.Prime 9029) (hm : 9029 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9029 + a) ∧ Nat.Prime (9029 + a ^ 2) :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9030 (hp : Nat.Prime 9030) (hm : 9030 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9030 + a) ∧ Nat.Prime (9030 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9031 (hp : Nat.Prime 9031) (hm : 9031 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9031 + a) ∧ Nat.Prime (9031 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9032 (hp : Nat.Prime 9032) (hm : 9032 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9032 + a) ∧ Nat.Prime (9032 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9033 (hp : Nat.Prime 9033) (hm : 9033 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9033 + a) ∧ Nat.Prime (9033 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9034 (hp : Nat.Prime 9034) (hm : 9034 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9034 + a) ∧ Nat.Prime (9034 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9035 (hp : Nat.Prime 9035) (hm : 9035 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9035 + a) ∧ Nat.Prime (9035 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9036 (hp : Nat.Prime 9036) (hm : 9036 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9036 + a) ∧ Nat.Prime (9036 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9037 (hp : Nat.Prime 9037) (hm : 9037 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9037 + a) ∧ Nat.Prime (9037 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9038 (hp : Nat.Prime 9038) (hm : 9038 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9038 + a) ∧ Nat.Prime (9038 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9039 (hp : Nat.Prime 9039) (hm : 9039 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9039 + a) ∧ Nat.Prime (9039 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9040 (hp : Nat.Prime 9040) (hm : 9040 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9040 + a) ∧ Nat.Prime (9040 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9041 (hp : Nat.Prime 9041) (hm : 9041 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9041 + a) ∧ Nat.Prime (9041 + a ^ 2) :=
  ⟨96, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9042 (hp : Nat.Prime 9042) (hm : 9042 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9042 + a) ∧ Nat.Prime (9042 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9043 (hp : Nat.Prime 9043) (hm : 9043 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9043 + a) ∧ Nat.Prime (9043 + a ^ 2) :=
  absurd hm (by decide)
private theorem exists_9044 (hp : Nat.Prime 9044) (hm : 9044 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9044 + a) ∧ Nat.Prime (9044 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9045 (hp : Nat.Prime 9045) (hm : 9045 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9045 + a) ∧ Nat.Prime (9045 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9046 (hp : Nat.Prime 9046) (hm : 9046 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9046 + a) ∧ Nat.Prime (9046 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9047 (hp : Nat.Prime 9047) (hm : 9047 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9047 + a) ∧ Nat.Prime (9047 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9048 (hp : Nat.Prime 9048) (hm : 9048 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9048 + a) ∧ Nat.Prime (9048 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9049 (hp : Nat.Prime 9049) (hm : 9049 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9049 + a) ∧ Nat.Prime (9049 + a ^ 2) :=
  ⟨160, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9050 (hp : Nat.Prime 9050) (hm : 9050 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9050 + a) ∧ Nat.Prime (9050 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9051 (hp : Nat.Prime 9051) (hm : 9051 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9051 + a) ∧ Nat.Prime (9051 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9052 (hp : Nat.Prime 9052) (hm : 9052 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9052 + a) ∧ Nat.Prime (9052 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9053 (hp : Nat.Prime 9053) (hm : 9053 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9053 + a) ∧ Nat.Prime (9053 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9054 (hp : Nat.Prime 9054) (hm : 9054 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9054 + a) ∧ Nat.Prime (9054 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9055 (hp : Nat.Prime 9055) (hm : 9055 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9055 + a) ∧ Nat.Prime (9055 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9056 (hp : Nat.Prime 9056) (hm : 9056 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9056 + a) ∧ Nat.Prime (9056 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9057 (hp : Nat.Prime 9057) (hm : 9057 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9057 + a) ∧ Nat.Prime (9057 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9058 (hp : Nat.Prime 9058) (hm : 9058 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9058 + a) ∧ Nat.Prime (9058 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9059 (hp : Nat.Prime 9059) (hm : 9059 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9059 + a) ∧ Nat.Prime (9059 + a ^ 2) :=
  absurd hm (by decide)
private theorem exists_9060 (hp : Nat.Prime 9060) (hm : 9060 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9060 + a) ∧ Nat.Prime (9060 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9061 (hp : Nat.Prime 9061) (hm : 9061 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9061 + a) ∧ Nat.Prime (9061 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9062 (hp : Nat.Prime 9062) (hm : 9062 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9062 + a) ∧ Nat.Prime (9062 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9063 (hp : Nat.Prime 9063) (hm : 9063 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9063 + a) ∧ Nat.Prime (9063 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9064 (hp : Nat.Prime 9064) (hm : 9064 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9064 + a) ∧ Nat.Prime (9064 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9065 (hp : Nat.Prime 9065) (hm : 9065 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9065 + a) ∧ Nat.Prime (9065 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9066 (hp : Nat.Prime 9066) (hm : 9066 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9066 + a) ∧ Nat.Prime (9066 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9067 (hp : Nat.Prime 9067) (hm : 9067 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9067 + a) ∧ Nat.Prime (9067 + a ^ 2) :=
  absurd hm (by decide)
private theorem exists_9068 (hp : Nat.Prime 9068) (hm : 9068 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9068 + a) ∧ Nat.Prime (9068 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9069 (hp : Nat.Prime 9069) (hm : 9069 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9069 + a) ∧ Nat.Prime (9069 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9070 (hp : Nat.Prime 9070) (hm : 9070 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9070 + a) ∧ Nat.Prime (9070 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9071 (hp : Nat.Prime 9071) (hm : 9071 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9071 + a) ∧ Nat.Prime (9071 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9072 (hp : Nat.Prime 9072) (hm : 9072 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9072 + a) ∧ Nat.Prime (9072 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9073 (hp : Nat.Prime 9073) (hm : 9073 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9073 + a) ∧ Nat.Prime (9073 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9074 (hp : Nat.Prime 9074) (hm : 9074 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9074 + a) ∧ Nat.Prime (9074 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9075 (hp : Nat.Prime 9075) (hm : 9075 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9075 + a) ∧ Nat.Prime (9075 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9076 (hp : Nat.Prime 9076) (hm : 9076 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9076 + a) ∧ Nat.Prime (9076 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9077 (hp : Nat.Prime 9077) (hm : 9077 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9077 + a) ∧ Nat.Prime (9077 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9078 (hp : Nat.Prime 9078) (hm : 9078 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9078 + a) ∧ Nat.Prime (9078 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9079 (hp : Nat.Prime 9079) (hm : 9079 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9079 + a) ∧ Nat.Prime (9079 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9080 (hp : Nat.Prime 9080) (hm : 9080 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9080 + a) ∧ Nat.Prime (9080 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9081 (hp : Nat.Prime 9081) (hm : 9081 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9081 + a) ∧ Nat.Prime (9081 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9082 (hp : Nat.Prime 9082) (hm : 9082 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9082 + a) ∧ Nat.Prime (9082 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9083 (hp : Nat.Prime 9083) (hm : 9083 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9083 + a) ∧ Nat.Prime (9083 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9084 (hp : Nat.Prime 9084) (hm : 9084 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9084 + a) ∧ Nat.Prime (9084 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9085 (hp : Nat.Prime 9085) (hm : 9085 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9085 + a) ∧ Nat.Prime (9085 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9086 (hp : Nat.Prime 9086) (hm : 9086 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9086 + a) ∧ Nat.Prime (9086 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9087 (hp : Nat.Prime 9087) (hm : 9087 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9087 + a) ∧ Nat.Prime (9087 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9088 (hp : Nat.Prime 9088) (hm : 9088 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9088 + a) ∧ Nat.Prime (9088 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9089 (hp : Nat.Prime 9089) (hm : 9089 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9089 + a) ∧ Nat.Prime (9089 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9090 (hp : Nat.Prime 9090) (hm : 9090 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9090 + a) ∧ Nat.Prime (9090 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9091 (hp : Nat.Prime 9091) (hm : 9091 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9091 + a) ∧ Nat.Prime (9091 + a ^ 2) :=
  absurd hm (by decide)
private theorem exists_9092 (hp : Nat.Prime 9092) (hm : 9092 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9092 + a) ∧ Nat.Prime (9092 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9093 (hp : Nat.Prime 9093) (hm : 9093 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9093 + a) ∧ Nat.Prime (9093 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9094 (hp : Nat.Prime 9094) (hm : 9094 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9094 + a) ∧ Nat.Prime (9094 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9095 (hp : Nat.Prime 9095) (hm : 9095 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9095 + a) ∧ Nat.Prime (9095 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9096 (hp : Nat.Prime 9096) (hm : 9096 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9096 + a) ∧ Nat.Prime (9096 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9097 (hp : Nat.Prime 9097) (hm : 9097 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9097 + a) ∧ Nat.Prime (9097 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9098 (hp : Nat.Prime 9098) (hm : 9098 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9098 + a) ∧ Nat.Prime (9098 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9099 (hp : Nat.Prime 9099) (hm : 9099 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9099 + a) ∧ Nat.Prime (9099 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9100 (hp : Nat.Prime 9100) (hm : 9100 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9100 + a) ∧ Nat.Prime (9100 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9101 (hp : Nat.Prime 9101) (hm : 9101 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9101 + a) ∧ Nat.Prime (9101 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9102 (hp : Nat.Prime 9102) (hm : 9102 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9102 + a) ∧ Nat.Prime (9102 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9103 (hp : Nat.Prime 9103) (hm : 9103 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9103 + a) ∧ Nat.Prime (9103 + a ^ 2) :=
  absurd hm (by decide)
private theorem exists_9104 (hp : Nat.Prime 9104) (hm : 9104 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9104 + a) ∧ Nat.Prime (9104 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9105 (hp : Nat.Prime 9105) (hm : 9105 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9105 + a) ∧ Nat.Prime (9105 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9106 (hp : Nat.Prime 9106) (hm : 9106 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9106 + a) ∧ Nat.Prime (9106 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9107 (hp : Nat.Prime 9107) (hm : 9107 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9107 + a) ∧ Nat.Prime (9107 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9108 (hp : Nat.Prime 9108) (hm : 9108 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9108 + a) ∧ Nat.Prime (9108 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9109 (hp : Nat.Prime 9109) (hm : 9109 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9109 + a) ∧ Nat.Prime (9109 + a ^ 2) :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9110 (hp : Nat.Prime 9110) (hm : 9110 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9110 + a) ∧ Nat.Prime (9110 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9111 (hp : Nat.Prime 9111) (hm : 9111 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9111 + a) ∧ Nat.Prime (9111 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9112 (hp : Nat.Prime 9112) (hm : 9112 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9112 + a) ∧ Nat.Prime (9112 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9113 (hp : Nat.Prime 9113) (hm : 9113 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9113 + a) ∧ Nat.Prime (9113 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9114 (hp : Nat.Prime 9114) (hm : 9114 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9114 + a) ∧ Nat.Prime (9114 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9115 (hp : Nat.Prime 9115) (hm : 9115 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9115 + a) ∧ Nat.Prime (9115 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9116 (hp : Nat.Prime 9116) (hm : 9116 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9116 + a) ∧ Nat.Prime (9116 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9117 (hp : Nat.Prime 9117) (hm : 9117 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9117 + a) ∧ Nat.Prime (9117 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9118 (hp : Nat.Prime 9118) (hm : 9118 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9118 + a) ∧ Nat.Prime (9118 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9119 (hp : Nat.Prime 9119) (hm : 9119 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9119 + a) ∧ Nat.Prime (9119 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9120 (hp : Nat.Prime 9120) (hm : 9120 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9120 + a) ∧ Nat.Prime (9120 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9121 (hp : Nat.Prime 9121) (hm : 9121 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9121 + a) ∧ Nat.Prime (9121 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9122 (hp : Nat.Prime 9122) (hm : 9122 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9122 + a) ∧ Nat.Prime (9122 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9123 (hp : Nat.Prime 9123) (hm : 9123 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9123 + a) ∧ Nat.Prime (9123 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9124 (hp : Nat.Prime 9124) (hm : 9124 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9124 + a) ∧ Nat.Prime (9124 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9125 (hp : Nat.Prime 9125) (hm : 9125 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9125 + a) ∧ Nat.Prime (9125 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9126 (hp : Nat.Prime 9126) (hm : 9126 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9126 + a) ∧ Nat.Prime (9126 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9127 (hp : Nat.Prime 9127) (hm : 9127 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9127 + a) ∧ Nat.Prime (9127 + a ^ 2) :=
  absurd hm (by decide)
private theorem exists_9128 (hp : Nat.Prime 9128) (hm : 9128 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9128 + a) ∧ Nat.Prime (9128 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9129 (hp : Nat.Prime 9129) (hm : 9129 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9129 + a) ∧ Nat.Prime (9129 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9130 (hp : Nat.Prime 9130) (hm : 9130 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9130 + a) ∧ Nat.Prime (9130 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9131 (hp : Nat.Prime 9131) (hm : 9131 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9131 + a) ∧ Nat.Prime (9131 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9132 (hp : Nat.Prime 9132) (hm : 9132 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9132 + a) ∧ Nat.Prime (9132 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9133 (hp : Nat.Prime 9133) (hm : 9133 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9133 + a) ∧ Nat.Prime (9133 + a ^ 2) :=
  ⟨40, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9134 (hp : Nat.Prime 9134) (hm : 9134 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9134 + a) ∧ Nat.Prime (9134 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9135 (hp : Nat.Prime 9135) (hm : 9135 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9135 + a) ∧ Nat.Prime (9135 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9136 (hp : Nat.Prime 9136) (hm : 9136 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9136 + a) ∧ Nat.Prime (9136 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9137 (hp : Nat.Prime 9137) (hm : 9137 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9137 + a) ∧ Nat.Prime (9137 + a ^ 2) :=
  ⟨36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9138 (hp : Nat.Prime 9138) (hm : 9138 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9138 + a) ∧ Nat.Prime (9138 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9139 (hp : Nat.Prime 9139) (hm : 9139 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9139 + a) ∧ Nat.Prime (9139 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9140 (hp : Nat.Prime 9140) (hm : 9140 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9140 + a) ∧ Nat.Prime (9140 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9141 (hp : Nat.Prime 9141) (hm : 9141 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9141 + a) ∧ Nat.Prime (9141 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9142 (hp : Nat.Prime 9142) (hm : 9142 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9142 + a) ∧ Nat.Prime (9142 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9143 (hp : Nat.Prime 9143) (hm : 9143 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9143 + a) ∧ Nat.Prime (9143 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9144 (hp : Nat.Prime 9144) (hm : 9144 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9144 + a) ∧ Nat.Prime (9144 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9145 (hp : Nat.Prime 9145) (hm : 9145 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9145 + a) ∧ Nat.Prime (9145 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9146 (hp : Nat.Prime 9146) (hm : 9146 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9146 + a) ∧ Nat.Prime (9146 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9147 (hp : Nat.Prime 9147) (hm : 9147 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9147 + a) ∧ Nat.Prime (9147 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9148 (hp : Nat.Prime 9148) (hm : 9148 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9148 + a) ∧ Nat.Prime (9148 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9149 (hp : Nat.Prime 9149) (hm : 9149 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9149 + a) ∧ Nat.Prime (9149 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_9150 (hp : Nat.Prime 9150) (hm : 9150 % 4 = 1) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (9150 + a) ∧ Nat.Prime (9150 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_block_9001_9020 (p : ℕ) (hlo : 9001 ≤ p) (hhi : p ≤ 9020) (hp : Nat.Prime p) (hm : p % 4 = 1) :
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := by
  interval_cases p
  · exact exists_9001 hp hm
  · exact exists_9002 hp hm
  · exact exists_9003 hp hm
  · exact exists_9004 hp hm
  · exact exists_9005 hp hm
  · exact exists_9006 hp hm
  · exact exists_9007 hp hm
  · exact exists_9008 hp hm
  · exact exists_9009 hp hm
  · exact exists_9010 hp hm
  · exact exists_9011 hp hm
  · exact exists_9012 hp hm
  · exact exists_9013 hp hm
  · exact exists_9014 hp hm
  · exact exists_9015 hp hm
  · exact exists_9016 hp hm
  · exact exists_9017 hp hm
  · exact exists_9018 hp hm
  · exact exists_9019 hp hm
  · exact exists_9020 hp hm
private theorem exists_block_9021_9040 (p : ℕ) (hlo : 9021 ≤ p) (hhi : p ≤ 9040) (hp : Nat.Prime p) (hm : p % 4 = 1) :
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := by
  interval_cases p
  · exact exists_9021 hp hm
  · exact exists_9022 hp hm
  · exact exists_9023 hp hm
  · exact exists_9024 hp hm
  · exact exists_9025 hp hm
  · exact exists_9026 hp hm
  · exact exists_9027 hp hm
  · exact exists_9028 hp hm
  · exact exists_9029 hp hm
  · exact exists_9030 hp hm
  · exact exists_9031 hp hm
  · exact exists_9032 hp hm
  · exact exists_9033 hp hm
  · exact exists_9034 hp hm
  · exact exists_9035 hp hm
  · exact exists_9036 hp hm
  · exact exists_9037 hp hm
  · exact exists_9038 hp hm
  · exact exists_9039 hp hm
  · exact exists_9040 hp hm
private theorem exists_block_9041_9060 (p : ℕ) (hlo : 9041 ≤ p) (hhi : p ≤ 9060) (hp : Nat.Prime p) (hm : p % 4 = 1) :
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := by
  interval_cases p
  · exact exists_9041 hp hm
  · exact exists_9042 hp hm
  · exact exists_9043 hp hm
  · exact exists_9044 hp hm
  · exact exists_9045 hp hm
  · exact exists_9046 hp hm
  · exact exists_9047 hp hm
  · exact exists_9048 hp hm
  · exact exists_9049 hp hm
  · exact exists_9050 hp hm
  · exact exists_9051 hp hm
  · exact exists_9052 hp hm
  · exact exists_9053 hp hm
  · exact exists_9054 hp hm
  · exact exists_9055 hp hm
  · exact exists_9056 hp hm
  · exact exists_9057 hp hm
  · exact exists_9058 hp hm
  · exact exists_9059 hp hm
  · exact exists_9060 hp hm
private theorem exists_block_9061_9080 (p : ℕ) (hlo : 9061 ≤ p) (hhi : p ≤ 9080) (hp : Nat.Prime p) (hm : p % 4 = 1) :
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := by
  interval_cases p
  · exact exists_9061 hp hm
  · exact exists_9062 hp hm
  · exact exists_9063 hp hm
  · exact exists_9064 hp hm
  · exact exists_9065 hp hm
  · exact exists_9066 hp hm
  · exact exists_9067 hp hm
  · exact exists_9068 hp hm
  · exact exists_9069 hp hm
  · exact exists_9070 hp hm
  · exact exists_9071 hp hm
  · exact exists_9072 hp hm
  · exact exists_9073 hp hm
  · exact exists_9074 hp hm
  · exact exists_9075 hp hm
  · exact exists_9076 hp hm
  · exact exists_9077 hp hm
  · exact exists_9078 hp hm
  · exact exists_9079 hp hm
  · exact exists_9080 hp hm
private theorem exists_block_9081_9100 (p : ℕ) (hlo : 9081 ≤ p) (hhi : p ≤ 9100) (hp : Nat.Prime p) (hm : p % 4 = 1) :
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := by
  interval_cases p
  · exact exists_9081 hp hm
  · exact exists_9082 hp hm
  · exact exists_9083 hp hm
  · exact exists_9084 hp hm
  · exact exists_9085 hp hm
  · exact exists_9086 hp hm
  · exact exists_9087 hp hm
  · exact exists_9088 hp hm
  · exact exists_9089 hp hm
  · exact exists_9090 hp hm
  · exact exists_9091 hp hm
  · exact exists_9092 hp hm
  · exact exists_9093 hp hm
  · exact exists_9094 hp hm
  · exact exists_9095 hp hm
  · exact exists_9096 hp hm
  · exact exists_9097 hp hm
  · exact exists_9098 hp hm
  · exact exists_9099 hp hm
  · exact exists_9100 hp hm
private theorem exists_block_9101_9120 (p : ℕ) (hlo : 9101 ≤ p) (hhi : p ≤ 9120) (hp : Nat.Prime p) (hm : p % 4 = 1) :
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := by
  interval_cases p
  · exact exists_9101 hp hm
  · exact exists_9102 hp hm
  · exact exists_9103 hp hm
  · exact exists_9104 hp hm
  · exact exists_9105 hp hm
  · exact exists_9106 hp hm
  · exact exists_9107 hp hm
  · exact exists_9108 hp hm
  · exact exists_9109 hp hm
  · exact exists_9110 hp hm
  · exact exists_9111 hp hm
  · exact exists_9112 hp hm
  · exact exists_9113 hp hm
  · exact exists_9114 hp hm
  · exact exists_9115 hp hm
  · exact exists_9116 hp hm
  · exact exists_9117 hp hm
  · exact exists_9118 hp hm
  · exact exists_9119 hp hm
  · exact exists_9120 hp hm
private theorem exists_block_9121_9140 (p : ℕ) (hlo : 9121 ≤ p) (hhi : p ≤ 9140) (hp : Nat.Prime p) (hm : p % 4 = 1) :
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := by
  interval_cases p
  · exact exists_9121 hp hm
  · exact exists_9122 hp hm
  · exact exists_9123 hp hm
  · exact exists_9124 hp hm
  · exact exists_9125 hp hm
  · exact exists_9126 hp hm
  · exact exists_9127 hp hm
  · exact exists_9128 hp hm
  · exact exists_9129 hp hm
  · exact exists_9130 hp hm
  · exact exists_9131 hp hm
  · exact exists_9132 hp hm
  · exact exists_9133 hp hm
  · exact exists_9134 hp hm
  · exact exists_9135 hp hm
  · exact exists_9136 hp hm
  · exact exists_9137 hp hm
  · exact exists_9138 hp hm
  · exact exists_9139 hp hm
  · exact exists_9140 hp hm
private theorem exists_block_9141_9150 (p : ℕ) (hlo : 9141 ≤ p) (hhi : p ≤ 9150) (hp : Nat.Prime p) (hm : p % 4 = 1) :
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := by
  interval_cases p
  · exact exists_9141 hp hm
  · exact exists_9142 hp hm
  · exact exists_9143 hp hm
  · exact exists_9144 hp hm
  · exact exists_9145 hp hm
  · exact exists_9146 hp hm
  · exact exists_9147 hp hm
  · exact exists_9148 hp hm
  · exact exists_9149 hp hm
  · exact exists_9150 hp hm

private theorem exists_of_range (p : ℕ) (hn : 9000 < p) (hN : p ≤ 9150) (hp : Nat.Prime p) (hm : p % 4 = 1) :
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := by
  rcases Nat.lt_or_ge p 9021 with h9021 | h9021
  · exact exists_block_9001_9020 p (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h9021) hp hm
  rcases Nat.lt_or_ge p 9041 with h9041 | h9041
  · exact exists_block_9021_9040 p h9021 (Nat.lt_succ_iff.mp h9041) hp hm
  rcases Nat.lt_or_ge p 9061 with h9061 | h9061
  · exact exists_block_9041_9060 p h9041 (Nat.lt_succ_iff.mp h9061) hp hm
  rcases Nat.lt_or_ge p 9081 with h9081 | h9081
  · exact exists_block_9061_9080 p h9061 (Nat.lt_succ_iff.mp h9081) hp hm
  rcases Nat.lt_or_ge p 9101 with h9101 | h9101
  · exact exists_block_9081_9100 p h9081 (Nat.lt_succ_iff.mp h9101) hp hm
  rcases Nat.lt_or_ge p 9121 with h9121 | h9121
  · exact exists_block_9101_9120 p h9101 (Nat.lt_succ_iff.mp h9121) hp hm
  rcases Nat.lt_or_ge p 9141 with h9141 | h9141
  · exact exists_block_9121_9140 p h9121 (Nat.lt_succ_iff.mp h9141) hp hm
  exact exists_block_9141_9150 p h9141 hN hp hm

def H1 : Prop :=
  ∀ p : ℕ, 9000 < p → p ≤ 9150 → Nat.Prime p → p % 4 = 1 → ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2)

def H2 : Prop :=
  ∀ p : ℕ, 9150 < p → Nat.Prime p → p % 4 = 1 → ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2)

theorem H1_holds : H1 := by
  intro p hn hN hp hm
  exact exists_of_range p hn hN hp hm

theorem main : H1 → H2 → OMA.R_oeis_a240232_R1_H2_R1_H1_R1.H4 := by
  intro h1 h2 p hl hp hm
  rcases Nat.lt_or_ge 9150 p with h | h
  · exact h2 p h hp hm
  · exact h1 p hl h hp hm

end OMA.R_oeis_a240232_R1_H2_R1_H1_R1_H4_R1
