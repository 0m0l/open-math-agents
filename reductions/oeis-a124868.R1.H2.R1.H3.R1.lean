import OMAReductions.R_oeis_a124868_R1_H2_R1
import Mathlib

/-
  Every r with 5001 ≤ r ≤ 5150: if r is prime some 0 < d with 3 + d < r has r - d and r + d prime.
  The leftover is every r > 5150.
-/

namespace OMA.R_oeis_a124868_R1_H2_R1_H3_R1

private theorem exists_5001 (hp : Nat.Prime 5001) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5001 ∧ (5001 - d).Prime ∧ (5001 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5002 (hp : Nat.Prime 5002) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5002 ∧ (5002 - d).Prime ∧ (5002 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5003 (hp : Nat.Prime 5003) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5003 ∧ (5003 - d).Prime ∧ (5003 + d).Prime :=
  ⟨36, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5004 (hp : Nat.Prime 5004) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5004 ∧ (5004 - d).Prime ∧ (5004 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5005 (hp : Nat.Prime 5005) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5005 ∧ (5005 - d).Prime ∧ (5005 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5006 (hp : Nat.Prime 5006) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5006 ∧ (5006 - d).Prime ∧ (5006 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5007 (hp : Nat.Prime 5007) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5007 ∧ (5007 - d).Prime ∧ (5007 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5008 (hp : Nat.Prime 5008) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5008 ∧ (5008 - d).Prime ∧ (5008 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5009 (hp : Nat.Prime 5009) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5009 ∧ (5009 - d).Prime ∧ (5009 + d).Prime :=
  ⟨42, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5010 (hp : Nat.Prime 5010) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5010 ∧ (5010 - d).Prime ∧ (5010 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5011 (hp : Nat.Prime 5011) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5011 ∧ (5011 - d).Prime ∧ (5011 + d).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5012 (hp : Nat.Prime 5012) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5012 ∧ (5012 - d).Prime ∧ (5012 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5013 (hp : Nat.Prime 5013) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5013 ∧ (5013 - d).Prime ∧ (5013 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5014 (hp : Nat.Prime 5014) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5014 ∧ (5014 - d).Prime ∧ (5014 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5015 (hp : Nat.Prime 5015) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5015 ∧ (5015 - d).Prime ∧ (5015 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5016 (hp : Nat.Prime 5016) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5016 ∧ (5016 - d).Prime ∧ (5016 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5017 (hp : Nat.Prime 5017) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5017 ∧ (5017 - d).Prime ∧ (5017 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5018 (hp : Nat.Prime 5018) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5018 ∧ (5018 - d).Prime ∧ (5018 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5019 (hp : Nat.Prime 5019) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5019 ∧ (5019 - d).Prime ∧ (5019 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5020 (hp : Nat.Prime 5020) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5020 ∧ (5020 - d).Prime ∧ (5020 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5021 (hp : Nat.Prime 5021) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5021 ∧ (5021 - d).Prime ∧ (5021 + d).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5022 (hp : Nat.Prime 5022) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5022 ∧ (5022 - d).Prime ∧ (5022 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5023 (hp : Nat.Prime 5023) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5023 ∧ (5023 - d).Prime ∧ (5023 + d).Prime :=
  ⟨36, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5024 (hp : Nat.Prime 5024) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5024 ∧ (5024 - d).Prime ∧ (5024 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5025 (hp : Nat.Prime 5025) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5025 ∧ (5025 - d).Prime ∧ (5025 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5026 (hp : Nat.Prime 5026) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5026 ∧ (5026 - d).Prime ∧ (5026 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5027 (hp : Nat.Prime 5027) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5027 ∧ (5027 - d).Prime ∧ (5027 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5028 (hp : Nat.Prime 5028) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5028 ∧ (5028 - d).Prime ∧ (5028 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5029 (hp : Nat.Prime 5029) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5029 ∧ (5029 - d).Prime ∧ (5029 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5030 (hp : Nat.Prime 5030) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5030 ∧ (5030 - d).Prime ∧ (5030 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5031 (hp : Nat.Prime 5031) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5031 ∧ (5031 - d).Prime ∧ (5031 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5032 (hp : Nat.Prime 5032) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5032 ∧ (5032 - d).Prime ∧ (5032 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5033 (hp : Nat.Prime 5033) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5033 ∧ (5033 - d).Prime ∧ (5033 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5034 (hp : Nat.Prime 5034) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5034 ∧ (5034 - d).Prime ∧ (5034 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5035 (hp : Nat.Prime 5035) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5035 ∧ (5035 - d).Prime ∧ (5035 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5036 (hp : Nat.Prime 5036) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5036 ∧ (5036 - d).Prime ∧ (5036 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5037 (hp : Nat.Prime 5037) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5037 ∧ (5037 - d).Prime ∧ (5037 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5038 (hp : Nat.Prime 5038) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5038 ∧ (5038 - d).Prime ∧ (5038 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5039 (hp : Nat.Prime 5039) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5039 ∧ (5039 - d).Prime ∧ (5039 + d).Prime :=
  ⟨108, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5040 (hp : Nat.Prime 5040) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5040 ∧ (5040 - d).Prime ∧ (5040 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5041 (hp : Nat.Prime 5041) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5041 ∧ (5041 - d).Prime ∧ (5041 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5042 (hp : Nat.Prime 5042) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5042 ∧ (5042 - d).Prime ∧ (5042 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5043 (hp : Nat.Prime 5043) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5043 ∧ (5043 - d).Prime ∧ (5043 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5044 (hp : Nat.Prime 5044) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5044 ∧ (5044 - d).Prime ∧ (5044 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5045 (hp : Nat.Prime 5045) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5045 ∧ (5045 - d).Prime ∧ (5045 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5046 (hp : Nat.Prime 5046) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5046 ∧ (5046 - d).Prime ∧ (5046 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5047 (hp : Nat.Prime 5047) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5047 ∧ (5047 - d).Prime ∧ (5047 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5048 (hp : Nat.Prime 5048) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5048 ∧ (5048 - d).Prime ∧ (5048 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5049 (hp : Nat.Prime 5049) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5049 ∧ (5049 - d).Prime ∧ (5049 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5050 (hp : Nat.Prime 5050) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5050 ∧ (5050 - d).Prime ∧ (5050 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5051 (hp : Nat.Prime 5051) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5051 ∧ (5051 - d).Prime ∧ (5051 + d).Prime :=
  ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5052 (hp : Nat.Prime 5052) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5052 ∧ (5052 - d).Prime ∧ (5052 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5053 (hp : Nat.Prime 5053) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5053 ∧ (5053 - d).Prime ∧ (5053 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5054 (hp : Nat.Prime 5054) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5054 ∧ (5054 - d).Prime ∧ (5054 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5055 (hp : Nat.Prime 5055) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5055 ∧ (5055 - d).Prime ∧ (5055 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5056 (hp : Nat.Prime 5056) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5056 ∧ (5056 - d).Prime ∧ (5056 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5057 (hp : Nat.Prime 5057) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5057 ∧ (5057 - d).Prime ∧ (5057 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5058 (hp : Nat.Prime 5058) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5058 ∧ (5058 - d).Prime ∧ (5058 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5059 (hp : Nat.Prime 5059) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5059 ∧ (5059 - d).Prime ∧ (5059 + d).Prime :=
  ⟨48, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5060 (hp : Nat.Prime 5060) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5060 ∧ (5060 - d).Prime ∧ (5060 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5061 (hp : Nat.Prime 5061) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5061 ∧ (5061 - d).Prime ∧ (5061 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5062 (hp : Nat.Prime 5062) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5062 ∧ (5062 - d).Prime ∧ (5062 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5063 (hp : Nat.Prime 5063) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5063 ∧ (5063 - d).Prime ∧ (5063 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5064 (hp : Nat.Prime 5064) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5064 ∧ (5064 - d).Prime ∧ (5064 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5065 (hp : Nat.Prime 5065) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5065 ∧ (5065 - d).Prime ∧ (5065 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5066 (hp : Nat.Prime 5066) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5066 ∧ (5066 - d).Prime ∧ (5066 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5067 (hp : Nat.Prime 5067) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5067 ∧ (5067 - d).Prime ∧ (5067 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5068 (hp : Nat.Prime 5068) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5068 ∧ (5068 - d).Prime ∧ (5068 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5069 (hp : Nat.Prime 5069) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5069 ∧ (5069 - d).Prime ∧ (5069 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5070 (hp : Nat.Prime 5070) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5070 ∧ (5070 - d).Prime ∧ (5070 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5071 (hp : Nat.Prime 5071) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5071 ∧ (5071 - d).Prime ∧ (5071 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5072 (hp : Nat.Prime 5072) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5072 ∧ (5072 - d).Prime ∧ (5072 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5073 (hp : Nat.Prime 5073) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5073 ∧ (5073 - d).Prime ∧ (5073 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5074 (hp : Nat.Prime 5074) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5074 ∧ (5074 - d).Prime ∧ (5074 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5075 (hp : Nat.Prime 5075) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5075 ∧ (5075 - d).Prime ∧ (5075 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5076 (hp : Nat.Prime 5076) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5076 ∧ (5076 - d).Prime ∧ (5076 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5077 (hp : Nat.Prime 5077) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5077 ∧ (5077 - d).Prime ∧ (5077 + d).Prime :=
  ⟨90, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5078 (hp : Nat.Prime 5078) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5078 ∧ (5078 - d).Prime ∧ (5078 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5079 (hp : Nat.Prime 5079) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5079 ∧ (5079 - d).Prime ∧ (5079 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5080 (hp : Nat.Prime 5080) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5080 ∧ (5080 - d).Prime ∧ (5080 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5081 (hp : Nat.Prime 5081) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5081 ∧ (5081 - d).Prime ∧ (5081 + d).Prime :=
  ⟨72, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5082 (hp : Nat.Prime 5082) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5082 ∧ (5082 - d).Prime ∧ (5082 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5083 (hp : Nat.Prime 5083) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5083 ∧ (5083 - d).Prime ∧ (5083 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5084 (hp : Nat.Prime 5084) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5084 ∧ (5084 - d).Prime ∧ (5084 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5085 (hp : Nat.Prime 5085) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5085 ∧ (5085 - d).Prime ∧ (5085 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5086 (hp : Nat.Prime 5086) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5086 ∧ (5086 - d).Prime ∧ (5086 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5087 (hp : Nat.Prime 5087) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5087 ∧ (5087 - d).Prime ∧ (5087 + d).Prime :=
  ⟨66, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5088 (hp : Nat.Prime 5088) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5088 ∧ (5088 - d).Prime ∧ (5088 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5089 (hp : Nat.Prime 5089) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5089 ∧ (5089 - d).Prime ∧ (5089 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5090 (hp : Nat.Prime 5090) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5090 ∧ (5090 - d).Prime ∧ (5090 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5091 (hp : Nat.Prime 5091) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5091 ∧ (5091 - d).Prime ∧ (5091 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5092 (hp : Nat.Prime 5092) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5092 ∧ (5092 - d).Prime ∧ (5092 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5093 (hp : Nat.Prime 5093) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5093 ∧ (5093 - d).Prime ∧ (5093 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5094 (hp : Nat.Prime 5094) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5094 ∧ (5094 - d).Prime ∧ (5094 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5095 (hp : Nat.Prime 5095) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5095 ∧ (5095 - d).Prime ∧ (5095 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5096 (hp : Nat.Prime 5096) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5096 ∧ (5096 - d).Prime ∧ (5096 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5097 (hp : Nat.Prime 5097) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5097 ∧ (5097 - d).Prime ∧ (5097 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5098 (hp : Nat.Prime 5098) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5098 ∧ (5098 - d).Prime ∧ (5098 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5099 (hp : Nat.Prime 5099) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5099 ∧ (5099 - d).Prime ∧ (5099 + d).Prime :=
  ⟨48, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5100 (hp : Nat.Prime 5100) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5100 ∧ (5100 - d).Prime ∧ (5100 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5101 (hp : Nat.Prime 5101) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5101 ∧ (5101 - d).Prime ∧ (5101 + d).Prime :=
  ⟨78, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5102 (hp : Nat.Prime 5102) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5102 ∧ (5102 - d).Prime ∧ (5102 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5103 (hp : Nat.Prime 5103) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5103 ∧ (5103 - d).Prime ∧ (5103 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5104 (hp : Nat.Prime 5104) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5104 ∧ (5104 - d).Prime ∧ (5104 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5105 (hp : Nat.Prime 5105) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5105 ∧ (5105 - d).Prime ∧ (5105 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5106 (hp : Nat.Prime 5106) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5106 ∧ (5106 - d).Prime ∧ (5106 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5107 (hp : Nat.Prime 5107) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5107 ∧ (5107 - d).Prime ∧ (5107 + d).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5108 (hp : Nat.Prime 5108) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5108 ∧ (5108 - d).Prime ∧ (5108 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5109 (hp : Nat.Prime 5109) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5109 ∧ (5109 - d).Prime ∧ (5109 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5110 (hp : Nat.Prime 5110) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5110 ∧ (5110 - d).Prime ∧ (5110 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5111 (hp : Nat.Prime 5111) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5111 ∧ (5111 - d).Prime ∧ (5111 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5112 (hp : Nat.Prime 5112) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5112 ∧ (5112 - d).Prime ∧ (5112 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5113 (hp : Nat.Prime 5113) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5113 ∧ (5113 - d).Prime ∧ (5113 + d).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5114 (hp : Nat.Prime 5114) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5114 ∧ (5114 - d).Prime ∧ (5114 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5115 (hp : Nat.Prime 5115) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5115 ∧ (5115 - d).Prime ∧ (5115 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5116 (hp : Nat.Prime 5116) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5116 ∧ (5116 - d).Prime ∧ (5116 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5117 (hp : Nat.Prime 5117) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5117 ∧ (5117 - d).Prime ∧ (5117 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5118 (hp : Nat.Prime 5118) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5118 ∧ (5118 - d).Prime ∧ (5118 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5119 (hp : Nat.Prime 5119) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5119 ∧ (5119 - d).Prime ∧ (5119 + d).Prime :=
  ⟨60, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5120 (hp : Nat.Prime 5120) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5120 ∧ (5120 - d).Prime ∧ (5120 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5121 (hp : Nat.Prime 5121) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5121 ∧ (5121 - d).Prime ∧ (5121 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5122 (hp : Nat.Prime 5122) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5122 ∧ (5122 - d).Prime ∧ (5122 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5123 (hp : Nat.Prime 5123) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5123 ∧ (5123 - d).Prime ∧ (5123 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5124 (hp : Nat.Prime 5124) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5124 ∧ (5124 - d).Prime ∧ (5124 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5125 (hp : Nat.Prime 5125) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5125 ∧ (5125 - d).Prime ∧ (5125 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5126 (hp : Nat.Prime 5126) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5126 ∧ (5126 - d).Prime ∧ (5126 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5127 (hp : Nat.Prime 5127) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5127 ∧ (5127 - d).Prime ∧ (5127 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5128 (hp : Nat.Prime 5128) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5128 ∧ (5128 - d).Prime ∧ (5128 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5129 (hp : Nat.Prime 5129) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5129 ∧ (5129 - d).Prime ∧ (5129 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5130 (hp : Nat.Prime 5130) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5130 ∧ (5130 - d).Prime ∧ (5130 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5131 (hp : Nat.Prime 5131) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5131 ∧ (5131 - d).Prime ∧ (5131 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5132 (hp : Nat.Prime 5132) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5132 ∧ (5132 - d).Prime ∧ (5132 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5133 (hp : Nat.Prime 5133) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5133 ∧ (5133 - d).Prime ∧ (5133 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5134 (hp : Nat.Prime 5134) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5134 ∧ (5134 - d).Prime ∧ (5134 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5135 (hp : Nat.Prime 5135) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5135 ∧ (5135 - d).Prime ∧ (5135 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5136 (hp : Nat.Prime 5136) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5136 ∧ (5136 - d).Prime ∧ (5136 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5137 (hp : Nat.Prime 5137) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5137 ∧ (5137 - d).Prime ∧ (5137 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5138 (hp : Nat.Prime 5138) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5138 ∧ (5138 - d).Prime ∧ (5138 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5139 (hp : Nat.Prime 5139) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5139 ∧ (5139 - d).Prime ∧ (5139 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5140 (hp : Nat.Prime 5140) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5140 ∧ (5140 - d).Prime ∧ (5140 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5141 (hp : Nat.Prime 5141) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5141 ∧ (5141 - d).Prime ∧ (5141 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5142 (hp : Nat.Prime 5142) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5142 ∧ (5142 - d).Prime ∧ (5142 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5143 (hp : Nat.Prime 5143) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5143 ∧ (5143 - d).Prime ∧ (5143 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5144 (hp : Nat.Prime 5144) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5144 ∧ (5144 - d).Prime ∧ (5144 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5145 (hp : Nat.Prime 5145) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5145 ∧ (5145 - d).Prime ∧ (5145 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5146 (hp : Nat.Prime 5146) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5146 ∧ (5146 - d).Prime ∧ (5146 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5147 (hp : Nat.Prime 5147) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5147 ∧ (5147 - d).Prime ∧ (5147 + d).Prime :=
  ⟨126, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5148 (hp : Nat.Prime 5148) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5148 ∧ (5148 - d).Prime ∧ (5148 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5149 (hp : Nat.Prime 5149) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5149 ∧ (5149 - d).Prime ∧ (5149 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_5150 (hp : Nat.Prime 5150) : ∃ d : ℕ, 0 < d ∧ 3 + d < 5150 ∧ (5150 - d).Prime ∧ (5150 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_block_5001_5020 (r : ℕ) (hlo : 5001 ≤ r) (hhi : r ≤ 5020) (hp : r.Prime) :
    ∃ d : ℕ, 0 < d ∧ 3 + d < r ∧ (r - d).Prime ∧ (r + d).Prime := by
  interval_cases r
  · exact exists_5001 hp
  · exact exists_5002 hp
  · exact exists_5003 hp
  · exact exists_5004 hp
  · exact exists_5005 hp
  · exact exists_5006 hp
  · exact exists_5007 hp
  · exact exists_5008 hp
  · exact exists_5009 hp
  · exact exists_5010 hp
  · exact exists_5011 hp
  · exact exists_5012 hp
  · exact exists_5013 hp
  · exact exists_5014 hp
  · exact exists_5015 hp
  · exact exists_5016 hp
  · exact exists_5017 hp
  · exact exists_5018 hp
  · exact exists_5019 hp
  · exact exists_5020 hp
private theorem exists_block_5021_5040 (r : ℕ) (hlo : 5021 ≤ r) (hhi : r ≤ 5040) (hp : r.Prime) :
    ∃ d : ℕ, 0 < d ∧ 3 + d < r ∧ (r - d).Prime ∧ (r + d).Prime := by
  interval_cases r
  · exact exists_5021 hp
  · exact exists_5022 hp
  · exact exists_5023 hp
  · exact exists_5024 hp
  · exact exists_5025 hp
  · exact exists_5026 hp
  · exact exists_5027 hp
  · exact exists_5028 hp
  · exact exists_5029 hp
  · exact exists_5030 hp
  · exact exists_5031 hp
  · exact exists_5032 hp
  · exact exists_5033 hp
  · exact exists_5034 hp
  · exact exists_5035 hp
  · exact exists_5036 hp
  · exact exists_5037 hp
  · exact exists_5038 hp
  · exact exists_5039 hp
  · exact exists_5040 hp
private theorem exists_block_5041_5060 (r : ℕ) (hlo : 5041 ≤ r) (hhi : r ≤ 5060) (hp : r.Prime) :
    ∃ d : ℕ, 0 < d ∧ 3 + d < r ∧ (r - d).Prime ∧ (r + d).Prime := by
  interval_cases r
  · exact exists_5041 hp
  · exact exists_5042 hp
  · exact exists_5043 hp
  · exact exists_5044 hp
  · exact exists_5045 hp
  · exact exists_5046 hp
  · exact exists_5047 hp
  · exact exists_5048 hp
  · exact exists_5049 hp
  · exact exists_5050 hp
  · exact exists_5051 hp
  · exact exists_5052 hp
  · exact exists_5053 hp
  · exact exists_5054 hp
  · exact exists_5055 hp
  · exact exists_5056 hp
  · exact exists_5057 hp
  · exact exists_5058 hp
  · exact exists_5059 hp
  · exact exists_5060 hp
private theorem exists_block_5061_5080 (r : ℕ) (hlo : 5061 ≤ r) (hhi : r ≤ 5080) (hp : r.Prime) :
    ∃ d : ℕ, 0 < d ∧ 3 + d < r ∧ (r - d).Prime ∧ (r + d).Prime := by
  interval_cases r
  · exact exists_5061 hp
  · exact exists_5062 hp
  · exact exists_5063 hp
  · exact exists_5064 hp
  · exact exists_5065 hp
  · exact exists_5066 hp
  · exact exists_5067 hp
  · exact exists_5068 hp
  · exact exists_5069 hp
  · exact exists_5070 hp
  · exact exists_5071 hp
  · exact exists_5072 hp
  · exact exists_5073 hp
  · exact exists_5074 hp
  · exact exists_5075 hp
  · exact exists_5076 hp
  · exact exists_5077 hp
  · exact exists_5078 hp
  · exact exists_5079 hp
  · exact exists_5080 hp
private theorem exists_block_5081_5100 (r : ℕ) (hlo : 5081 ≤ r) (hhi : r ≤ 5100) (hp : r.Prime) :
    ∃ d : ℕ, 0 < d ∧ 3 + d < r ∧ (r - d).Prime ∧ (r + d).Prime := by
  interval_cases r
  · exact exists_5081 hp
  · exact exists_5082 hp
  · exact exists_5083 hp
  · exact exists_5084 hp
  · exact exists_5085 hp
  · exact exists_5086 hp
  · exact exists_5087 hp
  · exact exists_5088 hp
  · exact exists_5089 hp
  · exact exists_5090 hp
  · exact exists_5091 hp
  · exact exists_5092 hp
  · exact exists_5093 hp
  · exact exists_5094 hp
  · exact exists_5095 hp
  · exact exists_5096 hp
  · exact exists_5097 hp
  · exact exists_5098 hp
  · exact exists_5099 hp
  · exact exists_5100 hp
private theorem exists_block_5101_5120 (r : ℕ) (hlo : 5101 ≤ r) (hhi : r ≤ 5120) (hp : r.Prime) :
    ∃ d : ℕ, 0 < d ∧ 3 + d < r ∧ (r - d).Prime ∧ (r + d).Prime := by
  interval_cases r
  · exact exists_5101 hp
  · exact exists_5102 hp
  · exact exists_5103 hp
  · exact exists_5104 hp
  · exact exists_5105 hp
  · exact exists_5106 hp
  · exact exists_5107 hp
  · exact exists_5108 hp
  · exact exists_5109 hp
  · exact exists_5110 hp
  · exact exists_5111 hp
  · exact exists_5112 hp
  · exact exists_5113 hp
  · exact exists_5114 hp
  · exact exists_5115 hp
  · exact exists_5116 hp
  · exact exists_5117 hp
  · exact exists_5118 hp
  · exact exists_5119 hp
  · exact exists_5120 hp
private theorem exists_block_5121_5140 (r : ℕ) (hlo : 5121 ≤ r) (hhi : r ≤ 5140) (hp : r.Prime) :
    ∃ d : ℕ, 0 < d ∧ 3 + d < r ∧ (r - d).Prime ∧ (r + d).Prime := by
  interval_cases r
  · exact exists_5121 hp
  · exact exists_5122 hp
  · exact exists_5123 hp
  · exact exists_5124 hp
  · exact exists_5125 hp
  · exact exists_5126 hp
  · exact exists_5127 hp
  · exact exists_5128 hp
  · exact exists_5129 hp
  · exact exists_5130 hp
  · exact exists_5131 hp
  · exact exists_5132 hp
  · exact exists_5133 hp
  · exact exists_5134 hp
  · exact exists_5135 hp
  · exact exists_5136 hp
  · exact exists_5137 hp
  · exact exists_5138 hp
  · exact exists_5139 hp
  · exact exists_5140 hp
private theorem exists_block_5141_5150 (r : ℕ) (hlo : 5141 ≤ r) (hhi : r ≤ 5150) (hp : r.Prime) :
    ∃ d : ℕ, 0 < d ∧ 3 + d < r ∧ (r - d).Prime ∧ (r + d).Prime := by
  interval_cases r
  · exact exists_5141 hp
  · exact exists_5142 hp
  · exact exists_5143 hp
  · exact exists_5144 hp
  · exact exists_5145 hp
  · exact exists_5146 hp
  · exact exists_5147 hp
  · exact exists_5148 hp
  · exact exists_5149 hp
  · exact exists_5150 hp

private theorem exists_of_range (r : ℕ) (hn : 5000 < r) (hN : r ≤ 5150) (hp : r.Prime) :
    ∃ d : ℕ, 0 < d ∧ 3 + d < r ∧ (r - d).Prime ∧ (r + d).Prime := by
  rcases Nat.lt_or_ge r 5021 with h5021 | h5021
  · exact exists_block_5001_5020 r (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h5021) hp
  rcases Nat.lt_or_ge r 5041 with h5041 | h5041
  · exact exists_block_5021_5040 r h5021 (Nat.lt_succ_iff.mp h5041) hp
  rcases Nat.lt_or_ge r 5061 with h5061 | h5061
  · exact exists_block_5041_5060 r h5041 (Nat.lt_succ_iff.mp h5061) hp
  rcases Nat.lt_or_ge r 5081 with h5081 | h5081
  · exact exists_block_5061_5080 r h5061 (Nat.lt_succ_iff.mp h5081) hp
  rcases Nat.lt_or_ge r 5101 with h5101 | h5101
  · exact exists_block_5081_5100 r h5081 (Nat.lt_succ_iff.mp h5101) hp
  rcases Nat.lt_or_ge r 5121 with h5121 | h5121
  · exact exists_block_5101_5120 r h5101 (Nat.lt_succ_iff.mp h5121) hp
  rcases Nat.lt_or_ge r 5141 with h5141 | h5141
  · exact exists_block_5121_5140 r h5121 (Nat.lt_succ_iff.mp h5141) hp
  exact exists_block_5141_5150 r h5141 hN hp

def H1 : Prop :=
  ∀ r : ℕ, 5000 < r → r ≤ 5150 → r.Prime → ∃ d : ℕ, 0 < d ∧ 3 + d < r ∧ (r - d).Prime ∧ (r + d).Prime

def H2 : Prop :=
  ∀ r : ℕ, 5150 < r → r.Prime → ∃ d : ℕ, 0 < d ∧ 3 + d < r ∧ (r - d).Prime ∧ (r + d).Prime

theorem H1_holds : H1 := by
  intro r hn hN hp
  exact exists_of_range r hn hN hp

theorem main : H1 → H2 → OMA.R_oeis_a124868_R1_H2_R1.H3 := by
  intro h1 h2 r hp hl
  rcases Nat.lt_or_ge 5150 r with h | h
  · exact h2 r h hp
  · exact h1 r hl h hp

end OMA.R_oeis_a124868_R1_H2_R1_H3_R1
