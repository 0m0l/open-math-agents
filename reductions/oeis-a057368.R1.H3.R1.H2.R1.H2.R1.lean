import OMAReductions.R_oeis_a057368_R1_H3_R1_H2_R1
import Mathlib

/-
  Every n with 5001 ≤ n ≤ 5150: if n is a prime ≡ 5 mod 8 some 1 ≤ b ≤ n has n^2 + b^2 prime.
  The leftover is every n > 5150.
-/

namespace OMA.R_oeis_a057368_R1_H3_R1_H2_R1_H2_R1

private theorem exists_5001 (hp : Nat.Prime 5001) (hm : 5001 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5001 ∧ (5001 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5002 (hp : Nat.Prime 5002) (hm : 5002 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5002 ∧ (5002 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5003 (hp : Nat.Prime 5003) (hm : 5003 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5003 ∧ (5003 ^ 2 + b ^ 2).Prime :=
  absurd hm (by decide)
private theorem exists_5004 (hp : Nat.Prime 5004) (hm : 5004 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5004 ∧ (5004 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5005 (hp : Nat.Prime 5005) (hm : 5005 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5005 ∧ (5005 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5006 (hp : Nat.Prime 5006) (hm : 5006 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5006 ∧ (5006 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5007 (hp : Nat.Prime 5007) (hm : 5007 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5007 ∧ (5007 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5008 (hp : Nat.Prime 5008) (hm : 5008 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5008 ∧ (5008 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5009 (hp : Nat.Prime 5009) (hm : 5009 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5009 ∧ (5009 ^ 2 + b ^ 2).Prime :=
  absurd hm (by decide)
private theorem exists_5010 (hp : Nat.Prime 5010) (hm : 5010 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5010 ∧ (5010 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5011 (hp : Nat.Prime 5011) (hm : 5011 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5011 ∧ (5011 ^ 2 + b ^ 2).Prime :=
  absurd hm (by decide)
private theorem exists_5012 (hp : Nat.Prime 5012) (hm : 5012 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5012 ∧ (5012 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5013 (hp : Nat.Prime 5013) (hm : 5013 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5013 ∧ (5013 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5014 (hp : Nat.Prime 5014) (hm : 5014 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5014 ∧ (5014 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5015 (hp : Nat.Prime 5015) (hm : 5015 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5015 ∧ (5015 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5016 (hp : Nat.Prime 5016) (hm : 5016 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5016 ∧ (5016 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5017 (hp : Nat.Prime 5017) (hm : 5017 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5017 ∧ (5017 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5018 (hp : Nat.Prime 5018) (hm : 5018 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5018 ∧ (5018 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5019 (hp : Nat.Prime 5019) (hm : 5019 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5019 ∧ (5019 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5020 (hp : Nat.Prime 5020) (hm : 5020 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5020 ∧ (5020 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5021 (hp : Nat.Prime 5021) (hm : 5021 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5021 ∧ (5021 ^ 2 + b ^ 2).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5022 (hp : Nat.Prime 5022) (hm : 5022 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5022 ∧ (5022 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5023 (hp : Nat.Prime 5023) (hm : 5023 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5023 ∧ (5023 ^ 2 + b ^ 2).Prime :=
  absurd hm (by decide)
private theorem exists_5024 (hp : Nat.Prime 5024) (hm : 5024 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5024 ∧ (5024 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5025 (hp : Nat.Prime 5025) (hm : 5025 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5025 ∧ (5025 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5026 (hp : Nat.Prime 5026) (hm : 5026 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5026 ∧ (5026 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5027 (hp : Nat.Prime 5027) (hm : 5027 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5027 ∧ (5027 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5028 (hp : Nat.Prime 5028) (hm : 5028 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5028 ∧ (5028 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5029 (hp : Nat.Prime 5029) (hm : 5029 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5029 ∧ (5029 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5030 (hp : Nat.Prime 5030) (hm : 5030 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5030 ∧ (5030 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5031 (hp : Nat.Prime 5031) (hm : 5031 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5031 ∧ (5031 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5032 (hp : Nat.Prime 5032) (hm : 5032 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5032 ∧ (5032 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5033 (hp : Nat.Prime 5033) (hm : 5033 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5033 ∧ (5033 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5034 (hp : Nat.Prime 5034) (hm : 5034 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5034 ∧ (5034 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5035 (hp : Nat.Prime 5035) (hm : 5035 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5035 ∧ (5035 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5036 (hp : Nat.Prime 5036) (hm : 5036 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5036 ∧ (5036 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5037 (hp : Nat.Prime 5037) (hm : 5037 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5037 ∧ (5037 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5038 (hp : Nat.Prime 5038) (hm : 5038 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5038 ∧ (5038 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5039 (hp : Nat.Prime 5039) (hm : 5039 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5039 ∧ (5039 ^ 2 + b ^ 2).Prime :=
  absurd hm (by decide)
private theorem exists_5040 (hp : Nat.Prime 5040) (hm : 5040 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5040 ∧ (5040 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5041 (hp : Nat.Prime 5041) (hm : 5041 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5041 ∧ (5041 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5042 (hp : Nat.Prime 5042) (hm : 5042 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5042 ∧ (5042 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5043 (hp : Nat.Prime 5043) (hm : 5043 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5043 ∧ (5043 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5044 (hp : Nat.Prime 5044) (hm : 5044 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5044 ∧ (5044 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5045 (hp : Nat.Prime 5045) (hm : 5045 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5045 ∧ (5045 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5046 (hp : Nat.Prime 5046) (hm : 5046 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5046 ∧ (5046 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5047 (hp : Nat.Prime 5047) (hm : 5047 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5047 ∧ (5047 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5048 (hp : Nat.Prime 5048) (hm : 5048 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5048 ∧ (5048 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5049 (hp : Nat.Prime 5049) (hm : 5049 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5049 ∧ (5049 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5050 (hp : Nat.Prime 5050) (hm : 5050 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5050 ∧ (5050 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5051 (hp : Nat.Prime 5051) (hm : 5051 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5051 ∧ (5051 ^ 2 + b ^ 2).Prime :=
  absurd hm (by decide)
private theorem exists_5052 (hp : Nat.Prime 5052) (hm : 5052 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5052 ∧ (5052 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5053 (hp : Nat.Prime 5053) (hm : 5053 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5053 ∧ (5053 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5054 (hp : Nat.Prime 5054) (hm : 5054 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5054 ∧ (5054 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5055 (hp : Nat.Prime 5055) (hm : 5055 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5055 ∧ (5055 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5056 (hp : Nat.Prime 5056) (hm : 5056 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5056 ∧ (5056 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5057 (hp : Nat.Prime 5057) (hm : 5057 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5057 ∧ (5057 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5058 (hp : Nat.Prime 5058) (hm : 5058 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5058 ∧ (5058 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5059 (hp : Nat.Prime 5059) (hm : 5059 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5059 ∧ (5059 ^ 2 + b ^ 2).Prime :=
  absurd hm (by decide)
private theorem exists_5060 (hp : Nat.Prime 5060) (hm : 5060 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5060 ∧ (5060 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5061 (hp : Nat.Prime 5061) (hm : 5061 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5061 ∧ (5061 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5062 (hp : Nat.Prime 5062) (hm : 5062 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5062 ∧ (5062 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5063 (hp : Nat.Prime 5063) (hm : 5063 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5063 ∧ (5063 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5064 (hp : Nat.Prime 5064) (hm : 5064 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5064 ∧ (5064 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5065 (hp : Nat.Prime 5065) (hm : 5065 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5065 ∧ (5065 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5066 (hp : Nat.Prime 5066) (hm : 5066 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5066 ∧ (5066 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5067 (hp : Nat.Prime 5067) (hm : 5067 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5067 ∧ (5067 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5068 (hp : Nat.Prime 5068) (hm : 5068 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5068 ∧ (5068 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5069 (hp : Nat.Prime 5069) (hm : 5069 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5069 ∧ (5069 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5070 (hp : Nat.Prime 5070) (hm : 5070 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5070 ∧ (5070 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5071 (hp : Nat.Prime 5071) (hm : 5071 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5071 ∧ (5071 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5072 (hp : Nat.Prime 5072) (hm : 5072 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5072 ∧ (5072 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5073 (hp : Nat.Prime 5073) (hm : 5073 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5073 ∧ (5073 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5074 (hp : Nat.Prime 5074) (hm : 5074 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5074 ∧ (5074 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5075 (hp : Nat.Prime 5075) (hm : 5075 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5075 ∧ (5075 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5076 (hp : Nat.Prime 5076) (hm : 5076 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5076 ∧ (5076 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5077 (hp : Nat.Prime 5077) (hm : 5077 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5077 ∧ (5077 ^ 2 + b ^ 2).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5078 (hp : Nat.Prime 5078) (hm : 5078 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5078 ∧ (5078 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5079 (hp : Nat.Prime 5079) (hm : 5079 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5079 ∧ (5079 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5080 (hp : Nat.Prime 5080) (hm : 5080 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5080 ∧ (5080 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5081 (hp : Nat.Prime 5081) (hm : 5081 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5081 ∧ (5081 ^ 2 + b ^ 2).Prime :=
  absurd hm (by decide)
private theorem exists_5082 (hp : Nat.Prime 5082) (hm : 5082 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5082 ∧ (5082 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5083 (hp : Nat.Prime 5083) (hm : 5083 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5083 ∧ (5083 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5084 (hp : Nat.Prime 5084) (hm : 5084 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5084 ∧ (5084 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5085 (hp : Nat.Prime 5085) (hm : 5085 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5085 ∧ (5085 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5086 (hp : Nat.Prime 5086) (hm : 5086 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5086 ∧ (5086 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5087 (hp : Nat.Prime 5087) (hm : 5087 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5087 ∧ (5087 ^ 2 + b ^ 2).Prime :=
  absurd hm (by decide)
private theorem exists_5088 (hp : Nat.Prime 5088) (hm : 5088 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5088 ∧ (5088 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5089 (hp : Nat.Prime 5089) (hm : 5089 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5089 ∧ (5089 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5090 (hp : Nat.Prime 5090) (hm : 5090 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5090 ∧ (5090 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5091 (hp : Nat.Prime 5091) (hm : 5091 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5091 ∧ (5091 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5092 (hp : Nat.Prime 5092) (hm : 5092 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5092 ∧ (5092 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5093 (hp : Nat.Prime 5093) (hm : 5093 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5093 ∧ (5093 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5094 (hp : Nat.Prime 5094) (hm : 5094 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5094 ∧ (5094 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5095 (hp : Nat.Prime 5095) (hm : 5095 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5095 ∧ (5095 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5096 (hp : Nat.Prime 5096) (hm : 5096 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5096 ∧ (5096 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5097 (hp : Nat.Prime 5097) (hm : 5097 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5097 ∧ (5097 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5098 (hp : Nat.Prime 5098) (hm : 5098 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5098 ∧ (5098 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5099 (hp : Nat.Prime 5099) (hm : 5099 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5099 ∧ (5099 ^ 2 + b ^ 2).Prime :=
  absurd hm (by decide)
private theorem exists_5100 (hp : Nat.Prime 5100) (hm : 5100 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5100 ∧ (5100 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5101 (hp : Nat.Prime 5101) (hm : 5101 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5101 ∧ (5101 ^ 2 + b ^ 2).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5102 (hp : Nat.Prime 5102) (hm : 5102 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5102 ∧ (5102 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5103 (hp : Nat.Prime 5103) (hm : 5103 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5103 ∧ (5103 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5104 (hp : Nat.Prime 5104) (hm : 5104 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5104 ∧ (5104 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5105 (hp : Nat.Prime 5105) (hm : 5105 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5105 ∧ (5105 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5106 (hp : Nat.Prime 5106) (hm : 5106 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5106 ∧ (5106 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5107 (hp : Nat.Prime 5107) (hm : 5107 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5107 ∧ (5107 ^ 2 + b ^ 2).Prime :=
  absurd hm (by decide)
private theorem exists_5108 (hp : Nat.Prime 5108) (hm : 5108 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5108 ∧ (5108 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5109 (hp : Nat.Prime 5109) (hm : 5109 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5109 ∧ (5109 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5110 (hp : Nat.Prime 5110) (hm : 5110 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5110 ∧ (5110 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5111 (hp : Nat.Prime 5111) (hm : 5111 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5111 ∧ (5111 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5112 (hp : Nat.Prime 5112) (hm : 5112 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5112 ∧ (5112 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5113 (hp : Nat.Prime 5113) (hm : 5113 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5113 ∧ (5113 ^ 2 + b ^ 2).Prime :=
  absurd hm (by decide)
private theorem exists_5114 (hp : Nat.Prime 5114) (hm : 5114 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5114 ∧ (5114 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5115 (hp : Nat.Prime 5115) (hm : 5115 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5115 ∧ (5115 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5116 (hp : Nat.Prime 5116) (hm : 5116 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5116 ∧ (5116 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5117 (hp : Nat.Prime 5117) (hm : 5117 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5117 ∧ (5117 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5118 (hp : Nat.Prime 5118) (hm : 5118 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5118 ∧ (5118 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5119 (hp : Nat.Prime 5119) (hm : 5119 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5119 ∧ (5119 ^ 2 + b ^ 2).Prime :=
  absurd hm (by decide)
private theorem exists_5120 (hp : Nat.Prime 5120) (hm : 5120 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5120 ∧ (5120 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5121 (hp : Nat.Prime 5121) (hm : 5121 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5121 ∧ (5121 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5122 (hp : Nat.Prime 5122) (hm : 5122 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5122 ∧ (5122 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5123 (hp : Nat.Prime 5123) (hm : 5123 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5123 ∧ (5123 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5124 (hp : Nat.Prime 5124) (hm : 5124 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5124 ∧ (5124 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5125 (hp : Nat.Prime 5125) (hm : 5125 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5125 ∧ (5125 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5126 (hp : Nat.Prime 5126) (hm : 5126 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5126 ∧ (5126 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5127 (hp : Nat.Prime 5127) (hm : 5127 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5127 ∧ (5127 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5128 (hp : Nat.Prime 5128) (hm : 5128 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5128 ∧ (5128 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5129 (hp : Nat.Prime 5129) (hm : 5129 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5129 ∧ (5129 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5130 (hp : Nat.Prime 5130) (hm : 5130 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5130 ∧ (5130 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5131 (hp : Nat.Prime 5131) (hm : 5131 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5131 ∧ (5131 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5132 (hp : Nat.Prime 5132) (hm : 5132 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5132 ∧ (5132 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5133 (hp : Nat.Prime 5133) (hm : 5133 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5133 ∧ (5133 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5134 (hp : Nat.Prime 5134) (hm : 5134 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5134 ∧ (5134 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5135 (hp : Nat.Prime 5135) (hm : 5135 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5135 ∧ (5135 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5136 (hp : Nat.Prime 5136) (hm : 5136 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5136 ∧ (5136 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5137 (hp : Nat.Prime 5137) (hm : 5137 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5137 ∧ (5137 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5138 (hp : Nat.Prime 5138) (hm : 5138 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5138 ∧ (5138 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5139 (hp : Nat.Prime 5139) (hm : 5139 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5139 ∧ (5139 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5140 (hp : Nat.Prime 5140) (hm : 5140 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5140 ∧ (5140 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5141 (hp : Nat.Prime 5141) (hm : 5141 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5141 ∧ (5141 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5142 (hp : Nat.Prime 5142) (hm : 5142 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5142 ∧ (5142 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5143 (hp : Nat.Prime 5143) (hm : 5143 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5143 ∧ (5143 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5144 (hp : Nat.Prime 5144) (hm : 5144 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5144 ∧ (5144 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5145 (hp : Nat.Prime 5145) (hm : 5145 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5145 ∧ (5145 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5146 (hp : Nat.Prime 5146) (hm : 5146 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5146 ∧ (5146 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5147 (hp : Nat.Prime 5147) (hm : 5147 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5147 ∧ (5147 ^ 2 + b ^ 2).Prime :=
  absurd hm (by decide)
private theorem exists_5148 (hp : Nat.Prime 5148) (hm : 5148 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5148 ∧ (5148 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5149 (hp : Nat.Prime 5149) (hm : 5149 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5149 ∧ (5149 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_5150 (hp : Nat.Prime 5150) (hm : 5150 % 8 = 5) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 5150 ∧ (5150 ^ 2 + b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_block_5001_5020 (n : ℕ) (hlo : 5001 ≤ n) (hhi : n ≤ 5020) (hp : n.Prime) (hm : n % 8 = 5) :
    ∃ b : ℕ, 1 ≤ b ∧ b ≤ n ∧ (n ^ 2 + b ^ 2).Prime := by
  interval_cases n
  · exact exists_5001 hp hm
  · exact exists_5002 hp hm
  · exact exists_5003 hp hm
  · exact exists_5004 hp hm
  · exact exists_5005 hp hm
  · exact exists_5006 hp hm
  · exact exists_5007 hp hm
  · exact exists_5008 hp hm
  · exact exists_5009 hp hm
  · exact exists_5010 hp hm
  · exact exists_5011 hp hm
  · exact exists_5012 hp hm
  · exact exists_5013 hp hm
  · exact exists_5014 hp hm
  · exact exists_5015 hp hm
  · exact exists_5016 hp hm
  · exact exists_5017 hp hm
  · exact exists_5018 hp hm
  · exact exists_5019 hp hm
  · exact exists_5020 hp hm
private theorem exists_block_5021_5040 (n : ℕ) (hlo : 5021 ≤ n) (hhi : n ≤ 5040) (hp : n.Prime) (hm : n % 8 = 5) :
    ∃ b : ℕ, 1 ≤ b ∧ b ≤ n ∧ (n ^ 2 + b ^ 2).Prime := by
  interval_cases n
  · exact exists_5021 hp hm
  · exact exists_5022 hp hm
  · exact exists_5023 hp hm
  · exact exists_5024 hp hm
  · exact exists_5025 hp hm
  · exact exists_5026 hp hm
  · exact exists_5027 hp hm
  · exact exists_5028 hp hm
  · exact exists_5029 hp hm
  · exact exists_5030 hp hm
  · exact exists_5031 hp hm
  · exact exists_5032 hp hm
  · exact exists_5033 hp hm
  · exact exists_5034 hp hm
  · exact exists_5035 hp hm
  · exact exists_5036 hp hm
  · exact exists_5037 hp hm
  · exact exists_5038 hp hm
  · exact exists_5039 hp hm
  · exact exists_5040 hp hm
private theorem exists_block_5041_5060 (n : ℕ) (hlo : 5041 ≤ n) (hhi : n ≤ 5060) (hp : n.Prime) (hm : n % 8 = 5) :
    ∃ b : ℕ, 1 ≤ b ∧ b ≤ n ∧ (n ^ 2 + b ^ 2).Prime := by
  interval_cases n
  · exact exists_5041 hp hm
  · exact exists_5042 hp hm
  · exact exists_5043 hp hm
  · exact exists_5044 hp hm
  · exact exists_5045 hp hm
  · exact exists_5046 hp hm
  · exact exists_5047 hp hm
  · exact exists_5048 hp hm
  · exact exists_5049 hp hm
  · exact exists_5050 hp hm
  · exact exists_5051 hp hm
  · exact exists_5052 hp hm
  · exact exists_5053 hp hm
  · exact exists_5054 hp hm
  · exact exists_5055 hp hm
  · exact exists_5056 hp hm
  · exact exists_5057 hp hm
  · exact exists_5058 hp hm
  · exact exists_5059 hp hm
  · exact exists_5060 hp hm
private theorem exists_block_5061_5080 (n : ℕ) (hlo : 5061 ≤ n) (hhi : n ≤ 5080) (hp : n.Prime) (hm : n % 8 = 5) :
    ∃ b : ℕ, 1 ≤ b ∧ b ≤ n ∧ (n ^ 2 + b ^ 2).Prime := by
  interval_cases n
  · exact exists_5061 hp hm
  · exact exists_5062 hp hm
  · exact exists_5063 hp hm
  · exact exists_5064 hp hm
  · exact exists_5065 hp hm
  · exact exists_5066 hp hm
  · exact exists_5067 hp hm
  · exact exists_5068 hp hm
  · exact exists_5069 hp hm
  · exact exists_5070 hp hm
  · exact exists_5071 hp hm
  · exact exists_5072 hp hm
  · exact exists_5073 hp hm
  · exact exists_5074 hp hm
  · exact exists_5075 hp hm
  · exact exists_5076 hp hm
  · exact exists_5077 hp hm
  · exact exists_5078 hp hm
  · exact exists_5079 hp hm
  · exact exists_5080 hp hm
private theorem exists_block_5081_5100 (n : ℕ) (hlo : 5081 ≤ n) (hhi : n ≤ 5100) (hp : n.Prime) (hm : n % 8 = 5) :
    ∃ b : ℕ, 1 ≤ b ∧ b ≤ n ∧ (n ^ 2 + b ^ 2).Prime := by
  interval_cases n
  · exact exists_5081 hp hm
  · exact exists_5082 hp hm
  · exact exists_5083 hp hm
  · exact exists_5084 hp hm
  · exact exists_5085 hp hm
  · exact exists_5086 hp hm
  · exact exists_5087 hp hm
  · exact exists_5088 hp hm
  · exact exists_5089 hp hm
  · exact exists_5090 hp hm
  · exact exists_5091 hp hm
  · exact exists_5092 hp hm
  · exact exists_5093 hp hm
  · exact exists_5094 hp hm
  · exact exists_5095 hp hm
  · exact exists_5096 hp hm
  · exact exists_5097 hp hm
  · exact exists_5098 hp hm
  · exact exists_5099 hp hm
  · exact exists_5100 hp hm
private theorem exists_block_5101_5120 (n : ℕ) (hlo : 5101 ≤ n) (hhi : n ≤ 5120) (hp : n.Prime) (hm : n % 8 = 5) :
    ∃ b : ℕ, 1 ≤ b ∧ b ≤ n ∧ (n ^ 2 + b ^ 2).Prime := by
  interval_cases n
  · exact exists_5101 hp hm
  · exact exists_5102 hp hm
  · exact exists_5103 hp hm
  · exact exists_5104 hp hm
  · exact exists_5105 hp hm
  · exact exists_5106 hp hm
  · exact exists_5107 hp hm
  · exact exists_5108 hp hm
  · exact exists_5109 hp hm
  · exact exists_5110 hp hm
  · exact exists_5111 hp hm
  · exact exists_5112 hp hm
  · exact exists_5113 hp hm
  · exact exists_5114 hp hm
  · exact exists_5115 hp hm
  · exact exists_5116 hp hm
  · exact exists_5117 hp hm
  · exact exists_5118 hp hm
  · exact exists_5119 hp hm
  · exact exists_5120 hp hm
private theorem exists_block_5121_5140 (n : ℕ) (hlo : 5121 ≤ n) (hhi : n ≤ 5140) (hp : n.Prime) (hm : n % 8 = 5) :
    ∃ b : ℕ, 1 ≤ b ∧ b ≤ n ∧ (n ^ 2 + b ^ 2).Prime := by
  interval_cases n
  · exact exists_5121 hp hm
  · exact exists_5122 hp hm
  · exact exists_5123 hp hm
  · exact exists_5124 hp hm
  · exact exists_5125 hp hm
  · exact exists_5126 hp hm
  · exact exists_5127 hp hm
  · exact exists_5128 hp hm
  · exact exists_5129 hp hm
  · exact exists_5130 hp hm
  · exact exists_5131 hp hm
  · exact exists_5132 hp hm
  · exact exists_5133 hp hm
  · exact exists_5134 hp hm
  · exact exists_5135 hp hm
  · exact exists_5136 hp hm
  · exact exists_5137 hp hm
  · exact exists_5138 hp hm
  · exact exists_5139 hp hm
  · exact exists_5140 hp hm
private theorem exists_block_5141_5150 (n : ℕ) (hlo : 5141 ≤ n) (hhi : n ≤ 5150) (hp : n.Prime) (hm : n % 8 = 5) :
    ∃ b : ℕ, 1 ≤ b ∧ b ≤ n ∧ (n ^ 2 + b ^ 2).Prime := by
  interval_cases n
  · exact exists_5141 hp hm
  · exact exists_5142 hp hm
  · exact exists_5143 hp hm
  · exact exists_5144 hp hm
  · exact exists_5145 hp hm
  · exact exists_5146 hp hm
  · exact exists_5147 hp hm
  · exact exists_5148 hp hm
  · exact exists_5149 hp hm
  · exact exists_5150 hp hm

private theorem exists_of_range (n : ℕ) (hn : 5000 < n) (hN : n ≤ 5150) (hp : n.Prime) (hm : n % 8 = 5) :
    ∃ b : ℕ, 1 ≤ b ∧ b ≤ n ∧ (n ^ 2 + b ^ 2).Prime := by
  rcases Nat.lt_or_ge n 5021 with h5021 | h5021
  · exact exists_block_5001_5020 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h5021) hp hm
  rcases Nat.lt_or_ge n 5041 with h5041 | h5041
  · exact exists_block_5021_5040 n h5021 (Nat.lt_succ_iff.mp h5041) hp hm
  rcases Nat.lt_or_ge n 5061 with h5061 | h5061
  · exact exists_block_5041_5060 n h5041 (Nat.lt_succ_iff.mp h5061) hp hm
  rcases Nat.lt_or_ge n 5081 with h5081 | h5081
  · exact exists_block_5061_5080 n h5061 (Nat.lt_succ_iff.mp h5081) hp hm
  rcases Nat.lt_or_ge n 5101 with h5101 | h5101
  · exact exists_block_5081_5100 n h5081 (Nat.lt_succ_iff.mp h5101) hp hm
  rcases Nat.lt_or_ge n 5121 with h5121 | h5121
  · exact exists_block_5101_5120 n h5101 (Nat.lt_succ_iff.mp h5121) hp hm
  rcases Nat.lt_or_ge n 5141 with h5141 | h5141
  · exact exists_block_5121_5140 n h5121 (Nat.lt_succ_iff.mp h5141) hp hm
  exact exists_block_5141_5150 n h5141 hN hp hm

def H1 : Prop :=
  ∀ n : ℕ, 5000 < n → n ≤ 5150 → n.Prime → n % 8 = 5 → ∃ b : ℕ, 1 ≤ b ∧ b ≤ n ∧ (n ^ 2 + b ^ 2).Prime

def H2 : Prop :=
  ∀ n : ℕ, 5150 < n → n.Prime → n % 8 = 5 → ∃ b : ℕ, 1 ≤ b ∧ b ≤ n ∧ (n ^ 2 + b ^ 2).Prime

theorem H1_holds : H1 := by
  intro n hn hN hp hm
  exact exists_of_range n hn hN hp hm

theorem main : H1 → H2 → OMA.R_oeis_a057368_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 n hp hm hl
  rcases Nat.lt_or_ge 5150 n with h | h
  · exact h2 n h hp hm
  · exact h1 n hl h hp hm

end OMA.R_oeis_a057368_R1_H3_R1_H2_R1_H2_R1
