import OMAReductions.R_oeis_a046927_R1_H1_R1
import Mathlib

/-
  Every odd n with 5000 < n ≤ 5150 is p + 2q with p, q prime.
  The leftover is every odd n > 5150.
-/

namespace OMA.R_oeis_a046927_R1_H1_R1_H2_R1

private theorem exists_5001 (ho : Odd 5001) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5001 = p + 2 * q :=
  ⟨4987, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5002 (ho : Odd 5002) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5002 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_5003 (ho : Odd 5003) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5003 = p + 2 * q :=
  ⟨4999, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5004 (ho : Odd 5004) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5004 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_5005 (ho : Odd 5005) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5005 = p + 2 * q :=
  ⟨4999, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5006 (ho : Odd 5006) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5006 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_5007 (ho : Odd 5007) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5007 = p + 2 * q :=
  ⟨5003, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5008 (ho : Odd 5008) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5008 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_5009 (ho : Odd 5009) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5009 = p + 2 * q :=
  ⟨5003, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5010 (ho : Odd 5010) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5010 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_5011 (ho : Odd 5011) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5011 = p + 2 * q :=
  ⟨4973, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5012 (ho : Odd 5012) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5012 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_5013 (ho : Odd 5013) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5013 = p + 2 * q :=
  ⟨5009, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5014 (ho : Odd 5014) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5014 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_5015 (ho : Odd 5015) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5015 = p + 2 * q :=
  ⟨5011, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5016 (ho : Odd 5016) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5016 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_5017 (ho : Odd 5017) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5017 = p + 2 * q :=
  ⟨5011, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5018 (ho : Odd 5018) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5018 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_5019 (ho : Odd 5019) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5019 = p + 2 * q :=
  ⟨5009, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5020 (ho : Odd 5020) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5020 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_5021 (ho : Odd 5021) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5021 = p + 2 * q :=
  ⟨5011, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5022 (ho : Odd 5022) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5022 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_5023 (ho : Odd 5023) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5023 = p + 2 * q :=
  ⟨5009, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5024 (ho : Odd 5024) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5024 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_5025 (ho : Odd 5025) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5025 = p + 2 * q :=
  ⟨5021, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5026 (ho : Odd 5026) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5026 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_5027 (ho : Odd 5027) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5027 = p + 2 * q :=
  ⟨5023, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5028 (ho : Odd 5028) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5028 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_5029 (ho : Odd 5029) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5029 = p + 2 * q :=
  ⟨5023, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5030 (ho : Odd 5030) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5030 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_5031 (ho : Odd 5031) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5031 = p + 2 * q :=
  ⟨5021, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5032 (ho : Odd 5032) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5032 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_5033 (ho : Odd 5033) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5033 = p + 2 * q :=
  ⟨5023, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5034 (ho : Odd 5034) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5034 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_5035 (ho : Odd 5035) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5035 = p + 2 * q :=
  ⟨5021, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5036 (ho : Odd 5036) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5036 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_5037 (ho : Odd 5037) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5037 = p + 2 * q :=
  ⟨5023, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5038 (ho : Odd 5038) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5038 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_5039 (ho : Odd 5039) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5039 = p + 2 * q :=
  ⟨4993, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5040 (ho : Odd 5040) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5040 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_5041 (ho : Odd 5041) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5041 = p + 2 * q :=
  ⟨5003, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5042 (ho : Odd 5042) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5042 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_5043 (ho : Odd 5043) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5043 = p + 2 * q :=
  ⟨5039, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5044 (ho : Odd 5044) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5044 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_5045 (ho : Odd 5045) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5045 = p + 2 * q :=
  ⟨5039, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5046 (ho : Odd 5046) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5046 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_5047 (ho : Odd 5047) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5047 = p + 2 * q :=
  ⟨5021, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5048 (ho : Odd 5048) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5048 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_5049 (ho : Odd 5049) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5049 = p + 2 * q :=
  ⟨5039, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5050 (ho : Odd 5050) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5050 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_5051 (ho : Odd 5051) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5051 = p + 2 * q :=
  ⟨4993, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5052 (ho : Odd 5052) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5052 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_5053 (ho : Odd 5053) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5053 = p + 2 * q :=
  ⟨5039, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5054 (ho : Odd 5054) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5054 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_5055 (ho : Odd 5055) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5055 = p + 2 * q :=
  ⟨5051, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5056 (ho : Odd 5056) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5056 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_5057 (ho : Odd 5057) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5057 = p + 2 * q :=
  ⟨5051, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5058 (ho : Odd 5058) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5058 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_5059 (ho : Odd 5059) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5059 = p + 2 * q :=
  ⟨5021, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5060 (ho : Odd 5060) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5060 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_5061 (ho : Odd 5061) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5061 = p + 2 * q :=
  ⟨5051, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5062 (ho : Odd 5062) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5062 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_5063 (ho : Odd 5063) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5063 = p + 2 * q :=
  ⟨5059, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5064 (ho : Odd 5064) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5064 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_5065 (ho : Odd 5065) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5065 = p + 2 * q :=
  ⟨5059, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5066 (ho : Odd 5066) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5066 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_5067 (ho : Odd 5067) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5067 = p + 2 * q :=
  ⟨5021, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5068 (ho : Odd 5068) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5068 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_5069 (ho : Odd 5069) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5069 = p + 2 * q :=
  ⟨5059, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5070 (ho : Odd 5070) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5070 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_5071 (ho : Odd 5071) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5071 = p + 2 * q :=
  ⟨5009, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5072 (ho : Odd 5072) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5072 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_5073 (ho : Odd 5073) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5073 = p + 2 * q :=
  ⟨5059, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5074 (ho : Odd 5074) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5074 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_5075 (ho : Odd 5075) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5075 = p + 2 * q :=
  ⟨4993, 41, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5076 (ho : Odd 5076) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5076 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_5077 (ho : Odd 5077) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5077 = p + 2 * q :=
  ⟨5051, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5078 (ho : Odd 5078) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5078 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_5079 (ho : Odd 5079) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5079 = p + 2 * q :=
  ⟨5021, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5080 (ho : Odd 5080) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5080 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_5081 (ho : Odd 5081) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5081 = p + 2 * q :=
  ⟨5077, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5082 (ho : Odd 5082) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5082 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_5083 (ho : Odd 5083) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5083 = p + 2 * q :=
  ⟨5077, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5084 (ho : Odd 5084) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5084 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_5085 (ho : Odd 5085) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5085 = p + 2 * q :=
  ⟨5081, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5086 (ho : Odd 5086) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5086 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_5087 (ho : Odd 5087) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5087 = p + 2 * q :=
  ⟨5081, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5088 (ho : Odd 5088) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5088 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_5089 (ho : Odd 5089) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5089 = p + 2 * q :=
  ⟨5051, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5090 (ho : Odd 5090) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5090 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_5091 (ho : Odd 5091) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5091 = p + 2 * q :=
  ⟨5087, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5092 (ho : Odd 5092) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5092 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_5093 (ho : Odd 5093) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5093 = p + 2 * q :=
  ⟨5087, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5094 (ho : Odd 5094) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5094 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_5095 (ho : Odd 5095) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5095 = p + 2 * q :=
  ⟨5081, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5096 (ho : Odd 5096) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5096 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_5097 (ho : Odd 5097) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5097 = p + 2 * q :=
  ⟨5087, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5098 (ho : Odd 5098) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5098 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_5099 (ho : Odd 5099) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5099 = p + 2 * q :=
  ⟨5077, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5100 (ho : Odd 5100) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5100 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_5101 (ho : Odd 5101) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5101 = p + 2 * q :=
  ⟨5087, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5102 (ho : Odd 5102) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5102 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_5103 (ho : Odd 5103) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5103 = p + 2 * q :=
  ⟨5099, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5104 (ho : Odd 5104) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5104 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_5105 (ho : Odd 5105) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5105 = p + 2 * q :=
  ⟨5101, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5106 (ho : Odd 5106) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5106 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_5107 (ho : Odd 5107) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5107 = p + 2 * q :=
  ⟨5101, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5108 (ho : Odd 5108) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5108 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_5109 (ho : Odd 5109) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5109 = p + 2 * q :=
  ⟨5099, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5110 (ho : Odd 5110) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5110 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_5111 (ho : Odd 5111) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5111 = p + 2 * q :=
  ⟨5107, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5112 (ho : Odd 5112) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5112 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_5113 (ho : Odd 5113) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5113 = p + 2 * q :=
  ⟨5107, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5114 (ho : Odd 5114) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5114 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_5115 (ho : Odd 5115) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5115 = p + 2 * q :=
  ⟨5101, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5116 (ho : Odd 5116) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5116 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_5117 (ho : Odd 5117) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5117 = p + 2 * q :=
  ⟨5113, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5118 (ho : Odd 5118) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5118 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_5119 (ho : Odd 5119) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5119 = p + 2 * q :=
  ⟨5113, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5120 (ho : Odd 5120) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5120 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_5121 (ho : Odd 5121) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5121 = p + 2 * q :=
  ⟨5107, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5122 (ho : Odd 5122) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5122 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_5123 (ho : Odd 5123) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5123 = p + 2 * q :=
  ⟨5119, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5124 (ho : Odd 5124) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5124 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_5125 (ho : Odd 5125) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5125 = p + 2 * q :=
  ⟨5119, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5126 (ho : Odd 5126) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5126 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_5127 (ho : Odd 5127) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5127 = p + 2 * q :=
  ⟨5113, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5128 (ho : Odd 5128) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5128 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_5129 (ho : Odd 5129) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5129 = p + 2 * q :=
  ⟨5119, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5130 (ho : Odd 5130) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5130 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_5131 (ho : Odd 5131) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5131 = p + 2 * q :=
  ⟨5009, 61, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5132 (ho : Odd 5132) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5132 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_5133 (ho : Odd 5133) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5133 = p + 2 * q :=
  ⟨5119, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5134 (ho : Odd 5134) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5134 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_5135 (ho : Odd 5135) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5135 = p + 2 * q :=
  ⟨5113, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5136 (ho : Odd 5136) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5136 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_5137 (ho : Odd 5137) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5137 = p + 2 * q :=
  ⟨5099, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5138 (ho : Odd 5138) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5138 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_5139 (ho : Odd 5139) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5139 = p + 2 * q :=
  ⟨5113, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5140 (ho : Odd 5140) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5140 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_5141 (ho : Odd 5141) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5141 = p + 2 * q :=
  ⟨5119, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5142 (ho : Odd 5142) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5142 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_5143 (ho : Odd 5143) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5143 = p + 2 * q :=
  ⟨5081, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5144 (ho : Odd 5144) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5144 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_5145 (ho : Odd 5145) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5145 = p + 2 * q :=
  ⟨5119, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5146 (ho : Odd 5146) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5146 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_5147 (ho : Odd 5147) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5147 = p + 2 * q :=
  ⟨5113, 17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5148 (ho : Odd 5148) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5148 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_5149 (ho : Odd 5149) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5149 = p + 2 * q :=
  ⟨5087, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5150 (ho : Odd 5150) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5150 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_block_5001_5020 (n : ℕ) (hlo : 5001 ≤ n) (hhi : n ≤ 5020) (ho : Odd n) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p + 2 * q := by
  interval_cases n
  · exact exists_5001 ho
  · exact exists_5002 ho
  · exact exists_5003 ho
  · exact exists_5004 ho
  · exact exists_5005 ho
  · exact exists_5006 ho
  · exact exists_5007 ho
  · exact exists_5008 ho
  · exact exists_5009 ho
  · exact exists_5010 ho
  · exact exists_5011 ho
  · exact exists_5012 ho
  · exact exists_5013 ho
  · exact exists_5014 ho
  · exact exists_5015 ho
  · exact exists_5016 ho
  · exact exists_5017 ho
  · exact exists_5018 ho
  · exact exists_5019 ho
  · exact exists_5020 ho
private theorem exists_block_5021_5040 (n : ℕ) (hlo : 5021 ≤ n) (hhi : n ≤ 5040) (ho : Odd n) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p + 2 * q := by
  interval_cases n
  · exact exists_5021 ho
  · exact exists_5022 ho
  · exact exists_5023 ho
  · exact exists_5024 ho
  · exact exists_5025 ho
  · exact exists_5026 ho
  · exact exists_5027 ho
  · exact exists_5028 ho
  · exact exists_5029 ho
  · exact exists_5030 ho
  · exact exists_5031 ho
  · exact exists_5032 ho
  · exact exists_5033 ho
  · exact exists_5034 ho
  · exact exists_5035 ho
  · exact exists_5036 ho
  · exact exists_5037 ho
  · exact exists_5038 ho
  · exact exists_5039 ho
  · exact exists_5040 ho
private theorem exists_block_5041_5060 (n : ℕ) (hlo : 5041 ≤ n) (hhi : n ≤ 5060) (ho : Odd n) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p + 2 * q := by
  interval_cases n
  · exact exists_5041 ho
  · exact exists_5042 ho
  · exact exists_5043 ho
  · exact exists_5044 ho
  · exact exists_5045 ho
  · exact exists_5046 ho
  · exact exists_5047 ho
  · exact exists_5048 ho
  · exact exists_5049 ho
  · exact exists_5050 ho
  · exact exists_5051 ho
  · exact exists_5052 ho
  · exact exists_5053 ho
  · exact exists_5054 ho
  · exact exists_5055 ho
  · exact exists_5056 ho
  · exact exists_5057 ho
  · exact exists_5058 ho
  · exact exists_5059 ho
  · exact exists_5060 ho
private theorem exists_block_5061_5080 (n : ℕ) (hlo : 5061 ≤ n) (hhi : n ≤ 5080) (ho : Odd n) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p + 2 * q := by
  interval_cases n
  · exact exists_5061 ho
  · exact exists_5062 ho
  · exact exists_5063 ho
  · exact exists_5064 ho
  · exact exists_5065 ho
  · exact exists_5066 ho
  · exact exists_5067 ho
  · exact exists_5068 ho
  · exact exists_5069 ho
  · exact exists_5070 ho
  · exact exists_5071 ho
  · exact exists_5072 ho
  · exact exists_5073 ho
  · exact exists_5074 ho
  · exact exists_5075 ho
  · exact exists_5076 ho
  · exact exists_5077 ho
  · exact exists_5078 ho
  · exact exists_5079 ho
  · exact exists_5080 ho
private theorem exists_block_5081_5100 (n : ℕ) (hlo : 5081 ≤ n) (hhi : n ≤ 5100) (ho : Odd n) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p + 2 * q := by
  interval_cases n
  · exact exists_5081 ho
  · exact exists_5082 ho
  · exact exists_5083 ho
  · exact exists_5084 ho
  · exact exists_5085 ho
  · exact exists_5086 ho
  · exact exists_5087 ho
  · exact exists_5088 ho
  · exact exists_5089 ho
  · exact exists_5090 ho
  · exact exists_5091 ho
  · exact exists_5092 ho
  · exact exists_5093 ho
  · exact exists_5094 ho
  · exact exists_5095 ho
  · exact exists_5096 ho
  · exact exists_5097 ho
  · exact exists_5098 ho
  · exact exists_5099 ho
  · exact exists_5100 ho
private theorem exists_block_5101_5120 (n : ℕ) (hlo : 5101 ≤ n) (hhi : n ≤ 5120) (ho : Odd n) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p + 2 * q := by
  interval_cases n
  · exact exists_5101 ho
  · exact exists_5102 ho
  · exact exists_5103 ho
  · exact exists_5104 ho
  · exact exists_5105 ho
  · exact exists_5106 ho
  · exact exists_5107 ho
  · exact exists_5108 ho
  · exact exists_5109 ho
  · exact exists_5110 ho
  · exact exists_5111 ho
  · exact exists_5112 ho
  · exact exists_5113 ho
  · exact exists_5114 ho
  · exact exists_5115 ho
  · exact exists_5116 ho
  · exact exists_5117 ho
  · exact exists_5118 ho
  · exact exists_5119 ho
  · exact exists_5120 ho
private theorem exists_block_5121_5140 (n : ℕ) (hlo : 5121 ≤ n) (hhi : n ≤ 5140) (ho : Odd n) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p + 2 * q := by
  interval_cases n
  · exact exists_5121 ho
  · exact exists_5122 ho
  · exact exists_5123 ho
  · exact exists_5124 ho
  · exact exists_5125 ho
  · exact exists_5126 ho
  · exact exists_5127 ho
  · exact exists_5128 ho
  · exact exists_5129 ho
  · exact exists_5130 ho
  · exact exists_5131 ho
  · exact exists_5132 ho
  · exact exists_5133 ho
  · exact exists_5134 ho
  · exact exists_5135 ho
  · exact exists_5136 ho
  · exact exists_5137 ho
  · exact exists_5138 ho
  · exact exists_5139 ho
  · exact exists_5140 ho
private theorem exists_block_5141_5150 (n : ℕ) (hlo : 5141 ≤ n) (hhi : n ≤ 5150) (ho : Odd n) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p + 2 * q := by
  interval_cases n
  · exact exists_5141 ho
  · exact exists_5142 ho
  · exact exists_5143 ho
  · exact exists_5144 ho
  · exact exists_5145 ho
  · exact exists_5146 ho
  · exact exists_5147 ho
  · exact exists_5148 ho
  · exact exists_5149 ho
  · exact exists_5150 ho

private theorem exists_of_range (n : ℕ) (hn : 5000 < n) (hN : n ≤ 5150) (ho : Odd n) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p + 2 * q := by
  rcases Nat.lt_or_ge n 5021 with h5021 | h5021
  · exact exists_block_5001_5020 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h5021) ho
  rcases Nat.lt_or_ge n 5041 with h5041 | h5041
  · exact exists_block_5021_5040 n h5021 (Nat.lt_succ_iff.mp h5041) ho
  rcases Nat.lt_or_ge n 5061 with h5061 | h5061
  · exact exists_block_5041_5060 n h5041 (Nat.lt_succ_iff.mp h5061) ho
  rcases Nat.lt_or_ge n 5081 with h5081 | h5081
  · exact exists_block_5061_5080 n h5061 (Nat.lt_succ_iff.mp h5081) ho
  rcases Nat.lt_or_ge n 5101 with h5101 | h5101
  · exact exists_block_5081_5100 n h5081 (Nat.lt_succ_iff.mp h5101) ho
  rcases Nat.lt_or_ge n 5121 with h5121 | h5121
  · exact exists_block_5101_5120 n h5101 (Nat.lt_succ_iff.mp h5121) ho
  rcases Nat.lt_or_ge n 5141 with h5141 | h5141
  · exact exists_block_5121_5140 n h5121 (Nat.lt_succ_iff.mp h5141) ho
  exact exists_block_5141_5150 n h5141 hN ho

def H1 : Prop :=
  ∀ n : ℕ, 5000 < n → n ≤ 5150 → Odd n → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p + 2 * q

def H2 : Prop :=
  ∀ n : ℕ, 5150 < n → Odd n → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p + 2 * q

theorem H1_holds : H1 := by
  intro n hn hN ho
  exact exists_of_range n hn hN ho

theorem main : H1 → H2 → OMA.R_oeis_a046927_R1_H1_R1.H2 := by
  intro h1 h2 n _ ho hn
  rcases Nat.lt_or_ge 5150 n with h | h
  · exact h2 n h ho
  · exact h1 n hn h ho

end OMA.R_oeis_a046927_R1_H1_R1_H2_R1
