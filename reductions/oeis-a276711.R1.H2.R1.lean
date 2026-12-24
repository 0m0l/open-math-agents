import OMAReductions.R_oeis_a276711_R1
import Mathlib

/-
  Every n with 5000 < n ≤ 5200 is a prime plus a perfect power x^k (k ≥ 2).
  The leftover is every n > 5200 with n ≠ 11^6.
-/

namespace OMA.R_oeis_a276711_R1_H2_R1

private theorem exists_5001 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5001 :=
  ⟨4937, 8, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5002 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5002 :=
  ⟨4993, 3, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5003 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5003 :=
  ⟨4999, 2, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5004 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5004 :=
  ⟨5003, 1, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5005 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5005 :=
  ⟨4969, 6, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5006 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5006 :=
  ⟨4957, 7, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5007 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5007 :=
  ⟨5003, 2, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5008 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5008 :=
  ⟨4999, 3, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5009 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5009 :=
  ⟨4993, 4, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5010 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5010 :=
  ⟨5009, 1, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5011 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5011 :=
  ⟨4111, 30, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5012 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5012 :=
  ⟨5011, 1, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5013 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5013 :=
  ⟨5009, 2, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5014 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5014 :=
  ⟨4933, 9, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5015 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5015 :=
  ⟨5011, 2, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5016 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5016 :=
  ⟨4967, 7, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5017 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5017 :=
  ⟨4441, 24, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5018 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5018 :=
  ⟨5009, 3, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5019 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5019 :=
  ⟨5003, 4, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5020 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5020 :=
  ⟨5011, 3, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5021 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5021 :=
  ⟨4957, 8, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5022 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5022 :=
  ⟨5021, 1, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5023 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5023 :=
  ⟨4987, 6, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5024 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5024 :=
  ⟨5023, 1, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5025 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5025 :=
  ⟨5021, 2, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5026 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5026 :=
  ⟨4801, 15, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5027 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5027 :=
  ⟨5023, 2, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5028 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5028 :=
  ⟨5003, 5, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5029 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5029 :=
  ⟨4993, 6, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5030 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5030 :=
  ⟨5021, 3, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5031 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5031 :=
  ⟨4967, 8, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5032 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5032 :=
  ⟨5023, 3, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5033 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5033 :=
  ⟨4969, 8, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5034 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5034 :=
  ⟨5009, 5, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5035 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5035 :=
  ⟨4999, 6, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5036 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5036 :=
  ⟨5011, 5, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5037 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5037 :=
  ⟨5021, 4, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5038 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5038 :=
  ⟨4957, 9, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5039 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5039 :=
  ⟨5023, 4, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5040 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5040 :=
  ⟨5039, 1, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5041 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5041 :=
  ⟨3313, 12, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5042 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5042 :=
  ⟨4993, 7, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5043 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5043 :=
  ⟨5039, 2, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5044 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5044 :=
  ⟨4603, 21, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5045 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5045 :=
  ⟨5009, 6, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5046 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5046 :=
  ⟨5021, 5, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5047 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5047 :=
  ⟨5011, 6, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5048 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5048 :=
  ⟨5039, 3, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5049 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5049 :=
  ⟨4793, 16, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5050 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5050 :=
  ⟨4969, 9, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5051 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5051 :=
  ⟨4987, 8, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5052 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5052 :=
  ⟨5051, 1, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5053 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5053 :=
  ⟨4909, 12, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5054 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5054 :=
  ⟨4973, 9, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5055 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5055 :=
  ⟨5051, 2, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5056 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5056 :=
  ⟨4831, 15, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5057 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5057 :=
  ⟨5021, 6, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5058 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5058 :=
  ⟨5009, 7, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5059 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5059 :=
  ⟨5023, 6, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5060 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5060 :=
  ⟨5059, 1, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5061 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5061 :=
  ⟨3617, 38, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5062 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5062 :=
  ⟨4621, 21, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5063 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5063 :=
  ⟨5059, 2, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5064 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5064 :=
  ⟨5039, 5, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5065 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5065 :=
  ⟨3769, 36, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5066 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5066 :=
  ⟨4441, 25, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5067 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5067 :=
  ⟨5051, 4, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5068 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5068 :=
  ⟨5059, 3, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5069 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5069 :=
  ⟨4969, 10, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5070 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5070 :=
  ⟨5021, 7, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5071 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5071 :=
  ⟨3307, 42, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5072 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5072 :=
  ⟨5023, 7, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5073 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5073 :=
  ⟨5009, 8, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5074 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5074 :=
  ⟨4993, 9, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5075 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5075 :=
  ⟨5059, 4, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5076 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5076 :=
  ⟨5051, 5, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5077 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5077 :=
  ⟨4933, 12, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5078 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5078 :=
  ⟨5077, 1, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5079 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5079 :=
  ⟨4679, 20, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5080 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5080 :=
  ⟨4999, 9, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5081 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5081 :=
  ⟨5077, 2, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5082 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5082 :=
  ⟨5081, 1, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5083 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5083 :=
  ⟨4759, 18, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5084 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5084 :=
  ⟨5059, 5, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5085 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5085 :=
  ⟨5081, 2, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5086 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5086 :=
  ⟨5077, 3, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5087 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5087 :=
  ⟨5051, 6, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5088 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5088 :=
  ⟨5087, 1, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5089 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5089 :=
  ⟨4513, 24, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5090 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5090 :=
  ⟨5081, 3, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5091 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5091 :=
  ⟨5087, 2, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5092 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5092 :=
  ⟨5011, 9, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5093 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5093 :=
  ⟨5077, 4, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5094 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5094 :=
  ⟨4973, 11, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5095 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5095 :=
  ⟨5059, 6, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5096 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5096 :=
  ⟨5087, 3, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5097 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5097 :=
  ⟨5081, 4, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5098 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5098 :=
  ⟨4657, 21, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5099 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5099 :=
  ⟨4999, 10, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5100 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5100 :=
  ⟨5099, 1, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5101 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5101 :=
  ⟨4957, 12, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5102 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5102 :=
  ⟨5101, 1, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5103 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5103 :=
  ⟨5099, 2, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5104 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5104 :=
  ⟨5023, 9, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5105 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5105 :=
  ⟨5101, 2, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5106 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5106 :=
  ⟨5081, 5, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5107 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5107 :=
  ⟨4783, 18, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5108 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5108 :=
  ⟨5107, 1, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5109 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5109 :=
  ⟨5009, 10, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5110 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5110 :=
  ⟨5101, 3, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5111 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5111 :=
  ⟨5107, 2, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5112 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5112 :=
  ⟨5087, 5, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5113 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5113 :=
  ⟨5077, 6, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5114 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5114 :=
  ⟨5113, 1, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5115 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5115 :=
  ⟨5099, 4, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5116 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5116 :=
  ⟨5107, 3, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5117 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5117 :=
  ⟨5113, 2, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5118 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5118 :=
  ⟨4493, 25, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5119 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5119 :=
  ⟨4219, 30, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5120 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5120 :=
  ⟨5119, 1, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5121 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5121 :=
  ⟨5021, 10, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5122 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5122 :=
  ⟨5113, 3, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5123 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5123 :=
  ⟨5119, 2, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5124 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5124 :=
  ⟨5099, 5, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5125 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5125 :=
  ⟨4801, 18, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5126 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5126 :=
  ⟨5101, 5, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5127 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5127 :=
  ⟨4931, 14, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5128 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5128 :=
  ⟨5119, 3, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5129 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5129 :=
  ⟨5113, 4, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5130 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5130 :=
  ⟨5081, 7, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5131 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5131 :=
  ⟨4987, 12, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5132 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5132 :=
  ⟨5107, 5, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5133 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5133 :=
  ⟨4937, 14, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5134 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5134 :=
  ⟨4909, 15, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5135 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5135 :=
  ⟨5119, 4, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5136 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5136 :=
  ⟨5087, 7, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5137 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5137 :=
  ⟨5101, 6, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5138 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5138 :=
  ⟨5113, 5, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5139 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5139 :=
  ⟨5039, 10, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5140 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5140 :=
  ⟨5059, 9, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5141 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5141 :=
  ⟨5077, 8, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5142 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5142 :=
  ⟨5021, 11, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5143 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5143 :=
  ⟨5107, 6, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5144 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5144 :=
  ⟨5119, 5, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5145 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5145 :=
  ⟨5081, 8, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5146 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5146 :=
  ⟨4057, 33, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5147 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5147 :=
  ⟨5003, 12, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5148 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5148 :=
  ⟨5147, 1, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5149 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5149 :=
  ⟨5113, 6, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5150 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5150 :=
  ⟨5101, 7, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5151 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5151 :=
  ⟨5147, 2, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5152 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5152 :=
  ⟨4423, 27, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5153 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5153 :=
  ⟨5009, 12, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5154 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5154 :=
  ⟨5153, 1, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5155 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5155 :=
  ⟨5119, 6, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5156 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5156 :=
  ⟨5147, 3, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5157 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5157 :=
  ⟨5153, 2, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5158 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5158 :=
  ⟨5077, 9, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5159 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5159 :=
  ⟨5059, 10, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5160 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5160 :=
  ⟨5039, 11, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5161 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5161 :=
  ⟨4261, 30, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5162 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5162 :=
  ⟨5153, 3, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5163 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5163 :=
  ⟨5147, 4, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5164 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5164 :=
  ⟨4723, 21, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5165 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5165 :=
  ⟨5101, 8, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5166 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5166 :=
  ⟨4877, 17, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5167 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5167 :=
  ⟨5023, 12, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5168 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5168 :=
  ⟨5167, 1, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5169 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5169 :=
  ⟨5153, 4, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5170 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5170 :=
  ⟨4729, 21, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5171 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5171 :=
  ⟨5167, 2, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5172 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5172 :=
  ⟨5171, 1, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5173 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5173 :=
  ⟨4597, 24, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5174 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5174 :=
  ⟨4813, 19, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5175 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5175 :=
  ⟨5171, 2, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5176 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5176 :=
  ⟨5167, 3, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5177 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5177 :=
  ⟨5113, 8, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5178 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5178 :=
  ⟨5153, 5, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5179 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5179 :=
  ⟨4603, 24, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5180 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5180 :=
  ⟨5179, 1, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5181 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5181 :=
  ⟨5081, 10, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5182 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5182 :=
  ⟨5101, 9, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5183 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5183 :=
  ⟨5179, 2, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5184 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5184 :=
  ⟨5059, 5, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5185 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5185 :=
  ⟨4861, 18, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5186 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5186 :=
  ⟨4657, 23, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5187 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5187 :=
  ⟨5171, 4, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5188 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5188 :=
  ⟨5179, 3, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5189 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5189 :=
  ⟨5153, 6, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5190 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5190 :=
  ⟨5189, 1, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5191 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5191 :=
  ⟨2887, 48, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5192 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5192 :=
  ⟨5167, 5, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5193 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5193 :=
  ⟨5189, 2, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5194 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5194 :=
  ⟨5113, 9, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5195 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5195 :=
  ⟨5179, 4, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5196 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5196 :=
  ⟨5171, 5, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5197 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5197 :=
  ⟨4621, 24, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5198 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5198 :=
  ⟨5197, 1, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5199 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5199 :=
  ⟨5099, 10, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5200 : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = 5200 :=
  ⟨5119, 9, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_5001_5020 (n : ℕ) (hlo : 5001 ≤ n) (hhi : n ≤ 5020) :
    ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = n := by
  interval_cases n
  · exact exists_5001
  · exact exists_5002
  · exact exists_5003
  · exact exists_5004
  · exact exists_5005
  · exact exists_5006
  · exact exists_5007
  · exact exists_5008
  · exact exists_5009
  · exact exists_5010
  · exact exists_5011
  · exact exists_5012
  · exact exists_5013
  · exact exists_5014
  · exact exists_5015
  · exact exists_5016
  · exact exists_5017
  · exact exists_5018
  · exact exists_5019
  · exact exists_5020
private theorem exists_block_5021_5040 (n : ℕ) (hlo : 5021 ≤ n) (hhi : n ≤ 5040) :
    ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = n := by
  interval_cases n
  · exact exists_5021
  · exact exists_5022
  · exact exists_5023
  · exact exists_5024
  · exact exists_5025
  · exact exists_5026
  · exact exists_5027
  · exact exists_5028
  · exact exists_5029
  · exact exists_5030
  · exact exists_5031
  · exact exists_5032
  · exact exists_5033
  · exact exists_5034
  · exact exists_5035
  · exact exists_5036
  · exact exists_5037
  · exact exists_5038
  · exact exists_5039
  · exact exists_5040
private theorem exists_block_5041_5060 (n : ℕ) (hlo : 5041 ≤ n) (hhi : n ≤ 5060) :
    ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = n := by
  interval_cases n
  · exact exists_5041
  · exact exists_5042
  · exact exists_5043
  · exact exists_5044
  · exact exists_5045
  · exact exists_5046
  · exact exists_5047
  · exact exists_5048
  · exact exists_5049
  · exact exists_5050
  · exact exists_5051
  · exact exists_5052
  · exact exists_5053
  · exact exists_5054
  · exact exists_5055
  · exact exists_5056
  · exact exists_5057
  · exact exists_5058
  · exact exists_5059
  · exact exists_5060
private theorem exists_block_5061_5080 (n : ℕ) (hlo : 5061 ≤ n) (hhi : n ≤ 5080) :
    ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = n := by
  interval_cases n
  · exact exists_5061
  · exact exists_5062
  · exact exists_5063
  · exact exists_5064
  · exact exists_5065
  · exact exists_5066
  · exact exists_5067
  · exact exists_5068
  · exact exists_5069
  · exact exists_5070
  · exact exists_5071
  · exact exists_5072
  · exact exists_5073
  · exact exists_5074
  · exact exists_5075
  · exact exists_5076
  · exact exists_5077
  · exact exists_5078
  · exact exists_5079
  · exact exists_5080
private theorem exists_block_5081_5100 (n : ℕ) (hlo : 5081 ≤ n) (hhi : n ≤ 5100) :
    ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = n := by
  interval_cases n
  · exact exists_5081
  · exact exists_5082
  · exact exists_5083
  · exact exists_5084
  · exact exists_5085
  · exact exists_5086
  · exact exists_5087
  · exact exists_5088
  · exact exists_5089
  · exact exists_5090
  · exact exists_5091
  · exact exists_5092
  · exact exists_5093
  · exact exists_5094
  · exact exists_5095
  · exact exists_5096
  · exact exists_5097
  · exact exists_5098
  · exact exists_5099
  · exact exists_5100
private theorem exists_block_5101_5120 (n : ℕ) (hlo : 5101 ≤ n) (hhi : n ≤ 5120) :
    ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = n := by
  interval_cases n
  · exact exists_5101
  · exact exists_5102
  · exact exists_5103
  · exact exists_5104
  · exact exists_5105
  · exact exists_5106
  · exact exists_5107
  · exact exists_5108
  · exact exists_5109
  · exact exists_5110
  · exact exists_5111
  · exact exists_5112
  · exact exists_5113
  · exact exists_5114
  · exact exists_5115
  · exact exists_5116
  · exact exists_5117
  · exact exists_5118
  · exact exists_5119
  · exact exists_5120
private theorem exists_block_5121_5140 (n : ℕ) (hlo : 5121 ≤ n) (hhi : n ≤ 5140) :
    ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = n := by
  interval_cases n
  · exact exists_5121
  · exact exists_5122
  · exact exists_5123
  · exact exists_5124
  · exact exists_5125
  · exact exists_5126
  · exact exists_5127
  · exact exists_5128
  · exact exists_5129
  · exact exists_5130
  · exact exists_5131
  · exact exists_5132
  · exact exists_5133
  · exact exists_5134
  · exact exists_5135
  · exact exists_5136
  · exact exists_5137
  · exact exists_5138
  · exact exists_5139
  · exact exists_5140
private theorem exists_block_5141_5160 (n : ℕ) (hlo : 5141 ≤ n) (hhi : n ≤ 5160) :
    ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = n := by
  interval_cases n
  · exact exists_5141
  · exact exists_5142
  · exact exists_5143
  · exact exists_5144
  · exact exists_5145
  · exact exists_5146
  · exact exists_5147
  · exact exists_5148
  · exact exists_5149
  · exact exists_5150
  · exact exists_5151
  · exact exists_5152
  · exact exists_5153
  · exact exists_5154
  · exact exists_5155
  · exact exists_5156
  · exact exists_5157
  · exact exists_5158
  · exact exists_5159
  · exact exists_5160
private theorem exists_block_5161_5180 (n : ℕ) (hlo : 5161 ≤ n) (hhi : n ≤ 5180) :
    ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = n := by
  interval_cases n
  · exact exists_5161
  · exact exists_5162
  · exact exists_5163
  · exact exists_5164
  · exact exists_5165
  · exact exists_5166
  · exact exists_5167
  · exact exists_5168
  · exact exists_5169
  · exact exists_5170
  · exact exists_5171
  · exact exists_5172
  · exact exists_5173
  · exact exists_5174
  · exact exists_5175
  · exact exists_5176
  · exact exists_5177
  · exact exists_5178
  · exact exists_5179
  · exact exists_5180
private theorem exists_block_5181_5200 (n : ℕ) (hlo : 5181 ≤ n) (hhi : n ≤ 5200) :
    ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = n := by
  interval_cases n
  · exact exists_5181
  · exact exists_5182
  · exact exists_5183
  · exact exists_5184
  · exact exists_5185
  · exact exists_5186
  · exact exists_5187
  · exact exists_5188
  · exact exists_5189
  · exact exists_5190
  · exact exists_5191
  · exact exists_5192
  · exact exists_5193
  · exact exists_5194
  · exact exists_5195
  · exact exists_5196
  · exact exists_5197
  · exact exists_5198
  · exact exists_5199
  · exact exists_5200

private theorem exists_of_range (n : ℕ) (hn : 5000 < n) (hN : n ≤ 5200) :
    ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = n := by
  rcases Nat.lt_or_ge n 5021 with h5021 | h5021
  · exact exists_block_5001_5020 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h5021)
  rcases Nat.lt_or_ge n 5041 with h5041 | h5041
  · exact exists_block_5021_5040 n h5021 (Nat.lt_succ_iff.mp h5041)
  rcases Nat.lt_or_ge n 5061 with h5061 | h5061
  · exact exists_block_5041_5060 n h5041 (Nat.lt_succ_iff.mp h5061)
  rcases Nat.lt_or_ge n 5081 with h5081 | h5081
  · exact exists_block_5061_5080 n h5061 (Nat.lt_succ_iff.mp h5081)
  rcases Nat.lt_or_ge n 5101 with h5101 | h5101
  · exact exists_block_5081_5100 n h5081 (Nat.lt_succ_iff.mp h5101)
  rcases Nat.lt_or_ge n 5121 with h5121 | h5121
  · exact exists_block_5101_5120 n h5101 (Nat.lt_succ_iff.mp h5121)
  rcases Nat.lt_or_ge n 5141 with h5141 | h5141
  · exact exists_block_5121_5140 n h5121 (Nat.lt_succ_iff.mp h5141)
  rcases Nat.lt_or_ge n 5161 with h5161 | h5161
  · exact exists_block_5141_5160 n h5141 (Nat.lt_succ_iff.mp h5161)
  rcases Nat.lt_or_ge n 5181 with h5181 | h5181
  · exact exists_block_5161_5180 n h5161 (Nat.lt_succ_iff.mp h5181)
  exact exists_block_5181_5200 n h5181 hN

def H1 : Prop :=
  ∀ n : ℕ, 5000 < n → n ≤ 5200 → ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = n

def H2 : Prop :=
  ∀ n : ℕ, 5200 < n → n ≠ 11 ^ 6 → ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = n

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a276711_R1.H2 := by
  intro h1 h2 n hn hne
  rcases Nat.lt_or_ge 5200 n with h | h
  · exact h2 n h hne
  · exact h1 n hn h

end OMA.R_oeis_a276711_R1_H2_R1
