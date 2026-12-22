import OMAReductions.R_OeisA262824_conjecture_4_R1
import Mathlib

/-
  Every n with 4999 < n ≤ 5149 is w^2 + x^3 + 2y^3 + 6z^4.
  The leftover is every n > 5149.
-/

namespace OMA.R_OeisA262824_conjecture_4_R1_H2_R1

private theorem exists_5000 : ∃ w x y z : ℕ, 5000 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨65, 7, 6, 0, by norm_num⟩
private theorem exists_5001 : ∃ w x y z : ℕ, 5001 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨67, 8, 0, 0, by norm_num⟩
private theorem exists_5002 : ∃ w x y z : ℕ, 5002 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨57, 9, 8, 0, by norm_num⟩
private theorem exists_5003 : ∃ w x y z : ℕ, 5003 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨67, 8, 1, 0, by norm_num⟩
private theorem exists_5004 : ∃ w x y z : ℕ, 5004 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨66, 6, 6, 0, by norm_num⟩
private theorem exists_5005 : ∃ w x y z : ℕ, 5005 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨62, 9, 6, 0, by norm_num⟩
private theorem exists_5006 : ∃ w x y z : ℕ, 5006 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨53, 13, 0, 0, by norm_num⟩
private theorem exists_5007 : ∃ w x y z : ℕ, 5007 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨47, 14, 3, 0, by norm_num⟩
private theorem exists_5008 : ∃ w x y z : ℕ, 5008 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨53, 13, 1, 0, by norm_num⟩
private theorem exists_5009 : ∃ w x y z : ℕ, 5009 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨67, 8, 1, 1, by norm_num⟩
private theorem exists_5010 : ∃ w x y z : ℕ, 5010 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨9, 17, 2, 0, by norm_num⟩
private theorem exists_5011 : ∃ w x y z : ℕ, 5011 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨69, 0, 5, 0, by norm_num⟩
private theorem exists_5012 : ∃ w x y z : ℕ, 5012 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨30, 16, 2, 0, by norm_num⟩
private theorem exists_5013 : ∃ w x y z : ℕ, 5013 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨10, 17, 0, 0, by norm_num⟩
private theorem exists_5014 : ∃ w x y z : ℕ, 5014 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨69, 5, 4, 0, by norm_num⟩
private theorem exists_5015 : ∃ w x y z : ℕ, 5015 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨10, 17, 1, 0, by norm_num⟩
private theorem exists_5016 : ∃ w x y z : ℕ, 5016 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨7, 17, 3, 0, by norm_num⟩
private theorem exists_5017 : ∃ w x y z : ℕ, 5017 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨67, 8, 2, 0, by norm_num⟩
private theorem exists_5018 : ∃ w x y z : ℕ, 5018 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨70, 4, 3, 0, by norm_num⟩
private theorem exists_5019 : ∃ w x y z : ℕ, 5019 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨69, 2, 5, 0, by norm_num⟩
private theorem exists_5020 : ∃ w x y z : ℕ, 5020 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨63, 3, 8, 0, by norm_num⟩
private theorem exists_5021 : ∃ w x y z : ℕ, 5021 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨68, 7, 3, 0, by norm_num⟩
private theorem exists_5022 : ∃ w x y z : ℕ, 5022 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨53, 13, 2, 0, by norm_num⟩
private theorem exists_5023 : ∃ w x y z : ℕ, 5023 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨63, 10, 3, 0, by norm_num⟩
private theorem exists_5024 : ∃ w x y z : ℕ, 5024 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨39, 15, 4, 0, by norm_num⟩
private theorem exists_5025 : ∃ w x y z : ℕ, 5025 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨70, 5, 0, 0, by norm_num⟩
private theorem exists_5026 : ∃ w x y z : ℕ, 5026 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨55, 1, 10, 0, by norm_num⟩
private theorem exists_5027 : ∃ w x y z : ℕ, 5027 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨70, 5, 1, 0, by norm_num⟩
private theorem exists_5028 : ∃ w x y z : ℕ, 5028 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨70, 0, 4, 0, by norm_num⟩
private theorem exists_5029 : ∃ w x y z : ℕ, 5029 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨10, 17, 2, 0, by norm_num⟩
private theorem exists_5030 : ∃ w x y z : ℕ, 5030 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨49, 13, 6, 0, by norm_num⟩
private theorem exists_5031 : ∃ w x y z : ℕ, 5031 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨69, 6, 3, 0, by norm_num⟩
private theorem exists_5032 : ∃ w x y z : ℕ, 5032 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨60, 10, 6, 0, by norm_num⟩
private theorem exists_5033 : ∃ w x y z : ℕ, 5033 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨55, 2, 10, 0, by norm_num⟩
private theorem exists_5034 : ∃ w x y z : ℕ, 5034 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨11, 17, 0, 0, by norm_num⟩
private theorem exists_5035 : ∃ w x y z : ℕ, 5035 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨43, 12, 9, 0, by norm_num⟩
private theorem exists_5036 : ∃ w x y z : ℕ, 5036 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨11, 17, 1, 0, by norm_num⟩
private theorem exists_5037 : ∃ w x y z : ℕ, 5037 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨69, 6, 3, 1, by norm_num⟩
private theorem exists_5038 : ∃ w x y z : ℕ, 5038 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨69, 3, 5, 0, by norm_num⟩
private theorem exists_5039 : ∃ w x y z : ℕ, 5039 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨55, 2, 10, 1, by norm_num⟩
private theorem exists_5040 : ∃ w x y z : ℕ, 5040 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨64, 8, 6, 0, by norm_num⟩
private theorem exists_5041 : ∃ w x y z : ℕ, 5041 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨71, 0, 0, 0, by norm_num⟩
private theorem exists_5042 : ∃ w x y z : ℕ, 5042 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨71, 1, 0, 0, by norm_num⟩
private theorem exists_5043 : ∃ w x y z : ℕ, 5043 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨71, 0, 1, 0, by norm_num⟩
private theorem exists_5044 : ∃ w x y z : ℕ, 5044 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨71, 1, 1, 0, by norm_num⟩
private theorem exists_5045 : ∃ w x y z : ℕ, 5045 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨2, 17, 4, 0, by norm_num⟩
private theorem exists_5046 : ∃ w x y z : ℕ, 5046 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨67, 5, 6, 0, by norm_num⟩
private theorem exists_5047 : ∃ w x y z : ℕ, 5047 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨52, 7, 10, 0, by norm_num⟩
private theorem exists_5048 : ∃ w x y z : ℕ, 5048 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨48, 14, 0, 0, by norm_num⟩
private theorem exists_5049 : ∃ w x y z : ℕ, 5049 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨71, 2, 0, 0, by norm_num⟩
private theorem exists_5050 : ∃ w x y z : ℕ, 5050 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨48, 14, 1, 0, by norm_num⟩
private theorem exists_5051 : ∃ w x y z : ℕ, 5051 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨71, 2, 1, 0, by norm_num⟩
private theorem exists_5052 : ∃ w x y z : ℕ, 5052 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨61, 11, 0, 0, by norm_num⟩
private theorem exists_5053 : ∃ w x y z : ℕ, 5053 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨52, 7, 10, 1, by norm_num⟩
private theorem exists_5054 : ∃ w x y z : ℕ, 5054 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨61, 11, 1, 0, by norm_num⟩
private theorem exists_5055 : ∃ w x y z : ℕ, 5055 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨67, 8, 3, 0, by norm_num⟩
private theorem exists_5056 : ∃ w x y z : ℕ, 5056 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨41, 15, 0, 0, by norm_num⟩
private theorem exists_5057 : ∃ w x y z : ℕ, 5057 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨31, 16, 0, 0, by norm_num⟩
private theorem exists_5058 : ∃ w x y z : ℕ, 5058 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨41, 15, 1, 0, by norm_num⟩
private theorem exists_5059 : ∃ w x y z : ℕ, 5059 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨31, 16, 1, 0, by norm_num⟩
private theorem exists_5060 : ∃ w x y z : ℕ, 5060 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨53, 13, 3, 0, by norm_num⟩
private theorem exists_5061 : ∃ w x y z : ℕ, 5061 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨18, 7, 13, 0, by norm_num⟩
private theorem exists_5062 : ∃ w x y z : ℕ, 5062 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨59, 11, 5, 0, by norm_num⟩
private theorem exists_5063 : ∃ w x y z : ℕ, 5063 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨49, 0, 11, 0, by norm_num⟩
private theorem exists_5064 : ∃ w x y z : ℕ, 5064 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨48, 14, 2, 0, by norm_num⟩
private theorem exists_5065 : ∃ w x y z : ℕ, 5065 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨71, 2, 2, 0, by norm_num⟩
private theorem exists_5066 : ∃ w x y z : ℕ, 5066 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨5, 17, 4, 0, by norm_num⟩
private theorem exists_5067 : ∃ w x y z : ℕ, 5067 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨10, 17, 3, 0, by norm_num⟩
private theorem exists_5068 : ∃ w x y z : ℕ, 5068 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨71, 3, 0, 0, by norm_num⟩
private theorem exists_5069 : ∃ w x y z : ℕ, 5069 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨38, 15, 5, 0, by norm_num⟩
private theorem exists_5070 : ∃ w x y z : ℕ, 5070 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨71, 3, 1, 0, by norm_num⟩
private theorem exists_5071 : ∃ w x y z : ℕ, 5071 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨17, 16, 7, 0, by norm_num⟩
private theorem exists_5072 : ∃ w x y z : ℕ, 5072 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨41, 15, 2, 0, by norm_num⟩
private theorem exists_5073 : ∃ w x y z : ℕ, 5073 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨31, 16, 2, 0, by norm_num⟩
private theorem exists_5074 : ∃ w x y z : ℕ, 5074 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨71, 3, 0, 1, by norm_num⟩
private theorem exists_5075 : ∃ w x y z : ℕ, 5075 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨69, 4, 5, 0, by norm_num⟩
private theorem exists_5076 : ∃ w x y z : ℕ, 5076 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨54, 12, 6, 0, by norm_num⟩
private theorem exists_5077 : ∃ w x y z : ℕ, 5077 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨6, 17, 4, 0, by norm_num⟩
private theorem exists_5078 : ∃ w x y z : ℕ, 5078 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨26, 2, 13, 0, by norm_num⟩
private theorem exists_5079 : ∃ w x y z : ℕ, 5079 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨70, 5, 3, 0, by norm_num⟩
private theorem exists_5080 : ∃ w x y z : ℕ, 5080 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨40, 14, 5, 3, by norm_num⟩
private theorem exists_5081 : ∃ w x y z : ℕ, 5081 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨47, 14, 4, 0, by norm_num⟩
private theorem exists_5082 : ∃ w x y z : ℕ, 5082 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨13, 17, 0, 0, by norm_num⟩
private theorem exists_5083 : ∃ w x y z : ℕ, 5083 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨68, 3, 6, 0, by norm_num⟩
private theorem exists_5084 : ∃ w x y z : ℕ, 5084 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨13, 17, 1, 0, by norm_num⟩
private theorem exists_5085 : ∃ w x y z : ℕ, 5085 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨66, 9, 0, 0, by norm_num⟩
private theorem exists_5086 : ∃ w x y z : ℕ, 5086 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨60, 10, 0, 3, by norm_num⟩
private theorem exists_5087 : ∃ w x y z : ℕ, 5087 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨66, 9, 1, 0, by norm_num⟩
private theorem exists_5088 : ∃ w x y z : ℕ, 5088 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨11, 17, 3, 0, by norm_num⟩
private theorem exists_5089 : ∃ w x y z : ℕ, 5089 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨16, 15, 9, 0, by norm_num⟩
private theorem exists_5090 : ∃ w x y z : ℕ, 5090 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨7, 17, 4, 0, by norm_num⟩
private theorem exists_5091 : ∃ w x y z : ℕ, 5091 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨48, 5, 11, 0, by norm_num⟩
private theorem exists_5092 : ∃ w x y z : ℕ, 5092 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨58, 12, 0, 0, by norm_num⟩
private theorem exists_5093 : ∃ w x y z : ℕ, 5093 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨48, 11, 9, 0, by norm_num⟩
private theorem exists_5094 : ∃ w x y z : ℕ, 5094 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨58, 12, 1, 0, by norm_num⟩
private theorem exists_5095 : ∃ w x y z : ℕ, 5095 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨71, 0, 3, 0, by norm_num⟩
private theorem exists_5096 : ∃ w x y z : ℕ, 5096 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨64, 10, 0, 0, by norm_num⟩
private theorem exists_5097 : ∃ w x y z : ℕ, 5097 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨63, 10, 4, 0, by norm_num⟩
private theorem exists_5098 : ∃ w x y z : ℕ, 5098 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨64, 10, 1, 0, by norm_num⟩
private theorem exists_5099 : ∃ w x y z : ℕ, 5099 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨38, 13, 9, 0, by norm_num⟩
private theorem exists_5100 : ∃ w x y z : ℕ, 5100 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨58, 12, 1, 1, by norm_num⟩
private theorem exists_5101 : ∃ w x y z : ℕ, 5101 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨66, 9, 2, 0, by norm_num⟩
private theorem exists_5102 : ∃ w x y z : ℕ, 5102 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨48, 14, 3, 0, by norm_num⟩
private theorem exists_5103 : ∃ w x y z : ℕ, 5103 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨71, 2, 3, 0, by norm_num⟩
private theorem exists_5104 : ∃ w x y z : ℕ, 5104 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨69, 7, 0, 0, by norm_num⟩
private theorem exists_5105 : ∃ w x y z : ℕ, 5105 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨71, 4, 0, 0, by norm_num⟩
private theorem exists_5106 : ∃ w x y z : ℕ, 5106 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨69, 7, 1, 0, by norm_num⟩
private theorem exists_5107 : ∃ w x y z : ℕ, 5107 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨71, 4, 1, 0, by norm_num⟩
private theorem exists_5108 : ∃ w x y z : ℕ, 5108 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨58, 12, 2, 0, by norm_num⟩
private theorem exists_5109 : ∃ w x y z : ℕ, 5109 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨14, 17, 0, 0, by norm_num⟩
private theorem exists_5110 : ∃ w x y z : ℕ, 5110 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨41, 15, 3, 0, by norm_num⟩
private theorem exists_5111 : ∃ w x y z : ℕ, 5111 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨14, 17, 1, 0, by norm_num⟩
private theorem exists_5112 : ∃ w x y z : ℕ, 5112 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨64, 10, 2, 0, by norm_num⟩
private theorem exists_5113 : ∃ w x y z : ℕ, 5113 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨54, 13, 0, 0, by norm_num⟩
private theorem exists_5114 : ∃ w x y z : ℕ, 5114 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨56, 12, 5, 0, by norm_num⟩
private theorem exists_5115 : ∃ w x y z : ℕ, 5115 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨54, 13, 1, 0, by norm_num⟩
private theorem exists_5116 : ∃ w x y z : ℕ, 5116 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨70, 6, 0, 0, by norm_num⟩
private theorem exists_5117 : ∃ w x y z : ℕ, 5117 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨58, 9, 8, 0, by norm_num⟩
private theorem exists_5118 : ∃ w x y z : ℕ, 5118 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨70, 6, 1, 0, by norm_num⟩
private theorem exists_5119 : ∃ w x y z : ℕ, 5119 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨27, 12, 11, 0, by norm_num⟩
private theorem exists_5120 : ∃ w x y z : ℕ, 5120 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨32, 16, 0, 0, by norm_num⟩
private theorem exists_5121 : ∃ w x y z : ℕ, 5121 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨71, 4, 2, 0, by norm_num⟩
private theorem exists_5122 : ∃ w x y z : ℕ, 5122 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨32, 16, 1, 0, by norm_num⟩
private theorem exists_5123 : ∃ w x y z : ℕ, 5123 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨27, 0, 13, 0, by norm_num⟩
private theorem exists_5124 : ∃ w x y z : ℕ, 5124 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨30, 16, 4, 0, by norm_num⟩
private theorem exists_5125 : ∃ w x y z : ℕ, 5125 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨14, 17, 2, 0, by norm_num⟩
private theorem exists_5126 : ∃ w x y z : ℕ, 5126 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨32, 16, 0, 1, by norm_num⟩
private theorem exists_5127 : ∃ w x y z : ℕ, 5127 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨58, 11, 6, 0, by norm_num⟩
private theorem exists_5128 : ∃ w x y z : ℕ, 5128 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨64, 2, 8, 0, by norm_num⟩
private theorem exists_5129 : ∃ w x y z : ℕ, 5129 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨54, 13, 2, 0, by norm_num⟩
private theorem exists_5130 : ∃ w x y z : ℕ, 5130 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨28, 16, 5, 0, by norm_num⟩
private theorem exists_5131 : ∃ w x y z : ℕ, 5131 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨66, 7, 6, 0, by norm_num⟩
private theorem exists_5132 : ∃ w x y z : ℕ, 5132 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨70, 6, 2, 0, by norm_num⟩
private theorem exists_5133 : ∃ w x y z : ℕ, 5133 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨58, 11, 6, 1, by norm_num⟩
private theorem exists_5134 : ∃ w x y z : ℕ, 5134 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨53, 13, 4, 0, by norm_num⟩
private theorem exists_5135 : ∃ w x y z : ℕ, 5135 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨54, 13, 2, 1, by norm_num⟩
private theorem exists_5136 : ∃ w x y z : ℕ, 5136 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨68, 8, 0, 0, by norm_num⟩
private theorem exists_5137 : ∃ w x y z : ℕ, 5137 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨67, 6, 6, 0, by norm_num⟩
private theorem exists_5138 : ∃ w x y z : ℕ, 5138 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨15, 17, 0, 0, by norm_num⟩
private theorem exists_5139 : ∃ w x y z : ℕ, 5139 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨42, 15, 0, 0, by norm_num⟩
private theorem exists_5140 : ∃ w x y z : ℕ, 5140 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨15, 17, 1, 0, by norm_num⟩
private theorem exists_5141 : ∃ w x y z : ℕ, 5141 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨42, 15, 1, 0, by norm_num⟩
private theorem exists_5142 : ∃ w x y z : ℕ, 5142 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨68, 8, 0, 1, by norm_num⟩
private theorem exists_5143 : ∃ w x y z : ℕ, 5143 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨19, 16, 7, 0, by norm_num⟩
private theorem exists_5144 : ∃ w x y z : ℕ, 5144 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨56, 2, 10, 0, by norm_num⟩
private theorem exists_5145 : ∃ w x y z : ℕ, 5145 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨49, 14, 0, 0, by norm_num⟩
private theorem exists_5146 : ∃ w x y z : ℕ, 5146 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨58, 12, 3, 0, by norm_num⟩
private theorem exists_5147 : ∃ w x y z : ℕ, 5147 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨49, 14, 1, 0, by norm_num⟩
private theorem exists_5148 : ∃ w x y z : ℕ, 5148 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨17, 13, 11, 0, by norm_num⟩
private theorem exists_5149 : ∃ w x y z : ℕ, 5149 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨34, 11, 11, 0, by norm_num⟩
private theorem exists_block_5000_5019 (n : ℕ) (hlo : 5000 ≤ n) (hhi : n ≤ 5019) :
    ∃ w x y z : ℕ, n = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 := by
  interval_cases n
  · exact exists_5000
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
private theorem exists_block_5020_5039 (n : ℕ) (hlo : 5020 ≤ n) (hhi : n ≤ 5039) :
    ∃ w x y z : ℕ, n = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 := by
  interval_cases n
  · exact exists_5020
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
private theorem exists_block_5040_5059 (n : ℕ) (hlo : 5040 ≤ n) (hhi : n ≤ 5059) :
    ∃ w x y z : ℕ, n = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 := by
  interval_cases n
  · exact exists_5040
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
private theorem exists_block_5060_5079 (n : ℕ) (hlo : 5060 ≤ n) (hhi : n ≤ 5079) :
    ∃ w x y z : ℕ, n = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 := by
  interval_cases n
  · exact exists_5060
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
private theorem exists_block_5080_5099 (n : ℕ) (hlo : 5080 ≤ n) (hhi : n ≤ 5099) :
    ∃ w x y z : ℕ, n = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 := by
  interval_cases n
  · exact exists_5080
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
private theorem exists_block_5100_5119 (n : ℕ) (hlo : 5100 ≤ n) (hhi : n ≤ 5119) :
    ∃ w x y z : ℕ, n = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 := by
  interval_cases n
  · exact exists_5100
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
private theorem exists_block_5120_5139 (n : ℕ) (hlo : 5120 ≤ n) (hhi : n ≤ 5139) :
    ∃ w x y z : ℕ, n = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 := by
  interval_cases n
  · exact exists_5120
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
private theorem exists_block_5140_5149 (n : ℕ) (hlo : 5140 ≤ n) (hhi : n ≤ 5149) :
    ∃ w x y z : ℕ, n = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 := by
  interval_cases n
  · exact exists_5140
  · exact exists_5141
  · exact exists_5142
  · exact exists_5143
  · exact exists_5144
  · exact exists_5145
  · exact exists_5146
  · exact exists_5147
  · exact exists_5148
  · exact exists_5149

private theorem exists_of_range (n : ℕ) (hn : 4999 < n) (hN : n ≤ 5149) :
    ∃ w x y z : ℕ, n = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 := by
  rcases Nat.lt_or_ge n 5020 with h5020 | h5020
  · exact exists_block_5000_5019 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h5020)
  rcases Nat.lt_or_ge n 5040 with h5040 | h5040
  · exact exists_block_5020_5039 n h5020 (Nat.lt_succ_iff.mp h5040)
  rcases Nat.lt_or_ge n 5060 with h5060 | h5060
  · exact exists_block_5040_5059 n h5040 (Nat.lt_succ_iff.mp h5060)
  rcases Nat.lt_or_ge n 5080 with h5080 | h5080
  · exact exists_block_5060_5079 n h5060 (Nat.lt_succ_iff.mp h5080)
  rcases Nat.lt_or_ge n 5100 with h5100 | h5100
  · exact exists_block_5080_5099 n h5080 (Nat.lt_succ_iff.mp h5100)
  rcases Nat.lt_or_ge n 5120 with h5120 | h5120
  · exact exists_block_5100_5119 n h5100 (Nat.lt_succ_iff.mp h5120)
  rcases Nat.lt_or_ge n 5140 with h5140 | h5140
  · exact exists_block_5120_5139 n h5120 (Nat.lt_succ_iff.mp h5140)
  exact exists_block_5140_5149 n h5140 hN

def H1 : Prop :=
  ∀ n : ℕ, 4999 < n → n ≤ 5149 → ∃ w x y z : ℕ, n = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4

def H2 : Prop :=
  ∀ n : ℕ, 5149 < n → ∃ w x y z : ℕ, n = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_OeisA262824_conjecture_4_R1.H2 := by
  intro h1 h2 n hl
  rcases Nat.lt_or_ge 5149 n with h | h
  · exact h2 n h
  · exact h1 n hl h

end OMA.R_OeisA262824_conjecture_4_R1_H2_R1
