import OMAReductions.R_oeis_a219025_R1_H2_R1
import Mathlib

/-
  Every n with 5000 < n ≤ 5150 has a prime p < n with 6n - p and 6n + p prime.
  The leftover is every n > 5150.
-/

namespace OMA.R_oeis_a219025_R1_H2_R1_H2_R1

private theorem exists_5001 : ∃ p : ℕ, p < 5001 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5001 - p) ∧ Nat.Prime (6 * 5001 + p) :=
  ⟨23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5002 : ∃ p : ℕ, p < 5002 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5002 - p) ∧ Nat.Prime (6 * 5002 + p) :=
  ⟨149, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5003 : ∃ p : ℕ, p < 5003 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5003 - p) ∧ Nat.Prime (6 * 5003 + p) :=
  ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5004 : ∃ p : ℕ, p < 5004 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5004 - p) ∧ Nat.Prime (6 * 5004 + p) :=
  ⟨157, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5005 : ∃ p : ℕ, p < 5005 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5005 - p) ∧ Nat.Prime (6 * 5005 + p) :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5006 : ∃ p : ℕ, p < 5006 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5006 - p) ∧ Nat.Prime (6 * 5006 + p) :=
  ⟨23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5007 : ∃ p : ℕ, p < 5007 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5007 - p) ∧ Nat.Prime (6 * 5007 + p) :=
  ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5008 : ∃ p : ℕ, p < 5008 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5008 - p) ∧ Nat.Prime (6 * 5008 + p) :=
  ⟨89, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5009 : ∃ p : ℕ, p < 5009 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5009 - p) ∧ Nat.Prime (6 * 5009 + p) :=
  ⟨43, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5010 : ∃ p : ℕ, p < 5010 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5010 - p) ∧ Nat.Prime (6 * 5010 + p) :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5011 : ∃ p : ℕ, p < 5011 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5011 - p) ∧ Nat.Prime (6 * 5011 + p) :=
  ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5012 : ∃ p : ℕ, p < 5012 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5012 - p) ∧ Nat.Prime (6 * 5012 + p) :=
  ⟨61, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5013 : ∃ p : ℕ, p < 5013 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5013 - p) ∧ Nat.Prime (6 * 5013 + p) :=
  ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5014 : ∃ p : ℕ, p < 5014 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5014 - p) ∧ Nat.Prime (6 * 5014 + p) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5015 : ∃ p : ℕ, p < 5015 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5015 - p) ∧ Nat.Prime (6 * 5015 + p) :=
  ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5016 : ∃ p : ℕ, p < 5016 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5016 - p) ∧ Nat.Prime (6 * 5016 + p) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5017 : ∃ p : ℕ, p < 5017 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5017 - p) ∧ Nat.Prime (6 * 5017 + p) :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5018 : ∃ p : ℕ, p < 5018 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5018 - p) ∧ Nat.Prime (6 * 5018 + p) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5019 : ∃ p : ℕ, p < 5019 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5019 - p) ∧ Nat.Prime (6 * 5019 + p) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5020 : ∃ p : ℕ, p < 5020 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5020 - p) ∧ Nat.Prime (6 * 5020 + p) :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5021 : ∃ p : ℕ, p < 5021 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5021 - p) ∧ Nat.Prime (6 * 5021 + p) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5022 : ∃ p : ℕ, p < 5022 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5022 - p) ∧ Nat.Prime (6 * 5022 + p) :=
  ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5023 : ∃ p : ℕ, p < 5023 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5023 - p) ∧ Nat.Prime (6 * 5023 + p) :=
  ⟨379, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5024 : ∃ p : ℕ, p < 5024 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5024 - p) ∧ Nat.Prime (6 * 5024 + p) :=
  ⟨53, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5025 : ∃ p : ℕ, p < 5025 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5025 - p) ∧ Nat.Prime (6 * 5025 + p) :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5026 : ∃ p : ℕ, p < 5026 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5026 - p) ∧ Nat.Prime (6 * 5026 + p) :=
  ⟨47, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5027 : ∃ p : ℕ, p < 5027 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5027 - p) ∧ Nat.Prime (6 * 5027 + p) :=
  ⟨151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5028 : ∃ p : ℕ, p < 5028 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5028 - p) ∧ Nat.Prime (6 * 5028 + p) :=
  ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5029 : ∃ p : ℕ, p < 5029 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5029 - p) ∧ Nat.Prime (6 * 5029 + p) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5030 : ∃ p : ℕ, p < 5030 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5030 - p) ∧ Nat.Prime (6 * 5030 + p) :=
  ⟨43, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5031 : ∃ p : ℕ, p < 5031 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5031 - p) ∧ Nat.Prime (6 * 5031 + p) :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5032 : ∃ p : ℕ, p < 5032 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5032 - p) ∧ Nat.Prime (6 * 5032 + p) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5033 : ∃ p : ℕ, p < 5033 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5033 - p) ∧ Nat.Prime (6 * 5033 + p) :=
  ⟨61, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5034 : ∃ p : ℕ, p < 5034 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5034 - p) ∧ Nat.Prime (6 * 5034 + p) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5035 : ∃ p : ℕ, p < 5035 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5035 - p) ∧ Nat.Prime (6 * 5035 + p) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5036 : ∃ p : ℕ, p < 5036 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5036 - p) ∧ Nat.Prime (6 * 5036 + p) :=
  ⟨97, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5037 : ∃ p : ℕ, p < 5037 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5037 - p) ∧ Nat.Prime (6 * 5037 + p) :=
  ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5038 : ∃ p : ℕ, p < 5038 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5038 - p) ∧ Nat.Prime (6 * 5038 + p) :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5039 : ∃ p : ℕ, p < 5039 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5039 - p) ∧ Nat.Prime (6 * 5039 + p) :=
  ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5040 : ∃ p : ℕ, p < 5040 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5040 - p) ∧ Nat.Prime (6 * 5040 + p) :=
  ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5041 : ∃ p : ℕ, p < 5041 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5041 - p) ∧ Nat.Prime (6 * 5041 + p) :=
  ⟨23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5042 : ∃ p : ℕ, p < 5042 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5042 - p) ∧ Nat.Prime (6 * 5042 + p) :=
  ⟨41, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5043 : ∃ p : ℕ, p < 5043 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5043 - p) ∧ Nat.Prime (6 * 5043 + p) :=
  ⟨61, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5044 : ∃ p : ℕ, p < 5044 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5044 - p) ∧ Nat.Prime (6 * 5044 + p) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5045 : ∃ p : ℕ, p < 5045 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5045 - p) ∧ Nat.Prime (6 * 5045 + p) :=
  ⟨157, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5046 : ∃ p : ℕ, p < 5046 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5046 - p) ∧ Nat.Prime (6 * 5046 + p) :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5047 : ∃ p : ℕ, p < 5047 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5047 - p) ∧ Nat.Prime (6 * 5047 + p) :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5048 : ∃ p : ℕ, p < 5048 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5048 - p) ∧ Nat.Prime (6 * 5048 + p) :=
  ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5049 : ∃ p : ℕ, p < 5049 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5049 - p) ∧ Nat.Prime (6 * 5049 + p) :=
  ⟨53, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5050 : ∃ p : ℕ, p < 5050 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5050 - p) ∧ Nat.Prime (6 * 5050 + p) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5051 : ∃ p : ℕ, p < 5051 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5051 - p) ∧ Nat.Prime (6 * 5051 + p) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5052 : ∃ p : ℕ, p < 5052 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5052 - p) ∧ Nat.Prime (6 * 5052 + p) :=
  ⟨179, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5053 : ∃ p : ℕ, p < 5053 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5053 - p) ∧ Nat.Prime (6 * 5053 + p) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5054 : ∃ p : ℕ, p < 5054 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5054 - p) ∧ Nat.Prime (6 * 5054 + p) :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5055 : ∃ p : ℕ, p < 5055 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5055 - p) ∧ Nat.Prime (6 * 5055 + p) :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5056 : ∃ p : ℕ, p < 5056 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5056 - p) ∧ Nat.Prime (6 * 5056 + p) :=
  ⟨67, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5057 : ∃ p : ℕ, p < 5057 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5057 - p) ∧ Nat.Prime (6 * 5057 + p) :=
  ⟨89, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5058 : ∃ p : ℕ, p < 5058 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5058 - p) ∧ Nat.Prime (6 * 5058 + p) :=
  ⟨41, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5059 : ∃ p : ℕ, p < 5059 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5059 - p) ∧ Nat.Prime (6 * 5059 + p) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5060 : ∃ p : ℕ, p < 5060 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5060 - p) ∧ Nat.Prime (6 * 5060 + p) :=
  ⟨67, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5061 : ∃ p : ℕ, p < 5061 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5061 - p) ∧ Nat.Prime (6 * 5061 + p) :=
  ⟨163, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5062 : ∃ p : ℕ, p < 5062 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5062 - p) ∧ Nat.Prime (6 * 5062 + p) :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5063 : ∃ p : ℕ, p < 5063 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5063 - p) ∧ Nat.Prime (6 * 5063 + p) :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5064 : ∃ p : ℕ, p < 5064 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5064 - p) ∧ Nat.Prime (6 * 5064 + p) :=
  ⟨43, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5065 : ∃ p : ℕ, p < 5065 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5065 - p) ∧ Nat.Prime (6 * 5065 + p) :=
  ⟨149, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5066 : ∃ p : ℕ, p < 5066 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5066 - p) ∧ Nat.Prime (6 * 5066 + p) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5067 : ∃ p : ℕ, p < 5067 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5067 - p) ∧ Nat.Prime (6 * 5067 + p) :=
  ⟨89, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5068 : ∃ p : ℕ, p < 5068 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5068 - p) ∧ Nat.Prime (6 * 5068 + p) :=
  ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5069 : ∃ p : ℕ, p < 5069 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5069 - p) ∧ Nat.Prime (6 * 5069 + p) :=
  ⟨367, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5070 : ∃ p : ℕ, p < 5070 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5070 - p) ∧ Nat.Prime (6 * 5070 + p) :=
  ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5071 : ∃ p : ℕ, p < 5071 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5071 - p) ∧ Nat.Prime (6 * 5071 + p) :=
  ⟨23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5072 : ∃ p : ℕ, p < 5072 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5072 - p) ∧ Nat.Prime (6 * 5072 + p) :=
  ⟨229, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5073 : ∃ p : ℕ, p < 5073 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5073 - p) ∧ Nat.Prime (6 * 5073 + p) :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5074 : ∃ p : ℕ, p < 5074 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5074 - p) ∧ Nat.Prime (6 * 5074 + p) :=
  ⟨53, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5075 : ∃ p : ℕ, p < 5075 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5075 - p) ∧ Nat.Prime (6 * 5075 + p) :=
  ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5076 : ∃ p : ℕ, p < 5076 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5076 - p) ∧ Nat.Prime (6 * 5076 + p) :=
  ⟨53, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5077 : ∃ p : ℕ, p < 5077 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5077 - p) ∧ Nat.Prime (6 * 5077 + p) :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5078 : ∃ p : ℕ, p < 5078 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5078 - p) ∧ Nat.Prime (6 * 5078 + p) :=
  ⟨41, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5079 : ∃ p : ℕ, p < 5079 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5079 - p) ∧ Nat.Prime (6 * 5079 + p) :=
  ⟨43, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5080 : ∃ p : ℕ, p < 5080 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5080 - p) ∧ Nat.Prime (6 * 5080 + p) :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5081 : ∃ p : ℕ, p < 5081 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5081 - p) ∧ Nat.Prime (6 * 5081 + p) :=
  ⟨163, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5082 : ∃ p : ℕ, p < 5082 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5082 - p) ∧ Nat.Prime (6 * 5082 + p) :=
  ⟨61, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5083 : ∃ p : ℕ, p < 5083 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5083 - p) ∧ Nat.Prime (6 * 5083 + p) :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5084 : ∃ p : ℕ, p < 5084 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5084 - p) ∧ Nat.Prime (6 * 5084 + p) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5085 : ∃ p : ℕ, p < 5085 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5085 - p) ∧ Nat.Prime (6 * 5085 + p) :=
  ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5086 : ∃ p : ℕ, p < 5086 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5086 - p) ∧ Nat.Prime (6 * 5086 + p) :=
  ⟨23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5087 : ∃ p : ℕ, p < 5087 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5087 - p) ∧ Nat.Prime (6 * 5087 + p) :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5088 : ∃ p : ℕ, p < 5088 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5088 - p) ∧ Nat.Prime (6 * 5088 + p) :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5089 : ∃ p : ℕ, p < 5089 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5089 - p) ∧ Nat.Prime (6 * 5089 + p) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5090 : ∃ p : ℕ, p < 5090 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5090 - p) ∧ Nat.Prime (6 * 5090 + p) :=
  ⟨109, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5091 : ∃ p : ℕ, p < 5091 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5091 - p) ∧ Nat.Prime (6 * 5091 + p) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5092 : ∃ p : ℕ, p < 5092 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5092 - p) ∧ Nat.Prime (6 * 5092 + p) :=
  ⟨211, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5093 : ∃ p : ℕ, p < 5093 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5093 - p) ∧ Nat.Prime (6 * 5093 + p) :=
  ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5094 : ∃ p : ℕ, p < 5094 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5094 - p) ∧ Nat.Prime (6 * 5094 + p) :=
  ⟨67, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5095 : ∃ p : ℕ, p < 5095 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5095 - p) ∧ Nat.Prime (6 * 5095 + p) :=
  ⟨61, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5096 : ∃ p : ℕ, p < 5096 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5096 - p) ∧ Nat.Prime (6 * 5096 + p) :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5097 : ∃ p : ℕ, p < 5097 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5097 - p) ∧ Nat.Prime (6 * 5097 + p) :=
  ⟨89, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5098 : ∃ p : ℕ, p < 5098 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5098 - p) ∧ Nat.Prime (6 * 5098 + p) :=
  ⟨139, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5099 : ∃ p : ℕ, p < 5099 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5099 - p) ∧ Nat.Prime (6 * 5099 + p) :=
  ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5100 : ∃ p : ℕ, p < 5100 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5100 - p) ∧ Nat.Prime (6 * 5100 + p) :=
  ⟨43, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5101 : ∃ p : ℕ, p < 5101 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5101 - p) ∧ Nat.Prime (6 * 5101 + p) :=
  ⟨97, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5102 : ∃ p : ℕ, p < 5102 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5102 - p) ∧ Nat.Prime (6 * 5102 + p) :=
  ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5103 : ∃ p : ℕ, p < 5103 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5103 - p) ∧ Nat.Prime (6 * 5103 + p) :=
  ⟨59, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5104 : ∃ p : ℕ, p < 5104 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5104 - p) ∧ Nat.Prime (6 * 5104 + p) :=
  ⟨47, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5105 : ∃ p : ℕ, p < 5105 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5105 - p) ∧ Nat.Prime (6 * 5105 + p) :=
  ⟨73, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5106 : ∃ p : ℕ, p < 5106 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5106 - p) ∧ Nat.Prime (6 * 5106 + p) :=
  ⟨127, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5107 : ∃ p : ℕ, p < 5107 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5107 - p) ∧ Nat.Prime (6 * 5107 + p) :=
  ⟨211, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5108 : ∃ p : ℕ, p < 5108 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5108 - p) ∧ Nat.Prime (6 * 5108 + p) :=
  ⟨109, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5109 : ∃ p : ℕ, p < 5109 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5109 - p) ∧ Nat.Prime (6 * 5109 + p) :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5110 : ∃ p : ℕ, p < 5110 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5110 - p) ∧ Nat.Prime (6 * 5110 + p) :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5111 : ∃ p : ℕ, p < 5111 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5111 - p) ∧ Nat.Prime (6 * 5111 + p) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5112 : ∃ p : ℕ, p < 5112 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5112 - p) ∧ Nat.Prime (6 * 5112 + p) :=
  ⟨41, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5113 : ∃ p : ℕ, p < 5113 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5113 - p) ∧ Nat.Prime (6 * 5113 + p) :=
  ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5114 : ∃ p : ℕ, p < 5114 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5114 - p) ∧ Nat.Prime (6 * 5114 + p) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5115 : ∃ p : ℕ, p < 5115 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5115 - p) ∧ Nat.Prime (6 * 5115 + p) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5116 : ∃ p : ℕ, p < 5116 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5116 - p) ∧ Nat.Prime (6 * 5116 + p) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5117 : ∃ p : ℕ, p < 5117 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5117 - p) ∧ Nat.Prime (6 * 5117 + p) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5118 : ∃ p : ℕ, p < 5118 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5118 - p) ∧ Nat.Prime (6 * 5118 + p) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5119 : ∃ p : ℕ, p < 5119 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5119 - p) ∧ Nat.Prime (6 * 5119 + p) :=
  ⟨43, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5120 : ∃ p : ℕ, p < 5120 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5120 - p) ∧ Nat.Prime (6 * 5120 + p) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5121 : ∃ p : ℕ, p < 5121 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5121 - p) ∧ Nat.Prime (6 * 5121 + p) :=
  ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5122 : ∃ p : ℕ, p < 5122 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5122 - p) ∧ Nat.Prime (6 * 5122 + p) :=
  ⟨71, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5123 : ∃ p : ℕ, p < 5123 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5123 - p) ∧ Nat.Prime (6 * 5123 + p) :=
  ⟨101, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5124 : ∃ p : ℕ, p < 5124 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5124 - p) ∧ Nat.Prime (6 * 5124 + p) :=
  ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5125 : ∃ p : ℕ, p < 5125 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5125 - p) ∧ Nat.Prime (6 * 5125 + p) :=
  ⟨23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5126 : ∃ p : ℕ, p < 5126 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5126 - p) ∧ Nat.Prime (6 * 5126 + p) :=
  ⟨53, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5127 : ∃ p : ℕ, p < 5127 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5127 - p) ∧ Nat.Prime (6 * 5127 + p) :=
  ⟨131, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5128 : ∃ p : ℕ, p < 5128 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5128 - p) ∧ Nat.Prime (6 * 5128 + p) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5129 : ∃ p : ℕ, p < 5129 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5129 - p) ∧ Nat.Prime (6 * 5129 + p) :=
  ⟨67, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5130 : ∃ p : ℕ, p < 5130 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5130 - p) ∧ Nat.Prime (6 * 5130 + p) :=
  ⟨23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5131 : ∃ p : ℕ, p < 5131 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5131 - p) ∧ Nat.Prime (6 * 5131 + p) :=
  ⟨23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5132 : ∃ p : ℕ, p < 5132 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5132 - p) ∧ Nat.Prime (6 * 5132 + p) :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5133 : ∃ p : ℕ, p < 5133 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5133 - p) ∧ Nat.Prime (6 * 5133 + p) :=
  ⟨41, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5134 : ∃ p : ℕ, p < 5134 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5134 - p) ∧ Nat.Prime (6 * 5134 + p) :=
  ⟨47, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5135 : ∃ p : ℕ, p < 5135 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5135 - p) ∧ Nat.Prime (6 * 5135 + p) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5136 : ∃ p : ℕ, p < 5136 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5136 - p) ∧ Nat.Prime (6 * 5136 + p) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5137 : ∃ p : ℕ, p < 5137 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5137 - p) ∧ Nat.Prime (6 * 5137 + p) :=
  ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5138 : ∃ p : ℕ, p < 5138 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5138 - p) ∧ Nat.Prime (6 * 5138 + p) :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5139 : ∃ p : ℕ, p < 5139 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5139 - p) ∧ Nat.Prime (6 * 5139 + p) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5140 : ∃ p : ℕ, p < 5140 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5140 - p) ∧ Nat.Prime (6 * 5140 + p) :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5141 : ∃ p : ℕ, p < 5141 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5141 - p) ∧ Nat.Prime (6 * 5141 + p) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5142 : ∃ p : ℕ, p < 5142 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5142 - p) ∧ Nat.Prime (6 * 5142 + p) :=
  ⟨79, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5143 : ∃ p : ℕ, p < 5143 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5143 - p) ∧ Nat.Prime (6 * 5143 + p) :=
  ⟨181, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5144 : ∃ p : ℕ, p < 5144 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5144 - p) ∧ Nat.Prime (6 * 5144 + p) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5145 : ∃ p : ℕ, p < 5145 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5145 - p) ∧ Nat.Prime (6 * 5145 + p) :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5146 : ∃ p : ℕ, p < 5146 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5146 - p) ∧ Nat.Prime (6 * 5146 + p) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5147 : ∃ p : ℕ, p < 5147 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5147 - p) ∧ Nat.Prime (6 * 5147 + p) :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5148 : ∃ p : ℕ, p < 5148 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5148 - p) ∧ Nat.Prime (6 * 5148 + p) :=
  ⟨131, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5149 : ∃ p : ℕ, p < 5149 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5149 - p) ∧ Nat.Prime (6 * 5149 + p) :=
  ⟨43, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5150 : ∃ p : ℕ, p < 5150 ∧ Nat.Prime p ∧ Nat.Prime (6 * 5150 - p) ∧ Nat.Prime (6 * 5150 + p) :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_5001_5020 (n : ℕ) (hlo : 5001 ≤ n) (hhi : n ≤ 5020) :
    ∃ p : ℕ, p < n ∧ Nat.Prime p ∧ Nat.Prime (6 * n - p) ∧ Nat.Prime (6 * n + p) := by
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
    ∃ p : ℕ, p < n ∧ Nat.Prime p ∧ Nat.Prime (6 * n - p) ∧ Nat.Prime (6 * n + p) := by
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
    ∃ p : ℕ, p < n ∧ Nat.Prime p ∧ Nat.Prime (6 * n - p) ∧ Nat.Prime (6 * n + p) := by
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
    ∃ p : ℕ, p < n ∧ Nat.Prime p ∧ Nat.Prime (6 * n - p) ∧ Nat.Prime (6 * n + p) := by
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
    ∃ p : ℕ, p < n ∧ Nat.Prime p ∧ Nat.Prime (6 * n - p) ∧ Nat.Prime (6 * n + p) := by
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
    ∃ p : ℕ, p < n ∧ Nat.Prime p ∧ Nat.Prime (6 * n - p) ∧ Nat.Prime (6 * n + p) := by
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
    ∃ p : ℕ, p < n ∧ Nat.Prime p ∧ Nat.Prime (6 * n - p) ∧ Nat.Prime (6 * n + p) := by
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
private theorem exists_block_5141_5150 (n : ℕ) (hlo : 5141 ≤ n) (hhi : n ≤ 5150) :
    ∃ p : ℕ, p < n ∧ Nat.Prime p ∧ Nat.Prime (6 * n - p) ∧ Nat.Prime (6 * n + p) := by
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

private theorem exists_of_range (n : ℕ) (hn : 5000 < n) (hN : n ≤ 5150) :
    ∃ p : ℕ, p < n ∧ Nat.Prime p ∧ Nat.Prime (6 * n - p) ∧ Nat.Prime (6 * n + p) := by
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
  exact exists_block_5141_5150 n h5141 hN

def H1 : Prop :=
  ∀ n : ℕ, 5000 < n → n ≤ 5150 → ∃ p : ℕ, p < n ∧ Nat.Prime p ∧ Nat.Prime (6 * n - p) ∧ Nat.Prime (6 * n + p)

def H2 : Prop :=
  ∀ n : ℕ, 5150 < n → 6 ≤ n → ∃ p : ℕ, p < n ∧ Nat.Prime p ∧ Nat.Prime (6 * n - p) ∧ Nat.Prime (6 * n + p)

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a219025_R1_H2_R1.H2 := by
  intro h1 h2 n h6 hn
  rcases Nat.lt_or_ge 5150 n with h | h
  · exact h2 n h h6
  · exact h1 n hn h

end OMA.R_oeis_a219025_R1_H2_R1_H2_R1
