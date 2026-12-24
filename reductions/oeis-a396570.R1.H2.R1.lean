import OMAReductions.R_oeis_a396570_R1
import Mathlib

/-
  Every n ≡ 2 (mod 6) with 5000 < n ≤ 5900 is a sum of two distinct upper twin primes.
  The leftover is every n > 5900 with n % 6 = 2.
-/

namespace OMA.R_oeis_a396570_R1_H2_R1

open OMA.S_oeis_a396570

private theorem exists_5001 (hmod : 5001 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5001 = a + b := by
  omega
private theorem exists_5002 (hmod : 5002 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5002 = a + b := by
  omega
private theorem exists_5003 (hmod : 5003 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5003 = a + b := by
  omega
private theorem exists_5004 (hmod : 5004 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5004 = a + b := by
  omega
private theorem exists_5005 (hmod : 5005 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5005 = a + b := by
  omega
private theorem exists_5006 (_ : 5006 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5006 = a + b :=
  ⟨73, 4933, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5007 (hmod : 5007 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5007 = a + b := by
  omega
private theorem exists_5008 (hmod : 5008 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5008 = a + b := by
  omega
private theorem exists_5009 (hmod : 5009 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5009 = a + b := by
  omega
private theorem exists_5010 (hmod : 5010 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5010 = a + b := by
  omega
private theorem exists_5011 (hmod : 5011 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5011 = a + b := by
  omega
private theorem exists_5012 (_ : 5012 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5012 = a + b :=
  ⟨43, 4969, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5013 (hmod : 5013 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5013 = a + b := by
  omega
private theorem exists_5014 (hmod : 5014 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5014 = a + b := by
  omega
private theorem exists_5015 (hmod : 5015 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5015 = a + b := by
  omega
private theorem exists_5016 (hmod : 5016 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5016 = a + b := by
  omega
private theorem exists_5017 (hmod : 5017 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5017 = a + b := by
  omega
private theorem exists_5018 (_ : 5018 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5018 = a + b :=
  ⟨7, 5011, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5019 (hmod : 5019 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5019 = a + b := by
  omega
private theorem exists_5020 (hmod : 5020 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5020 = a + b := by
  omega
private theorem exists_5021 (hmod : 5021 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5021 = a + b := by
  omega
private theorem exists_5022 (hmod : 5022 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5022 = a + b := by
  omega
private theorem exists_5023 (hmod : 5023 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5023 = a + b := by
  omega
private theorem exists_5024 (_ : 5024 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5024 = a + b :=
  ⟨13, 5011, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5025 (hmod : 5025 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5025 = a + b := by
  omega
private theorem exists_5026 (hmod : 5026 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5026 = a + b := by
  omega
private theorem exists_5027 (hmod : 5027 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5027 = a + b := by
  omega
private theorem exists_5028 (hmod : 5028 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5028 = a + b := by
  omega
private theorem exists_5029 (hmod : 5029 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5029 = a + b := by
  omega
private theorem exists_5030 (_ : 5030 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5030 = a + b :=
  ⟨7, 5023, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5031 (hmod : 5031 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5031 = a + b := by
  omega
private theorem exists_5032 (hmod : 5032 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5032 = a + b := by
  omega
private theorem exists_5033 (hmod : 5033 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5033 = a + b := by
  omega
private theorem exists_5034 (hmod : 5034 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5034 = a + b := by
  omega
private theorem exists_5035 (hmod : 5035 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5035 = a + b := by
  omega
private theorem exists_5036 (_ : 5036 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5036 = a + b :=
  ⟨13, 5023, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5037 (hmod : 5037 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5037 = a + b := by
  omega
private theorem exists_5038 (hmod : 5038 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5038 = a + b := by
  omega
private theorem exists_5039 (hmod : 5039 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5039 = a + b := by
  omega
private theorem exists_5040 (hmod : 5040 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5040 = a + b := by
  omega
private theorem exists_5041 (hmod : 5041 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5041 = a + b := by
  omega
private theorem exists_5042 (_ : 5042 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5042 = a + b :=
  ⟨19, 5023, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5043 (hmod : 5043 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5043 = a + b := by
  omega
private theorem exists_5044 (hmod : 5044 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5044 = a + b := by
  omega
private theorem exists_5045 (hmod : 5045 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5045 = a + b := by
  omega
private theorem exists_5046 (hmod : 5046 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5046 = a + b := by
  omega
private theorem exists_5047 (hmod : 5047 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5047 = a + b := by
  omega
private theorem exists_5048 (_ : 5048 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5048 = a + b :=
  ⟨829, 4219, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5049 (hmod : 5049 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5049 = a + b := by
  omega
private theorem exists_5050 (hmod : 5050 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5050 = a + b := by
  omega
private theorem exists_5051 (hmod : 5051 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5051 = a + b := by
  omega
private theorem exists_5052 (hmod : 5052 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5052 = a + b := by
  omega
private theorem exists_5053 (hmod : 5053 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5053 = a + b := by
  omega
private theorem exists_5054 (_ : 5054 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5054 = a + b :=
  ⟨31, 5023, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5055 (hmod : 5055 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5055 = a + b := by
  omega
private theorem exists_5056 (hmod : 5056 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5056 = a + b := by
  omega
private theorem exists_5057 (hmod : 5057 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5057 = a + b := by
  omega
private theorem exists_5058 (hmod : 5058 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5058 = a + b := by
  omega
private theorem exists_5059 (hmod : 5059 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5059 = a + b := by
  omega
private theorem exists_5060 (_ : 5060 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5060 = a + b :=
  ⟨271, 4789, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5061 (hmod : 5061 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5061 = a + b := by
  omega
private theorem exists_5062 (hmod : 5062 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5062 = a + b := by
  omega
private theorem exists_5063 (hmod : 5063 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5063 = a + b := by
  omega
private theorem exists_5064 (hmod : 5064 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5064 = a + b := by
  omega
private theorem exists_5065 (hmod : 5065 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5065 = a + b := by
  omega
private theorem exists_5066 (_ : 5066 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5066 = a + b :=
  ⟨43, 5023, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5067 (hmod : 5067 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5067 = a + b := by
  omega
private theorem exists_5068 (hmod : 5068 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5068 = a + b := by
  omega
private theorem exists_5069 (hmod : 5069 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5069 = a + b := by
  omega
private theorem exists_5070 (hmod : 5070 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5070 = a + b := by
  omega
private theorem exists_5071 (hmod : 5071 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5071 = a + b := by
  omega
private theorem exists_5072 (_ : 5072 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5072 = a + b :=
  ⟨61, 5011, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5073 (hmod : 5073 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5073 = a + b := by
  omega
private theorem exists_5074 (hmod : 5074 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5074 = a + b := by
  omega
private theorem exists_5075 (hmod : 5075 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5075 = a + b := by
  omega
private theorem exists_5076 (hmod : 5076 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5076 = a + b := by
  omega
private theorem exists_5077 (hmod : 5077 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5077 = a + b := by
  omega
private theorem exists_5078 (_ : 5078 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5078 = a + b :=
  ⟨109, 4969, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5079 (hmod : 5079 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5079 = a + b := by
  omega
private theorem exists_5080 (hmod : 5080 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5080 = a + b := by
  omega
private theorem exists_5081 (hmod : 5081 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5081 = a + b := by
  omega
private theorem exists_5082 (hmod : 5082 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5082 = a + b := by
  omega
private theorem exists_5083 (hmod : 5083 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5083 = a + b := by
  omega
private theorem exists_5084 (_ : 5084 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5084 = a + b :=
  ⟨61, 5023, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5085 (hmod : 5085 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5085 = a + b := by
  omega
private theorem exists_5086 (hmod : 5086 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5086 = a + b := by
  omega
private theorem exists_5087 (hmod : 5087 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5087 = a + b := by
  omega
private theorem exists_5088 (hmod : 5088 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5088 = a + b := by
  omega
private theorem exists_5089 (hmod : 5089 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5089 = a + b := by
  omega
private theorem exists_5090 (_ : 5090 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5090 = a + b :=
  ⟨571, 4519, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5091 (hmod : 5091 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5091 = a + b := by
  omega
private theorem exists_5092 (hmod : 5092 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5092 = a + b := by
  omega
private theorem exists_5093 (hmod : 5093 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5093 = a + b := by
  omega
private theorem exists_5094 (hmod : 5094 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5094 = a + b := by
  omega
private theorem exists_5095 (hmod : 5095 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5095 = a + b := by
  omega
private theorem exists_5096 (_ : 5096 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5096 = a + b :=
  ⟨73, 5023, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5097 (hmod : 5097 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5097 = a + b := by
  omega
private theorem exists_5098 (hmod : 5098 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5098 = a + b := by
  omega
private theorem exists_5099 (hmod : 5099 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5099 = a + b := by
  omega
private theorem exists_5100 (hmod : 5100 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5100 = a + b := by
  omega
private theorem exists_5101 (hmod : 5101 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5101 = a + b := by
  omega
private theorem exists_5102 (_ : 5102 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5102 = a + b :=
  ⟨313, 4789, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5103 (hmod : 5103 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5103 = a + b := by
  omega
private theorem exists_5104 (hmod : 5104 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5104 = a + b := by
  omega
private theorem exists_5105 (hmod : 5105 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5105 = a + b := by
  omega
private theorem exists_5106 (hmod : 5106 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5106 = a + b := by
  omega
private theorem exists_5107 (hmod : 5107 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5107 = a + b := by
  omega
private theorem exists_5108 (_ : 5108 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5108 = a + b :=
  ⟨7, 5101, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5109 (hmod : 5109 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5109 = a + b := by
  omega
private theorem exists_5110 (hmod : 5110 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5110 = a + b := by
  omega
private theorem exists_5111 (hmod : 5111 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5111 = a + b := by
  omega
private theorem exists_5112 (hmod : 5112 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5112 = a + b := by
  omega
private theorem exists_5113 (hmod : 5113 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5113 = a + b := by
  omega
private theorem exists_5114 (_ : 5114 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5114 = a + b :=
  ⟨13, 5101, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5115 (hmod : 5115 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5115 = a + b := by
  omega
private theorem exists_5116 (hmod : 5116 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5116 = a + b := by
  omega
private theorem exists_5117 (hmod : 5117 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5117 = a + b := by
  omega
private theorem exists_5118 (hmod : 5118 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5118 = a + b := by
  omega
private theorem exists_5119 (hmod : 5119 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5119 = a + b := by
  omega
private theorem exists_5120 (_ : 5120 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5120 = a + b :=
  ⟨19, 5101, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5121 (hmod : 5121 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5121 = a + b := by
  omega
private theorem exists_5122 (hmod : 5122 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5122 = a + b := by
  omega
private theorem exists_5123 (hmod : 5123 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5123 = a + b := by
  omega
private theorem exists_5124 (hmod : 5124 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5124 = a + b := by
  omega
private theorem exists_5125 (hmod : 5125 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5125 = a + b := by
  omega
private theorem exists_5126 (_ : 5126 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5126 = a + b :=
  ⟨103, 5023, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5127 (hmod : 5127 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5127 = a + b := by
  omega
private theorem exists_5128 (hmod : 5128 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5128 = a + b := by
  omega
private theorem exists_5129 (hmod : 5129 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5129 = a + b := by
  omega
private theorem exists_5130 (hmod : 5130 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5130 = a + b := by
  omega
private theorem exists_5131 (hmod : 5131 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5131 = a + b := by
  omega
private theorem exists_5132 (_ : 5132 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5132 = a + b :=
  ⟨31, 5101, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5133 (hmod : 5133 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5133 = a + b := by
  omega
private theorem exists_5134 (hmod : 5134 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5134 = a + b := by
  omega
private theorem exists_5135 (hmod : 5135 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5135 = a + b := by
  omega
private theorem exists_5136 (hmod : 5136 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5136 = a + b := by
  omega
private theorem exists_5137 (hmod : 5137 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5137 = a + b := by
  omega
private theorem exists_5138 (_ : 5138 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5138 = a + b :=
  ⟨349, 4789, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5139 (hmod : 5139 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5139 = a + b := by
  omega
private theorem exists_5140 (hmod : 5140 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5140 = a + b := by
  omega
private theorem exists_5141 (hmod : 5141 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5141 = a + b := by
  omega
private theorem exists_5142 (hmod : 5142 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5142 = a + b := by
  omega
private theorem exists_5143 (hmod : 5143 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5143 = a + b := by
  omega
private theorem exists_5144 (_ : 5144 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5144 = a + b :=
  ⟨43, 5101, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5145 (hmod : 5145 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5145 = a + b := by
  omega
private theorem exists_5146 (hmod : 5146 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5146 = a + b := by
  omega
private theorem exists_5147 (hmod : 5147 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5147 = a + b := by
  omega
private theorem exists_5148 (hmod : 5148 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5148 = a + b := by
  omega
private theorem exists_5149 (hmod : 5149 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5149 = a + b := by
  omega
private theorem exists_5150 (_ : 5150 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5150 = a + b :=
  ⟨139, 5011, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5151 (hmod : 5151 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5151 = a + b := by
  omega
private theorem exists_5152 (hmod : 5152 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5152 = a + b := by
  omega
private theorem exists_5153 (hmod : 5153 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5153 = a + b := by
  omega
private theorem exists_5154 (hmod : 5154 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5154 = a + b := by
  omega
private theorem exists_5155 (hmod : 5155 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5155 = a + b := by
  omega
private theorem exists_5156 (_ : 5156 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5156 = a + b :=
  ⟨433, 4723, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5157 (hmod : 5157 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5157 = a + b := by
  omega
private theorem exists_5158 (hmod : 5158 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5158 = a + b := by
  omega
private theorem exists_5159 (hmod : 5159 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5159 = a + b := by
  omega
private theorem exists_5160 (hmod : 5160 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5160 = a + b := by
  omega
private theorem exists_5161 (hmod : 5161 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5161 = a + b := by
  omega
private theorem exists_5162 (_ : 5162 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5162 = a + b :=
  ⟨61, 5101, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5163 (hmod : 5163 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5163 = a + b := by
  omega
private theorem exists_5164 (hmod : 5164 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5164 = a + b := by
  omega
private theorem exists_5165 (hmod : 5165 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5165 = a + b := by
  omega
private theorem exists_5166 (hmod : 5166 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5166 = a + b := by
  omega
private theorem exists_5167 (hmod : 5167 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5167 = a + b := by
  omega
private theorem exists_5168 (_ : 5168 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5168 = a + b :=
  ⟨199, 4969, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5169 (hmod : 5169 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5169 = a + b := by
  omega
private theorem exists_5170 (hmod : 5170 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5170 = a + b := by
  omega
private theorem exists_5171 (hmod : 5171 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5171 = a + b := by
  omega
private theorem exists_5172 (hmod : 5172 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5172 = a + b := by
  omega
private theorem exists_5173 (hmod : 5173 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5173 = a + b := by
  omega
private theorem exists_5174 (_ : 5174 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5174 = a + b :=
  ⟨73, 5101, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5175 (hmod : 5175 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5175 = a + b := by
  omega
private theorem exists_5176 (hmod : 5176 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5176 = a + b := by
  omega
private theorem exists_5177 (hmod : 5177 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5177 = a + b := by
  omega
private theorem exists_5178 (hmod : 5178 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5178 = a + b := by
  omega
private theorem exists_5179 (hmod : 5179 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5179 = a + b := by
  omega
private theorem exists_5180 (_ : 5180 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5180 = a + b :=
  ⟨661, 4519, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5181 (hmod : 5181 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5181 = a + b := by
  omega
private theorem exists_5182 (hmod : 5182 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5182 = a + b := by
  omega
private theorem exists_5183 (hmod : 5183 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5183 = a + b := by
  omega
private theorem exists_5184 (hmod : 5184 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5184 = a + b := by
  omega
private theorem exists_5185 (hmod : 5185 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5185 = a + b := by
  omega
private theorem exists_5186 (_ : 5186 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5186 = a + b :=
  ⟨463, 4723, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5187 (hmod : 5187 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5187 = a + b := by
  omega
private theorem exists_5188 (hmod : 5188 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5188 = a + b := by
  omega
private theorem exists_5189 (hmod : 5189 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5189 = a + b := by
  omega
private theorem exists_5190 (hmod : 5190 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5190 = a + b := by
  omega
private theorem exists_5191 (hmod : 5191 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5191 = a + b := by
  omega
private theorem exists_5192 (_ : 5192 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5192 = a + b :=
  ⟨181, 5011, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5193 (hmod : 5193 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5193 = a + b := by
  omega
private theorem exists_5194 (hmod : 5194 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5194 = a + b := by
  omega
private theorem exists_5195 (hmod : 5195 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5195 = a + b := by
  omega
private theorem exists_5196 (hmod : 5196 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5196 = a + b := by
  omega
private theorem exists_5197 (hmod : 5197 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5197 = a + b := by
  omega
private theorem exists_5198 (_ : 5198 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5198 = a + b :=
  ⟨229, 4969, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5199 (hmod : 5199 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5199 = a + b := by
  omega
private theorem exists_5200 (hmod : 5200 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5200 = a + b := by
  omega
private theorem exists_5201 (hmod : 5201 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5201 = a + b := by
  omega
private theorem exists_5202 (hmod : 5202 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5202 = a + b := by
  omega
private theorem exists_5203 (hmod : 5203 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5203 = a + b := by
  omega
private theorem exists_5204 (_ : 5204 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5204 = a + b :=
  ⟨103, 5101, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5205 (hmod : 5205 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5205 = a + b := by
  omega
private theorem exists_5206 (hmod : 5206 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5206 = a + b := by
  omega
private theorem exists_5207 (hmod : 5207 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5207 = a + b := by
  omega
private theorem exists_5208 (hmod : 5208 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5208 = a + b := by
  omega
private theorem exists_5209 (hmod : 5209 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5209 = a + b := by
  omega
private theorem exists_5210 (_ : 5210 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5210 = a + b :=
  ⟨109, 5101, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5211 (hmod : 5211 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5211 = a + b := by
  omega
private theorem exists_5212 (hmod : 5212 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5212 = a + b := by
  omega
private theorem exists_5213 (hmod : 5213 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5213 = a + b := by
  omega
private theorem exists_5214 (hmod : 5214 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5214 = a + b := by
  omega
private theorem exists_5215 (hmod : 5215 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5215 = a + b := by
  omega
private theorem exists_5216 (_ : 5216 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5216 = a + b :=
  ⟨193, 5023, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5217 (hmod : 5217 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5217 = a + b := by
  omega
private theorem exists_5218 (hmod : 5218 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5218 = a + b := by
  omega
private theorem exists_5219 (hmod : 5219 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5219 = a + b := by
  omega
private theorem exists_5220 (hmod : 5220 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5220 = a + b := by
  omega
private theorem exists_5221 (hmod : 5221 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5221 = a + b := by
  omega
private theorem exists_5222 (_ : 5222 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5222 = a + b :=
  ⟨199, 5023, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5223 (hmod : 5223 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5223 = a + b := by
  omega
private theorem exists_5224 (hmod : 5224 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5224 = a + b := by
  omega
private theorem exists_5225 (hmod : 5225 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5225 = a + b := by
  omega
private theorem exists_5226 (hmod : 5226 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5226 = a + b := by
  omega
private theorem exists_5227 (hmod : 5227 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5227 = a + b := by
  omega
private theorem exists_5228 (_ : 5228 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5228 = a + b :=
  ⟨1669, 3559, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5229 (hmod : 5229 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5229 = a + b := by
  omega
private theorem exists_5230 (hmod : 5230 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5230 = a + b := by
  omega
private theorem exists_5231 (hmod : 5231 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5231 = a + b := by
  omega
private theorem exists_5232 (hmod : 5232 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5232 = a + b := by
  omega
private theorem exists_5233 (hmod : 5233 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5233 = a + b := by
  omega
private theorem exists_5234 (_ : 5234 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5234 = a + b :=
  ⟨433, 4801, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5235 (hmod : 5235 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5235 = a + b := by
  omega
private theorem exists_5236 (hmod : 5236 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5236 = a + b := by
  omega
private theorem exists_5237 (hmod : 5237 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5237 = a + b := by
  omega
private theorem exists_5238 (hmod : 5238 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5238 = a + b := by
  omega
private theorem exists_5239 (hmod : 5239 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5239 = a + b := by
  omega
private theorem exists_5240 (_ : 5240 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5240 = a + b :=
  ⟨7, 5233, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5241 (hmod : 5241 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5241 = a + b := by
  omega
private theorem exists_5242 (hmod : 5242 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5242 = a + b := by
  omega
private theorem exists_5243 (hmod : 5243 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5243 = a + b := by
  omega
private theorem exists_5244 (hmod : 5244 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5244 = a + b := by
  omega
private theorem exists_5245 (hmod : 5245 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5245 = a + b := by
  omega
private theorem exists_5246 (_ : 5246 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5246 = a + b :=
  ⟨13, 5233, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5247 (hmod : 5247 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5247 = a + b := by
  omega
private theorem exists_5248 (hmod : 5248 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5248 = a + b := by
  omega
private theorem exists_5249 (hmod : 5249 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5249 = a + b := by
  omega
private theorem exists_5250 (hmod : 5250 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5250 = a + b := by
  omega
private theorem exists_5251 (hmod : 5251 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5251 = a + b := by
  omega
private theorem exists_5252 (_ : 5252 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5252 = a + b :=
  ⟨19, 5233, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5253 (hmod : 5253 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5253 = a + b := by
  omega
private theorem exists_5254 (hmod : 5254 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5254 = a + b := by
  omega
private theorem exists_5255 (hmod : 5255 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5255 = a + b := by
  omega
private theorem exists_5256 (hmod : 5256 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5256 = a + b := by
  omega
private theorem exists_5257 (hmod : 5257 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5257 = a + b := by
  omega
private theorem exists_5258 (_ : 5258 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5258 = a + b :=
  ⟨619, 4639, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5259 (hmod : 5259 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5259 = a + b := by
  omega
private theorem exists_5260 (hmod : 5260 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5260 = a + b := by
  omega
private theorem exists_5261 (hmod : 5261 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5261 = a + b := by
  omega
private theorem exists_5262 (hmod : 5262 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5262 = a + b := by
  omega
private theorem exists_5263 (hmod : 5263 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5263 = a + b := by
  omega
private theorem exists_5264 (_ : 5264 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5264 = a + b :=
  ⟨31, 5233, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5265 (hmod : 5265 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5265 = a + b := by
  omega
private theorem exists_5266 (hmod : 5266 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5266 = a + b := by
  omega
private theorem exists_5267 (hmod : 5267 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5267 = a + b := by
  omega
private theorem exists_5268 (hmod : 5268 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5268 = a + b := by
  omega
private theorem exists_5269 (hmod : 5269 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5269 = a + b := by
  omega
private theorem exists_5270 (_ : 5270 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5270 = a + b :=
  ⟨619, 4651, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5271 (hmod : 5271 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5271 = a + b := by
  omega
private theorem exists_5272 (hmod : 5272 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5272 = a + b := by
  omega
private theorem exists_5273 (hmod : 5273 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5273 = a + b := by
  omega
private theorem exists_5274 (hmod : 5274 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5274 = a + b := by
  omega
private theorem exists_5275 (hmod : 5275 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5275 = a + b := by
  omega
private theorem exists_5276 (_ : 5276 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5276 = a + b :=
  ⟨43, 5233, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5277 (hmod : 5277 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5277 = a + b := by
  omega
private theorem exists_5278 (hmod : 5278 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5278 = a + b := by
  omega
private theorem exists_5279 (hmod : 5279 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5279 = a + b := by
  omega
private theorem exists_5280 (hmod : 5280 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5280 = a + b := by
  omega
private theorem exists_5281 (hmod : 5281 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5281 = a + b := by
  omega
private theorem exists_5282 (_ : 5282 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5282 = a + b :=
  ⟨181, 5101, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5283 (hmod : 5283 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5283 = a + b := by
  omega
private theorem exists_5284 (hmod : 5284 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5284 = a + b := by
  omega
private theorem exists_5285 (hmod : 5285 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5285 = a + b := by
  omega
private theorem exists_5286 (hmod : 5286 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5286 = a + b := by
  omega
private theorem exists_5287 (hmod : 5287 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5287 = a + b := by
  omega
private theorem exists_5288 (_ : 5288 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5288 = a + b :=
  ⟨7, 5281, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5289 (hmod : 5289 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5289 = a + b := by
  omega
private theorem exists_5290 (hmod : 5290 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5290 = a + b := by
  omega
private theorem exists_5291 (hmod : 5291 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5291 = a + b := by
  omega
private theorem exists_5292 (hmod : 5292 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5292 = a + b := by
  omega
private theorem exists_5293 (hmod : 5293 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5293 = a + b := by
  omega
private theorem exists_5294 (_ : 5294 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5294 = a + b :=
  ⟨13, 5281, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5295 (hmod : 5295 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5295 = a + b := by
  omega
private theorem exists_5296 (hmod : 5296 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5296 = a + b := by
  omega
private theorem exists_5297 (hmod : 5297 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5297 = a + b := by
  omega
private theorem exists_5298 (hmod : 5298 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5298 = a + b := by
  omega
private theorem exists_5299 (hmod : 5299 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5299 = a + b := by
  omega
private theorem exists_5300 (_ : 5300 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5300 = a + b :=
  ⟨19, 5281, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5301 (hmod : 5301 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5301 = a + b := by
  omega
private theorem exists_5302 (hmod : 5302 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5302 = a + b := by
  omega
private theorem exists_5303 (hmod : 5303 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5303 = a + b := by
  omega
private theorem exists_5304 (hmod : 5304 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5304 = a + b := by
  omega
private theorem exists_5305 (hmod : 5305 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5305 = a + b := by
  omega
private theorem exists_5306 (_ : 5306 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5306 = a + b :=
  ⟨73, 5233, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5307 (hmod : 5307 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5307 = a + b := by
  omega
private theorem exists_5308 (hmod : 5308 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5308 = a + b := by
  omega
private theorem exists_5309 (hmod : 5309 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5309 = a + b := by
  omega
private theorem exists_5310 (hmod : 5310 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5310 = a + b := by
  omega
private theorem exists_5311 (hmod : 5311 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5311 = a + b := by
  omega
private theorem exists_5312 (_ : 5312 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5312 = a + b :=
  ⟨31, 5281, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5313 (hmod : 5313 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5313 = a + b := by
  omega
private theorem exists_5314 (hmod : 5314 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5314 = a + b := by
  omega
private theorem exists_5315 (hmod : 5315 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5315 = a + b := by
  omega
private theorem exists_5316 (hmod : 5316 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5316 = a + b := by
  omega
private theorem exists_5317 (hmod : 5317 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5317 = a + b := by
  omega
private theorem exists_5318 (_ : 5318 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5318 = a + b :=
  ⟨349, 4969, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5319 (hmod : 5319 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5319 = a + b := by
  omega
private theorem exists_5320 (hmod : 5320 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5320 = a + b := by
  omega
private theorem exists_5321 (hmod : 5321 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5321 = a + b := by
  omega
private theorem exists_5322 (hmod : 5322 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5322 = a + b := by
  omega
private theorem exists_5323 (hmod : 5323 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5323 = a + b := by
  omega
private theorem exists_5324 (_ : 5324 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5324 = a + b :=
  ⟨43, 5281, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5325 (hmod : 5325 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5325 = a + b := by
  omega
private theorem exists_5326 (hmod : 5326 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5326 = a + b := by
  omega
private theorem exists_5327 (hmod : 5327 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5327 = a + b := by
  omega
private theorem exists_5328 (hmod : 5328 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5328 = a + b := by
  omega
private theorem exists_5329 (hmod : 5329 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5329 = a + b := by
  omega
private theorem exists_5330 (_ : 5330 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5330 = a + b :=
  ⟨229, 5101, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5331 (hmod : 5331 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5331 = a + b := by
  omega
private theorem exists_5332 (hmod : 5332 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5332 = a + b := by
  omega
private theorem exists_5333 (hmod : 5333 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5333 = a + b := by
  omega
private theorem exists_5334 (hmod : 5334 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5334 = a + b := by
  omega
private theorem exists_5335 (hmod : 5335 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5335 = a + b := by
  omega
private theorem exists_5336 (_ : 5336 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5336 = a + b :=
  ⟨103, 5233, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5337 (hmod : 5337 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5337 = a + b := by
  omega
private theorem exists_5338 (hmod : 5338 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5338 = a + b := by
  omega
private theorem exists_5339 (hmod : 5339 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5339 = a + b := by
  omega
private theorem exists_5340 (hmod : 5340 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5340 = a + b := by
  omega
private theorem exists_5341 (hmod : 5341 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5341 = a + b := by
  omega
private theorem exists_5342 (_ : 5342 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5342 = a + b :=
  ⟨61, 5281, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5343 (hmod : 5343 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5343 = a + b := by
  omega
private theorem exists_5344 (hmod : 5344 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5344 = a + b := by
  omega
private theorem exists_5345 (hmod : 5345 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5345 = a + b := by
  omega
private theorem exists_5346 (hmod : 5346 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5346 = a + b := by
  omega
private theorem exists_5347 (hmod : 5347 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5347 = a + b := by
  omega
private theorem exists_5348 (_ : 5348 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5348 = a + b :=
  ⟨829, 4519, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5349 (hmod : 5349 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5349 = a + b := by
  omega
private theorem exists_5350 (hmod : 5350 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5350 = a + b := by
  omega
private theorem exists_5351 (hmod : 5351 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5351 = a + b := by
  omega
private theorem exists_5352 (hmod : 5352 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5352 = a + b := by
  omega
private theorem exists_5353 (hmod : 5353 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5353 = a + b := by
  omega
private theorem exists_5354 (_ : 5354 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5354 = a + b :=
  ⟨73, 5281, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5355 (hmod : 5355 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5355 = a + b := by
  omega
private theorem exists_5356 (hmod : 5356 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5356 = a + b := by
  omega
private theorem exists_5357 (hmod : 5357 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5357 = a + b := by
  omega
private theorem exists_5358 (hmod : 5358 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5358 = a + b := by
  omega
private theorem exists_5359 (hmod : 5359 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5359 = a + b := by
  omega
private theorem exists_5360 (_ : 5360 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5360 = a + b :=
  ⟨349, 5011, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5361 (hmod : 5361 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5361 = a + b := by
  omega
private theorem exists_5362 (hmod : 5362 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5362 = a + b := by
  omega
private theorem exists_5363 (hmod : 5363 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5363 = a + b := by
  omega
private theorem exists_5364 (hmod : 5364 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5364 = a + b := by
  omega
private theorem exists_5365 (hmod : 5365 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5365 = a + b := by
  omega
private theorem exists_5366 (_ : 5366 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5366 = a + b :=
  ⟨433, 4933, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5367 (hmod : 5367 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5367 = a + b := by
  omega
private theorem exists_5368 (hmod : 5368 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5368 = a + b := by
  omega
private theorem exists_5369 (hmod : 5369 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5369 = a + b := by
  omega
private theorem exists_5370 (hmod : 5370 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5370 = a + b := by
  omega
private theorem exists_5371 (hmod : 5371 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5371 = a + b := by
  omega
private theorem exists_5372 (_ : 5372 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5372 = a + b :=
  ⟨139, 5233, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5373 (hmod : 5373 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5373 = a + b := by
  omega
private theorem exists_5374 (hmod : 5374 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5374 = a + b := by
  omega
private theorem exists_5375 (hmod : 5375 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5375 = a + b := by
  omega
private theorem exists_5376 (hmod : 5376 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5376 = a + b := by
  omega
private theorem exists_5377 (hmod : 5377 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5377 = a + b := by
  omega
private theorem exists_5378 (_ : 5378 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5378 = a + b :=
  ⟨829, 4549, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5379 (hmod : 5379 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5379 = a + b := by
  omega
private theorem exists_5380 (hmod : 5380 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5380 = a + b := by
  omega
private theorem exists_5381 (hmod : 5381 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5381 = a + b := by
  omega
private theorem exists_5382 (hmod : 5382 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5382 = a + b := by
  omega
private theorem exists_5383 (hmod : 5383 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5383 = a + b := by
  omega
private theorem exists_5384 (_ : 5384 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5384 = a + b :=
  ⟨103, 5281, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5385 (hmod : 5385 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5385 = a + b := by
  omega
private theorem exists_5386 (hmod : 5386 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5386 = a + b := by
  omega
private theorem exists_5387 (hmod : 5387 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5387 = a + b := by
  omega
private theorem exists_5388 (hmod : 5388 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5388 = a + b := by
  omega
private theorem exists_5389 (hmod : 5389 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5389 = a + b := by
  omega
private theorem exists_5390 (_ : 5390 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5390 = a + b :=
  ⟨109, 5281, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5391 (hmod : 5391 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5391 = a + b := by
  omega
private theorem exists_5392 (hmod : 5392 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5392 = a + b := by
  omega
private theorem exists_5393 (hmod : 5393 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5393 = a + b := by
  omega
private theorem exists_5394 (hmod : 5394 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5394 = a + b := by
  omega
private theorem exists_5395 (hmod : 5395 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5395 = a + b := by
  omega
private theorem exists_5396 (_ : 5396 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5396 = a + b :=
  ⟨463, 4933, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5397 (hmod : 5397 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5397 = a + b := by
  omega
private theorem exists_5398 (hmod : 5398 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5398 = a + b := by
  omega
private theorem exists_5399 (hmod : 5399 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5399 = a + b := by
  omega
private theorem exists_5400 (hmod : 5400 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5400 = a + b := by
  omega
private theorem exists_5401 (hmod : 5401 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5401 = a + b := by
  omega
private theorem exists_5402 (_ : 5402 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5402 = a + b :=
  ⟨433, 4969, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5403 (hmod : 5403 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5403 = a + b := by
  omega
private theorem exists_5404 (hmod : 5404 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5404 = a + b := by
  omega
private theorem exists_5405 (hmod : 5405 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5405 = a + b := by
  omega
private theorem exists_5406 (hmod : 5406 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5406 = a + b := by
  omega
private theorem exists_5407 (hmod : 5407 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5407 = a + b := by
  omega
private theorem exists_5408 (_ : 5408 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5408 = a + b :=
  ⟨619, 4789, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5409 (hmod : 5409 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5409 = a + b := by
  omega
private theorem exists_5410 (hmod : 5410 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5410 = a + b := by
  omega
private theorem exists_5411 (hmod : 5411 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5411 = a + b := by
  omega
private theorem exists_5412 (hmod : 5412 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5412 = a + b := by
  omega
private theorem exists_5413 (hmod : 5413 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5413 = a + b := by
  omega
private theorem exists_5414 (_ : 5414 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5414 = a + b :=
  ⟨181, 5233, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5415 (hmod : 5415 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5415 = a + b := by
  omega
private theorem exists_5416 (hmod : 5416 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5416 = a + b := by
  omega
private theorem exists_5417 (hmod : 5417 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5417 = a + b := by
  omega
private theorem exists_5418 (hmod : 5418 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5418 = a + b := by
  omega
private theorem exists_5419 (hmod : 5419 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5419 = a + b := by
  omega
private theorem exists_5420 (_ : 5420 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5420 = a + b :=
  ⟨139, 5281, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5421 (hmod : 5421 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5421 = a + b := by
  omega
private theorem exists_5422 (hmod : 5422 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5422 = a + b := by
  omega
private theorem exists_5423 (hmod : 5423 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5423 = a + b := by
  omega
private theorem exists_5424 (hmod : 5424 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5424 = a + b := by
  omega
private theorem exists_5425 (hmod : 5425 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5425 = a + b := by
  omega
private theorem exists_5426 (_ : 5426 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5426 = a + b :=
  ⟨7, 5419, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5427 (hmod : 5427 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5427 = a + b := by
  omega
private theorem exists_5428 (hmod : 5428 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5428 = a + b := by
  omega
private theorem exists_5429 (hmod : 5429 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5429 = a + b := by
  omega
private theorem exists_5430 (hmod : 5430 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5430 = a + b := by
  omega
private theorem exists_5431 (hmod : 5431 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5431 = a + b := by
  omega
private theorem exists_5432 (_ : 5432 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5432 = a + b :=
  ⟨13, 5419, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5433 (hmod : 5433 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5433 = a + b := by
  omega
private theorem exists_5434 (hmod : 5434 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5434 = a + b := by
  omega
private theorem exists_5435 (hmod : 5435 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5435 = a + b := by
  omega
private theorem exists_5436 (hmod : 5436 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5436 = a + b := by
  omega
private theorem exists_5437 (hmod : 5437 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5437 = a + b := by
  omega
private theorem exists_5438 (_ : 5438 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5438 = a + b :=
  ⟨19, 5419, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5439 (hmod : 5439 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5439 = a + b := by
  omega
private theorem exists_5440 (hmod : 5440 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5440 = a + b := by
  omega
private theorem exists_5441 (hmod : 5441 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5441 = a + b := by
  omega
private theorem exists_5442 (hmod : 5442 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5442 = a + b := by
  omega
private theorem exists_5443 (hmod : 5443 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5443 = a + b := by
  omega
private theorem exists_5444 (_ : 5444 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5444 = a + b :=
  ⟨421, 5023, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5445 (hmod : 5445 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5445 = a + b := by
  omega
private theorem exists_5446 (hmod : 5446 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5446 = a + b := by
  omega
private theorem exists_5447 (hmod : 5447 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5447 = a + b := by
  omega
private theorem exists_5448 (hmod : 5448 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5448 = a + b := by
  omega
private theorem exists_5449 (hmod : 5449 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5449 = a + b := by
  omega
private theorem exists_5450 (_ : 5450 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5450 = a + b :=
  ⟨7, 5443, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5451 (hmod : 5451 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5451 = a + b := by
  omega
private theorem exists_5452 (hmod : 5452 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5452 = a + b := by
  omega
private theorem exists_5453 (hmod : 5453 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5453 = a + b := by
  omega
private theorem exists_5454 (hmod : 5454 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5454 = a + b := by
  omega
private theorem exists_5455 (hmod : 5455 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5455 = a + b := by
  omega
private theorem exists_5456 (_ : 5456 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5456 = a + b :=
  ⟨13, 5443, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5457 (hmod : 5457 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5457 = a + b := by
  omega
private theorem exists_5458 (hmod : 5458 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5458 = a + b := by
  omega
private theorem exists_5459 (hmod : 5459 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5459 = a + b := by
  omega
private theorem exists_5460 (hmod : 5460 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5460 = a + b := by
  omega
private theorem exists_5461 (hmod : 5461 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5461 = a + b := by
  omega
private theorem exists_5462 (_ : 5462 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5462 = a + b :=
  ⟨19, 5443, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5463 (hmod : 5463 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5463 = a + b := by
  omega
private theorem exists_5464 (hmod : 5464 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5464 = a + b := by
  omega
private theorem exists_5465 (hmod : 5465 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5465 = a + b := by
  omega
private theorem exists_5466 (hmod : 5466 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5466 = a + b := by
  omega
private theorem exists_5467 (hmod : 5467 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5467 = a + b := by
  omega
private theorem exists_5468 (_ : 5468 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5468 = a + b :=
  ⟨829, 4639, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5469 (hmod : 5469 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5469 = a + b := by
  omega
private theorem exists_5470 (hmod : 5470 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5470 = a + b := by
  omega
private theorem exists_5471 (hmod : 5471 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5471 = a + b := by
  omega
private theorem exists_5472 (hmod : 5472 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5472 = a + b := by
  omega
private theorem exists_5473 (hmod : 5473 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5473 = a + b := by
  omega
private theorem exists_5474 (_ : 5474 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5474 = a + b :=
  ⟨31, 5443, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5475 (hmod : 5475 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5475 = a + b := by
  omega
private theorem exists_5476 (hmod : 5476 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5476 = a + b := by
  omega
private theorem exists_5477 (hmod : 5477 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5477 = a + b := by
  omega
private theorem exists_5478 (hmod : 5478 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5478 = a + b := by
  omega
private theorem exists_5479 (hmod : 5479 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5479 = a + b := by
  omega
private theorem exists_5480 (_ : 5480 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5480 = a + b :=
  ⟨61, 5419, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5481 (hmod : 5481 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5481 = a + b := by
  omega
private theorem exists_5482 (hmod : 5482 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5482 = a + b := by
  omega
private theorem exists_5483 (hmod : 5483 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5483 = a + b := by
  omega
private theorem exists_5484 (hmod : 5484 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5484 = a + b := by
  omega
private theorem exists_5485 (hmod : 5485 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5485 = a + b := by
  omega
private theorem exists_5486 (_ : 5486 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5486 = a + b :=
  ⟨7, 5479, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5487 (hmod : 5487 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5487 = a + b := by
  omega
private theorem exists_5488 (hmod : 5488 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5488 = a + b := by
  omega
private theorem exists_5489 (hmod : 5489 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5489 = a + b := by
  omega
private theorem exists_5490 (hmod : 5490 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5490 = a + b := by
  omega
private theorem exists_5491 (hmod : 5491 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5491 = a + b := by
  omega
private theorem exists_5492 (_ : 5492 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5492 = a + b :=
  ⟨13, 5479, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5493 (hmod : 5493 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5493 = a + b := by
  omega
private theorem exists_5494 (hmod : 5494 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5494 = a + b := by
  omega
private theorem exists_5495 (hmod : 5495 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5495 = a + b := by
  omega
private theorem exists_5496 (hmod : 5496 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5496 = a + b := by
  omega
private theorem exists_5497 (hmod : 5497 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5497 = a + b := by
  omega
private theorem exists_5498 (_ : 5498 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5498 = a + b :=
  ⟨19, 5479, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5499 (hmod : 5499 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5499 = a + b := by
  omega
private theorem exists_5500 (hmod : 5500 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5500 = a + b := by
  omega
private theorem exists_5501 (hmod : 5501 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5501 = a + b := by
  omega
private theorem exists_5502 (hmod : 5502 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5502 = a + b := by
  omega
private theorem exists_5503 (hmod : 5503 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5503 = a + b := by
  omega
private theorem exists_5504 (_ : 5504 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5504 = a + b :=
  ⟨61, 5443, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5505 (hmod : 5505 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5505 = a + b := by
  omega
private theorem exists_5506 (hmod : 5506 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5506 = a + b := by
  omega
private theorem exists_5507 (hmod : 5507 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5507 = a + b := by
  omega
private theorem exists_5508 (hmod : 5508 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5508 = a + b := by
  omega
private theorem exists_5509 (hmod : 5509 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5509 = a + b := by
  omega
private theorem exists_5510 (_ : 5510 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5510 = a + b :=
  ⟨7, 5503, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5511 (hmod : 5511 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5511 = a + b := by
  omega
private theorem exists_5512 (hmod : 5512 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5512 = a + b := by
  omega
private theorem exists_5513 (hmod : 5513 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5513 = a + b := by
  omega
private theorem exists_5514 (hmod : 5514 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5514 = a + b := by
  omega
private theorem exists_5515 (hmod : 5515 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5515 = a + b := by
  omega
private theorem exists_5516 (_ : 5516 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5516 = a + b :=
  ⟨13, 5503, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5517 (hmod : 5517 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5517 = a + b := by
  omega
private theorem exists_5518 (hmod : 5518 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5518 = a + b := by
  omega
private theorem exists_5519 (hmod : 5519 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5519 = a + b := by
  omega
private theorem exists_5520 (hmod : 5520 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5520 = a + b := by
  omega
private theorem exists_5521 (hmod : 5521 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5521 = a + b := by
  omega
private theorem exists_5522 (_ : 5522 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5522 = a + b :=
  ⟨19, 5503, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5523 (hmod : 5523 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5523 = a + b := by
  omega
private theorem exists_5524 (hmod : 5524 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5524 = a + b := by
  omega
private theorem exists_5525 (hmod : 5525 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5525 = a + b := by
  omega
private theorem exists_5526 (hmod : 5526 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5526 = a + b := by
  omega
private theorem exists_5527 (hmod : 5527 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5527 = a + b := by
  omega
private theorem exists_5528 (_ : 5528 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5528 = a + b :=
  ⟨7, 5521, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5529 (hmod : 5529 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5529 = a + b := by
  omega
private theorem exists_5530 (hmod : 5530 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5530 = a + b := by
  omega
private theorem exists_5531 (hmod : 5531 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5531 = a + b := by
  omega
private theorem exists_5532 (hmod : 5532 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5532 = a + b := by
  omega
private theorem exists_5533 (hmod : 5533 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5533 = a + b := by
  omega
private theorem exists_5534 (_ : 5534 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5534 = a + b :=
  ⟨13, 5521, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5535 (hmod : 5535 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5535 = a + b := by
  omega
private theorem exists_5536 (hmod : 5536 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5536 = a + b := by
  omega
private theorem exists_5537 (hmod : 5537 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5537 = a + b := by
  omega
private theorem exists_5538 (hmod : 5538 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5538 = a + b := by
  omega
private theorem exists_5539 (hmod : 5539 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5539 = a + b := by
  omega
private theorem exists_5540 (_ : 5540 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5540 = a + b :=
  ⟨19, 5521, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5541 (hmod : 5541 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5541 = a + b := by
  omega
private theorem exists_5542 (hmod : 5542 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5542 = a + b := by
  omega
private theorem exists_5543 (hmod : 5543 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5543 = a + b := by
  omega
private theorem exists_5544 (hmod : 5544 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5544 = a + b := by
  omega
private theorem exists_5545 (hmod : 5545 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5545 = a + b := by
  omega
private theorem exists_5546 (_ : 5546 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5546 = a + b :=
  ⟨43, 5503, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5547 (hmod : 5547 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5547 = a + b := by
  omega
private theorem exists_5548 (hmod : 5548 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5548 = a + b := by
  omega
private theorem exists_5549 (hmod : 5549 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5549 = a + b := by
  omega
private theorem exists_5550 (hmod : 5550 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5550 = a + b := by
  omega
private theorem exists_5551 (hmod : 5551 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5551 = a + b := by
  omega
private theorem exists_5552 (_ : 5552 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5552 = a + b :=
  ⟨31, 5521, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5553 (hmod : 5553 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5553 = a + b := by
  omega
private theorem exists_5554 (hmod : 5554 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5554 = a + b := by
  omega
private theorem exists_5555 (hmod : 5555 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5555 = a + b := by
  omega
private theorem exists_5556 (hmod : 5556 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5556 = a + b := by
  omega
private theorem exists_5557 (hmod : 5557 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5557 = a + b := by
  omega
private theorem exists_5558 (_ : 5558 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5558 = a + b :=
  ⟨139, 5419, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5559 (hmod : 5559 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5559 = a + b := by
  omega
private theorem exists_5560 (hmod : 5560 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5560 = a + b := by
  omega
private theorem exists_5561 (hmod : 5561 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5561 = a + b := by
  omega
private theorem exists_5562 (hmod : 5562 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5562 = a + b := by
  omega
private theorem exists_5563 (hmod : 5563 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5563 = a + b := by
  omega
private theorem exists_5564 (_ : 5564 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5564 = a + b :=
  ⟨43, 5521, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5565 (hmod : 5565 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5565 = a + b := by
  omega
private theorem exists_5566 (hmod : 5566 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5566 = a + b := by
  omega
private theorem exists_5567 (hmod : 5567 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5567 = a + b := by
  omega
private theorem exists_5568 (hmod : 5568 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5568 = a + b := by
  omega
private theorem exists_5569 (hmod : 5569 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5569 = a + b := by
  omega
private theorem exists_5570 (_ : 5570 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5570 = a + b :=
  ⟨151, 5419, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5571 (hmod : 5571 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5571 = a + b := by
  omega
private theorem exists_5572 (hmod : 5572 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5572 = a + b := by
  omega
private theorem exists_5573 (hmod : 5573 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5573 = a + b := by
  omega
private theorem exists_5574 (hmod : 5574 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5574 = a + b := by
  omega
private theorem exists_5575 (hmod : 5575 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5575 = a + b := by
  omega
private theorem exists_5576 (_ : 5576 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5576 = a + b :=
  ⟨73, 5503, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5577 (hmod : 5577 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5577 = a + b := by
  omega
private theorem exists_5578 (hmod : 5578 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5578 = a + b := by
  omega
private theorem exists_5579 (hmod : 5579 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5579 = a + b := by
  omega
private theorem exists_5580 (hmod : 5580 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5580 = a + b := by
  omega
private theorem exists_5581 (hmod : 5581 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5581 = a + b := by
  omega
private theorem exists_5582 (_ : 5582 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5582 = a + b :=
  ⟨61, 5521, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5583 (hmod : 5583 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5583 = a + b := by
  omega
private theorem exists_5584 (hmod : 5584 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5584 = a + b := by
  omega
private theorem exists_5585 (hmod : 5585 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5585 = a + b := by
  omega
private theorem exists_5586 (hmod : 5586 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5586 = a + b := by
  omega
private theorem exists_5587 (hmod : 5587 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5587 = a + b := by
  omega
private theorem exists_5588 (_ : 5588 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5588 = a + b :=
  ⟨109, 5479, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5589 (hmod : 5589 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5589 = a + b := by
  omega
private theorem exists_5590 (hmod : 5590 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5590 = a + b := by
  omega
private theorem exists_5591 (hmod : 5591 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5591 = a + b := by
  omega
private theorem exists_5592 (hmod : 5592 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5592 = a + b := by
  omega
private theorem exists_5593 (hmod : 5593 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5593 = a + b := by
  omega
private theorem exists_5594 (_ : 5594 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5594 = a + b :=
  ⟨73, 5521, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5595 (hmod : 5595 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5595 = a + b := by
  omega
private theorem exists_5596 (hmod : 5596 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5596 = a + b := by
  omega
private theorem exists_5597 (hmod : 5597 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5597 = a + b := by
  omega
private theorem exists_5598 (hmod : 5598 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5598 = a + b := by
  omega
private theorem exists_5599 (hmod : 5599 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5599 = a + b := by
  omega
private theorem exists_5600 (_ : 5600 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5600 = a + b :=
  ⟨181, 5419, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5601 (hmod : 5601 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5601 = a + b := by
  omega
private theorem exists_5602 (hmod : 5602 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5602 = a + b := by
  omega
private theorem exists_5603 (hmod : 5603 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5603 = a + b := by
  omega
private theorem exists_5604 (hmod : 5604 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5604 = a + b := by
  omega
private theorem exists_5605 (hmod : 5605 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5605 = a + b := by
  omega
private theorem exists_5606 (_ : 5606 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5606 = a + b :=
  ⟨103, 5503, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5607 (hmod : 5607 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5607 = a + b := by
  omega
private theorem exists_5608 (hmod : 5608 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5608 = a + b := by
  omega
private theorem exists_5609 (hmod : 5609 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5609 = a + b := by
  omega
private theorem exists_5610 (hmod : 5610 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5610 = a + b := by
  omega
private theorem exists_5611 (hmod : 5611 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5611 = a + b := by
  omega
private theorem exists_5612 (_ : 5612 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5612 = a + b :=
  ⟨109, 5503, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5613 (hmod : 5613 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5613 = a + b := by
  omega
private theorem exists_5614 (hmod : 5614 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5614 = a + b := by
  omega
private theorem exists_5615 (hmod : 5615 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5615 = a + b := by
  omega
private theorem exists_5616 (hmod : 5616 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5616 = a + b := by
  omega
private theorem exists_5617 (hmod : 5617 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5617 = a + b := by
  omega
private theorem exists_5618 (_ : 5618 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5618 = a + b :=
  ⟨139, 5479, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5619 (hmod : 5619 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5619 = a + b := by
  omega
private theorem exists_5620 (hmod : 5620 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5620 = a + b := by
  omega
private theorem exists_5621 (hmod : 5621 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5621 = a + b := by
  omega
private theorem exists_5622 (hmod : 5622 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5622 = a + b := by
  omega
private theorem exists_5623 (hmod : 5623 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5623 = a + b := by
  omega
private theorem exists_5624 (_ : 5624 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5624 = a + b :=
  ⟨103, 5521, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5625 (hmod : 5625 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5625 = a + b := by
  omega
private theorem exists_5626 (hmod : 5626 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5626 = a + b := by
  omega
private theorem exists_5627 (hmod : 5627 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5627 = a + b := by
  omega
private theorem exists_5628 (hmod : 5628 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5628 = a + b := by
  omega
private theorem exists_5629 (hmod : 5629 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5629 = a + b := by
  omega
private theorem exists_5630 (_ : 5630 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5630 = a + b :=
  ⟨109, 5521, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5631 (hmod : 5631 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5631 = a + b := by
  omega
private theorem exists_5632 (hmod : 5632 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5632 = a + b := by
  omega
private theorem exists_5633 (hmod : 5633 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5633 = a + b := by
  omega
private theorem exists_5634 (hmod : 5634 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5634 = a + b := by
  omega
private theorem exists_5635 (hmod : 5635 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5635 = a + b := by
  omega
private theorem exists_5636 (_ : 5636 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5636 = a + b :=
  ⟨193, 5443, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5637 (hmod : 5637 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5637 = a + b := by
  omega
private theorem exists_5638 (hmod : 5638 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5638 = a + b := by
  omega
private theorem exists_5639 (hmod : 5639 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5639 = a + b := by
  omega
private theorem exists_5640 (hmod : 5640 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5640 = a + b := by
  omega
private theorem exists_5641 (hmod : 5641 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5641 = a + b := by
  omega
private theorem exists_5642 (_ : 5642 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5642 = a + b :=
  ⟨139, 5503, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5643 (hmod : 5643 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5643 = a + b := by
  omega
private theorem exists_5644 (hmod : 5644 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5644 = a + b := by
  omega
private theorem exists_5645 (hmod : 5645 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5645 = a + b := by
  omega
private theorem exists_5646 (hmod : 5646 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5646 = a + b := by
  omega
private theorem exists_5647 (hmod : 5647 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5647 = a + b := by
  omega
private theorem exists_5648 (_ : 5648 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5648 = a + b :=
  ⟨7, 5641, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5649 (hmod : 5649 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5649 = a + b := by
  omega
private theorem exists_5650 (hmod : 5650 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5650 = a + b := by
  omega
private theorem exists_5651 (hmod : 5651 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5651 = a + b := by
  omega
private theorem exists_5652 (hmod : 5652 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5652 = a + b := by
  omega
private theorem exists_5653 (hmod : 5653 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5653 = a + b := by
  omega
private theorem exists_5654 (_ : 5654 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5654 = a + b :=
  ⟨13, 5641, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5655 (hmod : 5655 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5655 = a + b := by
  omega
private theorem exists_5656 (hmod : 5656 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5656 = a + b := by
  omega
private theorem exists_5657 (hmod : 5657 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5657 = a + b := by
  omega
private theorem exists_5658 (hmod : 5658 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5658 = a + b := by
  omega
private theorem exists_5659 (hmod : 5659 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5659 = a + b := by
  omega
private theorem exists_5660 (_ : 5660 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5660 = a + b :=
  ⟨7, 5653, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5661 (hmod : 5661 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5661 = a + b := by
  omega
private theorem exists_5662 (hmod : 5662 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5662 = a + b := by
  omega
private theorem exists_5663 (hmod : 5663 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5663 = a + b := by
  omega
private theorem exists_5664 (hmod : 5664 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5664 = a + b := by
  omega
private theorem exists_5665 (hmod : 5665 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5665 = a + b := by
  omega
private theorem exists_5666 (_ : 5666 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5666 = a + b :=
  ⟨7, 5659, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5667 (hmod : 5667 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5667 = a + b := by
  omega
private theorem exists_5668 (hmod : 5668 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5668 = a + b := by
  omega
private theorem exists_5669 (hmod : 5669 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5669 = a + b := by
  omega
private theorem exists_5670 (hmod : 5670 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5670 = a + b := by
  omega
private theorem exists_5671 (hmod : 5671 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5671 = a + b := by
  omega
private theorem exists_5672 (_ : 5672 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5672 = a + b :=
  ⟨13, 5659, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5673 (hmod : 5673 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5673 = a + b := by
  omega
private theorem exists_5674 (hmod : 5674 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5674 = a + b := by
  omega
private theorem exists_5675 (hmod : 5675 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5675 = a + b := by
  omega
private theorem exists_5676 (hmod : 5676 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5676 = a + b := by
  omega
private theorem exists_5677 (hmod : 5677 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5677 = a + b := by
  omega
private theorem exists_5678 (_ : 5678 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5678 = a + b :=
  ⟨19, 5659, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5679 (hmod : 5679 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5679 = a + b := by
  omega
private theorem exists_5680 (hmod : 5680 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5680 = a + b := by
  omega
private theorem exists_5681 (hmod : 5681 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5681 = a + b := by
  omega
private theorem exists_5682 (hmod : 5682 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5682 = a + b := by
  omega
private theorem exists_5683 (hmod : 5683 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5683 = a + b := by
  omega
private theorem exists_5684 (_ : 5684 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5684 = a + b :=
  ⟨31, 5653, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5685 (hmod : 5685 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5685 = a + b := by
  omega
private theorem exists_5686 (hmod : 5686 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5686 = a + b := by
  omega
private theorem exists_5687 (hmod : 5687 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5687 = a + b := by
  omega
private theorem exists_5688 (hmod : 5688 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5688 = a + b := by
  omega
private theorem exists_5689 (hmod : 5689 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5689 = a + b := by
  omega
private theorem exists_5690 (_ : 5690 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5690 = a + b :=
  ⟨31, 5659, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5691 (hmod : 5691 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5691 = a + b := by
  omega
private theorem exists_5692 (hmod : 5692 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5692 = a + b := by
  omega
private theorem exists_5693 (hmod : 5693 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5693 = a + b := by
  omega
private theorem exists_5694 (hmod : 5694 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5694 = a + b := by
  omega
private theorem exists_5695 (hmod : 5695 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5695 = a + b := by
  omega
private theorem exists_5696 (_ : 5696 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5696 = a + b :=
  ⟨43, 5653, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5697 (hmod : 5697 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5697 = a + b := by
  omega
private theorem exists_5698 (hmod : 5698 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5698 = a + b := by
  omega
private theorem exists_5699 (hmod : 5699 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5699 = a + b := by
  omega
private theorem exists_5700 (hmod : 5700 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5700 = a + b := by
  omega
private theorem exists_5701 (hmod : 5701 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5701 = a + b := by
  omega
private theorem exists_5702 (_ : 5702 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5702 = a + b :=
  ⟨43, 5659, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5703 (hmod : 5703 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5703 = a + b := by
  omega
private theorem exists_5704 (hmod : 5704 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5704 = a + b := by
  omega
private theorem exists_5705 (hmod : 5705 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5705 = a + b := by
  omega
private theorem exists_5706 (hmod : 5706 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5706 = a + b := by
  omega
private theorem exists_5707 (hmod : 5707 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5707 = a + b := by
  omega
private theorem exists_5708 (_ : 5708 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5708 = a + b :=
  ⟨229, 5479, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5709 (hmod : 5709 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5709 = a + b := by
  omega
private theorem exists_5710 (hmod : 5710 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5710 = a + b := by
  omega
private theorem exists_5711 (hmod : 5711 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5711 = a + b := by
  omega
private theorem exists_5712 (hmod : 5712 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5712 = a + b := by
  omega
private theorem exists_5713 (hmod : 5713 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5713 = a + b := by
  omega
private theorem exists_5714 (_ : 5714 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5714 = a + b :=
  ⟨61, 5653, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5715 (hmod : 5715 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5715 = a + b := by
  omega
private theorem exists_5716 (hmod : 5716 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5716 = a + b := by
  omega
private theorem exists_5717 (hmod : 5717 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5717 = a + b := by
  omega
private theorem exists_5718 (hmod : 5718 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5718 = a + b := by
  omega
private theorem exists_5719 (hmod : 5719 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5719 = a + b := by
  omega
private theorem exists_5720 (_ : 5720 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5720 = a + b :=
  ⟨61, 5659, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5721 (hmod : 5721 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5721 = a + b := by
  omega
private theorem exists_5722 (hmod : 5722 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5722 = a + b := by
  omega
private theorem exists_5723 (hmod : 5723 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5723 = a + b := by
  omega
private theorem exists_5724 (hmod : 5724 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5724 = a + b := by
  omega
private theorem exists_5725 (hmod : 5725 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5725 = a + b := by
  omega
private theorem exists_5726 (_ : 5726 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5726 = a + b :=
  ⟨73, 5653, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5727 (hmod : 5727 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5727 = a + b := by
  omega
private theorem exists_5728 (hmod : 5728 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5728 = a + b := by
  omega
private theorem exists_5729 (hmod : 5729 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5729 = a + b := by
  omega
private theorem exists_5730 (hmod : 5730 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5730 = a + b := by
  omega
private theorem exists_5731 (hmod : 5731 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5731 = a + b := by
  omega
private theorem exists_5732 (_ : 5732 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5732 = a + b :=
  ⟨73, 5659, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5733 (hmod : 5733 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5733 = a + b := by
  omega
private theorem exists_5734 (hmod : 5734 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5734 = a + b := by
  omega
private theorem exists_5735 (hmod : 5735 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5735 = a + b := by
  omega
private theorem exists_5736 (hmod : 5736 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5736 = a + b := by
  omega
private theorem exists_5737 (hmod : 5737 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5737 = a + b := by
  omega
private theorem exists_5738 (_ : 5738 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5738 = a + b :=
  ⟨1609, 4129, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5739 (hmod : 5739 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5739 = a + b := by
  omega
private theorem exists_5740 (hmod : 5740 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5740 = a + b := by
  omega
private theorem exists_5741 (hmod : 5741 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5741 = a + b := by
  omega
private theorem exists_5742 (hmod : 5742 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5742 = a + b := by
  omega
private theorem exists_5743 (hmod : 5743 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5743 = a + b := by
  omega
private theorem exists_5744 (_ : 5744 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5744 = a + b :=
  ⟨103, 5641, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5745 (hmod : 5745 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5745 = a + b := by
  omega
private theorem exists_5746 (hmod : 5746 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5746 = a + b := by
  omega
private theorem exists_5747 (hmod : 5747 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5747 = a + b := by
  omega
private theorem exists_5748 (hmod : 5748 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5748 = a + b := by
  omega
private theorem exists_5749 (hmod : 5749 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5749 = a + b := by
  omega
private theorem exists_5750 (_ : 5750 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5750 = a + b :=
  ⟨7, 5743, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5751 (hmod : 5751 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5751 = a + b := by
  omega
private theorem exists_5752 (hmod : 5752 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5752 = a + b := by
  omega
private theorem exists_5753 (hmod : 5753 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5753 = a + b := by
  omega
private theorem exists_5754 (hmod : 5754 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5754 = a + b := by
  omega
private theorem exists_5755 (hmod : 5755 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5755 = a + b := by
  omega
private theorem exists_5756 (_ : 5756 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5756 = a + b :=
  ⟨13, 5743, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5757 (hmod : 5757 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5757 = a + b := by
  omega
private theorem exists_5758 (hmod : 5758 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5758 = a + b := by
  omega
private theorem exists_5759 (hmod : 5759 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5759 = a + b := by
  omega
private theorem exists_5760 (hmod : 5760 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5760 = a + b := by
  omega
private theorem exists_5761 (hmod : 5761 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5761 = a + b := by
  omega
private theorem exists_5762 (_ : 5762 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5762 = a + b :=
  ⟨19, 5743, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5763 (hmod : 5763 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5763 = a + b := by
  omega
private theorem exists_5764 (hmod : 5764 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5764 = a + b := by
  omega
private theorem exists_5765 (hmod : 5765 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5765 = a + b := by
  omega
private theorem exists_5766 (hmod : 5766 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5766 = a + b := by
  omega
private theorem exists_5767 (hmod : 5767 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5767 = a + b := by
  omega
private theorem exists_5768 (_ : 5768 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5768 = a + b :=
  ⟨109, 5659, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5769 (hmod : 5769 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5769 = a + b := by
  omega
private theorem exists_5770 (hmod : 5770 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5770 = a + b := by
  omega
private theorem exists_5771 (hmod : 5771 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5771 = a + b := by
  omega
private theorem exists_5772 (hmod : 5772 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5772 = a + b := by
  omega
private theorem exists_5773 (hmod : 5773 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5773 = a + b := by
  omega
private theorem exists_5774 (_ : 5774 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5774 = a + b :=
  ⟨31, 5743, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5775 (hmod : 5775 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5775 = a + b := by
  omega
private theorem exists_5776 (hmod : 5776 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5776 = a + b := by
  omega
private theorem exists_5777 (hmod : 5777 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5777 = a + b := by
  omega
private theorem exists_5778 (hmod : 5778 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5778 = a + b := by
  omega
private theorem exists_5779 (hmod : 5779 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5779 = a + b := by
  omega
private theorem exists_5780 (_ : 5780 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5780 = a + b :=
  ⟨139, 5641, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5781 (hmod : 5781 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5781 = a + b := by
  omega
private theorem exists_5782 (hmod : 5782 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5782 = a + b := by
  omega
private theorem exists_5783 (hmod : 5783 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5783 = a + b := by
  omega
private theorem exists_5784 (hmod : 5784 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5784 = a + b := by
  omega
private theorem exists_5785 (hmod : 5785 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5785 = a + b := by
  omega
private theorem exists_5786 (_ : 5786 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5786 = a + b :=
  ⟨43, 5743, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5787 (hmod : 5787 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5787 = a + b := by
  omega
private theorem exists_5788 (hmod : 5788 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5788 = a + b := by
  omega
private theorem exists_5789 (hmod : 5789 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5789 = a + b := by
  omega
private theorem exists_5790 (hmod : 5790 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5790 = a + b := by
  omega
private theorem exists_5791 (hmod : 5791 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5791 = a + b := by
  omega
private theorem exists_5792 (_ : 5792 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5792 = a + b :=
  ⟨139, 5653, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5793 (hmod : 5793 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5793 = a + b := by
  omega
private theorem exists_5794 (hmod : 5794 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5794 = a + b := by
  omega
private theorem exists_5795 (hmod : 5795 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5795 = a + b := by
  omega
private theorem exists_5796 (hmod : 5796 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5796 = a + b := by
  omega
private theorem exists_5797 (hmod : 5797 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5797 = a + b := by
  omega
private theorem exists_5798 (_ : 5798 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5798 = a + b :=
  ⟨139, 5659, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5799 (hmod : 5799 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5799 = a + b := by
  omega
private theorem exists_5800 (hmod : 5800 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5800 = a + b := by
  omega
private theorem exists_5801 (hmod : 5801 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5801 = a + b := by
  omega
private theorem exists_5802 (hmod : 5802 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5802 = a + b := by
  omega
private theorem exists_5803 (hmod : 5803 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5803 = a + b := by
  omega
private theorem exists_5804 (_ : 5804 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5804 = a + b :=
  ⟨61, 5743, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5805 (hmod : 5805 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5805 = a + b := by
  omega
private theorem exists_5806 (hmod : 5806 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5806 = a + b := by
  omega
private theorem exists_5807 (hmod : 5807 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5807 = a + b := by
  omega
private theorem exists_5808 (hmod : 5808 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5808 = a + b := by
  omega
private theorem exists_5809 (hmod : 5809 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5809 = a + b := by
  omega
private theorem exists_5810 (_ : 5810 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5810 = a + b :=
  ⟨151, 5659, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5811 (hmod : 5811 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5811 = a + b := by
  omega
private theorem exists_5812 (hmod : 5812 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5812 = a + b := by
  omega
private theorem exists_5813 (hmod : 5813 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5813 = a + b := by
  omega
private theorem exists_5814 (hmod : 5814 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5814 = a + b := by
  omega
private theorem exists_5815 (hmod : 5815 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5815 = a + b := by
  omega
private theorem exists_5816 (_ : 5816 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5816 = a + b :=
  ⟨73, 5743, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5817 (hmod : 5817 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5817 = a + b := by
  omega
private theorem exists_5818 (hmod : 5818 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5818 = a + b := by
  omega
private theorem exists_5819 (hmod : 5819 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5819 = a + b := by
  omega
private theorem exists_5820 (hmod : 5820 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5820 = a + b := by
  omega
private theorem exists_5821 (hmod : 5821 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5821 = a + b := by
  omega
private theorem exists_5822 (_ : 5822 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5822 = a + b :=
  ⟨181, 5641, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5823 (hmod : 5823 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5823 = a + b := by
  omega
private theorem exists_5824 (hmod : 5824 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5824 = a + b := by
  omega
private theorem exists_5825 (hmod : 5825 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5825 = a + b := by
  omega
private theorem exists_5826 (hmod : 5826 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5826 = a + b := by
  omega
private theorem exists_5827 (hmod : 5827 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5827 = a + b := by
  omega
private theorem exists_5828 (_ : 5828 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5828 = a + b :=
  ⟨349, 5479, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5829 (hmod : 5829 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5829 = a + b := by
  omega
private theorem exists_5830 (hmod : 5830 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5830 = a + b := by
  omega
private theorem exists_5831 (hmod : 5831 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5831 = a + b := by
  omega
private theorem exists_5832 (hmod : 5832 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5832 = a + b := by
  omega
private theorem exists_5833 (hmod : 5833 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5833 = a + b := by
  omega
private theorem exists_5834 (_ : 5834 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5834 = a + b :=
  ⟨181, 5653, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5835 (hmod : 5835 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5835 = a + b := by
  omega
private theorem exists_5836 (hmod : 5836 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5836 = a + b := by
  omega
private theorem exists_5837 (hmod : 5837 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5837 = a + b := by
  omega
private theorem exists_5838 (hmod : 5838 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5838 = a + b := by
  omega
private theorem exists_5839 (hmod : 5839 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5839 = a + b := by
  omega
private theorem exists_5840 (_ : 5840 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5840 = a + b :=
  ⟨181, 5659, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5841 (hmod : 5841 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5841 = a + b := by
  omega
private theorem exists_5842 (hmod : 5842 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5842 = a + b := by
  omega
private theorem exists_5843 (hmod : 5843 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5843 = a + b := by
  omega
private theorem exists_5844 (hmod : 5844 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5844 = a + b := by
  omega
private theorem exists_5845 (hmod : 5845 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5845 = a + b := by
  omega
private theorem exists_5846 (_ : 5846 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5846 = a + b :=
  ⟨103, 5743, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5847 (hmod : 5847 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5847 = a + b := by
  omega
private theorem exists_5848 (hmod : 5848 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5848 = a + b := by
  omega
private theorem exists_5849 (hmod : 5849 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5849 = a + b := by
  omega
private theorem exists_5850 (hmod : 5850 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5850 = a + b := by
  omega
private theorem exists_5851 (hmod : 5851 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5851 = a + b := by
  omega
private theorem exists_5852 (_ : 5852 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5852 = a + b :=
  ⟨109, 5743, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5853 (hmod : 5853 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5853 = a + b := by
  omega
private theorem exists_5854 (hmod : 5854 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5854 = a + b := by
  omega
private theorem exists_5855 (hmod : 5855 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5855 = a + b := by
  omega
private theorem exists_5856 (hmod : 5856 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5856 = a + b := by
  omega
private theorem exists_5857 (hmod : 5857 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5857 = a + b := by
  omega
private theorem exists_5858 (_ : 5858 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5858 = a + b :=
  ⟨7, 5851, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5859 (hmod : 5859 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5859 = a + b := by
  omega
private theorem exists_5860 (hmod : 5860 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5860 = a + b := by
  omega
private theorem exists_5861 (hmod : 5861 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5861 = a + b := by
  omega
private theorem exists_5862 (hmod : 5862 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5862 = a + b := by
  omega
private theorem exists_5863 (hmod : 5863 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5863 = a + b := by
  omega
private theorem exists_5864 (_ : 5864 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5864 = a + b :=
  ⟨13, 5851, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5865 (hmod : 5865 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5865 = a + b := by
  omega
private theorem exists_5866 (hmod : 5866 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5866 = a + b := by
  omega
private theorem exists_5867 (hmod : 5867 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5867 = a + b := by
  omega
private theorem exists_5868 (hmod : 5868 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5868 = a + b := by
  omega
private theorem exists_5869 (hmod : 5869 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5869 = a + b := by
  omega
private theorem exists_5870 (_ : 5870 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5870 = a + b :=
  ⟨19, 5851, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5871 (hmod : 5871 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5871 = a + b := by
  omega
private theorem exists_5872 (hmod : 5872 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5872 = a + b := by
  omega
private theorem exists_5873 (hmod : 5873 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5873 = a + b := by
  omega
private theorem exists_5874 (hmod : 5874 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5874 = a + b := by
  omega
private theorem exists_5875 (hmod : 5875 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5875 = a + b := by
  omega
private theorem exists_5876 (_ : 5876 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5876 = a + b :=
  ⟨7, 5869, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5877 (hmod : 5877 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5877 = a + b := by
  omega
private theorem exists_5878 (hmod : 5878 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5878 = a + b := by
  omega
private theorem exists_5879 (hmod : 5879 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5879 = a + b := by
  omega
private theorem exists_5880 (hmod : 5880 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5880 = a + b := by
  omega
private theorem exists_5881 (hmod : 5881 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5881 = a + b := by
  omega
private theorem exists_5882 (_ : 5882 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5882 = a + b :=
  ⟨13, 5869, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5883 (hmod : 5883 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5883 = a + b := by
  omega
private theorem exists_5884 (hmod : 5884 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5884 = a + b := by
  omega
private theorem exists_5885 (hmod : 5885 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5885 = a + b := by
  omega
private theorem exists_5886 (hmod : 5886 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5886 = a + b := by
  omega
private theorem exists_5887 (hmod : 5887 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5887 = a + b := by
  omega
private theorem exists_5888 (_ : 5888 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5888 = a + b :=
  ⟨7, 5881, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5889 (hmod : 5889 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5889 = a + b := by
  omega
private theorem exists_5890 (hmod : 5890 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5890 = a + b := by
  omega
private theorem exists_5891 (hmod : 5891 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5891 = a + b := by
  omega
private theorem exists_5892 (hmod : 5892 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5892 = a + b := by
  omega
private theorem exists_5893 (hmod : 5893 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5893 = a + b := by
  omega
private theorem exists_5894 (_ : 5894 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5894 = a + b :=
  ⟨13, 5881, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_5895 (hmod : 5895 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5895 = a + b := by
  omega
private theorem exists_5896 (hmod : 5896 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5896 = a + b := by
  omega
private theorem exists_5897 (hmod : 5897 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5897 = a + b := by
  omega
private theorem exists_5898 (hmod : 5898 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5898 = a + b := by
  omega
private theorem exists_5899 (hmod : 5899 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5899 = a + b := by
  omega
private theorem exists_5900 (_ : 5900 % 6 = 2) : ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ 5900 = a + b :=
  ⟨19, 5881, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_block_5001_5020 (n : ℕ) (hlo : 5001 ≤ n) (hhi : n ≤ 5020) (hmod : n % 6 = 2) :
    ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ n = a + b := by
  interval_cases n
  · exact exists_5001 hmod
  · exact exists_5002 hmod
  · exact exists_5003 hmod
  · exact exists_5004 hmod
  · exact exists_5005 hmod
  · exact exists_5006 hmod
  · exact exists_5007 hmod
  · exact exists_5008 hmod
  · exact exists_5009 hmod
  · exact exists_5010 hmod
  · exact exists_5011 hmod
  · exact exists_5012 hmod
  · exact exists_5013 hmod
  · exact exists_5014 hmod
  · exact exists_5015 hmod
  · exact exists_5016 hmod
  · exact exists_5017 hmod
  · exact exists_5018 hmod
  · exact exists_5019 hmod
  · exact exists_5020 hmod
private theorem exists_block_5021_5040 (n : ℕ) (hlo : 5021 ≤ n) (hhi : n ≤ 5040) (hmod : n % 6 = 2) :
    ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ n = a + b := by
  interval_cases n
  · exact exists_5021 hmod
  · exact exists_5022 hmod
  · exact exists_5023 hmod
  · exact exists_5024 hmod
  · exact exists_5025 hmod
  · exact exists_5026 hmod
  · exact exists_5027 hmod
  · exact exists_5028 hmod
  · exact exists_5029 hmod
  · exact exists_5030 hmod
  · exact exists_5031 hmod
  · exact exists_5032 hmod
  · exact exists_5033 hmod
  · exact exists_5034 hmod
  · exact exists_5035 hmod
  · exact exists_5036 hmod
  · exact exists_5037 hmod
  · exact exists_5038 hmod
  · exact exists_5039 hmod
  · exact exists_5040 hmod
private theorem exists_block_5041_5060 (n : ℕ) (hlo : 5041 ≤ n) (hhi : n ≤ 5060) (hmod : n % 6 = 2) :
    ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ n = a + b := by
  interval_cases n
  · exact exists_5041 hmod
  · exact exists_5042 hmod
  · exact exists_5043 hmod
  · exact exists_5044 hmod
  · exact exists_5045 hmod
  · exact exists_5046 hmod
  · exact exists_5047 hmod
  · exact exists_5048 hmod
  · exact exists_5049 hmod
  · exact exists_5050 hmod
  · exact exists_5051 hmod
  · exact exists_5052 hmod
  · exact exists_5053 hmod
  · exact exists_5054 hmod
  · exact exists_5055 hmod
  · exact exists_5056 hmod
  · exact exists_5057 hmod
  · exact exists_5058 hmod
  · exact exists_5059 hmod
  · exact exists_5060 hmod
private theorem exists_block_5061_5080 (n : ℕ) (hlo : 5061 ≤ n) (hhi : n ≤ 5080) (hmod : n % 6 = 2) :
    ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ n = a + b := by
  interval_cases n
  · exact exists_5061 hmod
  · exact exists_5062 hmod
  · exact exists_5063 hmod
  · exact exists_5064 hmod
  · exact exists_5065 hmod
  · exact exists_5066 hmod
  · exact exists_5067 hmod
  · exact exists_5068 hmod
  · exact exists_5069 hmod
  · exact exists_5070 hmod
  · exact exists_5071 hmod
  · exact exists_5072 hmod
  · exact exists_5073 hmod
  · exact exists_5074 hmod
  · exact exists_5075 hmod
  · exact exists_5076 hmod
  · exact exists_5077 hmod
  · exact exists_5078 hmod
  · exact exists_5079 hmod
  · exact exists_5080 hmod
private theorem exists_block_5081_5100 (n : ℕ) (hlo : 5081 ≤ n) (hhi : n ≤ 5100) (hmod : n % 6 = 2) :
    ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ n = a + b := by
  interval_cases n
  · exact exists_5081 hmod
  · exact exists_5082 hmod
  · exact exists_5083 hmod
  · exact exists_5084 hmod
  · exact exists_5085 hmod
  · exact exists_5086 hmod
  · exact exists_5087 hmod
  · exact exists_5088 hmod
  · exact exists_5089 hmod
  · exact exists_5090 hmod
  · exact exists_5091 hmod
  · exact exists_5092 hmod
  · exact exists_5093 hmod
  · exact exists_5094 hmod
  · exact exists_5095 hmod
  · exact exists_5096 hmod
  · exact exists_5097 hmod
  · exact exists_5098 hmod
  · exact exists_5099 hmod
  · exact exists_5100 hmod
private theorem exists_block_5101_5120 (n : ℕ) (hlo : 5101 ≤ n) (hhi : n ≤ 5120) (hmod : n % 6 = 2) :
    ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ n = a + b := by
  interval_cases n
  · exact exists_5101 hmod
  · exact exists_5102 hmod
  · exact exists_5103 hmod
  · exact exists_5104 hmod
  · exact exists_5105 hmod
  · exact exists_5106 hmod
  · exact exists_5107 hmod
  · exact exists_5108 hmod
  · exact exists_5109 hmod
  · exact exists_5110 hmod
  · exact exists_5111 hmod
  · exact exists_5112 hmod
  · exact exists_5113 hmod
  · exact exists_5114 hmod
  · exact exists_5115 hmod
  · exact exists_5116 hmod
  · exact exists_5117 hmod
  · exact exists_5118 hmod
  · exact exists_5119 hmod
  · exact exists_5120 hmod
private theorem exists_block_5121_5140 (n : ℕ) (hlo : 5121 ≤ n) (hhi : n ≤ 5140) (hmod : n % 6 = 2) :
    ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ n = a + b := by
  interval_cases n
  · exact exists_5121 hmod
  · exact exists_5122 hmod
  · exact exists_5123 hmod
  · exact exists_5124 hmod
  · exact exists_5125 hmod
  · exact exists_5126 hmod
  · exact exists_5127 hmod
  · exact exists_5128 hmod
  · exact exists_5129 hmod
  · exact exists_5130 hmod
  · exact exists_5131 hmod
  · exact exists_5132 hmod
  · exact exists_5133 hmod
  · exact exists_5134 hmod
  · exact exists_5135 hmod
  · exact exists_5136 hmod
  · exact exists_5137 hmod
  · exact exists_5138 hmod
  · exact exists_5139 hmod
  · exact exists_5140 hmod
private theorem exists_block_5141_5160 (n : ℕ) (hlo : 5141 ≤ n) (hhi : n ≤ 5160) (hmod : n % 6 = 2) :
    ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ n = a + b := by
  interval_cases n
  · exact exists_5141 hmod
  · exact exists_5142 hmod
  · exact exists_5143 hmod
  · exact exists_5144 hmod
  · exact exists_5145 hmod
  · exact exists_5146 hmod
  · exact exists_5147 hmod
  · exact exists_5148 hmod
  · exact exists_5149 hmod
  · exact exists_5150 hmod
  · exact exists_5151 hmod
  · exact exists_5152 hmod
  · exact exists_5153 hmod
  · exact exists_5154 hmod
  · exact exists_5155 hmod
  · exact exists_5156 hmod
  · exact exists_5157 hmod
  · exact exists_5158 hmod
  · exact exists_5159 hmod
  · exact exists_5160 hmod
private theorem exists_block_5161_5180 (n : ℕ) (hlo : 5161 ≤ n) (hhi : n ≤ 5180) (hmod : n % 6 = 2) :
    ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ n = a + b := by
  interval_cases n
  · exact exists_5161 hmod
  · exact exists_5162 hmod
  · exact exists_5163 hmod
  · exact exists_5164 hmod
  · exact exists_5165 hmod
  · exact exists_5166 hmod
  · exact exists_5167 hmod
  · exact exists_5168 hmod
  · exact exists_5169 hmod
  · exact exists_5170 hmod
  · exact exists_5171 hmod
  · exact exists_5172 hmod
  · exact exists_5173 hmod
  · exact exists_5174 hmod
  · exact exists_5175 hmod
  · exact exists_5176 hmod
  · exact exists_5177 hmod
  · exact exists_5178 hmod
  · exact exists_5179 hmod
  · exact exists_5180 hmod
private theorem exists_block_5181_5200 (n : ℕ) (hlo : 5181 ≤ n) (hhi : n ≤ 5200) (hmod : n % 6 = 2) :
    ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ n = a + b := by
  interval_cases n
  · exact exists_5181 hmod
  · exact exists_5182 hmod
  · exact exists_5183 hmod
  · exact exists_5184 hmod
  · exact exists_5185 hmod
  · exact exists_5186 hmod
  · exact exists_5187 hmod
  · exact exists_5188 hmod
  · exact exists_5189 hmod
  · exact exists_5190 hmod
  · exact exists_5191 hmod
  · exact exists_5192 hmod
  · exact exists_5193 hmod
  · exact exists_5194 hmod
  · exact exists_5195 hmod
  · exact exists_5196 hmod
  · exact exists_5197 hmod
  · exact exists_5198 hmod
  · exact exists_5199 hmod
  · exact exists_5200 hmod
private theorem exists_block_5201_5220 (n : ℕ) (hlo : 5201 ≤ n) (hhi : n ≤ 5220) (hmod : n % 6 = 2) :
    ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ n = a + b := by
  interval_cases n
  · exact exists_5201 hmod
  · exact exists_5202 hmod
  · exact exists_5203 hmod
  · exact exists_5204 hmod
  · exact exists_5205 hmod
  · exact exists_5206 hmod
  · exact exists_5207 hmod
  · exact exists_5208 hmod
  · exact exists_5209 hmod
  · exact exists_5210 hmod
  · exact exists_5211 hmod
  · exact exists_5212 hmod
  · exact exists_5213 hmod
  · exact exists_5214 hmod
  · exact exists_5215 hmod
  · exact exists_5216 hmod
  · exact exists_5217 hmod
  · exact exists_5218 hmod
  · exact exists_5219 hmod
  · exact exists_5220 hmod
private theorem exists_block_5221_5240 (n : ℕ) (hlo : 5221 ≤ n) (hhi : n ≤ 5240) (hmod : n % 6 = 2) :
    ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ n = a + b := by
  interval_cases n
  · exact exists_5221 hmod
  · exact exists_5222 hmod
  · exact exists_5223 hmod
  · exact exists_5224 hmod
  · exact exists_5225 hmod
  · exact exists_5226 hmod
  · exact exists_5227 hmod
  · exact exists_5228 hmod
  · exact exists_5229 hmod
  · exact exists_5230 hmod
  · exact exists_5231 hmod
  · exact exists_5232 hmod
  · exact exists_5233 hmod
  · exact exists_5234 hmod
  · exact exists_5235 hmod
  · exact exists_5236 hmod
  · exact exists_5237 hmod
  · exact exists_5238 hmod
  · exact exists_5239 hmod
  · exact exists_5240 hmod
private theorem exists_block_5241_5260 (n : ℕ) (hlo : 5241 ≤ n) (hhi : n ≤ 5260) (hmod : n % 6 = 2) :
    ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ n = a + b := by
  interval_cases n
  · exact exists_5241 hmod
  · exact exists_5242 hmod
  · exact exists_5243 hmod
  · exact exists_5244 hmod
  · exact exists_5245 hmod
  · exact exists_5246 hmod
  · exact exists_5247 hmod
  · exact exists_5248 hmod
  · exact exists_5249 hmod
  · exact exists_5250 hmod
  · exact exists_5251 hmod
  · exact exists_5252 hmod
  · exact exists_5253 hmod
  · exact exists_5254 hmod
  · exact exists_5255 hmod
  · exact exists_5256 hmod
  · exact exists_5257 hmod
  · exact exists_5258 hmod
  · exact exists_5259 hmod
  · exact exists_5260 hmod
private theorem exists_block_5261_5280 (n : ℕ) (hlo : 5261 ≤ n) (hhi : n ≤ 5280) (hmod : n % 6 = 2) :
    ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ n = a + b := by
  interval_cases n
  · exact exists_5261 hmod
  · exact exists_5262 hmod
  · exact exists_5263 hmod
  · exact exists_5264 hmod
  · exact exists_5265 hmod
  · exact exists_5266 hmod
  · exact exists_5267 hmod
  · exact exists_5268 hmod
  · exact exists_5269 hmod
  · exact exists_5270 hmod
  · exact exists_5271 hmod
  · exact exists_5272 hmod
  · exact exists_5273 hmod
  · exact exists_5274 hmod
  · exact exists_5275 hmod
  · exact exists_5276 hmod
  · exact exists_5277 hmod
  · exact exists_5278 hmod
  · exact exists_5279 hmod
  · exact exists_5280 hmod
private theorem exists_block_5281_5300 (n : ℕ) (hlo : 5281 ≤ n) (hhi : n ≤ 5300) (hmod : n % 6 = 2) :
    ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ n = a + b := by
  interval_cases n
  · exact exists_5281 hmod
  · exact exists_5282 hmod
  · exact exists_5283 hmod
  · exact exists_5284 hmod
  · exact exists_5285 hmod
  · exact exists_5286 hmod
  · exact exists_5287 hmod
  · exact exists_5288 hmod
  · exact exists_5289 hmod
  · exact exists_5290 hmod
  · exact exists_5291 hmod
  · exact exists_5292 hmod
  · exact exists_5293 hmod
  · exact exists_5294 hmod
  · exact exists_5295 hmod
  · exact exists_5296 hmod
  · exact exists_5297 hmod
  · exact exists_5298 hmod
  · exact exists_5299 hmod
  · exact exists_5300 hmod
private theorem exists_block_5301_5320 (n : ℕ) (hlo : 5301 ≤ n) (hhi : n ≤ 5320) (hmod : n % 6 = 2) :
    ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ n = a + b := by
  interval_cases n
  · exact exists_5301 hmod
  · exact exists_5302 hmod
  · exact exists_5303 hmod
  · exact exists_5304 hmod
  · exact exists_5305 hmod
  · exact exists_5306 hmod
  · exact exists_5307 hmod
  · exact exists_5308 hmod
  · exact exists_5309 hmod
  · exact exists_5310 hmod
  · exact exists_5311 hmod
  · exact exists_5312 hmod
  · exact exists_5313 hmod
  · exact exists_5314 hmod
  · exact exists_5315 hmod
  · exact exists_5316 hmod
  · exact exists_5317 hmod
  · exact exists_5318 hmod
  · exact exists_5319 hmod
  · exact exists_5320 hmod
private theorem exists_block_5321_5340 (n : ℕ) (hlo : 5321 ≤ n) (hhi : n ≤ 5340) (hmod : n % 6 = 2) :
    ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ n = a + b := by
  interval_cases n
  · exact exists_5321 hmod
  · exact exists_5322 hmod
  · exact exists_5323 hmod
  · exact exists_5324 hmod
  · exact exists_5325 hmod
  · exact exists_5326 hmod
  · exact exists_5327 hmod
  · exact exists_5328 hmod
  · exact exists_5329 hmod
  · exact exists_5330 hmod
  · exact exists_5331 hmod
  · exact exists_5332 hmod
  · exact exists_5333 hmod
  · exact exists_5334 hmod
  · exact exists_5335 hmod
  · exact exists_5336 hmod
  · exact exists_5337 hmod
  · exact exists_5338 hmod
  · exact exists_5339 hmod
  · exact exists_5340 hmod
private theorem exists_block_5341_5360 (n : ℕ) (hlo : 5341 ≤ n) (hhi : n ≤ 5360) (hmod : n % 6 = 2) :
    ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ n = a + b := by
  interval_cases n
  · exact exists_5341 hmod
  · exact exists_5342 hmod
  · exact exists_5343 hmod
  · exact exists_5344 hmod
  · exact exists_5345 hmod
  · exact exists_5346 hmod
  · exact exists_5347 hmod
  · exact exists_5348 hmod
  · exact exists_5349 hmod
  · exact exists_5350 hmod
  · exact exists_5351 hmod
  · exact exists_5352 hmod
  · exact exists_5353 hmod
  · exact exists_5354 hmod
  · exact exists_5355 hmod
  · exact exists_5356 hmod
  · exact exists_5357 hmod
  · exact exists_5358 hmod
  · exact exists_5359 hmod
  · exact exists_5360 hmod
private theorem exists_block_5361_5380 (n : ℕ) (hlo : 5361 ≤ n) (hhi : n ≤ 5380) (hmod : n % 6 = 2) :
    ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ n = a + b := by
  interval_cases n
  · exact exists_5361 hmod
  · exact exists_5362 hmod
  · exact exists_5363 hmod
  · exact exists_5364 hmod
  · exact exists_5365 hmod
  · exact exists_5366 hmod
  · exact exists_5367 hmod
  · exact exists_5368 hmod
  · exact exists_5369 hmod
  · exact exists_5370 hmod
  · exact exists_5371 hmod
  · exact exists_5372 hmod
  · exact exists_5373 hmod
  · exact exists_5374 hmod
  · exact exists_5375 hmod
  · exact exists_5376 hmod
  · exact exists_5377 hmod
  · exact exists_5378 hmod
  · exact exists_5379 hmod
  · exact exists_5380 hmod
private theorem exists_block_5381_5400 (n : ℕ) (hlo : 5381 ≤ n) (hhi : n ≤ 5400) (hmod : n % 6 = 2) :
    ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ n = a + b := by
  interval_cases n
  · exact exists_5381 hmod
  · exact exists_5382 hmod
  · exact exists_5383 hmod
  · exact exists_5384 hmod
  · exact exists_5385 hmod
  · exact exists_5386 hmod
  · exact exists_5387 hmod
  · exact exists_5388 hmod
  · exact exists_5389 hmod
  · exact exists_5390 hmod
  · exact exists_5391 hmod
  · exact exists_5392 hmod
  · exact exists_5393 hmod
  · exact exists_5394 hmod
  · exact exists_5395 hmod
  · exact exists_5396 hmod
  · exact exists_5397 hmod
  · exact exists_5398 hmod
  · exact exists_5399 hmod
  · exact exists_5400 hmod
private theorem exists_block_5401_5420 (n : ℕ) (hlo : 5401 ≤ n) (hhi : n ≤ 5420) (hmod : n % 6 = 2) :
    ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ n = a + b := by
  interval_cases n
  · exact exists_5401 hmod
  · exact exists_5402 hmod
  · exact exists_5403 hmod
  · exact exists_5404 hmod
  · exact exists_5405 hmod
  · exact exists_5406 hmod
  · exact exists_5407 hmod
  · exact exists_5408 hmod
  · exact exists_5409 hmod
  · exact exists_5410 hmod
  · exact exists_5411 hmod
  · exact exists_5412 hmod
  · exact exists_5413 hmod
  · exact exists_5414 hmod
  · exact exists_5415 hmod
  · exact exists_5416 hmod
  · exact exists_5417 hmod
  · exact exists_5418 hmod
  · exact exists_5419 hmod
  · exact exists_5420 hmod
private theorem exists_block_5421_5440 (n : ℕ) (hlo : 5421 ≤ n) (hhi : n ≤ 5440) (hmod : n % 6 = 2) :
    ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ n = a + b := by
  interval_cases n
  · exact exists_5421 hmod
  · exact exists_5422 hmod
  · exact exists_5423 hmod
  · exact exists_5424 hmod
  · exact exists_5425 hmod
  · exact exists_5426 hmod
  · exact exists_5427 hmod
  · exact exists_5428 hmod
  · exact exists_5429 hmod
  · exact exists_5430 hmod
  · exact exists_5431 hmod
  · exact exists_5432 hmod
  · exact exists_5433 hmod
  · exact exists_5434 hmod
  · exact exists_5435 hmod
  · exact exists_5436 hmod
  · exact exists_5437 hmod
  · exact exists_5438 hmod
  · exact exists_5439 hmod
  · exact exists_5440 hmod
private theorem exists_block_5441_5460 (n : ℕ) (hlo : 5441 ≤ n) (hhi : n ≤ 5460) (hmod : n % 6 = 2) :
    ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ n = a + b := by
  interval_cases n
  · exact exists_5441 hmod
  · exact exists_5442 hmod
  · exact exists_5443 hmod
  · exact exists_5444 hmod
  · exact exists_5445 hmod
  · exact exists_5446 hmod
  · exact exists_5447 hmod
  · exact exists_5448 hmod
  · exact exists_5449 hmod
  · exact exists_5450 hmod
  · exact exists_5451 hmod
  · exact exists_5452 hmod
  · exact exists_5453 hmod
  · exact exists_5454 hmod
  · exact exists_5455 hmod
  · exact exists_5456 hmod
  · exact exists_5457 hmod
  · exact exists_5458 hmod
  · exact exists_5459 hmod
  · exact exists_5460 hmod
private theorem exists_block_5461_5480 (n : ℕ) (hlo : 5461 ≤ n) (hhi : n ≤ 5480) (hmod : n % 6 = 2) :
    ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ n = a + b := by
  interval_cases n
  · exact exists_5461 hmod
  · exact exists_5462 hmod
  · exact exists_5463 hmod
  · exact exists_5464 hmod
  · exact exists_5465 hmod
  · exact exists_5466 hmod
  · exact exists_5467 hmod
  · exact exists_5468 hmod
  · exact exists_5469 hmod
  · exact exists_5470 hmod
  · exact exists_5471 hmod
  · exact exists_5472 hmod
  · exact exists_5473 hmod
  · exact exists_5474 hmod
  · exact exists_5475 hmod
  · exact exists_5476 hmod
  · exact exists_5477 hmod
  · exact exists_5478 hmod
  · exact exists_5479 hmod
  · exact exists_5480 hmod
private theorem exists_block_5481_5500 (n : ℕ) (hlo : 5481 ≤ n) (hhi : n ≤ 5500) (hmod : n % 6 = 2) :
    ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ n = a + b := by
  interval_cases n
  · exact exists_5481 hmod
  · exact exists_5482 hmod
  · exact exists_5483 hmod
  · exact exists_5484 hmod
  · exact exists_5485 hmod
  · exact exists_5486 hmod
  · exact exists_5487 hmod
  · exact exists_5488 hmod
  · exact exists_5489 hmod
  · exact exists_5490 hmod
  · exact exists_5491 hmod
  · exact exists_5492 hmod
  · exact exists_5493 hmod
  · exact exists_5494 hmod
  · exact exists_5495 hmod
  · exact exists_5496 hmod
  · exact exists_5497 hmod
  · exact exists_5498 hmod
  · exact exists_5499 hmod
  · exact exists_5500 hmod
private theorem exists_block_5501_5520 (n : ℕ) (hlo : 5501 ≤ n) (hhi : n ≤ 5520) (hmod : n % 6 = 2) :
    ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ n = a + b := by
  interval_cases n
  · exact exists_5501 hmod
  · exact exists_5502 hmod
  · exact exists_5503 hmod
  · exact exists_5504 hmod
  · exact exists_5505 hmod
  · exact exists_5506 hmod
  · exact exists_5507 hmod
  · exact exists_5508 hmod
  · exact exists_5509 hmod
  · exact exists_5510 hmod
  · exact exists_5511 hmod
  · exact exists_5512 hmod
  · exact exists_5513 hmod
  · exact exists_5514 hmod
  · exact exists_5515 hmod
  · exact exists_5516 hmod
  · exact exists_5517 hmod
  · exact exists_5518 hmod
  · exact exists_5519 hmod
  · exact exists_5520 hmod
private theorem exists_block_5521_5540 (n : ℕ) (hlo : 5521 ≤ n) (hhi : n ≤ 5540) (hmod : n % 6 = 2) :
    ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ n = a + b := by
  interval_cases n
  · exact exists_5521 hmod
  · exact exists_5522 hmod
  · exact exists_5523 hmod
  · exact exists_5524 hmod
  · exact exists_5525 hmod
  · exact exists_5526 hmod
  · exact exists_5527 hmod
  · exact exists_5528 hmod
  · exact exists_5529 hmod
  · exact exists_5530 hmod
  · exact exists_5531 hmod
  · exact exists_5532 hmod
  · exact exists_5533 hmod
  · exact exists_5534 hmod
  · exact exists_5535 hmod
  · exact exists_5536 hmod
  · exact exists_5537 hmod
  · exact exists_5538 hmod
  · exact exists_5539 hmod
  · exact exists_5540 hmod
private theorem exists_block_5541_5560 (n : ℕ) (hlo : 5541 ≤ n) (hhi : n ≤ 5560) (hmod : n % 6 = 2) :
    ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ n = a + b := by
  interval_cases n
  · exact exists_5541 hmod
  · exact exists_5542 hmod
  · exact exists_5543 hmod
  · exact exists_5544 hmod
  · exact exists_5545 hmod
  · exact exists_5546 hmod
  · exact exists_5547 hmod
  · exact exists_5548 hmod
  · exact exists_5549 hmod
  · exact exists_5550 hmod
  · exact exists_5551 hmod
  · exact exists_5552 hmod
  · exact exists_5553 hmod
  · exact exists_5554 hmod
  · exact exists_5555 hmod
  · exact exists_5556 hmod
  · exact exists_5557 hmod
  · exact exists_5558 hmod
  · exact exists_5559 hmod
  · exact exists_5560 hmod
private theorem exists_block_5561_5580 (n : ℕ) (hlo : 5561 ≤ n) (hhi : n ≤ 5580) (hmod : n % 6 = 2) :
    ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ n = a + b := by
  interval_cases n
  · exact exists_5561 hmod
  · exact exists_5562 hmod
  · exact exists_5563 hmod
  · exact exists_5564 hmod
  · exact exists_5565 hmod
  · exact exists_5566 hmod
  · exact exists_5567 hmod
  · exact exists_5568 hmod
  · exact exists_5569 hmod
  · exact exists_5570 hmod
  · exact exists_5571 hmod
  · exact exists_5572 hmod
  · exact exists_5573 hmod
  · exact exists_5574 hmod
  · exact exists_5575 hmod
  · exact exists_5576 hmod
  · exact exists_5577 hmod
  · exact exists_5578 hmod
  · exact exists_5579 hmod
  · exact exists_5580 hmod
private theorem exists_block_5581_5600 (n : ℕ) (hlo : 5581 ≤ n) (hhi : n ≤ 5600) (hmod : n % 6 = 2) :
    ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ n = a + b := by
  interval_cases n
  · exact exists_5581 hmod
  · exact exists_5582 hmod
  · exact exists_5583 hmod
  · exact exists_5584 hmod
  · exact exists_5585 hmod
  · exact exists_5586 hmod
  · exact exists_5587 hmod
  · exact exists_5588 hmod
  · exact exists_5589 hmod
  · exact exists_5590 hmod
  · exact exists_5591 hmod
  · exact exists_5592 hmod
  · exact exists_5593 hmod
  · exact exists_5594 hmod
  · exact exists_5595 hmod
  · exact exists_5596 hmod
  · exact exists_5597 hmod
  · exact exists_5598 hmod
  · exact exists_5599 hmod
  · exact exists_5600 hmod
private theorem exists_block_5601_5620 (n : ℕ) (hlo : 5601 ≤ n) (hhi : n ≤ 5620) (hmod : n % 6 = 2) :
    ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ n = a + b := by
  interval_cases n
  · exact exists_5601 hmod
  · exact exists_5602 hmod
  · exact exists_5603 hmod
  · exact exists_5604 hmod
  · exact exists_5605 hmod
  · exact exists_5606 hmod
  · exact exists_5607 hmod
  · exact exists_5608 hmod
  · exact exists_5609 hmod
  · exact exists_5610 hmod
  · exact exists_5611 hmod
  · exact exists_5612 hmod
  · exact exists_5613 hmod
  · exact exists_5614 hmod
  · exact exists_5615 hmod
  · exact exists_5616 hmod
  · exact exists_5617 hmod
  · exact exists_5618 hmod
  · exact exists_5619 hmod
  · exact exists_5620 hmod
private theorem exists_block_5621_5640 (n : ℕ) (hlo : 5621 ≤ n) (hhi : n ≤ 5640) (hmod : n % 6 = 2) :
    ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ n = a + b := by
  interval_cases n
  · exact exists_5621 hmod
  · exact exists_5622 hmod
  · exact exists_5623 hmod
  · exact exists_5624 hmod
  · exact exists_5625 hmod
  · exact exists_5626 hmod
  · exact exists_5627 hmod
  · exact exists_5628 hmod
  · exact exists_5629 hmod
  · exact exists_5630 hmod
  · exact exists_5631 hmod
  · exact exists_5632 hmod
  · exact exists_5633 hmod
  · exact exists_5634 hmod
  · exact exists_5635 hmod
  · exact exists_5636 hmod
  · exact exists_5637 hmod
  · exact exists_5638 hmod
  · exact exists_5639 hmod
  · exact exists_5640 hmod
private theorem exists_block_5641_5660 (n : ℕ) (hlo : 5641 ≤ n) (hhi : n ≤ 5660) (hmod : n % 6 = 2) :
    ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ n = a + b := by
  interval_cases n
  · exact exists_5641 hmod
  · exact exists_5642 hmod
  · exact exists_5643 hmod
  · exact exists_5644 hmod
  · exact exists_5645 hmod
  · exact exists_5646 hmod
  · exact exists_5647 hmod
  · exact exists_5648 hmod
  · exact exists_5649 hmod
  · exact exists_5650 hmod
  · exact exists_5651 hmod
  · exact exists_5652 hmod
  · exact exists_5653 hmod
  · exact exists_5654 hmod
  · exact exists_5655 hmod
  · exact exists_5656 hmod
  · exact exists_5657 hmod
  · exact exists_5658 hmod
  · exact exists_5659 hmod
  · exact exists_5660 hmod
private theorem exists_block_5661_5680 (n : ℕ) (hlo : 5661 ≤ n) (hhi : n ≤ 5680) (hmod : n % 6 = 2) :
    ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ n = a + b := by
  interval_cases n
  · exact exists_5661 hmod
  · exact exists_5662 hmod
  · exact exists_5663 hmod
  · exact exists_5664 hmod
  · exact exists_5665 hmod
  · exact exists_5666 hmod
  · exact exists_5667 hmod
  · exact exists_5668 hmod
  · exact exists_5669 hmod
  · exact exists_5670 hmod
  · exact exists_5671 hmod
  · exact exists_5672 hmod
  · exact exists_5673 hmod
  · exact exists_5674 hmod
  · exact exists_5675 hmod
  · exact exists_5676 hmod
  · exact exists_5677 hmod
  · exact exists_5678 hmod
  · exact exists_5679 hmod
  · exact exists_5680 hmod
private theorem exists_block_5681_5700 (n : ℕ) (hlo : 5681 ≤ n) (hhi : n ≤ 5700) (hmod : n % 6 = 2) :
    ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ n = a + b := by
  interval_cases n
  · exact exists_5681 hmod
  · exact exists_5682 hmod
  · exact exists_5683 hmod
  · exact exists_5684 hmod
  · exact exists_5685 hmod
  · exact exists_5686 hmod
  · exact exists_5687 hmod
  · exact exists_5688 hmod
  · exact exists_5689 hmod
  · exact exists_5690 hmod
  · exact exists_5691 hmod
  · exact exists_5692 hmod
  · exact exists_5693 hmod
  · exact exists_5694 hmod
  · exact exists_5695 hmod
  · exact exists_5696 hmod
  · exact exists_5697 hmod
  · exact exists_5698 hmod
  · exact exists_5699 hmod
  · exact exists_5700 hmod
private theorem exists_block_5701_5720 (n : ℕ) (hlo : 5701 ≤ n) (hhi : n ≤ 5720) (hmod : n % 6 = 2) :
    ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ n = a + b := by
  interval_cases n
  · exact exists_5701 hmod
  · exact exists_5702 hmod
  · exact exists_5703 hmod
  · exact exists_5704 hmod
  · exact exists_5705 hmod
  · exact exists_5706 hmod
  · exact exists_5707 hmod
  · exact exists_5708 hmod
  · exact exists_5709 hmod
  · exact exists_5710 hmod
  · exact exists_5711 hmod
  · exact exists_5712 hmod
  · exact exists_5713 hmod
  · exact exists_5714 hmod
  · exact exists_5715 hmod
  · exact exists_5716 hmod
  · exact exists_5717 hmod
  · exact exists_5718 hmod
  · exact exists_5719 hmod
  · exact exists_5720 hmod
private theorem exists_block_5721_5740 (n : ℕ) (hlo : 5721 ≤ n) (hhi : n ≤ 5740) (hmod : n % 6 = 2) :
    ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ n = a + b := by
  interval_cases n
  · exact exists_5721 hmod
  · exact exists_5722 hmod
  · exact exists_5723 hmod
  · exact exists_5724 hmod
  · exact exists_5725 hmod
  · exact exists_5726 hmod
  · exact exists_5727 hmod
  · exact exists_5728 hmod
  · exact exists_5729 hmod
  · exact exists_5730 hmod
  · exact exists_5731 hmod
  · exact exists_5732 hmod
  · exact exists_5733 hmod
  · exact exists_5734 hmod
  · exact exists_5735 hmod
  · exact exists_5736 hmod
  · exact exists_5737 hmod
  · exact exists_5738 hmod
  · exact exists_5739 hmod
  · exact exists_5740 hmod
private theorem exists_block_5741_5760 (n : ℕ) (hlo : 5741 ≤ n) (hhi : n ≤ 5760) (hmod : n % 6 = 2) :
    ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ n = a + b := by
  interval_cases n
  · exact exists_5741 hmod
  · exact exists_5742 hmod
  · exact exists_5743 hmod
  · exact exists_5744 hmod
  · exact exists_5745 hmod
  · exact exists_5746 hmod
  · exact exists_5747 hmod
  · exact exists_5748 hmod
  · exact exists_5749 hmod
  · exact exists_5750 hmod
  · exact exists_5751 hmod
  · exact exists_5752 hmod
  · exact exists_5753 hmod
  · exact exists_5754 hmod
  · exact exists_5755 hmod
  · exact exists_5756 hmod
  · exact exists_5757 hmod
  · exact exists_5758 hmod
  · exact exists_5759 hmod
  · exact exists_5760 hmod
private theorem exists_block_5761_5780 (n : ℕ) (hlo : 5761 ≤ n) (hhi : n ≤ 5780) (hmod : n % 6 = 2) :
    ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ n = a + b := by
  interval_cases n
  · exact exists_5761 hmod
  · exact exists_5762 hmod
  · exact exists_5763 hmod
  · exact exists_5764 hmod
  · exact exists_5765 hmod
  · exact exists_5766 hmod
  · exact exists_5767 hmod
  · exact exists_5768 hmod
  · exact exists_5769 hmod
  · exact exists_5770 hmod
  · exact exists_5771 hmod
  · exact exists_5772 hmod
  · exact exists_5773 hmod
  · exact exists_5774 hmod
  · exact exists_5775 hmod
  · exact exists_5776 hmod
  · exact exists_5777 hmod
  · exact exists_5778 hmod
  · exact exists_5779 hmod
  · exact exists_5780 hmod
private theorem exists_block_5781_5800 (n : ℕ) (hlo : 5781 ≤ n) (hhi : n ≤ 5800) (hmod : n % 6 = 2) :
    ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ n = a + b := by
  interval_cases n
  · exact exists_5781 hmod
  · exact exists_5782 hmod
  · exact exists_5783 hmod
  · exact exists_5784 hmod
  · exact exists_5785 hmod
  · exact exists_5786 hmod
  · exact exists_5787 hmod
  · exact exists_5788 hmod
  · exact exists_5789 hmod
  · exact exists_5790 hmod
  · exact exists_5791 hmod
  · exact exists_5792 hmod
  · exact exists_5793 hmod
  · exact exists_5794 hmod
  · exact exists_5795 hmod
  · exact exists_5796 hmod
  · exact exists_5797 hmod
  · exact exists_5798 hmod
  · exact exists_5799 hmod
  · exact exists_5800 hmod
private theorem exists_block_5801_5820 (n : ℕ) (hlo : 5801 ≤ n) (hhi : n ≤ 5820) (hmod : n % 6 = 2) :
    ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ n = a + b := by
  interval_cases n
  · exact exists_5801 hmod
  · exact exists_5802 hmod
  · exact exists_5803 hmod
  · exact exists_5804 hmod
  · exact exists_5805 hmod
  · exact exists_5806 hmod
  · exact exists_5807 hmod
  · exact exists_5808 hmod
  · exact exists_5809 hmod
  · exact exists_5810 hmod
  · exact exists_5811 hmod
  · exact exists_5812 hmod
  · exact exists_5813 hmod
  · exact exists_5814 hmod
  · exact exists_5815 hmod
  · exact exists_5816 hmod
  · exact exists_5817 hmod
  · exact exists_5818 hmod
  · exact exists_5819 hmod
  · exact exists_5820 hmod
private theorem exists_block_5821_5840 (n : ℕ) (hlo : 5821 ≤ n) (hhi : n ≤ 5840) (hmod : n % 6 = 2) :
    ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ n = a + b := by
  interval_cases n
  · exact exists_5821 hmod
  · exact exists_5822 hmod
  · exact exists_5823 hmod
  · exact exists_5824 hmod
  · exact exists_5825 hmod
  · exact exists_5826 hmod
  · exact exists_5827 hmod
  · exact exists_5828 hmod
  · exact exists_5829 hmod
  · exact exists_5830 hmod
  · exact exists_5831 hmod
  · exact exists_5832 hmod
  · exact exists_5833 hmod
  · exact exists_5834 hmod
  · exact exists_5835 hmod
  · exact exists_5836 hmod
  · exact exists_5837 hmod
  · exact exists_5838 hmod
  · exact exists_5839 hmod
  · exact exists_5840 hmod
private theorem exists_block_5841_5860 (n : ℕ) (hlo : 5841 ≤ n) (hhi : n ≤ 5860) (hmod : n % 6 = 2) :
    ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ n = a + b := by
  interval_cases n
  · exact exists_5841 hmod
  · exact exists_5842 hmod
  · exact exists_5843 hmod
  · exact exists_5844 hmod
  · exact exists_5845 hmod
  · exact exists_5846 hmod
  · exact exists_5847 hmod
  · exact exists_5848 hmod
  · exact exists_5849 hmod
  · exact exists_5850 hmod
  · exact exists_5851 hmod
  · exact exists_5852 hmod
  · exact exists_5853 hmod
  · exact exists_5854 hmod
  · exact exists_5855 hmod
  · exact exists_5856 hmod
  · exact exists_5857 hmod
  · exact exists_5858 hmod
  · exact exists_5859 hmod
  · exact exists_5860 hmod
private theorem exists_block_5861_5880 (n : ℕ) (hlo : 5861 ≤ n) (hhi : n ≤ 5880) (hmod : n % 6 = 2) :
    ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ n = a + b := by
  interval_cases n
  · exact exists_5861 hmod
  · exact exists_5862 hmod
  · exact exists_5863 hmod
  · exact exists_5864 hmod
  · exact exists_5865 hmod
  · exact exists_5866 hmod
  · exact exists_5867 hmod
  · exact exists_5868 hmod
  · exact exists_5869 hmod
  · exact exists_5870 hmod
  · exact exists_5871 hmod
  · exact exists_5872 hmod
  · exact exists_5873 hmod
  · exact exists_5874 hmod
  · exact exists_5875 hmod
  · exact exists_5876 hmod
  · exact exists_5877 hmod
  · exact exists_5878 hmod
  · exact exists_5879 hmod
  · exact exists_5880 hmod
private theorem exists_block_5881_5900 (n : ℕ) (hlo : 5881 ≤ n) (hhi : n ≤ 5900) (hmod : n % 6 = 2) :
    ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ n = a + b := by
  interval_cases n
  · exact exists_5881 hmod
  · exact exists_5882 hmod
  · exact exists_5883 hmod
  · exact exists_5884 hmod
  · exact exists_5885 hmod
  · exact exists_5886 hmod
  · exact exists_5887 hmod
  · exact exists_5888 hmod
  · exact exists_5889 hmod
  · exact exists_5890 hmod
  · exact exists_5891 hmod
  · exact exists_5892 hmod
  · exact exists_5893 hmod
  · exact exists_5894 hmod
  · exact exists_5895 hmod
  · exact exists_5896 hmod
  · exact exists_5897 hmod
  · exact exists_5898 hmod
  · exact exists_5899 hmod
  · exact exists_5900 hmod

private theorem exists_of_range (n : ℕ) (hn : 5000 < n) (hN : n ≤ 5900) (hmod : n % 6 = 2) :
    ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ n = a + b := by
  rcases Nat.lt_or_ge n 5021 with h5021 | h5021
  · exact exists_block_5001_5020 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h5021) hmod
  rcases Nat.lt_or_ge n 5041 with h5041 | h5041
  · exact exists_block_5021_5040 n h5021 (Nat.lt_succ_iff.mp h5041) hmod
  rcases Nat.lt_or_ge n 5061 with h5061 | h5061
  · exact exists_block_5041_5060 n h5041 (Nat.lt_succ_iff.mp h5061) hmod
  rcases Nat.lt_or_ge n 5081 with h5081 | h5081
  · exact exists_block_5061_5080 n h5061 (Nat.lt_succ_iff.mp h5081) hmod
  rcases Nat.lt_or_ge n 5101 with h5101 | h5101
  · exact exists_block_5081_5100 n h5081 (Nat.lt_succ_iff.mp h5101) hmod
  rcases Nat.lt_or_ge n 5121 with h5121 | h5121
  · exact exists_block_5101_5120 n h5101 (Nat.lt_succ_iff.mp h5121) hmod
  rcases Nat.lt_or_ge n 5141 with h5141 | h5141
  · exact exists_block_5121_5140 n h5121 (Nat.lt_succ_iff.mp h5141) hmod
  rcases Nat.lt_or_ge n 5161 with h5161 | h5161
  · exact exists_block_5141_5160 n h5141 (Nat.lt_succ_iff.mp h5161) hmod
  rcases Nat.lt_or_ge n 5181 with h5181 | h5181
  · exact exists_block_5161_5180 n h5161 (Nat.lt_succ_iff.mp h5181) hmod
  rcases Nat.lt_or_ge n 5201 with h5201 | h5201
  · exact exists_block_5181_5200 n h5181 (Nat.lt_succ_iff.mp h5201) hmod
  rcases Nat.lt_or_ge n 5221 with h5221 | h5221
  · exact exists_block_5201_5220 n h5201 (Nat.lt_succ_iff.mp h5221) hmod
  rcases Nat.lt_or_ge n 5241 with h5241 | h5241
  · exact exists_block_5221_5240 n h5221 (Nat.lt_succ_iff.mp h5241) hmod
  rcases Nat.lt_or_ge n 5261 with h5261 | h5261
  · exact exists_block_5241_5260 n h5241 (Nat.lt_succ_iff.mp h5261) hmod
  rcases Nat.lt_or_ge n 5281 with h5281 | h5281
  · exact exists_block_5261_5280 n h5261 (Nat.lt_succ_iff.mp h5281) hmod
  rcases Nat.lt_or_ge n 5301 with h5301 | h5301
  · exact exists_block_5281_5300 n h5281 (Nat.lt_succ_iff.mp h5301) hmod
  rcases Nat.lt_or_ge n 5321 with h5321 | h5321
  · exact exists_block_5301_5320 n h5301 (Nat.lt_succ_iff.mp h5321) hmod
  rcases Nat.lt_or_ge n 5341 with h5341 | h5341
  · exact exists_block_5321_5340 n h5321 (Nat.lt_succ_iff.mp h5341) hmod
  rcases Nat.lt_or_ge n 5361 with h5361 | h5361
  · exact exists_block_5341_5360 n h5341 (Nat.lt_succ_iff.mp h5361) hmod
  rcases Nat.lt_or_ge n 5381 with h5381 | h5381
  · exact exists_block_5361_5380 n h5361 (Nat.lt_succ_iff.mp h5381) hmod
  rcases Nat.lt_or_ge n 5401 with h5401 | h5401
  · exact exists_block_5381_5400 n h5381 (Nat.lt_succ_iff.mp h5401) hmod
  rcases Nat.lt_or_ge n 5421 with h5421 | h5421
  · exact exists_block_5401_5420 n h5401 (Nat.lt_succ_iff.mp h5421) hmod
  rcases Nat.lt_or_ge n 5441 with h5441 | h5441
  · exact exists_block_5421_5440 n h5421 (Nat.lt_succ_iff.mp h5441) hmod
  rcases Nat.lt_or_ge n 5461 with h5461 | h5461
  · exact exists_block_5441_5460 n h5441 (Nat.lt_succ_iff.mp h5461) hmod
  rcases Nat.lt_or_ge n 5481 with h5481 | h5481
  · exact exists_block_5461_5480 n h5461 (Nat.lt_succ_iff.mp h5481) hmod
  rcases Nat.lt_or_ge n 5501 with h5501 | h5501
  · exact exists_block_5481_5500 n h5481 (Nat.lt_succ_iff.mp h5501) hmod
  rcases Nat.lt_or_ge n 5521 with h5521 | h5521
  · exact exists_block_5501_5520 n h5501 (Nat.lt_succ_iff.mp h5521) hmod
  rcases Nat.lt_or_ge n 5541 with h5541 | h5541
  · exact exists_block_5521_5540 n h5521 (Nat.lt_succ_iff.mp h5541) hmod
  rcases Nat.lt_or_ge n 5561 with h5561 | h5561
  · exact exists_block_5541_5560 n h5541 (Nat.lt_succ_iff.mp h5561) hmod
  rcases Nat.lt_or_ge n 5581 with h5581 | h5581
  · exact exists_block_5561_5580 n h5561 (Nat.lt_succ_iff.mp h5581) hmod
  rcases Nat.lt_or_ge n 5601 with h5601 | h5601
  · exact exists_block_5581_5600 n h5581 (Nat.lt_succ_iff.mp h5601) hmod
  rcases Nat.lt_or_ge n 5621 with h5621 | h5621
  · exact exists_block_5601_5620 n h5601 (Nat.lt_succ_iff.mp h5621) hmod
  rcases Nat.lt_or_ge n 5641 with h5641 | h5641
  · exact exists_block_5621_5640 n h5621 (Nat.lt_succ_iff.mp h5641) hmod
  rcases Nat.lt_or_ge n 5661 with h5661 | h5661
  · exact exists_block_5641_5660 n h5641 (Nat.lt_succ_iff.mp h5661) hmod
  rcases Nat.lt_or_ge n 5681 with h5681 | h5681
  · exact exists_block_5661_5680 n h5661 (Nat.lt_succ_iff.mp h5681) hmod
  rcases Nat.lt_or_ge n 5701 with h5701 | h5701
  · exact exists_block_5681_5700 n h5681 (Nat.lt_succ_iff.mp h5701) hmod
  rcases Nat.lt_or_ge n 5721 with h5721 | h5721
  · exact exists_block_5701_5720 n h5701 (Nat.lt_succ_iff.mp h5721) hmod
  rcases Nat.lt_or_ge n 5741 with h5741 | h5741
  · exact exists_block_5721_5740 n h5721 (Nat.lt_succ_iff.mp h5741) hmod
  rcases Nat.lt_or_ge n 5761 with h5761 | h5761
  · exact exists_block_5741_5760 n h5741 (Nat.lt_succ_iff.mp h5761) hmod
  rcases Nat.lt_or_ge n 5781 with h5781 | h5781
  · exact exists_block_5761_5780 n h5761 (Nat.lt_succ_iff.mp h5781) hmod
  rcases Nat.lt_or_ge n 5801 with h5801 | h5801
  · exact exists_block_5781_5800 n h5781 (Nat.lt_succ_iff.mp h5801) hmod
  rcases Nat.lt_or_ge n 5821 with h5821 | h5821
  · exact exists_block_5801_5820 n h5801 (Nat.lt_succ_iff.mp h5821) hmod
  rcases Nat.lt_or_ge n 5841 with h5841 | h5841
  · exact exists_block_5821_5840 n h5821 (Nat.lt_succ_iff.mp h5841) hmod
  rcases Nat.lt_or_ge n 5861 with h5861 | h5861
  · exact exists_block_5841_5860 n h5841 (Nat.lt_succ_iff.mp h5861) hmod
  rcases Nat.lt_or_ge n 5881 with h5881 | h5881
  · exact exists_block_5861_5880 n h5861 (Nat.lt_succ_iff.mp h5881) hmod
  exact exists_block_5881_5900 n h5881 hN hmod

def H1 : Prop :=
  ∀ n : ℕ, 5000 < n → n ≤ 5900 → n % 6 = 2 → ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ n = a + b

def H2 : Prop :=
  ∀ n : ℕ, 5900 < n → n % 6 = 2 → ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ n = a + b

theorem H1_holds : H1 := by
  intro n hn hN hmod
  exact exists_of_range n hn hN hmod

theorem main : H1 → H2 → OMA.R_oeis_a396570_R1.H2 := by
  intro h1 h2 n hn hmod
  rcases Nat.lt_or_ge 5900 n with h | h
  · exact h2 n h hmod
  · exact h1 n hn h hmod

end OMA.R_oeis_a396570_R1_H2_R1
