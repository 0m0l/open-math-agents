import OMAReductions.R_oeis_a214891_R1_H1_R3
import Mathlib

/-
  Every m with 5000 < m ≤ 5300 satisfies the leftover claim H1 of oeis-a214891.R1.H1.R3, by explicit witnesses.
  The leftover is every m > 5300.
-/

namespace OMA.R_oeis_a214891_R1_H1_R3_H1_R1

private theorem exists_5001 (hc1 : 5001 % 4 = 1) (hc3 : 5001 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5001 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨10, 70, 1, 0, by norm_num⟩
private theorem exists_5002 (hc1 : 5002 % 4 = 1) (hc3 : 5002 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5002 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5003 (hc1 : 5003 % 4 = 1) (hc3 : 5003 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5003 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5004 (hc1 : 5004 % 4 = 1) (hc3 : 5004 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5004 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5005 (hc1 : 5005 % 4 = 1) (hc3 : 5005 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5005 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨22, 67, 2, 2, by norm_num⟩
private theorem exists_5006 (hc1 : 5006 % 4 = 1) (hc3 : 5006 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5006 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5007 (hc1 : 5007 % 4 = 1) (hc3 : 5007 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5007 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5008 (hc1 : 5008 % 4 = 1) (hc3 : 5008 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5008 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5009 (hc1 : 5009 % 4 = 1) (hc3 : 5009 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5009 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨28, 65, 0, 0, by norm_num⟩
private theorem exists_5010 (hc1 : 5010 % 4 = 1) (hc3 : 5010 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5010 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5011 (hc1 : 5011 % 4 = 1) (hc3 : 5011 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5011 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5012 (hc1 : 5012 % 4 = 1) (hc3 : 5012 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5012 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5013 (hc1 : 5013 % 4 = 1) (hc3 : 5013 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5013 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨42, 57, 0, 0, by norm_num⟩
private theorem exists_5014 (hc1 : 5014 % 4 = 1) (hc3 : 5014 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5014 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5015 (hc1 : 5015 % 4 = 1) (hc3 : 5015 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5015 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5016 (hc1 : 5016 % 4 = 1) (hc3 : 5016 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5016 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5017 (hc1 : 5017 % 4 = 1) (hc3 : 5017 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5017 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨16, 69, 0, 0, by norm_num⟩
private theorem exists_5018 (hc1 : 5018 % 4 = 1) (hc3 : 5018 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5018 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5019 (hc1 : 5019 % 4 = 1) (hc3 : 5019 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5019 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5020 (hc1 : 5020 % 4 = 1) (hc3 : 5020 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5020 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5021 (hc1 : 5021 % 4 = 1) (hc3 : 5021 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5021 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨11, 70, 0, 0, by norm_num⟩
private theorem exists_5022 (hc1 : 5022 % 4 = 1) (hc3 : 5022 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5022 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5023 (hc1 : 5023 % 4 = 1) (hc3 : 5023 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5023 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5024 (hc1 : 5024 % 4 = 1) (hc3 : 5024 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5024 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5025 (hc1 : 5025 % 4 = 1) (hc3 : 5025 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5025 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨20, 68, 1, 0, by norm_num⟩
private theorem exists_5026 (hc1 : 5026 % 4 = 1) (hc3 : 5026 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5026 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5027 (hc1 : 5027 % 4 = 1) (hc3 : 5027 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5027 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5028 (hc1 : 5028 % 4 = 1) (hc3 : 5028 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5028 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5029 (hc1 : 5029 % 4 = 1) (hc3 : 5029 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5029 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨42, 57, 2, 0, by norm_num⟩
private theorem exists_5030 (hc1 : 5030 % 4 = 1) (hc3 : 5030 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5030 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5031 (hc1 : 5031 % 4 = 1) (hc3 : 5031 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5031 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5032 (hc1 : 5032 % 4 = 1) (hc3 : 5032 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5032 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5033 (hc1 : 5033 % 4 = 1) (hc3 : 5033 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5033 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨26, 66, 1, 0, by norm_num⟩
private theorem exists_5034 (hc1 : 5034 % 4 = 1) (hc3 : 5034 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5034 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5035 (hc1 : 5035 % 4 = 1) (hc3 : 5035 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5035 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5036 (hc1 : 5036 % 4 = 1) (hc3 : 5036 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5036 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5037 (hc1 : 5037 % 4 = 1) (hc3 : 5037 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5037 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨11, 70, 2, 0, by norm_num⟩
private theorem exists_5038 (hc1 : 5038 % 4 = 1) (hc3 : 5038 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5038 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5039 (hc1 : 5039 % 4 = 1) (hc3 : 5039 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5039 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5040 (hc1 : 5040 % 4 = 1) (hc3 : 5040 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5040 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5041 (hc1 : 5041 % 4 = 1) (hc3 : 5041 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5041 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨0, 71, 0, 0, by norm_num⟩
private theorem exists_5042 (hc1 : 5042 % 4 = 1) (hc3 : 5042 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5042 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5043 (hc1 : 5043 % 4 = 1) (hc3 : 5043 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5043 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5044 (hc1 : 5044 % 4 = 1) (hc3 : 5044 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5044 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5045 (hc1 : 5045 % 4 = 1) (hc3 : 5045 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5045 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨2, 71, 0, 0, by norm_num⟩
private theorem exists_5046 (hc1 : 5046 % 4 = 1) (hc3 : 5046 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5046 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5047 (hc1 : 5047 % 4 = 1) (hc3 : 5047 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5047 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5048 (hc1 : 5048 % 4 = 1) (hc3 : 5048 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5048 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5049 (hc1 : 5049 % 4 = 1) (hc3 : 5049 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5049 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨26, 66, 2, 1, by norm_num⟩
private theorem exists_5050 (hc1 : 5050 % 4 = 1) (hc3 : 5050 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5050 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5051 (hc1 : 5051 % 4 = 1) (hc3 : 5051 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5051 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5052 (hc1 : 5052 % 4 = 1) (hc3 : 5052 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5052 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5053 (hc1 : 5053 % 4 = 1) (hc3 : 5053 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5053 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨11, 70, 2, 2, by norm_num⟩
private theorem exists_5054 (hc1 : 5054 % 4 = 1) (hc3 : 5054 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5054 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5055 (hc1 : 5055 % 4 = 1) (hc3 : 5055 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5055 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5056 (hc1 : 5056 % 4 = 1) (hc3 : 5056 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5056 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5057 (hc1 : 5057 % 4 = 1) (hc3 : 5057 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5057 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨4, 71, 0, 0, by norm_num⟩
private theorem exists_5058 (hc1 : 5058 % 4 = 1) (hc3 : 5058 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5058 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5059 (hc1 : 5059 % 4 = 1) (hc3 : 5059 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5059 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5060 (hc1 : 5060 % 4 = 1) (hc3 : 5060 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5060 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5061 (hc1 : 5061 % 4 = 1) (hc3 : 5061 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5061 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨2, 71, 2, 0, by norm_num⟩
private theorem exists_5062 (hc1 : 5062 % 4 = 1) (hc3 : 5062 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5062 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5063 (hc1 : 5063 % 4 = 1) (hc3 : 5063 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5063 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5064 (hc1 : 5064 % 4 = 1) (hc3 : 5064 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5064 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5065 (hc1 : 5065 % 4 = 1) (hc3 : 5065 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5065 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨21, 68, 0, 0, by norm_num⟩
private theorem exists_5066 (hc1 : 5066 % 4 = 1) (hc3 : 5066 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5066 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5067 (hc1 : 5067 % 4 = 1) (hc3 : 5067 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5067 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5068 (hc1 : 5068 % 4 = 1) (hc3 : 5068 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5068 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5069 (hc1 : 5069 % 4 = 1) (hc3 : 5069 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5069 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨13, 70, 0, 0, by norm_num⟩
private theorem exists_5070 (hc1 : 5070 % 4 = 1) (hc3 : 5070 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5070 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5071 (hc1 : 5071 % 4 = 1) (hc3 : 5071 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5071 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5072 (hc1 : 5072 % 4 = 1) (hc3 : 5072 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5072 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5073 (hc1 : 5073 % 4 = 1) (hc3 : 5073 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5073 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨44, 56, 1, 0, by norm_num⟩
private theorem exists_5074 (hc1 : 5074 % 4 = 1) (hc3 : 5074 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5074 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5075 (hc1 : 5075 % 4 = 1) (hc3 : 5075 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5075 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5076 (hc1 : 5076 % 4 = 1) (hc3 : 5076 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5076 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5077 (hc1 : 5077 % 4 = 1) (hc3 : 5077 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5077 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨6, 71, 0, 0, by norm_num⟩
private theorem exists_5078 (hc1 : 5078 % 4 = 1) (hc3 : 5078 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5078 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5079 (hc1 : 5079 % 4 = 1) (hc3 : 5079 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5079 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5080 (hc1 : 5080 % 4 = 1) (hc3 : 5080 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5080 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5081 (hc1 : 5081 % 4 = 1) (hc3 : 5081 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5081 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨40, 59, 0, 0, by norm_num⟩
private theorem exists_5082 (hc1 : 5082 % 4 = 1) (hc3 : 5082 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5082 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5083 (hc1 : 5083 % 4 = 1) (hc3 : 5083 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5083 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5084 (hc1 : 5084 % 4 = 1) (hc3 : 5084 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5084 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5085 (hc1 : 5085 % 4 = 1) (hc3 : 5085 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5085 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨18, 69, 0, 0, by norm_num⟩
private theorem exists_5086 (hc1 : 5086 % 4 = 1) (hc3 : 5086 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5086 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5087 (hc1 : 5087 % 4 = 1) (hc3 : 5087 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5087 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5088 (hc1 : 5088 % 4 = 1) (hc3 : 5088 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5088 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5089 (hc1 : 5089 % 4 = 1) (hc3 : 5089 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5089 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨44, 56, 2, 1, by norm_num⟩
private theorem exists_5090 (hc1 : 5090 % 4 = 1) (hc3 : 5090 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5090 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5091 (hc1 : 5091 % 4 = 1) (hc3 : 5091 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5091 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5092 (hc1 : 5092 % 4 = 1) (hc3 : 5092 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5092 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5093 (hc1 : 5093 % 4 = 1) (hc3 : 5093 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5093 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨6, 71, 2, 0, by norm_num⟩
private theorem exists_5094 (hc1 : 5094 % 4 = 1) (hc3 : 5094 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5094 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5095 (hc1 : 5095 % 4 = 1) (hc3 : 5095 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5095 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5096 (hc1 : 5096 % 4 = 1) (hc3 : 5096 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5096 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5097 (hc1 : 5097 % 4 = 1) (hc3 : 5097 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5097 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨14, 70, 1, 0, by norm_num⟩
private theorem exists_5098 (hc1 : 5098 % 4 = 1) (hc3 : 5098 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5098 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5099 (hc1 : 5099 % 4 = 1) (hc3 : 5099 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5099 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5100 (hc1 : 5100 % 4 = 1) (hc3 : 5100 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5100 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5101 (hc1 : 5101 % 4 = 1) (hc3 : 5101 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5101 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨50, 51, 0, 0, by norm_num⟩
private theorem exists_5102 (hc1 : 5102 % 4 = 1) (hc3 : 5102 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5102 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5103 (hc1 : 5103 % 4 = 1) (hc3 : 5103 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5103 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5104 (hc1 : 5104 % 4 = 1) (hc3 : 5104 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5104 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5105 (hc1 : 5105 % 4 = 1) (hc3 : 5105 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5105 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨8, 71, 0, 0, by norm_num⟩
private theorem exists_5106 (hc1 : 5106 % 4 = 1) (hc3 : 5106 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5106 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5107 (hc1 : 5107 % 4 = 1) (hc3 : 5107 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5107 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5108 (hc1 : 5108 % 4 = 1) (hc3 : 5108 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5108 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5109 (hc1 : 5109 % 4 = 1) (hc3 : 5109 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5109 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨22, 68, 1, 0, by norm_num⟩
private theorem exists_5110 (hc1 : 5110 % 4 = 1) (hc3 : 5110 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5110 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5111 (hc1 : 5111 % 4 = 1) (hc3 : 5111 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5111 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5112 (hc1 : 5112 % 4 = 1) (hc3 : 5112 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5112 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5113 (hc1 : 5113 % 4 = 1) (hc3 : 5113 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5113 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨48, 53, 0, 0, by norm_num⟩
private theorem exists_5114 (hc1 : 5114 % 4 = 1) (hc3 : 5114 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5114 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5115 (hc1 : 5115 % 4 = 1) (hc3 : 5115 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5115 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5116 (hc1 : 5116 % 4 = 1) (hc3 : 5116 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5116 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5117 (hc1 : 5117 % 4 = 1) (hc3 : 5117 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5117 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨50, 51, 2, 0, by norm_num⟩
private theorem exists_5118 (hc1 : 5118 % 4 = 1) (hc3 : 5118 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5118 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5119 (hc1 : 5119 % 4 = 1) (hc3 : 5119 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5119 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5120 (hc1 : 5120 % 4 = 1) (hc3 : 5120 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5120 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5121 (hc1 : 5121 % 4 = 1) (hc3 : 5121 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5121 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨39, 60, 0, 0, by norm_num⟩
private theorem exists_5122 (hc1 : 5122 % 4 = 1) (hc3 : 5122 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5122 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5123 (hc1 : 5123 % 4 = 1) (hc3 : 5123 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5123 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5124 (hc1 : 5124 % 4 = 1) (hc3 : 5124 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5124 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5125 (hc1 : 5125 % 4 = 1) (hc3 : 5125 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5125 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨15, 70, 0, 0, by norm_num⟩
private theorem exists_5126 (hc1 : 5126 % 4 = 1) (hc3 : 5126 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5126 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5127 (hc1 : 5127 % 4 = 1) (hc3 : 5127 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5127 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5128 (hc1 : 5128 % 4 = 1) (hc3 : 5128 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5128 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5129 (hc1 : 5129 % 4 = 1) (hc3 : 5129 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5129 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨42, 58, 1, 0, by norm_num⟩
private theorem exists_5130 (hc1 : 5130 % 4 = 1) (hc3 : 5130 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5130 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5131 (hc1 : 5131 % 4 = 1) (hc3 : 5131 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5131 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5132 (hc1 : 5132 % 4 = 1) (hc3 : 5132 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5132 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5133 (hc1 : 5133 % 4 = 1) (hc3 : 5133 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5133 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨50, 51, 2, 2, by norm_num⟩
private theorem exists_5134 (hc1 : 5134 % 4 = 1) (hc3 : 5134 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5134 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5135 (hc1 : 5135 % 4 = 1) (hc3 : 5135 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5135 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5136 (hc1 : 5136 % 4 = 1) (hc3 : 5136 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5136 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5137 (hc1 : 5137 % 4 = 1) (hc3 : 5137 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5137 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨39, 60, 2, 0, by norm_num⟩
private theorem exists_5138 (hc1 : 5138 % 4 = 1) (hc3 : 5138 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5138 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5139 (hc1 : 5139 % 4 = 1) (hc3 : 5139 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5139 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5140 (hc1 : 5140 % 4 = 1) (hc3 : 5140 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5140 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5141 (hc1 : 5141 % 4 = 1) (hc3 : 5141 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5141 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨10, 71, 0, 0, by norm_num⟩
private theorem exists_5142 (hc1 : 5142 % 4 = 1) (hc3 : 5142 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5142 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5143 (hc1 : 5143 % 4 = 1) (hc3 : 5143 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5143 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5144 (hc1 : 5144 % 4 = 1) (hc3 : 5144 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5144 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5145 (hc1 : 5145 % 4 = 1) (hc3 : 5145 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5145 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨42, 58, 2, 1, by norm_num⟩
private theorem exists_5146 (hc1 : 5146 % 4 = 1) (hc3 : 5146 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5146 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5147 (hc1 : 5147 % 4 = 1) (hc3 : 5147 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5147 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5148 (hc1 : 5148 % 4 = 1) (hc3 : 5148 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5148 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5149 (hc1 : 5149 % 4 = 1) (hc3 : 5149 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5149 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨34, 61, 4, 2, by norm_num⟩
private theorem exists_5150 (hc1 : 5150 % 4 = 1) (hc3 : 5150 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5150 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5151 (hc1 : 5151 % 4 = 1) (hc3 : 5151 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5151 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5152 (hc1 : 5152 % 4 = 1) (hc3 : 5152 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5152 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5153 (hc1 : 5153 % 4 = 1) (hc3 : 5153 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5153 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨23, 68, 0, 0, by norm_num⟩
private theorem exists_5154 (hc1 : 5154 % 4 = 1) (hc3 : 5154 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5154 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5155 (hc1 : 5155 % 4 = 1) (hc3 : 5155 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5155 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5156 (hc1 : 5156 % 4 = 1) (hc3 : 5156 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5156 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5157 (hc1 : 5157 % 4 = 1) (hc3 : 5157 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5157 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨16, 70, 1, 0, by norm_num⟩
private theorem exists_5158 (hc1 : 5158 % 4 = 1) (hc3 : 5158 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5158 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5159 (hc1 : 5159 % 4 = 1) (hc3 : 5159 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5159 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5160 (hc1 : 5160 % 4 = 1) (hc3 : 5160 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5160 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5161 (hc1 : 5161 % 4 = 1) (hc3 : 5161 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5161 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨20, 69, 0, 0, by norm_num⟩
private theorem exists_5162 (hc1 : 5162 % 4 = 1) (hc3 : 5162 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5162 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5163 (hc1 : 5163 % 4 = 1) (hc3 : 5163 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5163 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5164 (hc1 : 5164 % 4 = 1) (hc3 : 5164 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5164 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5165 (hc1 : 5165 % 4 = 1) (hc3 : 5165 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5165 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨26, 67, 0, 0, by norm_num⟩
private theorem exists_5166 (hc1 : 5166 % 4 = 1) (hc3 : 5166 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5166 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5167 (hc1 : 5167 % 4 = 1) (hc3 : 5167 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5167 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5168 (hc1 : 5168 % 4 = 1) (hc3 : 5168 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5168 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5169 (hc1 : 5169 % 4 = 1) (hc3 : 5169 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5169 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨23, 68, 2, 0, by norm_num⟩
private theorem exists_5170 (hc1 : 5170 % 4 = 1) (hc3 : 5170 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5170 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5171 (hc1 : 5171 % 4 = 1) (hc3 : 5171 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5171 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5172 (hc1 : 5172 % 4 = 1) (hc3 : 5172 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5172 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5173 (hc1 : 5173 % 4 = 1) (hc3 : 5173 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5173 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨16, 70, 2, 1, by norm_num⟩
private theorem exists_5174 (hc1 : 5174 % 4 = 1) (hc3 : 5174 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5174 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5175 (hc1 : 5175 % 4 = 1) (hc3 : 5175 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5175 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5176 (hc1 : 5176 % 4 = 1) (hc3 : 5176 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5176 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5177 (hc1 : 5177 % 4 = 1) (hc3 : 5177 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5177 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨20, 69, 2, 0, by norm_num⟩
private theorem exists_5178 (hc1 : 5178 % 4 = 1) (hc3 : 5178 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5178 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5179 (hc1 : 5179 % 4 = 1) (hc3 : 5179 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5179 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5180 (hc1 : 5180 % 4 = 1) (hc3 : 5180 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5180 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5181 (hc1 : 5181 % 4 = 1) (hc3 : 5181 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5181 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨26, 67, 2, 0, by norm_num⟩
private theorem exists_5182 (hc1 : 5182 % 4 = 1) (hc3 : 5182 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5182 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5183 (hc1 : 5183 % 4 = 1) (hc3 : 5183 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5183 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5184 (hc1 : 5184 % 4 = 1) (hc3 : 5184 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5184 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5185 (hc1 : 5185 % 4 = 1) (hc3 : 5185 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5185 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨1, 72, 0, 0, by norm_num⟩
private theorem exists_5186 (hc1 : 5186 % 4 = 1) (hc3 : 5186 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5186 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5187 (hc1 : 5187 % 4 = 1) (hc3 : 5187 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5187 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5188 (hc1 : 5188 % 4 = 1) (hc3 : 5188 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5188 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5189 (hc1 : 5189 % 4 = 1) (hc3 : 5189 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5189 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨17, 70, 0, 0, by norm_num⟩
private theorem exists_5190 (hc1 : 5190 % 4 = 1) (hc3 : 5190 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5190 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5191 (hc1 : 5191 % 4 = 1) (hc3 : 5191 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5191 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5192 (hc1 : 5192 % 4 = 1) (hc3 : 5192 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5192 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5193 (hc1 : 5193 % 4 = 1) (hc3 : 5193 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5193 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨3, 72, 0, 0, by norm_num⟩
private theorem exists_5194 (hc1 : 5194 % 4 = 1) (hc3 : 5194 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5194 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5195 (hc1 : 5195 % 4 = 1) (hc3 : 5195 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5195 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5196 (hc1 : 5196 % 4 = 1) (hc3 : 5196 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5196 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5197 (hc1 : 5197 % 4 = 1) (hc3 : 5197 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5197 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨29, 66, 0, 0, by norm_num⟩
private theorem exists_5198 (hc1 : 5198 % 4 = 1) (hc3 : 5198 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5198 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5199 (hc1 : 5199 % 4 = 1) (hc3 : 5199 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5199 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5200 (hc1 : 5200 % 4 = 1) (hc3 : 5200 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5200 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5201 (hc1 : 5201 % 4 = 1) (hc3 : 5201 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5201 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨4, 72, 1, 0, by norm_num⟩
private theorem exists_5202 (hc1 : 5202 % 4 = 1) (hc3 : 5202 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5202 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5203 (hc1 : 5203 % 4 = 1) (hc3 : 5203 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5203 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5204 (hc1 : 5204 % 4 = 1) (hc3 : 5204 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5204 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5205 (hc1 : 5205 % 4 = 1) (hc3 : 5205 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5205 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨50, 52, 1, 0, by norm_num⟩
private theorem exists_5206 (hc1 : 5206 % 4 = 1) (hc3 : 5206 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5206 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5207 (hc1 : 5207 % 4 = 1) (hc3 : 5207 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5207 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5208 (hc1 : 5208 % 4 = 1) (hc3 : 5208 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5208 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5209 (hc1 : 5209 % 4 = 1) (hc3 : 5209 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5209 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨5, 72, 0, 0, by norm_num⟩
private theorem exists_5210 (hc1 : 5210 % 4 = 1) (hc3 : 5210 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5210 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5211 (hc1 : 5211 % 4 = 1) (hc3 : 5211 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5211 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5212 (hc1 : 5212 % 4 = 1) (hc3 : 5212 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5212 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5213 (hc1 : 5213 % 4 = 1) (hc3 : 5213 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5213 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨37, 62, 0, 0, by norm_num⟩
private theorem exists_5214 (hc1 : 5214 % 4 = 1) (hc3 : 5214 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5214 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5215 (hc1 : 5215 % 4 = 1) (hc3 : 5215 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5215 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5216 (hc1 : 5216 % 4 = 1) (hc3 : 5216 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5216 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5217 (hc1 : 5217 % 4 = 1) (hc3 : 5217 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5217 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨4, 72, 2, 1, by norm_num⟩
private theorem exists_5218 (hc1 : 5218 % 4 = 1) (hc3 : 5218 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5218 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5219 (hc1 : 5219 % 4 = 1) (hc3 : 5219 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5219 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5220 (hc1 : 5220 % 4 = 1) (hc3 : 5220 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5220 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5221 (hc1 : 5221 % 4 = 1) (hc3 : 5221 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5221 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨6, 72, 1, 0, by norm_num⟩
private theorem exists_5222 (hc1 : 5222 % 4 = 1) (hc3 : 5222 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5222 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5223 (hc1 : 5223 % 4 = 1) (hc3 : 5223 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5223 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5224 (hc1 : 5224 % 4 = 1) (hc3 : 5224 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5224 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5225 (hc1 : 5225 % 4 = 1) (hc3 : 5225 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5225 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨18, 70, 1, 0, by norm_num⟩
private theorem exists_5226 (hc1 : 5226 % 4 = 1) (hc3 : 5226 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5226 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5227 (hc1 : 5227 % 4 = 1) (hc3 : 5227 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5227 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5228 (hc1 : 5228 % 4 = 1) (hc3 : 5228 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5228 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5229 (hc1 : 5229 % 4 = 1) (hc3 : 5229 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5229 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨37, 62, 2, 0, by norm_num⟩
private theorem exists_5230 (hc1 : 5230 % 4 = 1) (hc3 : 5230 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5230 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5231 (hc1 : 5231 % 4 = 1) (hc3 : 5231 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5231 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5232 (hc1 : 5232 % 4 = 1) (hc3 : 5232 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5232 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5233 (hc1 : 5233 % 4 = 1) (hc3 : 5233 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5233 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨7, 72, 0, 0, by norm_num⟩
private theorem exists_5234 (hc1 : 5234 % 4 = 1) (hc3 : 5234 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5234 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5235 (hc1 : 5235 % 4 = 1) (hc3 : 5235 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5235 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5236 (hc1 : 5236 % 4 = 1) (hc3 : 5236 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5236 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5237 (hc1 : 5237 % 4 = 1) (hc3 : 5237 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5237 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨14, 71, 0, 0, by norm_num⟩
private theorem exists_5238 (hc1 : 5238 % 4 = 1) (hc3 : 5238 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5238 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5239 (hc1 : 5239 % 4 = 1) (hc3 : 5239 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5239 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5240 (hc1 : 5240 % 4 = 1) (hc3 : 5240 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5240 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5241 (hc1 : 5241 % 4 = 1) (hc3 : 5241 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5241 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨18, 70, 2, 1, by norm_num⟩
private theorem exists_5242 (hc1 : 5242 % 4 = 1) (hc3 : 5242 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5242 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5243 (hc1 : 5243 % 4 = 1) (hc3 : 5243 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5243 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5244 (hc1 : 5244 % 4 = 1) (hc3 : 5244 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5244 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5245 (hc1 : 5245 % 4 = 1) (hc3 : 5245 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5245 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨22, 69, 0, 0, by norm_num⟩
private theorem exists_5246 (hc1 : 5246 % 4 = 1) (hc3 : 5246 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5246 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5247 (hc1 : 5247 % 4 = 1) (hc3 : 5247 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5247 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5248 (hc1 : 5248 % 4 = 1) (hc3 : 5248 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5248 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5249 (hc1 : 5249 % 4 = 1) (hc3 : 5249 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5249 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨25, 68, 0, 0, by norm_num⟩
private theorem exists_5250 (hc1 : 5250 % 4 = 1) (hc3 : 5250 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5250 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5251 (hc1 : 5251 % 4 = 1) (hc3 : 5251 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5251 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5252 (hc1 : 5252 % 4 = 1) (hc3 : 5252 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5252 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5253 (hc1 : 5253 % 4 = 1) (hc3 : 5253 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5253 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨34, 64, 1, 0, by norm_num⟩
private theorem exists_5254 (hc1 : 5254 % 4 = 1) (hc3 : 5254 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5254 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5255 (hc1 : 5255 % 4 = 1) (hc3 : 5255 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5255 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5256 (hc1 : 5256 % 4 = 1) (hc3 : 5256 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5256 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5257 (hc1 : 5257 % 4 = 1) (hc3 : 5257 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5257 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨30, 66, 1, 0, by norm_num⟩
private theorem exists_5258 (hc1 : 5258 % 4 = 1) (hc3 : 5258 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5258 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5259 (hc1 : 5259 % 4 = 1) (hc3 : 5259 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5259 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5260 (hc1 : 5260 % 4 = 1) (hc3 : 5260 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5260 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5261 (hc1 : 5261 % 4 = 1) (hc3 : 5261 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5261 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨19, 70, 0, 0, by norm_num⟩
private theorem exists_5262 (hc1 : 5262 % 4 = 1) (hc3 : 5262 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5262 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5263 (hc1 : 5263 % 4 = 1) (hc3 : 5263 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5263 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5264 (hc1 : 5264 % 4 = 1) (hc3 : 5264 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5264 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5265 (hc1 : 5265 % 4 = 1) (hc3 : 5265 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5265 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨9, 72, 0, 0, by norm_num⟩
private theorem exists_5266 (hc1 : 5266 % 4 = 1) (hc3 : 5266 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5266 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5267 (hc1 : 5267 % 4 = 1) (hc3 : 5267 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5267 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5268 (hc1 : 5268 % 4 = 1) (hc3 : 5268 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5268 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5269 (hc1 : 5269 % 4 = 1) (hc3 : 5269 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5269 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨34, 64, 2, 1, by norm_num⟩
private theorem exists_5270 (hc1 : 5270 % 4 = 1) (hc3 : 5270 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5270 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5271 (hc1 : 5271 % 4 = 1) (hc3 : 5271 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5271 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5272 (hc1 : 5272 % 4 = 1) (hc3 : 5272 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5272 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5273 (hc1 : 5273 % 4 = 1) (hc3 : 5273 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5273 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨28, 67, 0, 0, by norm_num⟩
private theorem exists_5274 (hc1 : 5274 % 4 = 1) (hc3 : 5274 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5274 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5275 (hc1 : 5275 % 4 = 1) (hc3 : 5275 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5275 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5276 (hc1 : 5276 % 4 = 1) (hc3 : 5276 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5276 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5277 (hc1 : 5277 % 4 = 1) (hc3 : 5277 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5277 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨19, 70, 2, 0, by norm_num⟩
private theorem exists_5278 (hc1 : 5278 % 4 = 1) (hc3 : 5278 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5278 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5279 (hc1 : 5279 % 4 = 1) (hc3 : 5279 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5279 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5280 (hc1 : 5280 % 4 = 1) (hc3 : 5280 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5280 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5281 (hc1 : 5281 % 4 = 1) (hc3 : 5281 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5281 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨41, 60, 0, 0, by norm_num⟩
private theorem exists_5282 (hc1 : 5282 % 4 = 1) (hc3 : 5282 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5282 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5283 (hc1 : 5283 % 4 = 1) (hc3 : 5283 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5283 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5284 (hc1 : 5284 % 4 = 1) (hc3 : 5284 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5284 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5285 (hc1 : 5285 % 4 = 1) (hc3 : 5285 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5285 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨10, 72, 1, 0, by norm_num⟩
private theorem exists_5286 (hc1 : 5286 % 4 = 1) (hc3 : 5286 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5286 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5287 (hc1 : 5287 % 4 = 1) (hc3 : 5287 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5287 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5288 (hc1 : 5288 % 4 = 1) (hc3 : 5288 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5288 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5289 (hc1 : 5289 % 4 = 1) (hc3 : 5289 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5289 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨38, 62, 1, 0, by norm_num⟩
private theorem exists_5290 (hc1 : 5290 % 4 = 1) (hc3 : 5290 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5290 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5291 (hc1 : 5291 % 4 = 1) (hc3 : 5291 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5291 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5292 (hc1 : 5292 % 4 = 1) (hc3 : 5292 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5292 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5293 (hc1 : 5293 % 4 = 1) (hc3 : 5293 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5293 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨19, 70, 2, 2, by norm_num⟩
private theorem exists_5294 (hc1 : 5294 % 4 = 1) (hc3 : 5294 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5294 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5295 (hc1 : 5295 % 4 = 1) (hc3 : 5295 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5295 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5296 (hc1 : 5296 % 4 = 1) (hc3 : 5296 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5296 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5297 (hc1 : 5297 % 4 = 1) (hc3 : 5297 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5297 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨16, 71, 0, 0, by norm_num⟩
private theorem exists_5298 (hc1 : 5298 % 4 = 1) (hc3 : 5298 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5298 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5299 (hc1 : 5299 % 4 = 1) (hc3 : 5299 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5299 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_5300 (hc1 : 5300 % 4 = 1) (hc3 : 5300 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 5300 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_block_5001_5020 (m : ℕ) (hlo : 5001 ≤ m) (hhi : m ≤ 5020) (hc1 : m % 4 = 1) (hc3 : m ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, m = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 := by
  interval_cases m
  · exact exists_5001 hc1 hc3
  · exact exists_5002 hc1 hc3
  · exact exists_5003 hc1 hc3
  · exact exists_5004 hc1 hc3
  · exact exists_5005 hc1 hc3
  · exact exists_5006 hc1 hc3
  · exact exists_5007 hc1 hc3
  · exact exists_5008 hc1 hc3
  · exact exists_5009 hc1 hc3
  · exact exists_5010 hc1 hc3
  · exact exists_5011 hc1 hc3
  · exact exists_5012 hc1 hc3
  · exact exists_5013 hc1 hc3
  · exact exists_5014 hc1 hc3
  · exact exists_5015 hc1 hc3
  · exact exists_5016 hc1 hc3
  · exact exists_5017 hc1 hc3
  · exact exists_5018 hc1 hc3
  · exact exists_5019 hc1 hc3
  · exact exists_5020 hc1 hc3
private theorem exists_block_5021_5040 (m : ℕ) (hlo : 5021 ≤ m) (hhi : m ≤ 5040) (hc1 : m % 4 = 1) (hc3 : m ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, m = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 := by
  interval_cases m
  · exact exists_5021 hc1 hc3
  · exact exists_5022 hc1 hc3
  · exact exists_5023 hc1 hc3
  · exact exists_5024 hc1 hc3
  · exact exists_5025 hc1 hc3
  · exact exists_5026 hc1 hc3
  · exact exists_5027 hc1 hc3
  · exact exists_5028 hc1 hc3
  · exact exists_5029 hc1 hc3
  · exact exists_5030 hc1 hc3
  · exact exists_5031 hc1 hc3
  · exact exists_5032 hc1 hc3
  · exact exists_5033 hc1 hc3
  · exact exists_5034 hc1 hc3
  · exact exists_5035 hc1 hc3
  · exact exists_5036 hc1 hc3
  · exact exists_5037 hc1 hc3
  · exact exists_5038 hc1 hc3
  · exact exists_5039 hc1 hc3
  · exact exists_5040 hc1 hc3
private theorem exists_block_5041_5060 (m : ℕ) (hlo : 5041 ≤ m) (hhi : m ≤ 5060) (hc1 : m % 4 = 1) (hc3 : m ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, m = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 := by
  interval_cases m
  · exact exists_5041 hc1 hc3
  · exact exists_5042 hc1 hc3
  · exact exists_5043 hc1 hc3
  · exact exists_5044 hc1 hc3
  · exact exists_5045 hc1 hc3
  · exact exists_5046 hc1 hc3
  · exact exists_5047 hc1 hc3
  · exact exists_5048 hc1 hc3
  · exact exists_5049 hc1 hc3
  · exact exists_5050 hc1 hc3
  · exact exists_5051 hc1 hc3
  · exact exists_5052 hc1 hc3
  · exact exists_5053 hc1 hc3
  · exact exists_5054 hc1 hc3
  · exact exists_5055 hc1 hc3
  · exact exists_5056 hc1 hc3
  · exact exists_5057 hc1 hc3
  · exact exists_5058 hc1 hc3
  · exact exists_5059 hc1 hc3
  · exact exists_5060 hc1 hc3
private theorem exists_block_5061_5080 (m : ℕ) (hlo : 5061 ≤ m) (hhi : m ≤ 5080) (hc1 : m % 4 = 1) (hc3 : m ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, m = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 := by
  interval_cases m
  · exact exists_5061 hc1 hc3
  · exact exists_5062 hc1 hc3
  · exact exists_5063 hc1 hc3
  · exact exists_5064 hc1 hc3
  · exact exists_5065 hc1 hc3
  · exact exists_5066 hc1 hc3
  · exact exists_5067 hc1 hc3
  · exact exists_5068 hc1 hc3
  · exact exists_5069 hc1 hc3
  · exact exists_5070 hc1 hc3
  · exact exists_5071 hc1 hc3
  · exact exists_5072 hc1 hc3
  · exact exists_5073 hc1 hc3
  · exact exists_5074 hc1 hc3
  · exact exists_5075 hc1 hc3
  · exact exists_5076 hc1 hc3
  · exact exists_5077 hc1 hc3
  · exact exists_5078 hc1 hc3
  · exact exists_5079 hc1 hc3
  · exact exists_5080 hc1 hc3
private theorem exists_block_5081_5100 (m : ℕ) (hlo : 5081 ≤ m) (hhi : m ≤ 5100) (hc1 : m % 4 = 1) (hc3 : m ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, m = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 := by
  interval_cases m
  · exact exists_5081 hc1 hc3
  · exact exists_5082 hc1 hc3
  · exact exists_5083 hc1 hc3
  · exact exists_5084 hc1 hc3
  · exact exists_5085 hc1 hc3
  · exact exists_5086 hc1 hc3
  · exact exists_5087 hc1 hc3
  · exact exists_5088 hc1 hc3
  · exact exists_5089 hc1 hc3
  · exact exists_5090 hc1 hc3
  · exact exists_5091 hc1 hc3
  · exact exists_5092 hc1 hc3
  · exact exists_5093 hc1 hc3
  · exact exists_5094 hc1 hc3
  · exact exists_5095 hc1 hc3
  · exact exists_5096 hc1 hc3
  · exact exists_5097 hc1 hc3
  · exact exists_5098 hc1 hc3
  · exact exists_5099 hc1 hc3
  · exact exists_5100 hc1 hc3
private theorem exists_block_5101_5120 (m : ℕ) (hlo : 5101 ≤ m) (hhi : m ≤ 5120) (hc1 : m % 4 = 1) (hc3 : m ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, m = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 := by
  interval_cases m
  · exact exists_5101 hc1 hc3
  · exact exists_5102 hc1 hc3
  · exact exists_5103 hc1 hc3
  · exact exists_5104 hc1 hc3
  · exact exists_5105 hc1 hc3
  · exact exists_5106 hc1 hc3
  · exact exists_5107 hc1 hc3
  · exact exists_5108 hc1 hc3
  · exact exists_5109 hc1 hc3
  · exact exists_5110 hc1 hc3
  · exact exists_5111 hc1 hc3
  · exact exists_5112 hc1 hc3
  · exact exists_5113 hc1 hc3
  · exact exists_5114 hc1 hc3
  · exact exists_5115 hc1 hc3
  · exact exists_5116 hc1 hc3
  · exact exists_5117 hc1 hc3
  · exact exists_5118 hc1 hc3
  · exact exists_5119 hc1 hc3
  · exact exists_5120 hc1 hc3
private theorem exists_block_5121_5140 (m : ℕ) (hlo : 5121 ≤ m) (hhi : m ≤ 5140) (hc1 : m % 4 = 1) (hc3 : m ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, m = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 := by
  interval_cases m
  · exact exists_5121 hc1 hc3
  · exact exists_5122 hc1 hc3
  · exact exists_5123 hc1 hc3
  · exact exists_5124 hc1 hc3
  · exact exists_5125 hc1 hc3
  · exact exists_5126 hc1 hc3
  · exact exists_5127 hc1 hc3
  · exact exists_5128 hc1 hc3
  · exact exists_5129 hc1 hc3
  · exact exists_5130 hc1 hc3
  · exact exists_5131 hc1 hc3
  · exact exists_5132 hc1 hc3
  · exact exists_5133 hc1 hc3
  · exact exists_5134 hc1 hc3
  · exact exists_5135 hc1 hc3
  · exact exists_5136 hc1 hc3
  · exact exists_5137 hc1 hc3
  · exact exists_5138 hc1 hc3
  · exact exists_5139 hc1 hc3
  · exact exists_5140 hc1 hc3
private theorem exists_block_5141_5160 (m : ℕ) (hlo : 5141 ≤ m) (hhi : m ≤ 5160) (hc1 : m % 4 = 1) (hc3 : m ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, m = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 := by
  interval_cases m
  · exact exists_5141 hc1 hc3
  · exact exists_5142 hc1 hc3
  · exact exists_5143 hc1 hc3
  · exact exists_5144 hc1 hc3
  · exact exists_5145 hc1 hc3
  · exact exists_5146 hc1 hc3
  · exact exists_5147 hc1 hc3
  · exact exists_5148 hc1 hc3
  · exact exists_5149 hc1 hc3
  · exact exists_5150 hc1 hc3
  · exact exists_5151 hc1 hc3
  · exact exists_5152 hc1 hc3
  · exact exists_5153 hc1 hc3
  · exact exists_5154 hc1 hc3
  · exact exists_5155 hc1 hc3
  · exact exists_5156 hc1 hc3
  · exact exists_5157 hc1 hc3
  · exact exists_5158 hc1 hc3
  · exact exists_5159 hc1 hc3
  · exact exists_5160 hc1 hc3
private theorem exists_block_5161_5180 (m : ℕ) (hlo : 5161 ≤ m) (hhi : m ≤ 5180) (hc1 : m % 4 = 1) (hc3 : m ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, m = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 := by
  interval_cases m
  · exact exists_5161 hc1 hc3
  · exact exists_5162 hc1 hc3
  · exact exists_5163 hc1 hc3
  · exact exists_5164 hc1 hc3
  · exact exists_5165 hc1 hc3
  · exact exists_5166 hc1 hc3
  · exact exists_5167 hc1 hc3
  · exact exists_5168 hc1 hc3
  · exact exists_5169 hc1 hc3
  · exact exists_5170 hc1 hc3
  · exact exists_5171 hc1 hc3
  · exact exists_5172 hc1 hc3
  · exact exists_5173 hc1 hc3
  · exact exists_5174 hc1 hc3
  · exact exists_5175 hc1 hc3
  · exact exists_5176 hc1 hc3
  · exact exists_5177 hc1 hc3
  · exact exists_5178 hc1 hc3
  · exact exists_5179 hc1 hc3
  · exact exists_5180 hc1 hc3
private theorem exists_block_5181_5200 (m : ℕ) (hlo : 5181 ≤ m) (hhi : m ≤ 5200) (hc1 : m % 4 = 1) (hc3 : m ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, m = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 := by
  interval_cases m
  · exact exists_5181 hc1 hc3
  · exact exists_5182 hc1 hc3
  · exact exists_5183 hc1 hc3
  · exact exists_5184 hc1 hc3
  · exact exists_5185 hc1 hc3
  · exact exists_5186 hc1 hc3
  · exact exists_5187 hc1 hc3
  · exact exists_5188 hc1 hc3
  · exact exists_5189 hc1 hc3
  · exact exists_5190 hc1 hc3
  · exact exists_5191 hc1 hc3
  · exact exists_5192 hc1 hc3
  · exact exists_5193 hc1 hc3
  · exact exists_5194 hc1 hc3
  · exact exists_5195 hc1 hc3
  · exact exists_5196 hc1 hc3
  · exact exists_5197 hc1 hc3
  · exact exists_5198 hc1 hc3
  · exact exists_5199 hc1 hc3
  · exact exists_5200 hc1 hc3
private theorem exists_block_5201_5220 (m : ℕ) (hlo : 5201 ≤ m) (hhi : m ≤ 5220) (hc1 : m % 4 = 1) (hc3 : m ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, m = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 := by
  interval_cases m
  · exact exists_5201 hc1 hc3
  · exact exists_5202 hc1 hc3
  · exact exists_5203 hc1 hc3
  · exact exists_5204 hc1 hc3
  · exact exists_5205 hc1 hc3
  · exact exists_5206 hc1 hc3
  · exact exists_5207 hc1 hc3
  · exact exists_5208 hc1 hc3
  · exact exists_5209 hc1 hc3
  · exact exists_5210 hc1 hc3
  · exact exists_5211 hc1 hc3
  · exact exists_5212 hc1 hc3
  · exact exists_5213 hc1 hc3
  · exact exists_5214 hc1 hc3
  · exact exists_5215 hc1 hc3
  · exact exists_5216 hc1 hc3
  · exact exists_5217 hc1 hc3
  · exact exists_5218 hc1 hc3
  · exact exists_5219 hc1 hc3
  · exact exists_5220 hc1 hc3
private theorem exists_block_5221_5240 (m : ℕ) (hlo : 5221 ≤ m) (hhi : m ≤ 5240) (hc1 : m % 4 = 1) (hc3 : m ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, m = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 := by
  interval_cases m
  · exact exists_5221 hc1 hc3
  · exact exists_5222 hc1 hc3
  · exact exists_5223 hc1 hc3
  · exact exists_5224 hc1 hc3
  · exact exists_5225 hc1 hc3
  · exact exists_5226 hc1 hc3
  · exact exists_5227 hc1 hc3
  · exact exists_5228 hc1 hc3
  · exact exists_5229 hc1 hc3
  · exact exists_5230 hc1 hc3
  · exact exists_5231 hc1 hc3
  · exact exists_5232 hc1 hc3
  · exact exists_5233 hc1 hc3
  · exact exists_5234 hc1 hc3
  · exact exists_5235 hc1 hc3
  · exact exists_5236 hc1 hc3
  · exact exists_5237 hc1 hc3
  · exact exists_5238 hc1 hc3
  · exact exists_5239 hc1 hc3
  · exact exists_5240 hc1 hc3
private theorem exists_block_5241_5260 (m : ℕ) (hlo : 5241 ≤ m) (hhi : m ≤ 5260) (hc1 : m % 4 = 1) (hc3 : m ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, m = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 := by
  interval_cases m
  · exact exists_5241 hc1 hc3
  · exact exists_5242 hc1 hc3
  · exact exists_5243 hc1 hc3
  · exact exists_5244 hc1 hc3
  · exact exists_5245 hc1 hc3
  · exact exists_5246 hc1 hc3
  · exact exists_5247 hc1 hc3
  · exact exists_5248 hc1 hc3
  · exact exists_5249 hc1 hc3
  · exact exists_5250 hc1 hc3
  · exact exists_5251 hc1 hc3
  · exact exists_5252 hc1 hc3
  · exact exists_5253 hc1 hc3
  · exact exists_5254 hc1 hc3
  · exact exists_5255 hc1 hc3
  · exact exists_5256 hc1 hc3
  · exact exists_5257 hc1 hc3
  · exact exists_5258 hc1 hc3
  · exact exists_5259 hc1 hc3
  · exact exists_5260 hc1 hc3
private theorem exists_block_5261_5280 (m : ℕ) (hlo : 5261 ≤ m) (hhi : m ≤ 5280) (hc1 : m % 4 = 1) (hc3 : m ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, m = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 := by
  interval_cases m
  · exact exists_5261 hc1 hc3
  · exact exists_5262 hc1 hc3
  · exact exists_5263 hc1 hc3
  · exact exists_5264 hc1 hc3
  · exact exists_5265 hc1 hc3
  · exact exists_5266 hc1 hc3
  · exact exists_5267 hc1 hc3
  · exact exists_5268 hc1 hc3
  · exact exists_5269 hc1 hc3
  · exact exists_5270 hc1 hc3
  · exact exists_5271 hc1 hc3
  · exact exists_5272 hc1 hc3
  · exact exists_5273 hc1 hc3
  · exact exists_5274 hc1 hc3
  · exact exists_5275 hc1 hc3
  · exact exists_5276 hc1 hc3
  · exact exists_5277 hc1 hc3
  · exact exists_5278 hc1 hc3
  · exact exists_5279 hc1 hc3
  · exact exists_5280 hc1 hc3
private theorem exists_block_5281_5300 (m : ℕ) (hlo : 5281 ≤ m) (hhi : m ≤ 5300) (hc1 : m % 4 = 1) (hc3 : m ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, m = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 := by
  interval_cases m
  · exact exists_5281 hc1 hc3
  · exact exists_5282 hc1 hc3
  · exact exists_5283 hc1 hc3
  · exact exists_5284 hc1 hc3
  · exact exists_5285 hc1 hc3
  · exact exists_5286 hc1 hc3
  · exact exists_5287 hc1 hc3
  · exact exists_5288 hc1 hc3
  · exact exists_5289 hc1 hc3
  · exact exists_5290 hc1 hc3
  · exact exists_5291 hc1 hc3
  · exact exists_5292 hc1 hc3
  · exact exists_5293 hc1 hc3
  · exact exists_5294 hc1 hc3
  · exact exists_5295 hc1 hc3
  · exact exists_5296 hc1 hc3
  · exact exists_5297 hc1 hc3
  · exact exists_5298 hc1 hc3
  · exact exists_5299 hc1 hc3
  · exact exists_5300 hc1 hc3

private theorem exists_of_range (m : ℕ) (hn : 5000 < m) (hN : m ≤ 5300) (hc1 : m % 4 = 1) (hc3 : m ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, m = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 := by
  rcases Nat.lt_or_ge m 5021 with h5021 | h5021
  · exact exists_block_5001_5020 m (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h5021) hc1 hc3
  rcases Nat.lt_or_ge m 5041 with h5041 | h5041
  · exact exists_block_5021_5040 m h5021 (Nat.lt_succ_iff.mp h5041) hc1 hc3
  rcases Nat.lt_or_ge m 5061 with h5061 | h5061
  · exact exists_block_5041_5060 m h5041 (Nat.lt_succ_iff.mp h5061) hc1 hc3
  rcases Nat.lt_or_ge m 5081 with h5081 | h5081
  · exact exists_block_5061_5080 m h5061 (Nat.lt_succ_iff.mp h5081) hc1 hc3
  rcases Nat.lt_or_ge m 5101 with h5101 | h5101
  · exact exists_block_5081_5100 m h5081 (Nat.lt_succ_iff.mp h5101) hc1 hc3
  rcases Nat.lt_or_ge m 5121 with h5121 | h5121
  · exact exists_block_5101_5120 m h5101 (Nat.lt_succ_iff.mp h5121) hc1 hc3
  rcases Nat.lt_or_ge m 5141 with h5141 | h5141
  · exact exists_block_5121_5140 m h5121 (Nat.lt_succ_iff.mp h5141) hc1 hc3
  rcases Nat.lt_or_ge m 5161 with h5161 | h5161
  · exact exists_block_5141_5160 m h5141 (Nat.lt_succ_iff.mp h5161) hc1 hc3
  rcases Nat.lt_or_ge m 5181 with h5181 | h5181
  · exact exists_block_5161_5180 m h5161 (Nat.lt_succ_iff.mp h5181) hc1 hc3
  rcases Nat.lt_or_ge m 5201 with h5201 | h5201
  · exact exists_block_5181_5200 m h5181 (Nat.lt_succ_iff.mp h5201) hc1 hc3
  rcases Nat.lt_or_ge m 5221 with h5221 | h5221
  · exact exists_block_5201_5220 m h5201 (Nat.lt_succ_iff.mp h5221) hc1 hc3
  rcases Nat.lt_or_ge m 5241 with h5241 | h5241
  · exact exists_block_5221_5240 m h5221 (Nat.lt_succ_iff.mp h5241) hc1 hc3
  rcases Nat.lt_or_ge m 5261 with h5261 | h5261
  · exact exists_block_5241_5260 m h5241 (Nat.lt_succ_iff.mp h5261) hc1 hc3
  rcases Nat.lt_or_ge m 5281 with h5281 | h5281
  · exact exists_block_5261_5280 m h5261 (Nat.lt_succ_iff.mp h5281) hc1 hc3
  exact exists_block_5281_5300 m h5281 hN hc1 hc3

def H1 : Prop :=
  ∀ m : ℕ, 5000 < m → m ≤ 5300 → m % 4 = 1 → m ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ) →
    ∃ a b c d : ℕ, m = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4

def H2 : Prop :=
  ∀ m : ℕ, 5300 < m → m % 4 = 1 → m ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ) →
    ∃ a b c d : ℕ, m = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4

theorem H1_holds : H1 := by
  intro m hn hN hc1 hc3
  exact exists_of_range m hn hN hc1 hc3

theorem main : H1 → H2 → OMA.R_oeis_a214891_R1_H1_R3.H1 := by
  intro h1 h2 m hn hc1 hc3
  rcases Nat.lt_or_ge 5300 m with h | h
  · exact h2 m h hc1 hc3
  · exact h1 m hn h hc1 hc3

end OMA.R_oeis_a214891_R1_H1_R3_H1_R1
