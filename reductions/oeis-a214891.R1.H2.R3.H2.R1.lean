import OMAReductions.R_oeis_a214891_R1_H2_R3
import Mathlib

/-
  Every m with 10000 < m ≤ 10300 satisfies the leftover claim H2 of oeis-a214891.R1.H2.R3, by explicit witnesses.
  The leftover is every m > 10300.
-/

namespace OMA.R_oeis_a214891_R1_H2_R3_H2_R1

private theorem exists_10001 (hc1 : 10001 % 4 = 0) (hc2 : 10001 % 16 ≠ 0) (hc3 : 10001 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10001 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10002 (hc1 : 10002 % 4 = 0) (hc2 : 10002 % 16 ≠ 0) (hc3 : 10002 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10002 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10003 (hc1 : 10003 % 4 = 0) (hc2 : 10003 % 16 ≠ 0) (hc3 : 10003 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10003 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10004 (hc1 : 10004 % 4 = 0) (hc2 : 10004 % 16 ≠ 0) (hc3 : 10004 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10004 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨2, 100, 0, 0, by norm_num⟩
private theorem exists_10005 (hc1 : 10005 % 4 = 0) (hc2 : 10005 % 16 ≠ 0) (hc3 : 10005 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10005 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10006 (hc1 : 10006 % 4 = 0) (hc2 : 10006 % 16 ≠ 0) (hc3 : 10006 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10006 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10007 (hc1 : 10007 % 4 = 0) (hc2 : 10007 % 16 ≠ 0) (hc3 : 10007 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10007 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10008 (hc1 : 10008 % 4 = 0) (hc2 : 10008 % 16 ≠ 0) (hc3 : 10008 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10008 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨34, 94, 2, 0, by norm_num⟩
private theorem exists_10009 (hc1 : 10009 % 4 = 0) (hc2 : 10009 % 16 ≠ 0) (hc3 : 10009 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10009 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10010 (hc1 : 10010 % 4 = 0) (hc2 : 10010 % 16 ≠ 0) (hc3 : 10010 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10010 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10011 (hc1 : 10011 % 4 = 0) (hc2 : 10011 % 16 ≠ 0) (hc3 : 10011 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10011 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10012 (hc1 : 10012 % 4 = 0) (hc2 : 10012 % 16 ≠ 0) (hc3 : 10012 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10012 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨7, 99, 3, 3, by norm_num⟩
private theorem exists_10013 (hc1 : 10013 % 4 = 0) (hc2 : 10013 % 16 ≠ 0) (hc3 : 10013 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10013 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10014 (hc1 : 10014 % 4 = 0) (hc2 : 10014 % 16 ≠ 0) (hc3 : 10014 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10014 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10015 (hc1 : 10015 % 4 = 0) (hc2 : 10015 % 16 ≠ 0) (hc3 : 10015 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10015 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10016 (hc1 : 10016 % 4 = 0) (hc2 : 10016 % 16 ≠ 0) (hc3 : 10016 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10016 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd rfl hc2
private theorem exists_10017 (hc1 : 10017 % 4 = 0) (hc2 : 10017 % 16 ≠ 0) (hc3 : 10017 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10017 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10018 (hc1 : 10018 % 4 = 0) (hc2 : 10018 % 16 ≠ 0) (hc3 : 10018 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10018 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10019 (hc1 : 10019 % 4 = 0) (hc2 : 10019 % 16 ≠ 0) (hc3 : 10019 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10019 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10020 (hc1 : 10020 % 4 = 0) (hc2 : 10020 % 16 ≠ 0) (hc3 : 10020 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10020 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨37, 93, 1, 1, by norm_num⟩
private theorem exists_10021 (hc1 : 10021 % 4 = 0) (hc2 : 10021 % 16 ≠ 0) (hc3 : 10021 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10021 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10022 (hc1 : 10022 % 4 = 0) (hc2 : 10022 % 16 ≠ 0) (hc3 : 10022 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10022 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10023 (hc1 : 10023 % 4 = 0) (hc2 : 10023 % 16 ≠ 0) (hc3 : 10023 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10023 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10024 (hc1 : 10024 % 4 = 0) (hc2 : 10024 % 16 ≠ 0) (hc3 : 10024 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10024 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨34, 94, 2, 2, by norm_num⟩
private theorem exists_10025 (hc1 : 10025 % 4 = 0) (hc2 : 10025 % 16 ≠ 0) (hc3 : 10025 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10025 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10026 (hc1 : 10026 % 4 = 0) (hc2 : 10026 % 16 ≠ 0) (hc3 : 10026 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10026 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10027 (hc1 : 10027 % 4 = 0) (hc2 : 10027 % 16 ≠ 0) (hc3 : 10027 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10027 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10028 (hc1 : 10028 % 4 = 0) (hc2 : 10028 % 16 ≠ 0) (hc3 : 10028 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10028 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨15, 99, 1, 1, by norm_num⟩
private theorem exists_10029 (hc1 : 10029 % 4 = 0) (hc2 : 10029 % 16 ≠ 0) (hc3 : 10029 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10029 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10030 (hc1 : 10030 % 4 = 0) (hc2 : 10030 % 16 ≠ 0) (hc3 : 10030 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10030 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10031 (hc1 : 10031 % 4 = 0) (hc2 : 10031 % 16 ≠ 0) (hc3 : 10031 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10031 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10032 (hc1 : 10032 % 4 = 0) (hc2 : 10032 % 16 ≠ 0) (hc3 : 10032 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10032 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd rfl hc2
private theorem exists_10033 (hc1 : 10033 % 4 = 0) (hc2 : 10033 % 16 ≠ 0) (hc3 : 10033 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10033 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10034 (hc1 : 10034 % 4 = 0) (hc2 : 10034 % 16 ≠ 0) (hc3 : 10034 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10034 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10035 (hc1 : 10035 % 4 = 0) (hc2 : 10035 % 16 ≠ 0) (hc3 : 10035 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10035 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10036 (hc1 : 10036 % 4 = 0) (hc2 : 10036 % 16 ≠ 0) (hc3 : 10036 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10036 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨6, 100, 0, 0, by norm_num⟩
private theorem exists_10037 (hc1 : 10037 % 4 = 0) (hc2 : 10037 % 16 ≠ 0) (hc3 : 10037 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10037 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10038 (hc1 : 10038 % 4 = 0) (hc2 : 10038 % 16 ≠ 0) (hc3 : 10038 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10038 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10039 (hc1 : 10039 % 4 = 0) (hc2 : 10039 % 16 ≠ 0) (hc3 : 10039 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10039 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10040 (hc1 : 10040 % 4 = 0) (hc2 : 10040 % 16 ≠ 0) (hc3 : 10040 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10040 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨62, 70, 6, 0, by norm_num⟩
private theorem exists_10041 (hc1 : 10041 % 4 = 0) (hc2 : 10041 % 16 ≠ 0) (hc3 : 10041 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10041 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10042 (hc1 : 10042 % 4 = 0) (hc2 : 10042 % 16 ≠ 0) (hc3 : 10042 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10042 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10043 (hc1 : 10043 % 4 = 0) (hc2 : 10043 % 16 ≠ 0) (hc3 : 10043 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10043 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10044 (hc1 : 10044 % 4 = 0) (hc2 : 10044 % 16 ≠ 0) (hc3 : 10044 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10044 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨59, 81, 1, 1, by norm_num⟩
private theorem exists_10045 (hc1 : 10045 % 4 = 0) (hc2 : 10045 % 16 ≠ 0) (hc3 : 10045 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10045 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10046 (hc1 : 10046 % 4 = 0) (hc2 : 10046 % 16 ≠ 0) (hc3 : 10046 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10046 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10047 (hc1 : 10047 % 4 = 0) (hc2 : 10047 % 16 ≠ 0) (hc3 : 10047 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10047 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10048 (hc1 : 10048 % 4 = 0) (hc2 : 10048 % 16 ≠ 0) (hc3 : 10048 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10048 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd rfl hc2
private theorem exists_10049 (hc1 : 10049 % 4 = 0) (hc2 : 10049 % 16 ≠ 0) (hc3 : 10049 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10049 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10050 (hc1 : 10050 % 4 = 0) (hc2 : 10050 % 16 ≠ 0) (hc3 : 10050 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10050 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10051 (hc1 : 10051 % 4 = 0) (hc2 : 10051 % 16 ≠ 0) (hc3 : 10051 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10051 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10052 (hc1 : 10052 % 4 = 0) (hc2 : 10052 % 16 ≠ 0) (hc3 : 10052 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10052 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨6, 100, 2, 0, by norm_num⟩
private theorem exists_10053 (hc1 : 10053 % 4 = 0) (hc2 : 10053 % 16 ≠ 0) (hc3 : 10053 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10053 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10054 (hc1 : 10054 % 4 = 0) (hc2 : 10054 % 16 ≠ 0) (hc3 : 10054 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10054 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10055 (hc1 : 10055 % 4 = 0) (hc2 : 10055 % 16 ≠ 0) (hc3 : 10055 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10055 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10056 (hc1 : 10056 % 4 = 0) (hc2 : 10056 % 16 ≠ 0) (hc3 : 10056 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10056 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨14, 98, 4, 0, by norm_num⟩
private theorem exists_10057 (hc1 : 10057 % 4 = 0) (hc2 : 10057 % 16 ≠ 0) (hc3 : 10057 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10057 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10058 (hc1 : 10058 % 4 = 0) (hc2 : 10058 % 16 ≠ 0) (hc3 : 10058 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10058 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10059 (hc1 : 10059 % 4 = 0) (hc2 : 10059 % 16 ≠ 0) (hc3 : 10059 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10059 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10060 (hc1 : 10060 % 4 = 0) (hc2 : 10060 % 16 ≠ 0) (hc3 : 10060 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10060 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨63, 77, 3, 3, by norm_num⟩
private theorem exists_10061 (hc1 : 10061 % 4 = 0) (hc2 : 10061 % 16 ≠ 0) (hc3 : 10061 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10061 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10062 (hc1 : 10062 % 4 = 0) (hc2 : 10062 % 16 ≠ 0) (hc3 : 10062 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10062 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10063 (hc1 : 10063 % 4 = 0) (hc2 : 10063 % 16 ≠ 0) (hc3 : 10063 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10063 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10064 (hc1 : 10064 % 4 = 0) (hc2 : 10064 % 16 ≠ 0) (hc3 : 10064 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10064 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd rfl hc2
private theorem exists_10065 (hc1 : 10065 % 4 = 0) (hc2 : 10065 % 16 ≠ 0) (hc3 : 10065 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10065 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10066 (hc1 : 10066 % 4 = 0) (hc2 : 10066 % 16 ≠ 0) (hc3 : 10066 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10066 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10067 (hc1 : 10067 % 4 = 0) (hc2 : 10067 % 16 ≠ 0) (hc3 : 10067 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10067 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10068 (hc1 : 10068 % 4 = 0) (hc2 : 10068 % 16 ≠ 0) (hc3 : 10068 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10068 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨6, 100, 2, 2, by norm_num⟩
private theorem exists_10069 (hc1 : 10069 % 4 = 0) (hc2 : 10069 % 16 ≠ 0) (hc3 : 10069 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10069 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10070 (hc1 : 10070 % 4 = 0) (hc2 : 10070 % 16 ≠ 0) (hc3 : 10070 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10070 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10071 (hc1 : 10071 % 4 = 0) (hc2 : 10071 % 16 ≠ 0) (hc3 : 10071 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10071 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10072 (hc1 : 10072 % 4 = 0) (hc2 : 10072 % 16 ≠ 0) (hc3 : 10072 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10072 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨14, 98, 4, 2, by norm_num⟩
private theorem exists_10073 (hc1 : 10073 % 4 = 0) (hc2 : 10073 % 16 ≠ 0) (hc3 : 10073 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10073 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10074 (hc1 : 10074 % 4 = 0) (hc2 : 10074 % 16 ≠ 0) (hc3 : 10074 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10074 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10075 (hc1 : 10075 % 4 = 0) (hc2 : 10075 % 16 ≠ 0) (hc3 : 10075 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10075 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10076 (hc1 : 10076 % 4 = 0) (hc2 : 10076 % 16 ≠ 0) (hc3 : 10076 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10076 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨55, 83, 3, 3, by norm_num⟩
private theorem exists_10077 (hc1 : 10077 % 4 = 0) (hc2 : 10077 % 16 ≠ 0) (hc3 : 10077 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10077 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10078 (hc1 : 10078 % 4 = 0) (hc2 : 10078 % 16 ≠ 0) (hc3 : 10078 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10078 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10079 (hc1 : 10079 % 4 = 0) (hc2 : 10079 % 16 ≠ 0) (hc3 : 10079 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10079 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10080 (hc1 : 10080 % 4 = 0) (hc2 : 10080 % 16 ≠ 0) (hc3 : 10080 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10080 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd rfl hc2
private theorem exists_10081 (hc1 : 10081 % 4 = 0) (hc2 : 10081 % 16 ≠ 0) (hc3 : 10081 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10081 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10082 (hc1 : 10082 % 4 = 0) (hc2 : 10082 % 16 ≠ 0) (hc3 : 10082 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10082 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10083 (hc1 : 10083 % 4 = 0) (hc2 : 10083 % 16 ≠ 0) (hc3 : 10083 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10083 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10084 (hc1 : 10084 % 4 = 0) (hc2 : 10084 % 16 ≠ 0) (hc3 : 10084 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10084 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨70, 72, 0, 0, by norm_num⟩
private theorem exists_10085 (hc1 : 10085 % 4 = 0) (hc2 : 10085 % 16 ≠ 0) (hc3 : 10085 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10085 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10086 (hc1 : 10086 % 4 = 0) (hc2 : 10086 % 16 ≠ 0) (hc3 : 10086 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10086 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10087 (hc1 : 10087 % 4 = 0) (hc2 : 10087 % 16 ≠ 0) (hc3 : 10087 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10087 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10088 (hc1 : 10088 % 4 = 0) (hc2 : 10088 % 16 ≠ 0) (hc3 : 10088 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10088 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨22, 98, 0, 0, by norm_num⟩
private theorem exists_10089 (hc1 : 10089 % 4 = 0) (hc2 : 10089 % 16 ≠ 0) (hc3 : 10089 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10089 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10090 (hc1 : 10090 % 4 = 0) (hc2 : 10090 % 16 ≠ 0) (hc3 : 10090 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10090 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10091 (hc1 : 10091 % 4 = 0) (hc2 : 10091 % 16 ≠ 0) (hc3 : 10091 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10091 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10092 (hc1 : 10092 % 4 = 0) (hc2 : 10092 % 16 ≠ 0) (hc3 : 10092 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10092 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨17, 99, 1, 1, by norm_num⟩
private theorem exists_10093 (hc1 : 10093 % 4 = 0) (hc2 : 10093 % 16 ≠ 0) (hc3 : 10093 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10093 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10094 (hc1 : 10094 % 4 = 0) (hc2 : 10094 % 16 ≠ 0) (hc3 : 10094 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10094 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10095 (hc1 : 10095 % 4 = 0) (hc2 : 10095 % 16 ≠ 0) (hc3 : 10095 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10095 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10096 (hc1 : 10096 % 4 = 0) (hc2 : 10096 % 16 ≠ 0) (hc3 : 10096 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10096 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd rfl hc2
private theorem exists_10097 (hc1 : 10097 % 4 = 0) (hc2 : 10097 % 16 ≠ 0) (hc3 : 10097 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10097 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10098 (hc1 : 10098 % 4 = 0) (hc2 : 10098 % 16 ≠ 0) (hc3 : 10098 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10098 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10099 (hc1 : 10099 % 4 = 0) (hc2 : 10099 % 16 ≠ 0) (hc3 : 10099 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10099 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10100 (hc1 : 10100 % 4 = 0) (hc2 : 10100 % 16 ≠ 0) (hc3 : 10100 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10100 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨10, 100, 0, 0, by norm_num⟩
private theorem exists_10101 (hc1 : 10101 % 4 = 0) (hc2 : 10101 % 16 ≠ 0) (hc3 : 10101 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10101 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10102 (hc1 : 10102 % 4 = 0) (hc2 : 10102 % 16 ≠ 0) (hc3 : 10102 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10102 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10103 (hc1 : 10103 % 4 = 0) (hc2 : 10103 % 16 ≠ 0) (hc3 : 10103 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10103 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10104 (hc1 : 10104 % 4 = 0) (hc2 : 10104 % 16 ≠ 0) (hc3 : 10104 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10104 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨22, 98, 2, 0, by norm_num⟩
private theorem exists_10105 (hc1 : 10105 % 4 = 0) (hc2 : 10105 % 16 ≠ 0) (hc3 : 10105 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10105 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10106 (hc1 : 10106 % 4 = 0) (hc2 : 10106 % 16 ≠ 0) (hc3 : 10106 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10106 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10107 (hc1 : 10107 % 4 = 0) (hc2 : 10107 % 16 ≠ 0) (hc3 : 10107 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10107 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10108 (hc1 : 10108 % 4 = 0) (hc2 : 10108 % 16 ≠ 0) (hc3 : 10108 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10108 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨15, 99, 3, 1, by norm_num⟩
private theorem exists_10109 (hc1 : 10109 % 4 = 0) (hc2 : 10109 % 16 ≠ 0) (hc3 : 10109 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10109 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10110 (hc1 : 10110 % 4 = 0) (hc2 : 10110 % 16 ≠ 0) (hc3 : 10110 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10110 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10111 (hc1 : 10111 % 4 = 0) (hc2 : 10111 % 16 ≠ 0) (hc3 : 10111 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10111 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10112 (hc1 : 10112 % 4 = 0) (hc2 : 10112 % 16 ≠ 0) (hc3 : 10112 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10112 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd rfl hc2
private theorem exists_10113 (hc1 : 10113 % 4 = 0) (hc2 : 10113 % 16 ≠ 0) (hc3 : 10113 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10113 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10114 (hc1 : 10114 % 4 = 0) (hc2 : 10114 % 16 ≠ 0) (hc3 : 10114 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10114 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10115 (hc1 : 10115 % 4 = 0) (hc2 : 10115 % 16 ≠ 0) (hc3 : 10115 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10115 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10116 (hc1 : 10116 % 4 = 0) (hc2 : 10116 % 16 ≠ 0) (hc3 : 10116 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10116 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨30, 96, 0, 0, by norm_num⟩
private theorem exists_10117 (hc1 : 10117 % 4 = 0) (hc2 : 10117 % 16 ≠ 0) (hc3 : 10117 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10117 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10118 (hc1 : 10118 % 4 = 0) (hc2 : 10118 % 16 ≠ 0) (hc3 : 10118 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10118 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10119 (hc1 : 10119 % 4 = 0) (hc2 : 10119 % 16 ≠ 0) (hc3 : 10119 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10119 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10120 (hc1 : 10120 % 4 = 0) (hc2 : 10120 % 16 ≠ 0) (hc3 : 10120 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10120 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨22, 98, 2, 2, by norm_num⟩
private theorem exists_10121 (hc1 : 10121 % 4 = 0) (hc2 : 10121 % 16 ≠ 0) (hc3 : 10121 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10121 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10122 (hc1 : 10122 % 4 = 0) (hc2 : 10122 % 16 ≠ 0) (hc3 : 10122 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10122 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10123 (hc1 : 10123 % 4 = 0) (hc2 : 10123 % 16 ≠ 0) (hc3 : 10123 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10123 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10124 (hc1 : 10124 % 4 = 0) (hc2 : 10124 % 16 ≠ 0) (hc3 : 10124 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10124 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨59, 81, 3, 1, by norm_num⟩
private theorem exists_10125 (hc1 : 10125 % 4 = 0) (hc2 : 10125 % 16 ≠ 0) (hc3 : 10125 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10125 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10126 (hc1 : 10126 % 4 = 0) (hc2 : 10126 % 16 ≠ 0) (hc3 : 10126 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10126 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10127 (hc1 : 10127 % 4 = 0) (hc2 : 10127 % 16 ≠ 0) (hc3 : 10127 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10127 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10128 (hc1 : 10128 % 4 = 0) (hc2 : 10128 % 16 ≠ 0) (hc3 : 10128 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10128 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd rfl hc2
private theorem exists_10129 (hc1 : 10129 % 4 = 0) (hc2 : 10129 % 16 ≠ 0) (hc3 : 10129 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10129 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10130 (hc1 : 10130 % 4 = 0) (hc2 : 10130 % 16 ≠ 0) (hc3 : 10130 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10130 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10131 (hc1 : 10131 % 4 = 0) (hc2 : 10131 % 16 ≠ 0) (hc3 : 10131 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10131 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10132 (hc1 : 10132 % 4 = 0) (hc2 : 10132 % 16 ≠ 0) (hc3 : 10132 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10132 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨36, 94, 0, 0, by norm_num⟩
private theorem exists_10133 (hc1 : 10133 % 4 = 0) (hc2 : 10133 % 16 ≠ 0) (hc3 : 10133 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10133 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10134 (hc1 : 10134 % 4 = 0) (hc2 : 10134 % 16 ≠ 0) (hc3 : 10134 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10134 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10135 (hc1 : 10135 % 4 = 0) (hc2 : 10135 % 16 ≠ 0) (hc3 : 10135 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10135 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10136 (hc1 : 10136 % 4 = 0) (hc2 : 10136 % 16 ≠ 0) (hc3 : 10136 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10136 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨42, 90, 4, 2, by norm_num⟩
private theorem exists_10137 (hc1 : 10137 % 4 = 0) (hc2 : 10137 % 16 ≠ 0) (hc3 : 10137 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10137 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10138 (hc1 : 10138 % 4 = 0) (hc2 : 10138 % 16 ≠ 0) (hc3 : 10138 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10138 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10139 (hc1 : 10139 % 4 = 0) (hc2 : 10139 % 16 ≠ 0) (hc3 : 10139 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10139 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10140 (hc1 : 10140 % 4 = 0) (hc2 : 10140 % 16 ≠ 0) (hc3 : 10140 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10140 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨27, 97, 1, 1, by norm_num⟩
private theorem exists_10141 (hc1 : 10141 % 4 = 0) (hc2 : 10141 % 16 ≠ 0) (hc3 : 10141 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10141 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10142 (hc1 : 10142 % 4 = 0) (hc2 : 10142 % 16 ≠ 0) (hc3 : 10142 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10142 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10143 (hc1 : 10143 % 4 = 0) (hc2 : 10143 % 16 ≠ 0) (hc3 : 10143 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10143 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10144 (hc1 : 10144 % 4 = 0) (hc2 : 10144 % 16 ≠ 0) (hc3 : 10144 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10144 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd rfl hc2
private theorem exists_10145 (hc1 : 10145 % 4 = 0) (hc2 : 10145 % 16 ≠ 0) (hc3 : 10145 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10145 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10146 (hc1 : 10146 % 4 = 0) (hc2 : 10146 % 16 ≠ 0) (hc3 : 10146 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10146 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10147 (hc1 : 10147 % 4 = 0) (hc2 : 10147 % 16 ≠ 0) (hc3 : 10147 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10147 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10148 (hc1 : 10148 % 4 = 0) (hc2 : 10148 % 16 ≠ 0) (hc3 : 10148 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10148 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨36, 94, 2, 0, by norm_num⟩
private theorem exists_10149 (hc1 : 10149 % 4 = 0) (hc2 : 10149 % 16 ≠ 0) (hc3 : 10149 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10149 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10150 (hc1 : 10150 % 4 = 0) (hc2 : 10150 % 16 ≠ 0) (hc3 : 10150 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10150 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10151 (hc1 : 10151 % 4 = 0) (hc2 : 10151 % 16 ≠ 0) (hc3 : 10151 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10151 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10152 (hc1 : 10152 % 4 = 0) (hc2 : 10152 % 16 ≠ 0) (hc3 : 10152 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10152 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨50, 86, 4, 0, by norm_num⟩
private theorem exists_10153 (hc1 : 10153 % 4 = 0) (hc2 : 10153 % 16 ≠ 0) (hc3 : 10153 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10153 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10154 (hc1 : 10154 % 4 = 0) (hc2 : 10154 % 16 ≠ 0) (hc3 : 10154 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10154 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10155 (hc1 : 10155 % 4 = 0) (hc2 : 10155 % 16 ≠ 0) (hc3 : 10155 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10155 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10156 (hc1 : 10156 % 4 = 0) (hc2 : 10156 % 16 ≠ 0) (hc3 : 10156 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10156 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨65, 77, 1, 1, by norm_num⟩
private theorem exists_10157 (hc1 : 10157 % 4 = 0) (hc2 : 10157 % 16 ≠ 0) (hc3 : 10157 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10157 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10158 (hc1 : 10158 % 4 = 0) (hc2 : 10158 % 16 ≠ 0) (hc3 : 10158 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10158 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10159 (hc1 : 10159 % 4 = 0) (hc2 : 10159 % 16 ≠ 0) (hc3 : 10159 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10159 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10160 (hc1 : 10160 % 4 = 0) (hc2 : 10160 % 16 ≠ 0) (hc3 : 10160 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10160 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd rfl hc2
private theorem exists_10161 (hc1 : 10161 % 4 = 0) (hc2 : 10161 % 16 ≠ 0) (hc3 : 10161 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10161 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10162 (hc1 : 10162 % 4 = 0) (hc2 : 10162 % 16 ≠ 0) (hc3 : 10162 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10162 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10163 (hc1 : 10163 % 4 = 0) (hc2 : 10163 % 16 ≠ 0) (hc3 : 10163 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10163 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10164 (hc1 : 10164 % 4 = 0) (hc2 : 10164 % 16 ≠ 0) (hc3 : 10164 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10164 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨19, 99, 1, 1, by norm_num⟩
private theorem exists_10165 (hc1 : 10165 % 4 = 0) (hc2 : 10165 % 16 ≠ 0) (hc3 : 10165 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10165 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10166 (hc1 : 10166 % 4 = 0) (hc2 : 10166 % 16 ≠ 0) (hc3 : 10166 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10166 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10167 (hc1 : 10167 % 4 = 0) (hc2 : 10167 % 16 ≠ 0) (hc3 : 10167 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10167 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10168 (hc1 : 10168 % 4 = 0) (hc2 : 10168 % 16 ≠ 0) (hc3 : 10168 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10168 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨50, 86, 4, 2, by norm_num⟩
private theorem exists_10169 (hc1 : 10169 % 4 = 0) (hc2 : 10169 % 16 ≠ 0) (hc3 : 10169 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10169 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10170 (hc1 : 10170 % 4 = 0) (hc2 : 10170 % 16 ≠ 0) (hc3 : 10170 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10170 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10171 (hc1 : 10171 % 4 = 0) (hc2 : 10171 % 16 ≠ 0) (hc3 : 10171 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10171 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10172 (hc1 : 10172 % 4 = 0) (hc2 : 10172 % 16 ≠ 0) (hc3 : 10172 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10172 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨39, 93, 1, 1, by norm_num⟩
private theorem exists_10173 (hc1 : 10173 % 4 = 0) (hc2 : 10173 % 16 ≠ 0) (hc3 : 10173 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10173 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10174 (hc1 : 10174 % 4 = 0) (hc2 : 10174 % 16 ≠ 0) (hc3 : 10174 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10174 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10175 (hc1 : 10175 % 4 = 0) (hc2 : 10175 % 16 ≠ 0) (hc3 : 10175 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10175 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10176 (hc1 : 10176 % 4 = 0) (hc2 : 10176 % 16 ≠ 0) (hc3 : 10176 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10176 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd rfl hc2
private theorem exists_10177 (hc1 : 10177 % 4 = 0) (hc2 : 10177 % 16 ≠ 0) (hc3 : 10177 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10177 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10178 (hc1 : 10178 % 4 = 0) (hc2 : 10178 % 16 ≠ 0) (hc3 : 10178 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10178 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10179 (hc1 : 10179 % 4 = 0) (hc2 : 10179 % 16 ≠ 0) (hc3 : 10179 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10179 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10180 (hc1 : 10180 % 4 = 0) (hc2 : 10180 % 16 ≠ 0) (hc3 : 10180 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10180 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨24, 98, 0, 0, by norm_num⟩
private theorem exists_10181 (hc1 : 10181 % 4 = 0) (hc2 : 10181 % 16 ≠ 0) (hc3 : 10181 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10181 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10182 (hc1 : 10182 % 4 = 0) (hc2 : 10182 % 16 ≠ 0) (hc3 : 10182 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10182 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10183 (hc1 : 10183 % 4 = 0) (hc2 : 10183 % 16 ≠ 0) (hc3 : 10183 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10183 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10184 (hc1 : 10184 % 4 = 0) (hc2 : 10184 % 16 ≠ 0) (hc3 : 10184 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10184 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨18, 98, 4, 0, by norm_num⟩
private theorem exists_10185 (hc1 : 10185 % 4 = 0) (hc2 : 10185 % 16 ≠ 0) (hc3 : 10185 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10185 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10186 (hc1 : 10186 % 4 = 0) (hc2 : 10186 % 16 ≠ 0) (hc3 : 10186 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10186 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10187 (hc1 : 10187 % 4 = 0) (hc2 : 10187 % 16 ≠ 0) (hc3 : 10187 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10187 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10188 (hc1 : 10188 % 4 = 0) (hc2 : 10188 % 16 ≠ 0) (hc3 : 10188 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10188 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨15, 99, 3, 3, by norm_num⟩
private theorem exists_10189 (hc1 : 10189 % 4 = 0) (hc2 : 10189 % 16 ≠ 0) (hc3 : 10189 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10189 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10190 (hc1 : 10190 % 4 = 0) (hc2 : 10190 % 16 ≠ 0) (hc3 : 10190 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10190 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10191 (hc1 : 10191 % 4 = 0) (hc2 : 10191 % 16 ≠ 0) (hc3 : 10191 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10191 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10192 (hc1 : 10192 % 4 = 0) (hc2 : 10192 % 16 ≠ 0) (hc3 : 10192 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10192 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd rfl hc2
private theorem exists_10193 (hc1 : 10193 % 4 = 0) (hc2 : 10193 % 16 ≠ 0) (hc3 : 10193 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10193 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10194 (hc1 : 10194 % 4 = 0) (hc2 : 10194 % 16 ≠ 0) (hc3 : 10194 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10194 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10195 (hc1 : 10195 % 4 = 0) (hc2 : 10195 % 16 ≠ 0) (hc3 : 10195 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10195 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10196 (hc1 : 10196 % 4 = 0) (hc2 : 10196 % 16 ≠ 0) (hc3 : 10196 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10196 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨14, 100, 0, 0, by norm_num⟩
private theorem exists_10197 (hc1 : 10197 % 4 = 0) (hc2 : 10197 % 16 ≠ 0) (hc3 : 10197 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10197 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10198 (hc1 : 10198 % 4 = 0) (hc2 : 10198 % 16 ≠ 0) (hc3 : 10198 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10198 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10199 (hc1 : 10199 % 4 = 0) (hc2 : 10199 % 16 ≠ 0) (hc3 : 10199 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10199 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10200 (hc1 : 10200 % 4 = 0) (hc2 : 10200 % 16 ≠ 0) (hc3 : 10200 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10200 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨18, 98, 4, 2, by norm_num⟩
private theorem exists_10201 (hc1 : 10201 % 4 = 0) (hc2 : 10201 % 16 ≠ 0) (hc3 : 10201 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10201 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10202 (hc1 : 10202 % 4 = 0) (hc2 : 10202 % 16 ≠ 0) (hc3 : 10202 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10202 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10203 (hc1 : 10203 % 4 = 0) (hc2 : 10203 % 16 ≠ 0) (hc3 : 10203 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10203 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10204 (hc1 : 10204 % 4 = 0) (hc2 : 10204 % 16 ≠ 0) (hc3 : 10204 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10204 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨1, 101, 1, 1, by norm_num⟩
private theorem exists_10205 (hc1 : 10205 % 4 = 0) (hc2 : 10205 % 16 ≠ 0) (hc3 : 10205 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10205 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10206 (hc1 : 10206 % 4 = 0) (hc2 : 10206 % 16 ≠ 0) (hc3 : 10206 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10206 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10207 (hc1 : 10207 % 4 = 0) (hc2 : 10207 % 16 ≠ 0) (hc3 : 10207 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10207 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10208 (hc1 : 10208 % 4 = 0) (hc2 : 10208 % 16 ≠ 0) (hc3 : 10208 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10208 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd rfl hc2
private theorem exists_10209 (hc1 : 10209 % 4 = 0) (hc2 : 10209 % 16 ≠ 0) (hc3 : 10209 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10209 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10210 (hc1 : 10210 % 4 = 0) (hc2 : 10210 % 16 ≠ 0) (hc3 : 10210 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10210 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10211 (hc1 : 10211 % 4 = 0) (hc2 : 10211 % 16 ≠ 0) (hc3 : 10211 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10211 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10212 (hc1 : 10212 % 4 = 0) (hc2 : 10212 % 16 ≠ 0) (hc3 : 10212 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10212 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨3, 101, 1, 1, by norm_num⟩
private theorem exists_10213 (hc1 : 10213 % 4 = 0) (hc2 : 10213 % 16 ≠ 0) (hc3 : 10213 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10213 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10214 (hc1 : 10214 % 4 = 0) (hc2 : 10214 % 16 ≠ 0) (hc3 : 10214 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10214 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10215 (hc1 : 10215 % 4 = 0) (hc2 : 10215 % 16 ≠ 0) (hc3 : 10215 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10215 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10216 (hc1 : 10216 % 4 = 0) (hc2 : 10216 % 16 ≠ 0) (hc3 : 10216 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10216 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨46, 90, 0, 0, by norm_num⟩
private theorem exists_10217 (hc1 : 10217 % 4 = 0) (hc2 : 10217 % 16 ≠ 0) (hc3 : 10217 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10217 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10218 (hc1 : 10218 % 4 = 0) (hc2 : 10218 % 16 ≠ 0) (hc3 : 10218 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10218 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10219 (hc1 : 10219 % 4 = 0) (hc2 : 10219 % 16 ≠ 0) (hc3 : 10219 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10219 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10220 (hc1 : 10220 % 4 = 0) (hc2 : 10220 % 16 ≠ 0) (hc3 : 10220 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10220 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨27, 97, 3, 1, by norm_num⟩
private theorem exists_10221 (hc1 : 10221 % 4 = 0) (hc2 : 10221 % 16 ≠ 0) (hc3 : 10221 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10221 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10222 (hc1 : 10222 % 4 = 0) (hc2 : 10222 % 16 ≠ 0) (hc3 : 10222 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10222 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10223 (hc1 : 10223 % 4 = 0) (hc2 : 10223 % 16 ≠ 0) (hc3 : 10223 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10223 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10224 (hc1 : 10224 % 4 = 0) (hc2 : 10224 % 16 ≠ 0) (hc3 : 10224 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10224 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd rfl hc2
private theorem exists_10225 (hc1 : 10225 % 4 = 0) (hc2 : 10225 % 16 ≠ 0) (hc3 : 10225 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10225 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10226 (hc1 : 10226 % 4 = 0) (hc2 : 10226 % 16 ≠ 0) (hc3 : 10226 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10226 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10227 (hc1 : 10227 % 4 = 0) (hc2 : 10227 % 16 ≠ 0) (hc3 : 10227 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10227 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10228 (hc1 : 10228 % 4 = 0) (hc2 : 10228 % 16 ≠ 0) (hc3 : 10228 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10228 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨42, 92, 0, 0, by norm_num⟩
private theorem exists_10229 (hc1 : 10229 % 4 = 0) (hc2 : 10229 % 16 ≠ 0) (hc3 : 10229 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10229 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10230 (hc1 : 10230 % 4 = 0) (hc2 : 10230 % 16 ≠ 0) (hc3 : 10230 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10230 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10231 (hc1 : 10231 % 4 = 0) (hc2 : 10231 % 16 ≠ 0) (hc3 : 10231 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10231 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10232 (hc1 : 10232 % 4 = 0) (hc2 : 10232 % 16 ≠ 0) (hc3 : 10232 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10232 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨46, 90, 2, 0, by norm_num⟩
private theorem exists_10233 (hc1 : 10233 % 4 = 0) (hc2 : 10233 % 16 ≠ 0) (hc3 : 10233 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10233 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10234 (hc1 : 10234 % 4 = 0) (hc2 : 10234 % 16 ≠ 0) (hc3 : 10234 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10234 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10235 (hc1 : 10235 % 4 = 0) (hc2 : 10235 % 16 ≠ 0) (hc3 : 10235 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10235 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10236 (hc1 : 10236 % 4 = 0) (hc2 : 10236 % 16 ≠ 0) (hc3 : 10236 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10236 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨65, 77, 3, 1, by norm_num⟩
private theorem exists_10237 (hc1 : 10237 % 4 = 0) (hc2 : 10237 % 16 ≠ 0) (hc3 : 10237 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10237 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10238 (hc1 : 10238 % 4 = 0) (hc2 : 10238 % 16 ≠ 0) (hc3 : 10238 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10238 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10239 (hc1 : 10239 % 4 = 0) (hc2 : 10239 % 16 ≠ 0) (hc3 : 10239 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10239 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10240 (hc1 : 10240 % 4 = 0) (hc2 : 10240 % 16 ≠ 0) (hc3 : 10240 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10240 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd rfl hc2
private theorem exists_10241 (hc1 : 10241 % 4 = 0) (hc2 : 10241 % 16 ≠ 0) (hc3 : 10241 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10241 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10242 (hc1 : 10242 % 4 = 0) (hc2 : 10242 % 16 ≠ 0) (hc3 : 10242 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10242 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10243 (hc1 : 10243 % 4 = 0) (hc2 : 10243 % 16 ≠ 0) (hc3 : 10243 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10243 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10244 (hc1 : 10244 % 4 = 0) (hc2 : 10244 % 16 ≠ 0) (hc3 : 10244 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10244 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨50, 88, 0, 0, by norm_num⟩
private theorem exists_10245 (hc1 : 10245 % 4 = 0) (hc2 : 10245 % 16 ≠ 0) (hc3 : 10245 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10245 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10246 (hc1 : 10246 % 4 = 0) (hc2 : 10246 % 16 ≠ 0) (hc3 : 10246 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10246 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10247 (hc1 : 10247 % 4 = 0) (hc2 : 10247 % 16 ≠ 0) (hc3 : 10247 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10247 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10248 (hc1 : 10248 % 4 = 0) (hc2 : 10248 % 16 ≠ 0) (hc3 : 10248 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10248 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨46, 90, 2, 2, by norm_num⟩
private theorem exists_10249 (hc1 : 10249 % 4 = 0) (hc2 : 10249 % 16 ≠ 0) (hc3 : 10249 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10249 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10250 (hc1 : 10250 % 4 = 0) (hc2 : 10250 % 16 ≠ 0) (hc3 : 10250 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10250 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10251 (hc1 : 10251 % 4 = 0) (hc2 : 10251 % 16 ≠ 0) (hc3 : 10251 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10251 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10252 (hc1 : 10252 % 4 = 0) (hc2 : 10252 % 16 ≠ 0) (hc3 : 10252 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10252 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨7, 101, 1, 1, by norm_num⟩
private theorem exists_10253 (hc1 : 10253 % 4 = 0) (hc2 : 10253 % 16 ≠ 0) (hc3 : 10253 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10253 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10254 (hc1 : 10254 % 4 = 0) (hc2 : 10254 % 16 ≠ 0) (hc3 : 10254 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10254 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10255 (hc1 : 10255 % 4 = 0) (hc2 : 10255 % 16 ≠ 0) (hc3 : 10255 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10255 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10256 (hc1 : 10256 % 4 = 0) (hc2 : 10256 % 16 ≠ 0) (hc3 : 10256 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10256 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd rfl hc2
private theorem exists_10257 (hc1 : 10257 % 4 = 0) (hc2 : 10257 % 16 ≠ 0) (hc3 : 10257 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10257 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10258 (hc1 : 10258 % 4 = 0) (hc2 : 10258 % 16 ≠ 0) (hc3 : 10258 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10258 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10259 (hc1 : 10259 % 4 = 0) (hc2 : 10259 % 16 ≠ 0) (hc3 : 10259 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10259 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10260 (hc1 : 10260 % 4 = 0) (hc2 : 10260 % 16 ≠ 0) (hc3 : 10260 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10260 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨50, 88, 2, 0, by norm_num⟩
private theorem exists_10261 (hc1 : 10261 % 4 = 0) (hc2 : 10261 % 16 ≠ 0) (hc3 : 10261 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10261 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10262 (hc1 : 10262 % 4 = 0) (hc2 : 10262 % 16 ≠ 0) (hc3 : 10262 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10262 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10263 (hc1 : 10263 % 4 = 0) (hc2 : 10263 % 16 ≠ 0) (hc3 : 10263 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10263 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10264 (hc1 : 10264 % 4 = 0) (hc2 : 10264 % 16 ≠ 0) (hc3 : 10264 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10264 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨34, 94, 4, 2, by norm_num⟩
private theorem exists_10265 (hc1 : 10265 % 4 = 0) (hc2 : 10265 % 16 ≠ 0) (hc3 : 10265 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10265 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10266 (hc1 : 10266 % 4 = 0) (hc2 : 10266 % 16 ≠ 0) (hc3 : 10266 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10266 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10267 (hc1 : 10267 % 4 = 0) (hc2 : 10267 % 16 ≠ 0) (hc3 : 10267 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10267 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10268 (hc1 : 10268 % 4 = 0) (hc2 : 10268 % 16 ≠ 0) (hc3 : 10268 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10268 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨35, 81, 7, 3, by norm_num⟩
private theorem exists_10269 (hc1 : 10269 % 4 = 0) (hc2 : 10269 % 16 ≠ 0) (hc3 : 10269 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10269 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10270 (hc1 : 10270 % 4 = 0) (hc2 : 10270 % 16 ≠ 0) (hc3 : 10270 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10270 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10271 (hc1 : 10271 % 4 = 0) (hc2 : 10271 % 16 ≠ 0) (hc3 : 10271 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10271 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10272 (hc1 : 10272 % 4 = 0) (hc2 : 10272 % 16 ≠ 0) (hc3 : 10272 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10272 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd rfl hc2
private theorem exists_10273 (hc1 : 10273 % 4 = 0) (hc2 : 10273 % 16 ≠ 0) (hc3 : 10273 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10273 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10274 (hc1 : 10274 % 4 = 0) (hc2 : 10274 % 16 ≠ 0) (hc3 : 10274 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10274 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10275 (hc1 : 10275 % 4 = 0) (hc2 : 10275 % 16 ≠ 0) (hc3 : 10275 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10275 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10276 (hc1 : 10276 % 4 = 0) (hc2 : 10276 % 16 ≠ 0) (hc3 : 10276 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10276 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨50, 88, 2, 2, by norm_num⟩
private theorem exists_10277 (hc1 : 10277 % 4 = 0) (hc2 : 10277 % 16 ≠ 0) (hc3 : 10277 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10277 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10278 (hc1 : 10278 % 4 = 0) (hc2 : 10278 % 16 ≠ 0) (hc3 : 10278 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10278 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10279 (hc1 : 10279 % 4 = 0) (hc2 : 10279 % 16 ≠ 0) (hc3 : 10279 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10279 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10280 (hc1 : 10280 % 4 = 0) (hc2 : 10280 % 16 ≠ 0) (hc3 : 10280 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10280 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨26, 98, 0, 0, by norm_num⟩
private theorem exists_10281 (hc1 : 10281 % 4 = 0) (hc2 : 10281 % 16 ≠ 0) (hc3 : 10281 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10281 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10282 (hc1 : 10282 % 4 = 0) (hc2 : 10282 % 16 ≠ 0) (hc3 : 10282 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10282 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10283 (hc1 : 10283 % 4 = 0) (hc2 : 10283 % 16 ≠ 0) (hc3 : 10283 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10283 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10284 (hc1 : 10284 % 4 = 0) (hc2 : 10284 % 16 ≠ 0) (hc3 : 10284 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10284 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨9, 101, 1, 1, by norm_num⟩
private theorem exists_10285 (hc1 : 10285 % 4 = 0) (hc2 : 10285 % 16 ≠ 0) (hc3 : 10285 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10285 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10286 (hc1 : 10286 % 4 = 0) (hc2 : 10286 % 16 ≠ 0) (hc3 : 10286 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10286 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10287 (hc1 : 10287 % 4 = 0) (hc2 : 10287 % 16 ≠ 0) (hc3 : 10287 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10287 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10288 (hc1 : 10288 % 4 = 0) (hc2 : 10288 % 16 ≠ 0) (hc3 : 10288 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10288 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd rfl hc2
private theorem exists_10289 (hc1 : 10289 % 4 = 0) (hc2 : 10289 % 16 ≠ 0) (hc3 : 10289 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10289 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10290 (hc1 : 10290 % 4 = 0) (hc2 : 10290 % 16 ≠ 0) (hc3 : 10290 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10290 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10291 (hc1 : 10291 % 4 = 0) (hc2 : 10291 % 16 ≠ 0) (hc3 : 10291 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10291 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10292 (hc1 : 10292 % 4 = 0) (hc2 : 10292 % 16 ≠ 0) (hc3 : 10292 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10292 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨3, 101, 3, 1, by norm_num⟩
private theorem exists_10293 (hc1 : 10293 % 4 = 0) (hc2 : 10293 % 16 ≠ 0) (hc3 : 10293 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10293 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10294 (hc1 : 10294 % 4 = 0) (hc2 : 10294 % 16 ≠ 0) (hc3 : 10294 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10294 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10295 (hc1 : 10295 % 4 = 0) (hc2 : 10295 % 16 ≠ 0) (hc3 : 10295 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10295 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10296 (hc1 : 10296 % 4 = 0) (hc2 : 10296 % 16 ≠ 0) (hc3 : 10296 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10296 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨26, 98, 2, 0, by norm_num⟩
private theorem exists_10297 (hc1 : 10297 % 4 = 0) (hc2 : 10297 % 16 ≠ 0) (hc3 : 10297 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10297 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10298 (hc1 : 10298 % 4 = 0) (hc2 : 10298 % 16 ≠ 0) (hc3 : 10298 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10298 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10299 (hc1 : 10299 % 4 = 0) (hc2 : 10299 % 16 ≠ 0) (hc3 : 10299 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10299 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_10300 (hc1 : 10300 % 4 = 0) (hc2 : 10300 % 16 ≠ 0) (hc3 : 10300 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, 10300 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨27, 97, 3, 3, by norm_num⟩
private theorem exists_block_10001_10020 (m : ℕ) (hlo : 10001 ≤ m) (hhi : m ≤ 10020) (hc1 : m % 4 = 0) (hc2 : m % 16 ≠ 0) (hc3 : m ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, m = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 := by
  interval_cases m
  · exact exists_10001 hc1 hc2 hc3
  · exact exists_10002 hc1 hc2 hc3
  · exact exists_10003 hc1 hc2 hc3
  · exact exists_10004 hc1 hc2 hc3
  · exact exists_10005 hc1 hc2 hc3
  · exact exists_10006 hc1 hc2 hc3
  · exact exists_10007 hc1 hc2 hc3
  · exact exists_10008 hc1 hc2 hc3
  · exact exists_10009 hc1 hc2 hc3
  · exact exists_10010 hc1 hc2 hc3
  · exact exists_10011 hc1 hc2 hc3
  · exact exists_10012 hc1 hc2 hc3
  · exact exists_10013 hc1 hc2 hc3
  · exact exists_10014 hc1 hc2 hc3
  · exact exists_10015 hc1 hc2 hc3
  · exact exists_10016 hc1 hc2 hc3
  · exact exists_10017 hc1 hc2 hc3
  · exact exists_10018 hc1 hc2 hc3
  · exact exists_10019 hc1 hc2 hc3
  · exact exists_10020 hc1 hc2 hc3
private theorem exists_block_10021_10040 (m : ℕ) (hlo : 10021 ≤ m) (hhi : m ≤ 10040) (hc1 : m % 4 = 0) (hc2 : m % 16 ≠ 0) (hc3 : m ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, m = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 := by
  interval_cases m
  · exact exists_10021 hc1 hc2 hc3
  · exact exists_10022 hc1 hc2 hc3
  · exact exists_10023 hc1 hc2 hc3
  · exact exists_10024 hc1 hc2 hc3
  · exact exists_10025 hc1 hc2 hc3
  · exact exists_10026 hc1 hc2 hc3
  · exact exists_10027 hc1 hc2 hc3
  · exact exists_10028 hc1 hc2 hc3
  · exact exists_10029 hc1 hc2 hc3
  · exact exists_10030 hc1 hc2 hc3
  · exact exists_10031 hc1 hc2 hc3
  · exact exists_10032 hc1 hc2 hc3
  · exact exists_10033 hc1 hc2 hc3
  · exact exists_10034 hc1 hc2 hc3
  · exact exists_10035 hc1 hc2 hc3
  · exact exists_10036 hc1 hc2 hc3
  · exact exists_10037 hc1 hc2 hc3
  · exact exists_10038 hc1 hc2 hc3
  · exact exists_10039 hc1 hc2 hc3
  · exact exists_10040 hc1 hc2 hc3
private theorem exists_block_10041_10060 (m : ℕ) (hlo : 10041 ≤ m) (hhi : m ≤ 10060) (hc1 : m % 4 = 0) (hc2 : m % 16 ≠ 0) (hc3 : m ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, m = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 := by
  interval_cases m
  · exact exists_10041 hc1 hc2 hc3
  · exact exists_10042 hc1 hc2 hc3
  · exact exists_10043 hc1 hc2 hc3
  · exact exists_10044 hc1 hc2 hc3
  · exact exists_10045 hc1 hc2 hc3
  · exact exists_10046 hc1 hc2 hc3
  · exact exists_10047 hc1 hc2 hc3
  · exact exists_10048 hc1 hc2 hc3
  · exact exists_10049 hc1 hc2 hc3
  · exact exists_10050 hc1 hc2 hc3
  · exact exists_10051 hc1 hc2 hc3
  · exact exists_10052 hc1 hc2 hc3
  · exact exists_10053 hc1 hc2 hc3
  · exact exists_10054 hc1 hc2 hc3
  · exact exists_10055 hc1 hc2 hc3
  · exact exists_10056 hc1 hc2 hc3
  · exact exists_10057 hc1 hc2 hc3
  · exact exists_10058 hc1 hc2 hc3
  · exact exists_10059 hc1 hc2 hc3
  · exact exists_10060 hc1 hc2 hc3
private theorem exists_block_10061_10080 (m : ℕ) (hlo : 10061 ≤ m) (hhi : m ≤ 10080) (hc1 : m % 4 = 0) (hc2 : m % 16 ≠ 0) (hc3 : m ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, m = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 := by
  interval_cases m
  · exact exists_10061 hc1 hc2 hc3
  · exact exists_10062 hc1 hc2 hc3
  · exact exists_10063 hc1 hc2 hc3
  · exact exists_10064 hc1 hc2 hc3
  · exact exists_10065 hc1 hc2 hc3
  · exact exists_10066 hc1 hc2 hc3
  · exact exists_10067 hc1 hc2 hc3
  · exact exists_10068 hc1 hc2 hc3
  · exact exists_10069 hc1 hc2 hc3
  · exact exists_10070 hc1 hc2 hc3
  · exact exists_10071 hc1 hc2 hc3
  · exact exists_10072 hc1 hc2 hc3
  · exact exists_10073 hc1 hc2 hc3
  · exact exists_10074 hc1 hc2 hc3
  · exact exists_10075 hc1 hc2 hc3
  · exact exists_10076 hc1 hc2 hc3
  · exact exists_10077 hc1 hc2 hc3
  · exact exists_10078 hc1 hc2 hc3
  · exact exists_10079 hc1 hc2 hc3
  · exact exists_10080 hc1 hc2 hc3
private theorem exists_block_10081_10100 (m : ℕ) (hlo : 10081 ≤ m) (hhi : m ≤ 10100) (hc1 : m % 4 = 0) (hc2 : m % 16 ≠ 0) (hc3 : m ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, m = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 := by
  interval_cases m
  · exact exists_10081 hc1 hc2 hc3
  · exact exists_10082 hc1 hc2 hc3
  · exact exists_10083 hc1 hc2 hc3
  · exact exists_10084 hc1 hc2 hc3
  · exact exists_10085 hc1 hc2 hc3
  · exact exists_10086 hc1 hc2 hc3
  · exact exists_10087 hc1 hc2 hc3
  · exact exists_10088 hc1 hc2 hc3
  · exact exists_10089 hc1 hc2 hc3
  · exact exists_10090 hc1 hc2 hc3
  · exact exists_10091 hc1 hc2 hc3
  · exact exists_10092 hc1 hc2 hc3
  · exact exists_10093 hc1 hc2 hc3
  · exact exists_10094 hc1 hc2 hc3
  · exact exists_10095 hc1 hc2 hc3
  · exact exists_10096 hc1 hc2 hc3
  · exact exists_10097 hc1 hc2 hc3
  · exact exists_10098 hc1 hc2 hc3
  · exact exists_10099 hc1 hc2 hc3
  · exact exists_10100 hc1 hc2 hc3
private theorem exists_block_10101_10120 (m : ℕ) (hlo : 10101 ≤ m) (hhi : m ≤ 10120) (hc1 : m % 4 = 0) (hc2 : m % 16 ≠ 0) (hc3 : m ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, m = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 := by
  interval_cases m
  · exact exists_10101 hc1 hc2 hc3
  · exact exists_10102 hc1 hc2 hc3
  · exact exists_10103 hc1 hc2 hc3
  · exact exists_10104 hc1 hc2 hc3
  · exact exists_10105 hc1 hc2 hc3
  · exact exists_10106 hc1 hc2 hc3
  · exact exists_10107 hc1 hc2 hc3
  · exact exists_10108 hc1 hc2 hc3
  · exact exists_10109 hc1 hc2 hc3
  · exact exists_10110 hc1 hc2 hc3
  · exact exists_10111 hc1 hc2 hc3
  · exact exists_10112 hc1 hc2 hc3
  · exact exists_10113 hc1 hc2 hc3
  · exact exists_10114 hc1 hc2 hc3
  · exact exists_10115 hc1 hc2 hc3
  · exact exists_10116 hc1 hc2 hc3
  · exact exists_10117 hc1 hc2 hc3
  · exact exists_10118 hc1 hc2 hc3
  · exact exists_10119 hc1 hc2 hc3
  · exact exists_10120 hc1 hc2 hc3
private theorem exists_block_10121_10140 (m : ℕ) (hlo : 10121 ≤ m) (hhi : m ≤ 10140) (hc1 : m % 4 = 0) (hc2 : m % 16 ≠ 0) (hc3 : m ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, m = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 := by
  interval_cases m
  · exact exists_10121 hc1 hc2 hc3
  · exact exists_10122 hc1 hc2 hc3
  · exact exists_10123 hc1 hc2 hc3
  · exact exists_10124 hc1 hc2 hc3
  · exact exists_10125 hc1 hc2 hc3
  · exact exists_10126 hc1 hc2 hc3
  · exact exists_10127 hc1 hc2 hc3
  · exact exists_10128 hc1 hc2 hc3
  · exact exists_10129 hc1 hc2 hc3
  · exact exists_10130 hc1 hc2 hc3
  · exact exists_10131 hc1 hc2 hc3
  · exact exists_10132 hc1 hc2 hc3
  · exact exists_10133 hc1 hc2 hc3
  · exact exists_10134 hc1 hc2 hc3
  · exact exists_10135 hc1 hc2 hc3
  · exact exists_10136 hc1 hc2 hc3
  · exact exists_10137 hc1 hc2 hc3
  · exact exists_10138 hc1 hc2 hc3
  · exact exists_10139 hc1 hc2 hc3
  · exact exists_10140 hc1 hc2 hc3
private theorem exists_block_10141_10160 (m : ℕ) (hlo : 10141 ≤ m) (hhi : m ≤ 10160) (hc1 : m % 4 = 0) (hc2 : m % 16 ≠ 0) (hc3 : m ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, m = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 := by
  interval_cases m
  · exact exists_10141 hc1 hc2 hc3
  · exact exists_10142 hc1 hc2 hc3
  · exact exists_10143 hc1 hc2 hc3
  · exact exists_10144 hc1 hc2 hc3
  · exact exists_10145 hc1 hc2 hc3
  · exact exists_10146 hc1 hc2 hc3
  · exact exists_10147 hc1 hc2 hc3
  · exact exists_10148 hc1 hc2 hc3
  · exact exists_10149 hc1 hc2 hc3
  · exact exists_10150 hc1 hc2 hc3
  · exact exists_10151 hc1 hc2 hc3
  · exact exists_10152 hc1 hc2 hc3
  · exact exists_10153 hc1 hc2 hc3
  · exact exists_10154 hc1 hc2 hc3
  · exact exists_10155 hc1 hc2 hc3
  · exact exists_10156 hc1 hc2 hc3
  · exact exists_10157 hc1 hc2 hc3
  · exact exists_10158 hc1 hc2 hc3
  · exact exists_10159 hc1 hc2 hc3
  · exact exists_10160 hc1 hc2 hc3
private theorem exists_block_10161_10180 (m : ℕ) (hlo : 10161 ≤ m) (hhi : m ≤ 10180) (hc1 : m % 4 = 0) (hc2 : m % 16 ≠ 0) (hc3 : m ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, m = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 := by
  interval_cases m
  · exact exists_10161 hc1 hc2 hc3
  · exact exists_10162 hc1 hc2 hc3
  · exact exists_10163 hc1 hc2 hc3
  · exact exists_10164 hc1 hc2 hc3
  · exact exists_10165 hc1 hc2 hc3
  · exact exists_10166 hc1 hc2 hc3
  · exact exists_10167 hc1 hc2 hc3
  · exact exists_10168 hc1 hc2 hc3
  · exact exists_10169 hc1 hc2 hc3
  · exact exists_10170 hc1 hc2 hc3
  · exact exists_10171 hc1 hc2 hc3
  · exact exists_10172 hc1 hc2 hc3
  · exact exists_10173 hc1 hc2 hc3
  · exact exists_10174 hc1 hc2 hc3
  · exact exists_10175 hc1 hc2 hc3
  · exact exists_10176 hc1 hc2 hc3
  · exact exists_10177 hc1 hc2 hc3
  · exact exists_10178 hc1 hc2 hc3
  · exact exists_10179 hc1 hc2 hc3
  · exact exists_10180 hc1 hc2 hc3
private theorem exists_block_10181_10200 (m : ℕ) (hlo : 10181 ≤ m) (hhi : m ≤ 10200) (hc1 : m % 4 = 0) (hc2 : m % 16 ≠ 0) (hc3 : m ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, m = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 := by
  interval_cases m
  · exact exists_10181 hc1 hc2 hc3
  · exact exists_10182 hc1 hc2 hc3
  · exact exists_10183 hc1 hc2 hc3
  · exact exists_10184 hc1 hc2 hc3
  · exact exists_10185 hc1 hc2 hc3
  · exact exists_10186 hc1 hc2 hc3
  · exact exists_10187 hc1 hc2 hc3
  · exact exists_10188 hc1 hc2 hc3
  · exact exists_10189 hc1 hc2 hc3
  · exact exists_10190 hc1 hc2 hc3
  · exact exists_10191 hc1 hc2 hc3
  · exact exists_10192 hc1 hc2 hc3
  · exact exists_10193 hc1 hc2 hc3
  · exact exists_10194 hc1 hc2 hc3
  · exact exists_10195 hc1 hc2 hc3
  · exact exists_10196 hc1 hc2 hc3
  · exact exists_10197 hc1 hc2 hc3
  · exact exists_10198 hc1 hc2 hc3
  · exact exists_10199 hc1 hc2 hc3
  · exact exists_10200 hc1 hc2 hc3
private theorem exists_block_10201_10220 (m : ℕ) (hlo : 10201 ≤ m) (hhi : m ≤ 10220) (hc1 : m % 4 = 0) (hc2 : m % 16 ≠ 0) (hc3 : m ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, m = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 := by
  interval_cases m
  · exact exists_10201 hc1 hc2 hc3
  · exact exists_10202 hc1 hc2 hc3
  · exact exists_10203 hc1 hc2 hc3
  · exact exists_10204 hc1 hc2 hc3
  · exact exists_10205 hc1 hc2 hc3
  · exact exists_10206 hc1 hc2 hc3
  · exact exists_10207 hc1 hc2 hc3
  · exact exists_10208 hc1 hc2 hc3
  · exact exists_10209 hc1 hc2 hc3
  · exact exists_10210 hc1 hc2 hc3
  · exact exists_10211 hc1 hc2 hc3
  · exact exists_10212 hc1 hc2 hc3
  · exact exists_10213 hc1 hc2 hc3
  · exact exists_10214 hc1 hc2 hc3
  · exact exists_10215 hc1 hc2 hc3
  · exact exists_10216 hc1 hc2 hc3
  · exact exists_10217 hc1 hc2 hc3
  · exact exists_10218 hc1 hc2 hc3
  · exact exists_10219 hc1 hc2 hc3
  · exact exists_10220 hc1 hc2 hc3
private theorem exists_block_10221_10240 (m : ℕ) (hlo : 10221 ≤ m) (hhi : m ≤ 10240) (hc1 : m % 4 = 0) (hc2 : m % 16 ≠ 0) (hc3 : m ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, m = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 := by
  interval_cases m
  · exact exists_10221 hc1 hc2 hc3
  · exact exists_10222 hc1 hc2 hc3
  · exact exists_10223 hc1 hc2 hc3
  · exact exists_10224 hc1 hc2 hc3
  · exact exists_10225 hc1 hc2 hc3
  · exact exists_10226 hc1 hc2 hc3
  · exact exists_10227 hc1 hc2 hc3
  · exact exists_10228 hc1 hc2 hc3
  · exact exists_10229 hc1 hc2 hc3
  · exact exists_10230 hc1 hc2 hc3
  · exact exists_10231 hc1 hc2 hc3
  · exact exists_10232 hc1 hc2 hc3
  · exact exists_10233 hc1 hc2 hc3
  · exact exists_10234 hc1 hc2 hc3
  · exact exists_10235 hc1 hc2 hc3
  · exact exists_10236 hc1 hc2 hc3
  · exact exists_10237 hc1 hc2 hc3
  · exact exists_10238 hc1 hc2 hc3
  · exact exists_10239 hc1 hc2 hc3
  · exact exists_10240 hc1 hc2 hc3
private theorem exists_block_10241_10260 (m : ℕ) (hlo : 10241 ≤ m) (hhi : m ≤ 10260) (hc1 : m % 4 = 0) (hc2 : m % 16 ≠ 0) (hc3 : m ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, m = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 := by
  interval_cases m
  · exact exists_10241 hc1 hc2 hc3
  · exact exists_10242 hc1 hc2 hc3
  · exact exists_10243 hc1 hc2 hc3
  · exact exists_10244 hc1 hc2 hc3
  · exact exists_10245 hc1 hc2 hc3
  · exact exists_10246 hc1 hc2 hc3
  · exact exists_10247 hc1 hc2 hc3
  · exact exists_10248 hc1 hc2 hc3
  · exact exists_10249 hc1 hc2 hc3
  · exact exists_10250 hc1 hc2 hc3
  · exact exists_10251 hc1 hc2 hc3
  · exact exists_10252 hc1 hc2 hc3
  · exact exists_10253 hc1 hc2 hc3
  · exact exists_10254 hc1 hc2 hc3
  · exact exists_10255 hc1 hc2 hc3
  · exact exists_10256 hc1 hc2 hc3
  · exact exists_10257 hc1 hc2 hc3
  · exact exists_10258 hc1 hc2 hc3
  · exact exists_10259 hc1 hc2 hc3
  · exact exists_10260 hc1 hc2 hc3
private theorem exists_block_10261_10280 (m : ℕ) (hlo : 10261 ≤ m) (hhi : m ≤ 10280) (hc1 : m % 4 = 0) (hc2 : m % 16 ≠ 0) (hc3 : m ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, m = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 := by
  interval_cases m
  · exact exists_10261 hc1 hc2 hc3
  · exact exists_10262 hc1 hc2 hc3
  · exact exists_10263 hc1 hc2 hc3
  · exact exists_10264 hc1 hc2 hc3
  · exact exists_10265 hc1 hc2 hc3
  · exact exists_10266 hc1 hc2 hc3
  · exact exists_10267 hc1 hc2 hc3
  · exact exists_10268 hc1 hc2 hc3
  · exact exists_10269 hc1 hc2 hc3
  · exact exists_10270 hc1 hc2 hc3
  · exact exists_10271 hc1 hc2 hc3
  · exact exists_10272 hc1 hc2 hc3
  · exact exists_10273 hc1 hc2 hc3
  · exact exists_10274 hc1 hc2 hc3
  · exact exists_10275 hc1 hc2 hc3
  · exact exists_10276 hc1 hc2 hc3
  · exact exists_10277 hc1 hc2 hc3
  · exact exists_10278 hc1 hc2 hc3
  · exact exists_10279 hc1 hc2 hc3
  · exact exists_10280 hc1 hc2 hc3
private theorem exists_block_10281_10300 (m : ℕ) (hlo : 10281 ≤ m) (hhi : m ≤ 10300) (hc1 : m % 4 = 0) (hc2 : m % 16 ≠ 0) (hc3 : m ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, m = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 := by
  interval_cases m
  · exact exists_10281 hc1 hc2 hc3
  · exact exists_10282 hc1 hc2 hc3
  · exact exists_10283 hc1 hc2 hc3
  · exact exists_10284 hc1 hc2 hc3
  · exact exists_10285 hc1 hc2 hc3
  · exact exists_10286 hc1 hc2 hc3
  · exact exists_10287 hc1 hc2 hc3
  · exact exists_10288 hc1 hc2 hc3
  · exact exists_10289 hc1 hc2 hc3
  · exact exists_10290 hc1 hc2 hc3
  · exact exists_10291 hc1 hc2 hc3
  · exact exists_10292 hc1 hc2 hc3
  · exact exists_10293 hc1 hc2 hc3
  · exact exists_10294 hc1 hc2 hc3
  · exact exists_10295 hc1 hc2 hc3
  · exact exists_10296 hc1 hc2 hc3
  · exact exists_10297 hc1 hc2 hc3
  · exact exists_10298 hc1 hc2 hc3
  · exact exists_10299 hc1 hc2 hc3
  · exact exists_10300 hc1 hc2 hc3

private theorem exists_of_range (m : ℕ) (hn : 10000 < m) (hN : m ≤ 10300) (hc1 : m % 4 = 0) (hc2 : m % 16 ≠ 0) (hc3 : m ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ∃ a b c d : ℕ, m = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 := by
  rcases Nat.lt_or_ge m 10021 with h10021 | h10021
  · exact exists_block_10001_10020 m (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h10021) hc1 hc2 hc3
  rcases Nat.lt_or_ge m 10041 with h10041 | h10041
  · exact exists_block_10021_10040 m h10021 (Nat.lt_succ_iff.mp h10041) hc1 hc2 hc3
  rcases Nat.lt_or_ge m 10061 with h10061 | h10061
  · exact exists_block_10041_10060 m h10041 (Nat.lt_succ_iff.mp h10061) hc1 hc2 hc3
  rcases Nat.lt_or_ge m 10081 with h10081 | h10081
  · exact exists_block_10061_10080 m h10061 (Nat.lt_succ_iff.mp h10081) hc1 hc2 hc3
  rcases Nat.lt_or_ge m 10101 with h10101 | h10101
  · exact exists_block_10081_10100 m h10081 (Nat.lt_succ_iff.mp h10101) hc1 hc2 hc3
  rcases Nat.lt_or_ge m 10121 with h10121 | h10121
  · exact exists_block_10101_10120 m h10101 (Nat.lt_succ_iff.mp h10121) hc1 hc2 hc3
  rcases Nat.lt_or_ge m 10141 with h10141 | h10141
  · exact exists_block_10121_10140 m h10121 (Nat.lt_succ_iff.mp h10141) hc1 hc2 hc3
  rcases Nat.lt_or_ge m 10161 with h10161 | h10161
  · exact exists_block_10141_10160 m h10141 (Nat.lt_succ_iff.mp h10161) hc1 hc2 hc3
  rcases Nat.lt_or_ge m 10181 with h10181 | h10181
  · exact exists_block_10161_10180 m h10161 (Nat.lt_succ_iff.mp h10181) hc1 hc2 hc3
  rcases Nat.lt_or_ge m 10201 with h10201 | h10201
  · exact exists_block_10181_10200 m h10181 (Nat.lt_succ_iff.mp h10201) hc1 hc2 hc3
  rcases Nat.lt_or_ge m 10221 with h10221 | h10221
  · exact exists_block_10201_10220 m h10201 (Nat.lt_succ_iff.mp h10221) hc1 hc2 hc3
  rcases Nat.lt_or_ge m 10241 with h10241 | h10241
  · exact exists_block_10221_10240 m h10221 (Nat.lt_succ_iff.mp h10241) hc1 hc2 hc3
  rcases Nat.lt_or_ge m 10261 with h10261 | h10261
  · exact exists_block_10241_10260 m h10241 (Nat.lt_succ_iff.mp h10261) hc1 hc2 hc3
  rcases Nat.lt_or_ge m 10281 with h10281 | h10281
  · exact exists_block_10261_10280 m h10261 (Nat.lt_succ_iff.mp h10281) hc1 hc2 hc3
  exact exists_block_10281_10300 m h10281 hN hc1 hc2 hc3

def H1 : Prop :=
  ∀ m : ℕ, 10000 < m → m ≤ 10300 → m % 4 = 0 → m % 16 ≠ 0 → m ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ) →
    ∃ a b c d : ℕ, m = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4

def H2 : Prop :=
  ∀ m : ℕ, 10300 < m → m % 4 = 0 → m % 16 ≠ 0 → m ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ) →
    ∃ a b c d : ℕ, m = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4

theorem H1_holds : H1 := by
  intro m hn hN hc1 hc2 hc3
  exact exists_of_range m hn hN hc1 hc2 hc3

theorem main : H1 → H2 → OMA.R_oeis_a214891_R1_H2_R3.H2 := by
  intro h1 h2 m hn hc1 hc2 hc3
  rcases Nat.lt_or_ge 10300 m with h | h
  · exact h2 m h hc1 hc2 hc3
  · exact h1 m hn h hc1 hc2 hc3

end OMA.R_oeis_a214891_R1_H2_R3_H2_R1
