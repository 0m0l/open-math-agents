import OMAReductions.R_oeis_a219157_R1
import Mathlib

/-
  Every n with 40000 < n ≤ 40150 has a prime pair (p, q) counted by A219157.
  The leftover is every n > 40150.
-/

namespace OMA.R_oeis_a219157_R1_H2_R1

open OMA.S_oeis_a219157

private theorem exists_40001 : ∃ p q : ℕ, Counted 40001 p q :=
  ⟨39163, 419, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40002 : ∃ p q : ℕ, Counted 40002 p q :=
  ⟨39343, 659, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40003 : ∃ p q : ℕ, Counted 40003 p q :=
  ⟨39829, 29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40004 : ∃ p q : ℕ, Counted 40004 p q :=
  ⟨40153, 149, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40005 : ∃ p q : ℕ, Counted 40005 p q :=
  ⟨39841, 41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40006 : ∃ p q : ℕ, Counted 40006 p q :=
  ⟨39829, 59, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40007 : ∃ p q : ℕ, Counted 40007 p q :=
  ⟨37549, 1229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40008 : ∃ p q : ℕ, Counted 40008 p q :=
  ⟨39829, 179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40009 : ∃ p q : ℕ, Counted 40009 p q :=
  ⟨35083, 821, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40010 : ∃ p q : ℕ, Counted 40010 p q :=
  ⟨40039, 29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40011 : ∃ p q : ℕ, Counted 40011 p q :=
  ⟨34303, 1427, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40012 : ∃ p q : ℕ, Counted 40012 p q :=
  ⟨38449, 521, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40013 : ∃ p q : ℕ, Counted 40013 p q :=
  ⟨35839, 2087, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40014 : ∃ p q : ℕ, Counted 40014 p q :=
  ⟨39373, 641, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40015 : ∃ p q : ℕ, Counted 40015 p q :=
  ⟨39841, 29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40016 : ∃ p q : ℕ, Counted 40016 p q :=
  ⟨40153, 137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40017 : ∃ p q : ℕ, Counted 40017 p q :=
  ⟨39229, 197, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40018 : ∃ p q : ℕ, Counted 40018 p q :=
  ⟨39841, 59, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40019 : ∃ p q : ℕ, Counted 40019 p q :=
  ⟨36781, 1619, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40020 : ∃ p q : ℕ, Counted 40020 p q :=
  ⟨39841, 179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40021 : ∃ p q : ℕ, Counted 40021 p q :=
  ⟨21019, 3167, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40022 : ∃ p q : ℕ, Counted 40022 p q :=
  ⟨40039, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40023 : ∃ p q : ℕ, Counted 40023 p q :=
  ⟨35899, 1031, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40024 : ∃ p q : ℕ, Counted 40024 p q :=
  ⟨39343, 227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40025 : ∃ p q : ℕ, Counted 40025 p q :=
  ⟨39163, 431, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40026 : ∃ p q : ℕ, Counted 40026 p q :=
  ⟨39829, 197, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40027 : ∃ p q : ℕ, Counted 40027 p q :=
  ⟨36901, 521, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40028 : ∃ p q : ℕ, Counted 40028 p q :=
  ⟨40039, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40029 : ∃ p q : ℕ, Counted 40029 p q :=
  ⟨39241, 197, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40030 : ∃ p q : ℕ, Counted 40030 p q :=
  ⟨37549, 827, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40031 : ∃ p q : ℕ, Counted 40031 p q :=
  ⟨39829, 101, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40032 : ∃ p q : ℕ, Counted 40032 p q :=
  ⟨39841, 191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40033 : ∃ p q : ℕ, Counted 40033 p q :=
  ⟨38671, 227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40034 : ∃ p q : ℕ, Counted 40034 p q :=
  ⟨40039, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40035 : ∃ p q : ℕ, Counted 40035 p q :=
  ⟨35839, 1049, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40036 : ∃ p q : ℕ, Counted 40036 p q :=
  ⟨39229, 269, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40037 : ∃ p q : ℕ, Counted 40037 p q :=
  ⟨39343, 347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40038 : ∃ p q : ℕ, Counted 40038 p q :=
  ⟨39841, 197, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40039 : ∃ p q : ℕ, Counted 40039 p q :=
  ⟨31153, 1481, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40040 : ∃ p q : ℕ, Counted 40040 p q :=
  ⟨40639, 599, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40041 : ∃ p q : ℕ, Counted 40041 p q :=
  ⟨38653, 347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40042 : ∃ p q : ℕ, Counted 40042 p q :=
  ⟨39829, 71, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40043 : ∃ p q : ℕ, Counted 40043 p q :=
  ⟨39841, 101, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40044 : ∃ p q : ℕ, Counted 40044 p q :=
  ⟨40039, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40045 : ∃ p q : ℕ, Counted 40045 p q :=
  ⟨38611, 239, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40046 : ∃ p q : ℕ, Counted 40046 p q :=
  ⟨40153, 107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40047 : ∃ p q : ℕ, Counted 40047 p q :=
  ⟨38923, 281, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40048 : ∃ p q : ℕ, Counted 40048 p q :=
  ⟨40039, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40049 : ∃ p q : ℕ, Counted 40049 p q :=
  ⟨40039, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40050 : ∃ p q : ℕ, Counted 40050 p q :=
  ⟨40039, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40051 : ∃ p q : ℕ, Counted 40051 p q :=
  ⟨39229, 137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40052 : ∃ p q : ℕ, Counted 40052 p q :=
  ⟨40153, 101, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40053 : ∃ p q : ℕ, Counted 40053 p q :=
  ⟨38329, 431, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40054 : ∃ p q : ℕ, Counted 40054 p q :=
  ⟨40039, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40055 : ∃ p q : ℕ, Counted 40055 p q :=
  ⟨39841, 107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40056 : ∃ p q : ℕ, Counted 40056 p q :=
  ⟨40039, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40057 : ∃ p q : ℕ, Counted 40057 p q :=
  ⟨40039, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40058 : ∃ p q : ℕ, Counted 40058 p q :=
  ⟨40129, 71, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40059 : ∃ p q : ℕ, Counted 40059 p q :=
  ⟨40039, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40060 : ∃ p q : ℕ, Counted 40060 p q :=
  ⟨39343, 239, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40061 : ∃ p q : ℕ, Counted 40061 p q :=
  ⟨40039, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40062 : ∃ p q : ℕ, Counted 40062 p q :=
  ⟨39241, 821, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40063 : ∃ p q : ℕ, Counted 40063 p q :=
  ⟨39241, 137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40064 : ∃ p q : ℕ, Counted 40064 p q :=
  ⟨41761, 1697, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40065 : ∃ p q : ℕ, Counted 40065 p q :=
  ⟨39829, 59, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40066 : ∃ p q : ℕ, Counted 40066 p q :=
  ⟨36793, 1091, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40067 : ∃ p q : ℕ, Counted 40067 p q :=
  ⟨39373, 347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40068 : ∃ p q : ℕ, Counted 40068 p q :=
  ⟨40039, 29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40069 : ∃ p q : ℕ, Counted 40069 p q :=
  ⟨40039, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40070 : ∃ p q : ℕ, Counted 40070 p q :=
  ⟨40129, 59, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40071 : ∃ p q : ℕ, Counted 40071 p q :=
  ⟨39163, 227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40072 : ∃ p q : ℕ, Counted 40072 p q :=
  ⟨40039, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40073 : ∃ p q : ℕ, Counted 40073 p q :=
  ⟨40039, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40074 : ∃ p q : ℕ, Counted 40074 p q :=
  ⟨39043, 1031, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40075 : ∃ p q : ℕ, Counted 40075 p q :=
  ⟨39829, 41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40076 : ∃ p q : ℕ, Counted 40076 p q :=
  ⟨42073, 1997, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40077 : ∃ p q : ℕ, Counted 40077 p q :=
  ⟨39841, 59, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40078 : ∃ p q : ℕ, Counted 40078 p q :=
  ⟨37021, 1019, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40079 : ∃ p q : ℕ, Counted 40079 p q :=
  ⟨39241, 419, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40080 : ∃ p q : ℕ, Counted 40080 p q :=
  ⟨40039, 41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40081 : ∃ p q : ℕ, Counted 40081 p q :=
  ⟨28099, 1997, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40082 : ∃ p q : ℕ, Counted 40082 p q :=
  ⟨40153, 71, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40083 : ∃ p q : ℕ, Counted 40083 p q :=
  ⟨40039, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40084 : ∃ p q : ℕ, Counted 40084 p q :=
  ⟨39511, 191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40085 : ∃ p q : ℕ, Counted 40085 p q :=
  ⟨39163, 461, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40086 : ∃ p q : ℕ, Counted 40086 p q :=
  ⟨39229, 857, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40087 : ∃ p q : ℕ, Counted 40087 p q :=
  ⟨39841, 41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40088 : ∃ p q : ℕ, Counted 40088 p q :=
  ⟨40129, 41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40089 : ∃ p q : ℕ, Counted 40089 p q :=
  ⟨39373, 179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40090 : ∃ p q : ℕ, Counted 40090 p q :=
  ⟨40039, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40091 : ∃ p q : ℕ, Counted 40091 p q :=
  ⟨39229, 431, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40092 : ∃ p q : ℕ, Counted 40092 p q :=
  ⟨39043, 1049, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40093 : ∃ p q : ℕ, Counted 40093 p q :=
  ⟨32719, 1229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40094 : ∃ p q : ℕ, Counted 40094 p q :=
  ⟨40153, 59, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40095 : ∃ p q : ℕ, Counted 40095 p q :=
  ⟨35899, 1049, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40096 : ∃ p q : ℕ, Counted 40096 p q :=
  ⟨39163, 311, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40097 : ∃ p q : ℕ, Counted 40097 p q :=
  ⟨40039, 29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40098 : ∃ p q : ℕ, Counted 40098 p q :=
  ⟨40039, 59, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40099 : ∃ p q : ℕ, Counted 40099 p q :=
  ⟨31393, 1451, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40100 : ∃ p q : ℕ, Counted 40100 p q :=
  ⟨40129, 29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40101 : ∃ p q : ℕ, Counted 40101 p q :=
  ⟨38713, 347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40102 : ∃ p q : ℕ, Counted 40102 p q :=
  ⟨39511, 197, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40103 : ∃ p q : ℕ, Counted 40103 p q :=
  ⟨39829, 137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40104 : ∃ p q : ℕ, Counted 40104 p q :=
  ⟨39043, 1061, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40105 : ∃ p q : ℕ, Counted 40105 p q :=
  ⟨40039, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40106 : ∃ p q : ℕ, Counted 40106 p q :=
  ⟨41983, 1877, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40107 : ∃ p q : ℕ, Counted 40107 p q :=
  ⟨40039, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40108 : ∃ p q : ℕ, Counted 40108 p q :=
  ⟨34261, 1949, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40109 : ∃ p q : ℕ, Counted 40109 p q :=
  ⟨34651, 2729, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40110 : ∃ p q : ℕ, Counted 40110 p q :=
  ⟨40039, 71, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40111 : ∃ p q : ℕ, Counted 40111 p q :=
  ⟨38749, 227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40112 : ∃ p q : ℕ, Counted 40112 p q :=
  ⟨40129, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40113 : ∃ p q : ℕ, Counted 40113 p q :=
  ⟨39829, 71, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40114 : ∃ p q : ℕ, Counted 40114 p q :=
  ⟨37021, 1031, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40115 : ∃ p q : ℕ, Counted 40115 p q :=
  ⟨39841, 137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40116 : ∃ p q : ℕ, Counted 40116 p q :=
  ⟨38449, 1667, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40117 : ∃ p q : ℕ, Counted 40117 p q :=
  ⟨39511, 101, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40118 : ∃ p q : ℕ, Counted 40118 p q :=
  ⟨40129, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40119 : ∃ p q : ℕ, Counted 40119 p q :=
  ⟨39163, 239, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40120 : ∃ p q : ℕ, Counted 40120 p q :=
  ⟨37693, 809, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40121 : ∃ p q : ℕ, Counted 40121 p q :=
  ⟨40039, 41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40122 : ∃ p q : ℕ, Counted 40122 p q :=
  ⟨39841, 281, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40123 : ∃ p q : ℕ, Counted 40123 p q :=
  ⟨39229, 149, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40124 : ∃ p q : ℕ, Counted 40124 p q :=
  ⟨40129, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40125 : ∃ p q : ℕ, Counted 40125 p q :=
  ⟨39841, 71, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40126 : ∃ p q : ℕ, Counted 40126 p q :=
  ⟨40039, 29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40127 : ∃ p q : ℕ, Counted 40127 p q :=
  ⟨39829, 149, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40128 : ∃ p q : ℕ, Counted 40128 p q :=
  ⟨39511, 617, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40129 : ∃ p q : ℕ, Counted 40129 p q :=
  ⟨37363, 461, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40130 : ∃ p q : ℕ, Counted 40130 p q :=
  ⟨40699, 569, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40131 : ∃ p q : ℕ, Counted 40131 p q :=
  ⟨39343, 197, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40132 : ∃ p q : ℕ, Counted 40132 p q :=
  ⟨39829, 101, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40133 : ∃ p q : ℕ, Counted 40133 p q :=
  ⟨39511, 311, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40134 : ∃ p q : ℕ, Counted 40134 p q :=
  ⟨40129, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40135 : ∃ p q : ℕ, Counted 40135 p q :=
  ⟨39241, 149, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40136 : ∃ p q : ℕ, Counted 40136 p q :=
  ⟨40153, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40137 : ∃ p q : ℕ, Counted 40137 p q :=
  ⟨39373, 191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40138 : ∃ p q : ℕ, Counted 40138 p q :=
  ⟨40129, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40139 : ∃ p q : ℕ, Counted 40139 p q :=
  ⟨40129, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40140 : ∃ p q : ℕ, Counted 40140 p q :=
  ⟨40129, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40141 : ∃ p q : ℕ, Counted 40141 p q :=
  ⟨40039, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40142 : ∃ p q : ℕ, Counted 40142 p q :=
  ⟨40153, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40143 : ∃ p q : ℕ, Counted 40143 p q :=
  ⟨35899, 1061, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40144 : ∃ p q : ℕ, Counted 40144 p q :=
  ⟨40129, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40145 : ∃ p q : ℕ, Counted 40145 p q :=
  ⟨37591, 1277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40146 : ∃ p q : ℕ, Counted 40146 p q :=
  ⟨40129, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40147 : ∃ p q : ℕ, Counted 40147 p q :=
  ⟨40129, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40148 : ∃ p q : ℕ, Counted 40148 p q :=
  ⟨40153, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40149 : ∃ p q : ℕ, Counted 40149 p q :=
  ⟨40129, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40150 : ∃ p q : ℕ, Counted 40150 p q :=
  ⟨39829, 107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_40001_40020 (n : ℕ) (hlo : 40001 ≤ n) (hhi : n ≤ 40020) :
    ∃ p q : ℕ, Counted n p q := by
  interval_cases n
  · exact exists_40001
  · exact exists_40002
  · exact exists_40003
  · exact exists_40004
  · exact exists_40005
  · exact exists_40006
  · exact exists_40007
  · exact exists_40008
  · exact exists_40009
  · exact exists_40010
  · exact exists_40011
  · exact exists_40012
  · exact exists_40013
  · exact exists_40014
  · exact exists_40015
  · exact exists_40016
  · exact exists_40017
  · exact exists_40018
  · exact exists_40019
  · exact exists_40020
private theorem exists_block_40021_40040 (n : ℕ) (hlo : 40021 ≤ n) (hhi : n ≤ 40040) :
    ∃ p q : ℕ, Counted n p q := by
  interval_cases n
  · exact exists_40021
  · exact exists_40022
  · exact exists_40023
  · exact exists_40024
  · exact exists_40025
  · exact exists_40026
  · exact exists_40027
  · exact exists_40028
  · exact exists_40029
  · exact exists_40030
  · exact exists_40031
  · exact exists_40032
  · exact exists_40033
  · exact exists_40034
  · exact exists_40035
  · exact exists_40036
  · exact exists_40037
  · exact exists_40038
  · exact exists_40039
  · exact exists_40040
private theorem exists_block_40041_40060 (n : ℕ) (hlo : 40041 ≤ n) (hhi : n ≤ 40060) :
    ∃ p q : ℕ, Counted n p q := by
  interval_cases n
  · exact exists_40041
  · exact exists_40042
  · exact exists_40043
  · exact exists_40044
  · exact exists_40045
  · exact exists_40046
  · exact exists_40047
  · exact exists_40048
  · exact exists_40049
  · exact exists_40050
  · exact exists_40051
  · exact exists_40052
  · exact exists_40053
  · exact exists_40054
  · exact exists_40055
  · exact exists_40056
  · exact exists_40057
  · exact exists_40058
  · exact exists_40059
  · exact exists_40060
private theorem exists_block_40061_40080 (n : ℕ) (hlo : 40061 ≤ n) (hhi : n ≤ 40080) :
    ∃ p q : ℕ, Counted n p q := by
  interval_cases n
  · exact exists_40061
  · exact exists_40062
  · exact exists_40063
  · exact exists_40064
  · exact exists_40065
  · exact exists_40066
  · exact exists_40067
  · exact exists_40068
  · exact exists_40069
  · exact exists_40070
  · exact exists_40071
  · exact exists_40072
  · exact exists_40073
  · exact exists_40074
  · exact exists_40075
  · exact exists_40076
  · exact exists_40077
  · exact exists_40078
  · exact exists_40079
  · exact exists_40080
private theorem exists_block_40081_40100 (n : ℕ) (hlo : 40081 ≤ n) (hhi : n ≤ 40100) :
    ∃ p q : ℕ, Counted n p q := by
  interval_cases n
  · exact exists_40081
  · exact exists_40082
  · exact exists_40083
  · exact exists_40084
  · exact exists_40085
  · exact exists_40086
  · exact exists_40087
  · exact exists_40088
  · exact exists_40089
  · exact exists_40090
  · exact exists_40091
  · exact exists_40092
  · exact exists_40093
  · exact exists_40094
  · exact exists_40095
  · exact exists_40096
  · exact exists_40097
  · exact exists_40098
  · exact exists_40099
  · exact exists_40100
private theorem exists_block_40101_40120 (n : ℕ) (hlo : 40101 ≤ n) (hhi : n ≤ 40120) :
    ∃ p q : ℕ, Counted n p q := by
  interval_cases n
  · exact exists_40101
  · exact exists_40102
  · exact exists_40103
  · exact exists_40104
  · exact exists_40105
  · exact exists_40106
  · exact exists_40107
  · exact exists_40108
  · exact exists_40109
  · exact exists_40110
  · exact exists_40111
  · exact exists_40112
  · exact exists_40113
  · exact exists_40114
  · exact exists_40115
  · exact exists_40116
  · exact exists_40117
  · exact exists_40118
  · exact exists_40119
  · exact exists_40120
private theorem exists_block_40121_40140 (n : ℕ) (hlo : 40121 ≤ n) (hhi : n ≤ 40140) :
    ∃ p q : ℕ, Counted n p q := by
  interval_cases n
  · exact exists_40121
  · exact exists_40122
  · exact exists_40123
  · exact exists_40124
  · exact exists_40125
  · exact exists_40126
  · exact exists_40127
  · exact exists_40128
  · exact exists_40129
  · exact exists_40130
  · exact exists_40131
  · exact exists_40132
  · exact exists_40133
  · exact exists_40134
  · exact exists_40135
  · exact exists_40136
  · exact exists_40137
  · exact exists_40138
  · exact exists_40139
  · exact exists_40140
private theorem exists_block_40141_40150 (n : ℕ) (hlo : 40141 ≤ n) (hhi : n ≤ 40150) :
    ∃ p q : ℕ, Counted n p q := by
  interval_cases n
  · exact exists_40141
  · exact exists_40142
  · exact exists_40143
  · exact exists_40144
  · exact exists_40145
  · exact exists_40146
  · exact exists_40147
  · exact exists_40148
  · exact exists_40149
  · exact exists_40150

private theorem exists_of_range (n : ℕ) (hn : 40000 < n) (hN : n ≤ 40150) :
    ∃ p q : ℕ, Counted n p q := by
  rcases Nat.lt_or_ge n 40021 with h40021 | h40021
  · exact exists_block_40001_40020 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h40021)
  rcases Nat.lt_or_ge n 40041 with h40041 | h40041
  · exact exists_block_40021_40040 n h40021 (Nat.lt_succ_iff.mp h40041)
  rcases Nat.lt_or_ge n 40061 with h40061 | h40061
  · exact exists_block_40041_40060 n h40041 (Nat.lt_succ_iff.mp h40061)
  rcases Nat.lt_or_ge n 40081 with h40081 | h40081
  · exact exists_block_40061_40080 n h40061 (Nat.lt_succ_iff.mp h40081)
  rcases Nat.lt_or_ge n 40101 with h40101 | h40101
  · exact exists_block_40081_40100 n h40081 (Nat.lt_succ_iff.mp h40101)
  rcases Nat.lt_or_ge n 40121 with h40121 | h40121
  · exact exists_block_40101_40120 n h40101 (Nat.lt_succ_iff.mp h40121)
  rcases Nat.lt_or_ge n 40141 with h40141 | h40141
  · exact exists_block_40121_40140 n h40121 (Nat.lt_succ_iff.mp h40141)
  exact exists_block_40141_40150 n h40141 hN

def H1 : Prop :=
  ∀ n : ℕ, 40000 < n → n ≤ 40150 → ∃ p q : ℕ, Counted n p q

def H2 : Prop :=
  ∀ n : ℕ, 40150 < n → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a219157_R1.H2 := by
  intro h1 h2 n hn hne
  rcases Nat.lt_or_ge 40150 n with h | h
  · exact h2 n h hne
  · exact h1 n hn h

end OMA.R_oeis_a219157_R1_H2_R1
