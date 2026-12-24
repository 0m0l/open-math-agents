import OMAReductions.R_oeis_a223175_R1
import Mathlib

/-
  Every odd m with 40001 < m ≤ 40151 is p + 8q with p, q prime.
  The leftover is every such m > 40151.
-/

namespace OMA.R_oeis_a223175_R1_H2_R1

private theorem exists_40002 (ho : Odd 40002) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40002 = p + 8 * q :=
  absurd ho (by decide)
private theorem exists_40003 (ho : Odd 40003) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40003 = p + 8 * q :=
  ⟨39979, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40004 (ho : Odd 40004) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40004 = p + 8 * q :=
  absurd ho (by decide)
private theorem exists_40005 (ho : Odd 40005) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40005 = p + 8 * q :=
  ⟨39989, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40006 (ho : Odd 40006) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40006 = p + 8 * q :=
  absurd ho (by decide)
private theorem exists_40007 (ho : Odd 40007) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40007 = p + 8 * q :=
  ⟨39983, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40008 (ho : Odd 40008) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40008 = p + 8 * q :=
  absurd ho (by decide)
private theorem exists_40009 (ho : Odd 40009) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40009 = p + 8 * q :=
  ⟨39953, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40010 (ho : Odd 40010) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40010 = p + 8 * q :=
  absurd ho (by decide)
private theorem exists_40011 (ho : Odd 40011) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40011 = p + 8 * q :=
  ⟨39971, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40012 (ho : Odd 40012) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40012 = p + 8 * q :=
  absurd ho (by decide)
private theorem exists_40013 (ho : Odd 40013) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40013 = p + 8 * q :=
  ⟨39989, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40014 (ho : Odd 40014) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40014 = p + 8 * q :=
  absurd ho (by decide)
private theorem exists_40015 (ho : Odd 40015) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40015 = p + 8 * q :=
  ⟨39863, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40016 (ho : Odd 40016) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40016 = p + 8 * q :=
  absurd ho (by decide)
private theorem exists_40017 (ho : Odd 40017) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40017 = p + 8 * q :=
  ⟨39929, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40018 (ho : Odd 40018) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40018 = p + 8 * q :=
  absurd ho (by decide)
private theorem exists_40019 (ho : Odd 40019) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40019 = p + 8 * q :=
  ⟨39979, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40020 (ho : Odd 40020) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40020 = p + 8 * q :=
  absurd ho (by decide)
private theorem exists_40021 (ho : Odd 40021) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40021 = p + 8 * q :=
  ⟨39869, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40022 (ho : Odd 40022) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40022 = p + 8 * q :=
  absurd ho (by decide)
private theorem exists_40023 (ho : Odd 40023) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40023 = p + 8 * q :=
  ⟨39983, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40024 (ho : Odd 40024) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40024 = p + 8 * q :=
  absurd ho (by decide)
private theorem exists_40025 (ho : Odd 40025) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40025 = p + 8 * q :=
  ⟨40009, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40026 (ho : Odd 40026) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40026 = p + 8 * q :=
  absurd ho (by decide)
private theorem exists_40027 (ho : Odd 40027) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40027 = p + 8 * q :=
  ⟨39971, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40028 (ho : Odd 40028) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40028 = p + 8 * q :=
  absurd ho (by decide)
private theorem exists_40029 (ho : Odd 40029) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40029 = p + 8 * q :=
  ⟨40013, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40030 (ho : Odd 40030) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40030 = p + 8 * q :=
  absurd ho (by decide)
private theorem exists_40031 (ho : Odd 40031) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40031 = p + 8 * q :=
  ⟨39847, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40032 (ho : Odd 40032) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40032 = p + 8 * q :=
  absurd ho (by decide)
private theorem exists_40033 (ho : Odd 40033) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40033 = p + 8 * q :=
  ⟨40009, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40034 (ho : Odd 40034) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40034 = p + 8 * q :=
  absurd ho (by decide)
private theorem exists_40035 (ho : Odd 40035) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40035 = p + 8 * q :=
  ⟨39979, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40036 (ho : Odd 40036) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40036 = p + 8 * q :=
  absurd ho (by decide)
private theorem exists_40037 (ho : Odd 40037) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40037 = p + 8 * q :=
  ⟨40013, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40038 (ho : Odd 40038) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40038 = p + 8 * q :=
  absurd ho (by decide)
private theorem exists_40039 (ho : Odd 40039) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40039 = p + 8 * q :=
  ⟨39983, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40040 (ho : Odd 40040) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40040 = p + 8 * q :=
  absurd ho (by decide)
private theorem exists_40041 (ho : Odd 40041) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40041 = p + 8 * q :=
  ⟨39953, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40042 (ho : Odd 40042) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40042 = p + 8 * q :=
  absurd ho (by decide)
private theorem exists_40043 (ho : Odd 40043) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40043 = p + 8 * q :=
  ⟨39667, 47, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40044 (ho : Odd 40044) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40044 = p + 8 * q :=
  absurd ho (by decide)
private theorem exists_40045 (ho : Odd 40045) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40045 = p + 8 * q :=
  ⟨39989, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40046 (ho : Odd 40046) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40046 = p + 8 * q :=
  absurd ho (by decide)
private theorem exists_40047 (ho : Odd 40047) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40047 = p + 8 * q :=
  ⟨40031, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40048 (ho : Odd 40048) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40048 = p + 8 * q :=
  absurd ho (by decide)
private theorem exists_40049 (ho : Odd 40049) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40049 = p + 8 * q :=
  ⟨40009, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40050 (ho : Odd 40050) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40050 = p + 8 * q :=
  absurd ho (by decide)
private theorem exists_40051 (ho : Odd 40051) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40051 = p + 8 * q :=
  ⟨39563, 61, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40052 (ho : Odd 40052) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40052 = p + 8 * q :=
  absurd ho (by decide)
private theorem exists_40053 (ho : Odd 40053) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40053 = p + 8 * q :=
  ⟨40037, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40054 (ho : Odd 40054) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40054 = p + 8 * q :=
  absurd ho (by decide)
private theorem exists_40055 (ho : Odd 40055) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40055 = p + 8 * q :=
  ⟨40039, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40056 (ho : Odd 40056) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40056 = p + 8 * q :=
  absurd ho (by decide)
private theorem exists_40057 (ho : Odd 40057) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40057 = p + 8 * q :=
  ⟨39953, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40058 (ho : Odd 40058) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40058 = p + 8 * q :=
  absurd ho (by decide)
private theorem exists_40059 (ho : Odd 40059) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40059 = p + 8 * q :=
  ⟨39971, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40060 (ho : Odd 40060) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40060 = p + 8 * q :=
  absurd ho (by decide)
private theorem exists_40061 (ho : Odd 40061) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40061 = p + 8 * q :=
  ⟨40037, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40062 (ho : Odd 40062) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40062 = p + 8 * q :=
  absurd ho (by decide)
private theorem exists_40063 (ho : Odd 40063) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40063 = p + 8 * q :=
  ⟨40039, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40064 (ho : Odd 40064) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40064 = p + 8 * q :=
  absurd ho (by decide)
private theorem exists_40065 (ho : Odd 40065) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40065 = p + 8 * q :=
  ⟨40009, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40066 (ho : Odd 40066) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40066 = p + 8 * q :=
  absurd ho (by decide)
private theorem exists_40067 (ho : Odd 40067) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40067 = p + 8 * q :=
  ⟨39979, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40068 (ho : Odd 40068) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40068 = p + 8 * q :=
  absurd ho (by decide)
private theorem exists_40069 (ho : Odd 40069) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40069 = p + 8 * q :=
  ⟨40013, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40070 (ho : Odd 40070) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40070 = p + 8 * q :=
  absurd ho (by decide)
private theorem exists_40071 (ho : Odd 40071) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40071 = p + 8 * q :=
  ⟨40031, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40072 (ho : Odd 40072) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40072 = p + 8 * q :=
  absurd ho (by decide)
private theorem exists_40073 (ho : Odd 40073) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40073 = p + 8 * q :=
  ⟨39937, 17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40074 (ho : Odd 40074) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40074 = p + 8 * q :=
  absurd ho (by decide)
private theorem exists_40075 (ho : Odd 40075) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40075 = p + 8 * q :=
  ⟨39971, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40076 (ho : Odd 40076) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40076 = p + 8 * q :=
  absurd ho (by decide)
private theorem exists_40077 (ho : Odd 40077) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40077 = p + 8 * q :=
  ⟨40037, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40078 (ho : Odd 40078) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40078 = p + 8 * q :=
  absurd ho (by decide)
private theorem exists_40079 (ho : Odd 40079) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40079 = p + 8 * q :=
  ⟨40063, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40080 (ho : Odd 40080) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40080 = p + 8 * q :=
  absurd ho (by decide)
private theorem exists_40081 (ho : Odd 40081) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40081 = p + 8 * q :=
  ⟨39929, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40082 (ho : Odd 40082) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40082 = p + 8 * q :=
  absurd ho (by decide)
private theorem exists_40083 (ho : Odd 40083) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40083 = p + 8 * q :=
  ⟨39979, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40084 (ho : Odd 40084) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40084 = p + 8 * q :=
  absurd ho (by decide)
private theorem exists_40085 (ho : Odd 40085) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40085 = p + 8 * q :=
  ⟨39901, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40086 (ho : Odd 40086) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40086 = p + 8 * q :=
  absurd ho (by decide)
private theorem exists_40087 (ho : Odd 40087) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40087 = p + 8 * q :=
  ⟨40063, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40088 (ho : Odd 40088) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40088 = p + 8 * q :=
  absurd ho (by decide)
private theorem exists_40089 (ho : Odd 40089) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40089 = p + 8 * q :=
  ⟨39953, 17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40090 (ho : Odd 40090) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40090 = p + 8 * q :=
  absurd ho (by decide)
private theorem exists_40091 (ho : Odd 40091) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40091 = p + 8 * q :=
  ⟨39667, 53, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40092 (ho : Odd 40092) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40092 = p + 8 * q :=
  absurd ho (by decide)
private theorem exists_40093 (ho : Odd 40093) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40093 = p + 8 * q :=
  ⟨40037, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40094 (ho : Odd 40094) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40094 = p + 8 * q :=
  absurd ho (by decide)
private theorem exists_40095 (ho : Odd 40095) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40095 = p + 8 * q :=
  ⟨40039, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40096 (ho : Odd 40096) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40096 = p + 8 * q :=
  absurd ho (by decide)
private theorem exists_40097 (ho : Odd 40097) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40097 = p + 8 * q :=
  ⟨40009, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40098 (ho : Odd 40098) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40098 = p + 8 * q :=
  absurd ho (by decide)
private theorem exists_40099 (ho : Odd 40099) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40099 = p + 8 * q :=
  ⟨39563, 67, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40100 (ho : Odd 40100) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40100 = p + 8 * q :=
  absurd ho (by decide)
private theorem exists_40101 (ho : Odd 40101) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40101 = p + 8 * q :=
  ⟨40013, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40102 (ho : Odd 40102) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40102 = p + 8 * q :=
  absurd ho (by decide)
private theorem exists_40103 (ho : Odd 40103) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40103 = p + 8 * q :=
  ⟨40087, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40104 (ho : Odd 40104) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40104 = p + 8 * q :=
  absurd ho (by decide)
private theorem exists_40105 (ho : Odd 40105) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40105 = p + 8 * q :=
  ⟨39953, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40106 (ho : Odd 40106) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40106 = p + 8 * q :=
  absurd ho (by decide)
private theorem exists_40107 (ho : Odd 40107) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40107 = p + 8 * q :=
  ⟨39971, 17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40108 (ho : Odd 40108) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40108 = p + 8 * q :=
  absurd ho (by decide)
private theorem exists_40109 (ho : Odd 40109) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40109 = p + 8 * q :=
  ⟨40093, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40110 (ho : Odd 40110) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40110 = p + 8 * q :=
  absurd ho (by decide)
private theorem exists_40111 (ho : Odd 40111) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40111 = p + 8 * q :=
  ⟨40087, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40112 (ho : Odd 40112) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40112 = p + 8 * q :=
  absurd ho (by decide)
private theorem exists_40113 (ho : Odd 40113) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40113 = p + 8 * q :=
  ⟨40009, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40114 (ho : Odd 40114) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40114 = p + 8 * q :=
  absurd ho (by decide)
private theorem exists_40115 (ho : Odd 40115) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40115 = p + 8 * q :=
  ⟨40099, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40116 (ho : Odd 40116) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40116 = p + 8 * q :=
  absurd ho (by decide)
private theorem exists_40117 (ho : Odd 40117) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40117 = p + 8 * q :=
  ⟨40093, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40118 (ho : Odd 40118) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40118 = p + 8 * q :=
  absurd ho (by decide)
private theorem exists_40119 (ho : Odd 40119) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40119 = p + 8 * q :=
  ⟨40063, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40120 (ho : Odd 40120) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40120 = p + 8 * q :=
  absurd ho (by decide)
private theorem exists_40121 (ho : Odd 40121) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40121 = p + 8 * q :=
  ⟨39937, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40122 (ho : Odd 40122) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40122 = p + 8 * q :=
  absurd ho (by decide)
private theorem exists_40123 (ho : Odd 40123) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40123 = p + 8 * q :=
  ⟨40099, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40124 (ho : Odd 40124) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40124 = p + 8 * q :=
  absurd ho (by decide)
private theorem exists_40125 (ho : Odd 40125) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40125 = p + 8 * q :=
  ⟨40037, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40126 (ho : Odd 40126) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40126 = p + 8 * q :=
  absurd ho (by decide)
private theorem exists_40127 (ho : Odd 40127) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40127 = p + 8 * q :=
  ⟨40111, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40128 (ho : Odd 40128) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40128 = p + 8 * q :=
  absurd ho (by decide)
private theorem exists_40129 (ho : Odd 40129) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40129 = p + 8 * q :=
  ⟨39113, 127, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40130 (ho : Odd 40130) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40130 = p + 8 * q :=
  absurd ho (by decide)
private theorem exists_40131 (ho : Odd 40131) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40131 = p + 8 * q :=
  ⟨39979, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40132 (ho : Odd 40132) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40132 = p + 8 * q :=
  absurd ho (by decide)
private theorem exists_40133 (ho : Odd 40133) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40133 = p + 8 * q :=
  ⟨40093, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40134 (ho : Odd 40134) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40134 = p + 8 * q :=
  absurd ho (by decide)
private theorem exists_40135 (ho : Odd 40135) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40135 = p + 8 * q :=
  ⟨40111, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40136 (ho : Odd 40136) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40136 = p + 8 * q :=
  absurd ho (by decide)
private theorem exists_40137 (ho : Odd 40137) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40137 = p + 8 * q :=
  ⟨39953, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40138 (ho : Odd 40138) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40138 = p + 8 * q :=
  absurd ho (by decide)
private theorem exists_40139 (ho : Odd 40139) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40139 = p + 8 * q :=
  ⟨40123, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40140 (ho : Odd 40140) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40140 = p + 8 * q :=
  absurd ho (by decide)
private theorem exists_40141 (ho : Odd 40141) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40141 = p + 8 * q :=
  ⟨40037, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40142 (ho : Odd 40142) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40142 = p + 8 * q :=
  absurd ho (by decide)
private theorem exists_40143 (ho : Odd 40143) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40143 = p + 8 * q :=
  ⟨40127, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40144 (ho : Odd 40144) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40144 = p + 8 * q :=
  absurd ho (by decide)
private theorem exists_40145 (ho : Odd 40145) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40145 = p + 8 * q :=
  ⟨40129, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40146 (ho : Odd 40146) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40146 = p + 8 * q :=
  absurd ho (by decide)
private theorem exists_40147 (ho : Odd 40147) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40147 = p + 8 * q :=
  ⟨40123, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40148 (ho : Odd 40148) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40148 = p + 8 * q :=
  absurd ho (by decide)
private theorem exists_40149 (ho : Odd 40149) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40149 = p + 8 * q :=
  ⟨40093, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40150 (ho : Odd 40150) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40150 = p + 8 * q :=
  absurd ho (by decide)
private theorem exists_40151 (ho : Odd 40151) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40151 = p + 8 * q :=
  ⟨40127, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_40002_40021 (m : ℕ) (hlo : 40002 ≤ m) (hhi : m ≤ 40021) (ho : Odd m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q := by
  interval_cases m
  · exact exists_40002 ho
  · exact exists_40003 ho
  · exact exists_40004 ho
  · exact exists_40005 ho
  · exact exists_40006 ho
  · exact exists_40007 ho
  · exact exists_40008 ho
  · exact exists_40009 ho
  · exact exists_40010 ho
  · exact exists_40011 ho
  · exact exists_40012 ho
  · exact exists_40013 ho
  · exact exists_40014 ho
  · exact exists_40015 ho
  · exact exists_40016 ho
  · exact exists_40017 ho
  · exact exists_40018 ho
  · exact exists_40019 ho
  · exact exists_40020 ho
  · exact exists_40021 ho
private theorem exists_block_40022_40041 (m : ℕ) (hlo : 40022 ≤ m) (hhi : m ≤ 40041) (ho : Odd m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q := by
  interval_cases m
  · exact exists_40022 ho
  · exact exists_40023 ho
  · exact exists_40024 ho
  · exact exists_40025 ho
  · exact exists_40026 ho
  · exact exists_40027 ho
  · exact exists_40028 ho
  · exact exists_40029 ho
  · exact exists_40030 ho
  · exact exists_40031 ho
  · exact exists_40032 ho
  · exact exists_40033 ho
  · exact exists_40034 ho
  · exact exists_40035 ho
  · exact exists_40036 ho
  · exact exists_40037 ho
  · exact exists_40038 ho
  · exact exists_40039 ho
  · exact exists_40040 ho
  · exact exists_40041 ho
private theorem exists_block_40042_40061 (m : ℕ) (hlo : 40042 ≤ m) (hhi : m ≤ 40061) (ho : Odd m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q := by
  interval_cases m
  · exact exists_40042 ho
  · exact exists_40043 ho
  · exact exists_40044 ho
  · exact exists_40045 ho
  · exact exists_40046 ho
  · exact exists_40047 ho
  · exact exists_40048 ho
  · exact exists_40049 ho
  · exact exists_40050 ho
  · exact exists_40051 ho
  · exact exists_40052 ho
  · exact exists_40053 ho
  · exact exists_40054 ho
  · exact exists_40055 ho
  · exact exists_40056 ho
  · exact exists_40057 ho
  · exact exists_40058 ho
  · exact exists_40059 ho
  · exact exists_40060 ho
  · exact exists_40061 ho
private theorem exists_block_40062_40081 (m : ℕ) (hlo : 40062 ≤ m) (hhi : m ≤ 40081) (ho : Odd m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q := by
  interval_cases m
  · exact exists_40062 ho
  · exact exists_40063 ho
  · exact exists_40064 ho
  · exact exists_40065 ho
  · exact exists_40066 ho
  · exact exists_40067 ho
  · exact exists_40068 ho
  · exact exists_40069 ho
  · exact exists_40070 ho
  · exact exists_40071 ho
  · exact exists_40072 ho
  · exact exists_40073 ho
  · exact exists_40074 ho
  · exact exists_40075 ho
  · exact exists_40076 ho
  · exact exists_40077 ho
  · exact exists_40078 ho
  · exact exists_40079 ho
  · exact exists_40080 ho
  · exact exists_40081 ho
private theorem exists_block_40082_40101 (m : ℕ) (hlo : 40082 ≤ m) (hhi : m ≤ 40101) (ho : Odd m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q := by
  interval_cases m
  · exact exists_40082 ho
  · exact exists_40083 ho
  · exact exists_40084 ho
  · exact exists_40085 ho
  · exact exists_40086 ho
  · exact exists_40087 ho
  · exact exists_40088 ho
  · exact exists_40089 ho
  · exact exists_40090 ho
  · exact exists_40091 ho
  · exact exists_40092 ho
  · exact exists_40093 ho
  · exact exists_40094 ho
  · exact exists_40095 ho
  · exact exists_40096 ho
  · exact exists_40097 ho
  · exact exists_40098 ho
  · exact exists_40099 ho
  · exact exists_40100 ho
  · exact exists_40101 ho
private theorem exists_block_40102_40121 (m : ℕ) (hlo : 40102 ≤ m) (hhi : m ≤ 40121) (ho : Odd m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q := by
  interval_cases m
  · exact exists_40102 ho
  · exact exists_40103 ho
  · exact exists_40104 ho
  · exact exists_40105 ho
  · exact exists_40106 ho
  · exact exists_40107 ho
  · exact exists_40108 ho
  · exact exists_40109 ho
  · exact exists_40110 ho
  · exact exists_40111 ho
  · exact exists_40112 ho
  · exact exists_40113 ho
  · exact exists_40114 ho
  · exact exists_40115 ho
  · exact exists_40116 ho
  · exact exists_40117 ho
  · exact exists_40118 ho
  · exact exists_40119 ho
  · exact exists_40120 ho
  · exact exists_40121 ho
private theorem exists_block_40122_40141 (m : ℕ) (hlo : 40122 ≤ m) (hhi : m ≤ 40141) (ho : Odd m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q := by
  interval_cases m
  · exact exists_40122 ho
  · exact exists_40123 ho
  · exact exists_40124 ho
  · exact exists_40125 ho
  · exact exists_40126 ho
  · exact exists_40127 ho
  · exact exists_40128 ho
  · exact exists_40129 ho
  · exact exists_40130 ho
  · exact exists_40131 ho
  · exact exists_40132 ho
  · exact exists_40133 ho
  · exact exists_40134 ho
  · exact exists_40135 ho
  · exact exists_40136 ho
  · exact exists_40137 ho
  · exact exists_40138 ho
  · exact exists_40139 ho
  · exact exists_40140 ho
  · exact exists_40141 ho
private theorem exists_block_40142_40151 (m : ℕ) (hlo : 40142 ≤ m) (hhi : m ≤ 40151) (ho : Odd m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q := by
  interval_cases m
  · exact exists_40142 ho
  · exact exists_40143 ho
  · exact exists_40144 ho
  · exact exists_40145 ho
  · exact exists_40146 ho
  · exact exists_40147 ho
  · exact exists_40148 ho
  · exact exists_40149 ho
  · exact exists_40150 ho
  · exact exists_40151 ho

private theorem exists_of_range (m : ℕ) (hn : 40001 < m) (hN : m ≤ 40151) (ho : Odd m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q := by
  rcases Nat.lt_or_ge m 40022 with h40022 | h40022
  · exact exists_block_40002_40021 m (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h40022) ho
  rcases Nat.lt_or_ge m 40042 with h40042 | h40042
  · exact exists_block_40022_40041 m h40022 (Nat.lt_succ_iff.mp h40042) ho
  rcases Nat.lt_or_ge m 40062 with h40062 | h40062
  · exact exists_block_40042_40061 m h40042 (Nat.lt_succ_iff.mp h40062) ho
  rcases Nat.lt_or_ge m 40082 with h40082 | h40082
  · exact exists_block_40062_40081 m h40062 (Nat.lt_succ_iff.mp h40082) ho
  rcases Nat.lt_or_ge m 40102 with h40102 | h40102
  · exact exists_block_40082_40101 m h40082 (Nat.lt_succ_iff.mp h40102) ho
  rcases Nat.lt_or_ge m 40122 with h40122 | h40122
  · exact exists_block_40102_40121 m h40102 (Nat.lt_succ_iff.mp h40122) ho
  rcases Nat.lt_or_ge m 40142 with h40142 | h40142
  · exact exists_block_40122_40141 m h40122 (Nat.lt_succ_iff.mp h40142) ho
  exact exists_block_40142_40151 m h40142 hN ho

def H1 : Prop :=
  ∀ m : ℕ, 2 * 20000 + 1 < m → m ≤ 40151 → Odd m → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q

def H2 : Prop :=
  ∀ m : ℕ, 40151 < m → Odd m → 17 < m → m ≠ 25 → m ≠ 49 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q

theorem H1_holds : H1 := by
  intro m hn hN ho
  exact exists_of_range m hn hN ho

theorem main : H1 → H2 → OMA.R_oeis_a223175_R1.H2 := by
  intro h1 h2 m ho h17 h25 h49 hl
  rcases Nat.lt_or_ge 40151 m with h | h
  · exact h2 m h ho h17 h25 h49
  · exact h1 m hl h ho

end OMA.R_oeis_a223175_R1_H2_R1
