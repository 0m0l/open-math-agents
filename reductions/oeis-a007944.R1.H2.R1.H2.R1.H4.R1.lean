import OMAReductions.R_oeis_a007944_R1_H2_R1_H2_R1
import Mathlib

/-
  Every n with 40000 < n ≤ 40150: if n is even it is a sum of two primes.
  The leftover is every n > 40150.
-/

namespace OMA.R_oeis_a007944_R1_H2_R1_H2_R1_H4_R1

private theorem exists_40001 (hE : Even 40001) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40001 :=
  absurd hE (by decide)
private theorem exists_40002 (hE : Even 40002) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40002 :=
  ⟨13, 39989, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40003 (hE : Even 40003) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40003 :=
  absurd hE (by decide)
private theorem exists_40004 (hE : Even 40004) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40004 :=
  ⟨67, 39937, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40005 (hE : Even 40005) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40005 :=
  absurd hE (by decide)
private theorem exists_40006 (hE : Even 40006) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40006 :=
  ⟨17, 39989, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40007 (hE : Even 40007) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40007 :=
  absurd hE (by decide)
private theorem exists_40008 (hE : Even 40008) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40008 :=
  ⟨19, 39989, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40009 (hE : Even 40009) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40009 :=
  absurd hE (by decide)
private theorem exists_40010 (hE : Even 40010) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40010 :=
  ⟨31, 39979, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40011 (hE : Even 40011) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40011 :=
  absurd hE (by decide)
private theorem exists_40012 (hE : Even 40012) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40012 :=
  ⟨3, 40009, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40013 (hE : Even 40013) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40013 :=
  absurd hE (by decide)
private theorem exists_40014 (hE : Even 40014) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40014 :=
  ⟨5, 40009, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40015 (hE : Even 40015) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40015 :=
  absurd hE (by decide)
private theorem exists_40016 (hE : Even 40016) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40016 :=
  ⟨3, 40013, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40017 (hE : Even 40017) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40017 :=
  absurd hE (by decide)
private theorem exists_40018 (hE : Even 40018) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40018 :=
  ⟨5, 40013, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40019 (hE : Even 40019) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40019 :=
  absurd hE (by decide)
private theorem exists_40020 (hE : Even 40020) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40020 :=
  ⟨7, 40013, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40021 (hE : Even 40021) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40021 :=
  absurd hE (by decide)
private theorem exists_40022 (hE : Even 40022) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40022 :=
  ⟨13, 40009, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40023 (hE : Even 40023) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40023 :=
  absurd hE (by decide)
private theorem exists_40024 (hE : Even 40024) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40024 :=
  ⟨11, 40013, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40025 (hE : Even 40025) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40025 :=
  absurd hE (by decide)
private theorem exists_40026 (hE : Even 40026) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40026 :=
  ⟨13, 40013, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40027 (hE : Even 40027) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40027 :=
  absurd hE (by decide)
private theorem exists_40028 (hE : Even 40028) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40028 :=
  ⟨19, 40009, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40029 (hE : Even 40029) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40029 :=
  absurd hE (by decide)
private theorem exists_40030 (hE : Even 40030) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40030 :=
  ⟨17, 40013, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40031 (hE : Even 40031) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40031 :=
  absurd hE (by decide)
private theorem exists_40032 (hE : Even 40032) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40032 :=
  ⟨19, 40013, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40033 (hE : Even 40033) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40033 :=
  absurd hE (by decide)
private theorem exists_40034 (hE : Even 40034) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40034 :=
  ⟨3, 40031, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40035 (hE : Even 40035) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40035 :=
  absurd hE (by decide)
private theorem exists_40036 (hE : Even 40036) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40036 :=
  ⟨5, 40031, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40037 (hE : Even 40037) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40037 :=
  absurd hE (by decide)
private theorem exists_40038 (hE : Even 40038) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40038 :=
  ⟨7, 40031, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40039 (hE : Even 40039) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40039 :=
  absurd hE (by decide)
private theorem exists_40040 (hE : Even 40040) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40040 :=
  ⟨3, 40037, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40041 (hE : Even 40041) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40041 :=
  absurd hE (by decide)
private theorem exists_40042 (hE : Even 40042) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40042 :=
  ⟨3, 40039, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40043 (hE : Even 40043) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40043 :=
  absurd hE (by decide)
private theorem exists_40044 (hE : Even 40044) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40044 :=
  ⟨5, 40039, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40045 (hE : Even 40045) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40045 :=
  absurd hE (by decide)
private theorem exists_40046 (hE : Even 40046) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40046 :=
  ⟨7, 40039, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40047 (hE : Even 40047) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40047 :=
  absurd hE (by decide)
private theorem exists_40048 (hE : Even 40048) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40048 :=
  ⟨11, 40037, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40049 (hE : Even 40049) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40049 :=
  absurd hE (by decide)
private theorem exists_40050 (hE : Even 40050) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40050 :=
  ⟨11, 40039, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40051 (hE : Even 40051) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40051 :=
  absurd hE (by decide)
private theorem exists_40052 (hE : Even 40052) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40052 :=
  ⟨13, 40039, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40053 (hE : Even 40053) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40053 :=
  absurd hE (by decide)
private theorem exists_40054 (hE : Even 40054) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40054 :=
  ⟨17, 40037, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40055 (hE : Even 40055) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40055 :=
  absurd hE (by decide)
private theorem exists_40056 (hE : Even 40056) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40056 :=
  ⟨17, 40039, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40057 (hE : Even 40057) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40057 :=
  absurd hE (by decide)
private theorem exists_40058 (hE : Even 40058) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40058 :=
  ⟨19, 40039, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40059 (hE : Even 40059) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40059 :=
  absurd hE (by decide)
private theorem exists_40060 (hE : Even 40060) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40060 :=
  ⟨23, 40037, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40061 (hE : Even 40061) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40061 :=
  absurd hE (by decide)
private theorem exists_40062 (hE : Even 40062) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40062 :=
  ⟨23, 40039, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40063 (hE : Even 40063) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40063 :=
  absurd hE (by decide)
private theorem exists_40064 (hE : Even 40064) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40064 :=
  ⟨127, 39937, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40065 (hE : Even 40065) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40065 :=
  absurd hE (by decide)
private theorem exists_40066 (hE : Even 40066) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40066 :=
  ⟨3, 40063, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40067 (hE : Even 40067) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40067 :=
  absurd hE (by decide)
private theorem exists_40068 (hE : Even 40068) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40068 :=
  ⟨5, 40063, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40069 (hE : Even 40069) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40069 :=
  absurd hE (by decide)
private theorem exists_40070 (hE : Even 40070) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40070 :=
  ⟨7, 40063, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40071 (hE : Even 40071) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40071 :=
  absurd hE (by decide)
private theorem exists_40072 (hE : Even 40072) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40072 :=
  ⟨41, 40031, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40073 (hE : Even 40073) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40073 :=
  absurd hE (by decide)
private theorem exists_40074 (hE : Even 40074) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40074 :=
  ⟨11, 40063, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40075 (hE : Even 40075) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40075 :=
  absurd hE (by decide)
private theorem exists_40076 (hE : Even 40076) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40076 :=
  ⟨13, 40063, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40077 (hE : Even 40077) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40077 :=
  absurd hE (by decide)
private theorem exists_40078 (hE : Even 40078) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40078 :=
  ⟨41, 40037, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40079 (hE : Even 40079) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40079 :=
  absurd hE (by decide)
private theorem exists_40080 (hE : Even 40080) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40080 :=
  ⟨17, 40063, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40081 (hE : Even 40081) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40081 :=
  absurd hE (by decide)
private theorem exists_40082 (hE : Even 40082) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40082 :=
  ⟨19, 40063, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40083 (hE : Even 40083) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40083 :=
  absurd hE (by decide)
private theorem exists_40084 (hE : Even 40084) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40084 :=
  ⟨47, 40037, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40085 (hE : Even 40085) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40085 :=
  absurd hE (by decide)
private theorem exists_40086 (hE : Even 40086) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40086 :=
  ⟨23, 40063, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40087 (hE : Even 40087) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40087 :=
  absurd hE (by decide)
private theorem exists_40088 (hE : Even 40088) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40088 :=
  ⟨79, 40009, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40089 (hE : Even 40089) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40089 :=
  absurd hE (by decide)
private theorem exists_40090 (hE : Even 40090) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40090 :=
  ⟨3, 40087, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40091 (hE : Even 40091) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40091 :=
  absurd hE (by decide)
private theorem exists_40092 (hE : Even 40092) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40092 :=
  ⟨5, 40087, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40093 (hE : Even 40093) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40093 :=
  absurd hE (by decide)
private theorem exists_40094 (hE : Even 40094) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40094 :=
  ⟨7, 40087, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40095 (hE : Even 40095) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40095 :=
  absurd hE (by decide)
private theorem exists_40096 (hE : Even 40096) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40096 :=
  ⟨3, 40093, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40097 (hE : Even 40097) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40097 :=
  absurd hE (by decide)
private theorem exists_40098 (hE : Even 40098) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40098 :=
  ⟨5, 40093, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40099 (hE : Even 40099) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40099 :=
  absurd hE (by decide)
private theorem exists_40100 (hE : Even 40100) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40100 :=
  ⟨7, 40093, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40101 (hE : Even 40101) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40101 :=
  absurd hE (by decide)
private theorem exists_40102 (hE : Even 40102) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40102 :=
  ⟨3, 40099, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40103 (hE : Even 40103) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40103 :=
  absurd hE (by decide)
private theorem exists_40104 (hE : Even 40104) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40104 :=
  ⟨5, 40099, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40105 (hE : Even 40105) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40105 :=
  absurd hE (by decide)
private theorem exists_40106 (hE : Even 40106) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40106 :=
  ⟨7, 40099, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40107 (hE : Even 40107) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40107 :=
  absurd hE (by decide)
private theorem exists_40108 (hE : Even 40108) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40108 :=
  ⟨71, 40037, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40109 (hE : Even 40109) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40109 :=
  absurd hE (by decide)
private theorem exists_40110 (hE : Even 40110) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40110 :=
  ⟨11, 40099, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40111 (hE : Even 40111) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40111 :=
  absurd hE (by decide)
private theorem exists_40112 (hE : Even 40112) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40112 :=
  ⟨13, 40099, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40113 (hE : Even 40113) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40113 :=
  absurd hE (by decide)
private theorem exists_40114 (hE : Even 40114) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40114 :=
  ⟨3, 40111, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40115 (hE : Even 40115) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40115 :=
  absurd hE (by decide)
private theorem exists_40116 (hE : Even 40116) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40116 :=
  ⟨5, 40111, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40117 (hE : Even 40117) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40117 :=
  absurd hE (by decide)
private theorem exists_40118 (hE : Even 40118) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40118 :=
  ⟨7, 40111, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40119 (hE : Even 40119) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40119 :=
  absurd hE (by decide)
private theorem exists_40120 (hE : Even 40120) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40120 :=
  ⟨83, 40037, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40121 (hE : Even 40121) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40121 :=
  absurd hE (by decide)
private theorem exists_40122 (hE : Even 40122) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40122 :=
  ⟨11, 40111, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40123 (hE : Even 40123) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40123 :=
  absurd hE (by decide)
private theorem exists_40124 (hE : Even 40124) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40124 :=
  ⟨13, 40111, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40125 (hE : Even 40125) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40125 :=
  absurd hE (by decide)
private theorem exists_40126 (hE : Even 40126) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40126 :=
  ⟨3, 40123, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40127 (hE : Even 40127) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40127 :=
  absurd hE (by decide)
private theorem exists_40128 (hE : Even 40128) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40128 :=
  ⟨5, 40123, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40129 (hE : Even 40129) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40129 :=
  absurd hE (by decide)
private theorem exists_40130 (hE : Even 40130) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40130 :=
  ⟨3, 40127, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40131 (hE : Even 40131) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40131 :=
  absurd hE (by decide)
private theorem exists_40132 (hE : Even 40132) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40132 :=
  ⟨3, 40129, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40133 (hE : Even 40133) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40133 :=
  absurd hE (by decide)
private theorem exists_40134 (hE : Even 40134) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40134 :=
  ⟨5, 40129, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40135 (hE : Even 40135) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40135 :=
  absurd hE (by decide)
private theorem exists_40136 (hE : Even 40136) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40136 :=
  ⟨7, 40129, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40137 (hE : Even 40137) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40137 :=
  absurd hE (by decide)
private theorem exists_40138 (hE : Even 40138) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40138 :=
  ⟨11, 40127, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40139 (hE : Even 40139) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40139 :=
  absurd hE (by decide)
private theorem exists_40140 (hE : Even 40140) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40140 :=
  ⟨11, 40129, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40141 (hE : Even 40141) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40141 :=
  absurd hE (by decide)
private theorem exists_40142 (hE : Even 40142) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40142 :=
  ⟨13, 40129, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40143 (hE : Even 40143) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40143 :=
  absurd hE (by decide)
private theorem exists_40144 (hE : Even 40144) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40144 :=
  ⟨17, 40127, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40145 (hE : Even 40145) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40145 :=
  absurd hE (by decide)
private theorem exists_40146 (hE : Even 40146) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40146 :=
  ⟨17, 40129, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40147 (hE : Even 40147) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40147 :=
  absurd hE (by decide)
private theorem exists_40148 (hE : Even 40148) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40148 :=
  ⟨19, 40129, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40149 (hE : Even 40149) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40149 :=
  absurd hE (by decide)
private theorem exists_40150 (hE : Even 40150) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 40150 :=
  ⟨23, 40127, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_40001_40020 (n : ℕ) (hlo : 40001 ≤ n) (hhi : n ≤ 40020) (hE : Even n) :
    ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = n := by
  interval_cases n
  · exact exists_40001 hE
  · exact exists_40002 hE
  · exact exists_40003 hE
  · exact exists_40004 hE
  · exact exists_40005 hE
  · exact exists_40006 hE
  · exact exists_40007 hE
  · exact exists_40008 hE
  · exact exists_40009 hE
  · exact exists_40010 hE
  · exact exists_40011 hE
  · exact exists_40012 hE
  · exact exists_40013 hE
  · exact exists_40014 hE
  · exact exists_40015 hE
  · exact exists_40016 hE
  · exact exists_40017 hE
  · exact exists_40018 hE
  · exact exists_40019 hE
  · exact exists_40020 hE
private theorem exists_block_40021_40040 (n : ℕ) (hlo : 40021 ≤ n) (hhi : n ≤ 40040) (hE : Even n) :
    ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = n := by
  interval_cases n
  · exact exists_40021 hE
  · exact exists_40022 hE
  · exact exists_40023 hE
  · exact exists_40024 hE
  · exact exists_40025 hE
  · exact exists_40026 hE
  · exact exists_40027 hE
  · exact exists_40028 hE
  · exact exists_40029 hE
  · exact exists_40030 hE
  · exact exists_40031 hE
  · exact exists_40032 hE
  · exact exists_40033 hE
  · exact exists_40034 hE
  · exact exists_40035 hE
  · exact exists_40036 hE
  · exact exists_40037 hE
  · exact exists_40038 hE
  · exact exists_40039 hE
  · exact exists_40040 hE
private theorem exists_block_40041_40060 (n : ℕ) (hlo : 40041 ≤ n) (hhi : n ≤ 40060) (hE : Even n) :
    ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = n := by
  interval_cases n
  · exact exists_40041 hE
  · exact exists_40042 hE
  · exact exists_40043 hE
  · exact exists_40044 hE
  · exact exists_40045 hE
  · exact exists_40046 hE
  · exact exists_40047 hE
  · exact exists_40048 hE
  · exact exists_40049 hE
  · exact exists_40050 hE
  · exact exists_40051 hE
  · exact exists_40052 hE
  · exact exists_40053 hE
  · exact exists_40054 hE
  · exact exists_40055 hE
  · exact exists_40056 hE
  · exact exists_40057 hE
  · exact exists_40058 hE
  · exact exists_40059 hE
  · exact exists_40060 hE
private theorem exists_block_40061_40080 (n : ℕ) (hlo : 40061 ≤ n) (hhi : n ≤ 40080) (hE : Even n) :
    ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = n := by
  interval_cases n
  · exact exists_40061 hE
  · exact exists_40062 hE
  · exact exists_40063 hE
  · exact exists_40064 hE
  · exact exists_40065 hE
  · exact exists_40066 hE
  · exact exists_40067 hE
  · exact exists_40068 hE
  · exact exists_40069 hE
  · exact exists_40070 hE
  · exact exists_40071 hE
  · exact exists_40072 hE
  · exact exists_40073 hE
  · exact exists_40074 hE
  · exact exists_40075 hE
  · exact exists_40076 hE
  · exact exists_40077 hE
  · exact exists_40078 hE
  · exact exists_40079 hE
  · exact exists_40080 hE
private theorem exists_block_40081_40100 (n : ℕ) (hlo : 40081 ≤ n) (hhi : n ≤ 40100) (hE : Even n) :
    ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = n := by
  interval_cases n
  · exact exists_40081 hE
  · exact exists_40082 hE
  · exact exists_40083 hE
  · exact exists_40084 hE
  · exact exists_40085 hE
  · exact exists_40086 hE
  · exact exists_40087 hE
  · exact exists_40088 hE
  · exact exists_40089 hE
  · exact exists_40090 hE
  · exact exists_40091 hE
  · exact exists_40092 hE
  · exact exists_40093 hE
  · exact exists_40094 hE
  · exact exists_40095 hE
  · exact exists_40096 hE
  · exact exists_40097 hE
  · exact exists_40098 hE
  · exact exists_40099 hE
  · exact exists_40100 hE
private theorem exists_block_40101_40120 (n : ℕ) (hlo : 40101 ≤ n) (hhi : n ≤ 40120) (hE : Even n) :
    ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = n := by
  interval_cases n
  · exact exists_40101 hE
  · exact exists_40102 hE
  · exact exists_40103 hE
  · exact exists_40104 hE
  · exact exists_40105 hE
  · exact exists_40106 hE
  · exact exists_40107 hE
  · exact exists_40108 hE
  · exact exists_40109 hE
  · exact exists_40110 hE
  · exact exists_40111 hE
  · exact exists_40112 hE
  · exact exists_40113 hE
  · exact exists_40114 hE
  · exact exists_40115 hE
  · exact exists_40116 hE
  · exact exists_40117 hE
  · exact exists_40118 hE
  · exact exists_40119 hE
  · exact exists_40120 hE
private theorem exists_block_40121_40140 (n : ℕ) (hlo : 40121 ≤ n) (hhi : n ≤ 40140) (hE : Even n) :
    ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = n := by
  interval_cases n
  · exact exists_40121 hE
  · exact exists_40122 hE
  · exact exists_40123 hE
  · exact exists_40124 hE
  · exact exists_40125 hE
  · exact exists_40126 hE
  · exact exists_40127 hE
  · exact exists_40128 hE
  · exact exists_40129 hE
  · exact exists_40130 hE
  · exact exists_40131 hE
  · exact exists_40132 hE
  · exact exists_40133 hE
  · exact exists_40134 hE
  · exact exists_40135 hE
  · exact exists_40136 hE
  · exact exists_40137 hE
  · exact exists_40138 hE
  · exact exists_40139 hE
  · exact exists_40140 hE
private theorem exists_block_40141_40150 (n : ℕ) (hlo : 40141 ≤ n) (hhi : n ≤ 40150) (hE : Even n) :
    ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = n := by
  interval_cases n
  · exact exists_40141 hE
  · exact exists_40142 hE
  · exact exists_40143 hE
  · exact exists_40144 hE
  · exact exists_40145 hE
  · exact exists_40146 hE
  · exact exists_40147 hE
  · exact exists_40148 hE
  · exact exists_40149 hE
  · exact exists_40150 hE

private theorem exists_of_range (n : ℕ) (hn : 40000 < n) (hN : n ≤ 40150) (hE : Even n) :
    ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = n := by
  rcases Nat.lt_or_ge n 40021 with h40021 | h40021
  · exact exists_block_40001_40020 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h40021) hE
  rcases Nat.lt_or_ge n 40041 with h40041 | h40041
  · exact exists_block_40021_40040 n h40021 (Nat.lt_succ_iff.mp h40041) hE
  rcases Nat.lt_or_ge n 40061 with h40061 | h40061
  · exact exists_block_40041_40060 n h40041 (Nat.lt_succ_iff.mp h40061) hE
  rcases Nat.lt_or_ge n 40081 with h40081 | h40081
  · exact exists_block_40061_40080 n h40061 (Nat.lt_succ_iff.mp h40081) hE
  rcases Nat.lt_or_ge n 40101 with h40101 | h40101
  · exact exists_block_40081_40100 n h40081 (Nat.lt_succ_iff.mp h40101) hE
  rcases Nat.lt_or_ge n 40121 with h40121 | h40121
  · exact exists_block_40101_40120 n h40101 (Nat.lt_succ_iff.mp h40121) hE
  rcases Nat.lt_or_ge n 40141 with h40141 | h40141
  · exact exists_block_40121_40140 n h40121 (Nat.lt_succ_iff.mp h40141) hE
  exact exists_block_40141_40150 n h40141 hN hE

def H1 : Prop :=
  ∀ n : ℕ, 40000 < n → n ≤ 40150 → Even n → ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = n

def H2 : Prop :=
  ∀ n : ℕ, 40150 < n → Even n → ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = n

theorem H1_holds : H1 := by
  intro n hn hN hE
  exact exists_of_range n hn hN hE

theorem main : H1 → H2 → OMA.R_oeis_a007944_R1_H2_R1_H2_R1.H4 := by
  intro h1 h2 n hl hE
  rcases Nat.lt_or_ge 40150 n with h | h
  · exact h2 n h hE
  · exact h1 n hl h hE

end OMA.R_oeis_a007944_R1_H2_R1_H2_R1_H4_R1
