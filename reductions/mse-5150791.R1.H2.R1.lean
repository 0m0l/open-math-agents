import OMAReductions.R_mse_5150791_R1
import Mathlib

/-
  Every P with 23001 ≤ P ≤ 23150: if P is prime, P = ab + c - 1 with a, b, c prime.
  The leftover is every P > 23150.
-/

namespace OMA.R_mse_5150791_R1_H2_R1

private theorem exists_23001 (hp : Nat.Prime 23001) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23001 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23002 (hp : Nat.Prime 23002) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23002 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23003 (hp : Nat.Prime 23003) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23003 = a * b + c - 1 :=
  ⟨5, 29, 22859, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_23004 (hp : Nat.Prime 23004) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23004 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23005 (hp : Nat.Prime 23005) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23005 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23006 (hp : Nat.Prime 23006) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23006 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23007 (hp : Nat.Prime 23007) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23007 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23008 (hp : Nat.Prime 23008) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23008 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23009 (hp : Nat.Prime 23009) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23009 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23010 (hp : Nat.Prime 23010) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23010 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23011 (hp : Nat.Prime 23011) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23011 = a * b + c - 1 :=
  ⟨3, 3, 23003, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_23012 (hp : Nat.Prime 23012) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23012 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23013 (hp : Nat.Prime 23013) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23013 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23014 (hp : Nat.Prime 23014) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23014 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23015 (hp : Nat.Prime 23015) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23015 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23016 (hp : Nat.Prime 23016) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23016 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23017 (hp : Nat.Prime 23017) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23017 = a * b + c - 1 :=
  ⟨3, 5, 23003, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_23018 (hp : Nat.Prime 23018) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23018 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23019 (hp : Nat.Prime 23019) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23019 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23020 (hp : Nat.Prime 23020) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23020 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23021 (hp : Nat.Prime 23021) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23021 = a * b + c - 1 :=
  ⟨5, 17, 22937, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_23022 (hp : Nat.Prime 23022) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23022 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23023 (hp : Nat.Prime 23023) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23023 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23024 (hp : Nat.Prime 23024) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23024 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23025 (hp : Nat.Prime 23025) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23025 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23026 (hp : Nat.Prime 23026) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23026 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23027 (hp : Nat.Prime 23027) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23027 = a * b + c - 1 :=
  ⟨5, 5, 23003, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_23028 (hp : Nat.Prime 23028) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23028 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23029 (hp : Nat.Prime 23029) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23029 = a * b + c - 1 :=
  ⟨3, 3, 23021, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_23030 (hp : Nat.Prime 23030) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23030 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23031 (hp : Nat.Prime 23031) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23031 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23032 (hp : Nat.Prime 23032) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23032 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23033 (hp : Nat.Prime 23033) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23033 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23034 (hp : Nat.Prime 23034) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23034 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23035 (hp : Nat.Prime 23035) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23035 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23036 (hp : Nat.Prime 23036) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23036 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23037 (hp : Nat.Prime 23037) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23037 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23038 (hp : Nat.Prime 23038) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23038 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23039 (hp : Nat.Prime 23039) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23039 = a * b + c - 1 :=
  ⟨7, 11, 22963, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_23040 (hp : Nat.Prime 23040) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23040 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23041 (hp : Nat.Prime 23041) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23041 = a * b + c - 1 :=
  ⟨3, 5, 23027, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_23042 (hp : Nat.Prime 23042) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23042 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23043 (hp : Nat.Prime 23043) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23043 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23044 (hp : Nat.Prime 23044) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23044 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23045 (hp : Nat.Prime 23045) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23045 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23046 (hp : Nat.Prime 23046) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23046 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23047 (hp : Nat.Prime 23047) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23047 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23048 (hp : Nat.Prime 23048) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23048 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23049 (hp : Nat.Prime 23049) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23049 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23050 (hp : Nat.Prime 23050) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23050 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23051 (hp : Nat.Prime 23051) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23051 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23052 (hp : Nat.Prime 23052) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23052 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23053 (hp : Nat.Prime 23053) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23053 = a * b + c - 1 :=
  ⟨3, 5, 23039, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_23054 (hp : Nat.Prime 23054) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23054 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23055 (hp : Nat.Prime 23055) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23055 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23056 (hp : Nat.Prime 23056) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23056 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23057 (hp : Nat.Prime 23057) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23057 = a * b + c - 1 :=
  ⟨5, 11, 23003, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_23058 (hp : Nat.Prime 23058) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23058 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23059 (hp : Nat.Prime 23059) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23059 = a * b + c - 1 :=
  ⟨3, 7, 23039, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_23060 (hp : Nat.Prime 23060) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23060 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23061 (hp : Nat.Prime 23061) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23061 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23062 (hp : Nat.Prime 23062) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23062 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23063 (hp : Nat.Prime 23063) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23063 = a * b + c - 1 :=
  ⟨5, 5, 23039, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_23064 (hp : Nat.Prime 23064) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23064 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23065 (hp : Nat.Prime 23065) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23065 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23066 (hp : Nat.Prime 23066) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23066 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23067 (hp : Nat.Prime 23067) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23067 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23068 (hp : Nat.Prime 23068) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23068 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23069 (hp : Nat.Prime 23069) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23069 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23070 (hp : Nat.Prime 23070) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23070 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23071 (hp : Nat.Prime 23071) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23071 = a * b + c - 1 :=
  ⟨3, 3, 23063, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_23072 (hp : Nat.Prime 23072) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23072 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23073 (hp : Nat.Prime 23073) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23073 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23074 (hp : Nat.Prime 23074) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23074 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23075 (hp : Nat.Prime 23075) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23075 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23076 (hp : Nat.Prime 23076) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23076 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23077 (hp : Nat.Prime 23077) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23077 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23078 (hp : Nat.Prime 23078) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23078 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23079 (hp : Nat.Prime 23079) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23079 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23080 (hp : Nat.Prime 23080) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23080 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23081 (hp : Nat.Prime 23081) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23081 = a * b + c - 1 :=
  ⟨5, 5, 23057, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_23082 (hp : Nat.Prime 23082) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23082 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23083 (hp : Nat.Prime 23083) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23083 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23084 (hp : Nat.Prime 23084) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23084 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23085 (hp : Nat.Prime 23085) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23085 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23086 (hp : Nat.Prime 23086) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23086 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23087 (hp : Nat.Prime 23087) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23087 = a * b + c - 1 :=
  ⟨5, 5, 23063, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_23088 (hp : Nat.Prime 23088) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23088 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23089 (hp : Nat.Prime 23089) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23089 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23090 (hp : Nat.Prime 23090) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23090 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23091 (hp : Nat.Prime 23091) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23091 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23092 (hp : Nat.Prime 23092) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23092 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23093 (hp : Nat.Prime 23093) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23093 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23094 (hp : Nat.Prime 23094) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23094 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23095 (hp : Nat.Prime 23095) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23095 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23096 (hp : Nat.Prime 23096) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23096 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23097 (hp : Nat.Prime 23097) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23097 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23098 (hp : Nat.Prime 23098) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23098 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23099 (hp : Nat.Prime 23099) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23099 = a * b + c - 1 :=
  ⟨13, 19, 22853, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_23100 (hp : Nat.Prime 23100) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23100 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23101 (hp : Nat.Prime 23101) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23101 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23102 (hp : Nat.Prime 23102) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23102 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23103 (hp : Nat.Prime 23103) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23103 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23104 (hp : Nat.Prime 23104) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23104 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23105 (hp : Nat.Prime 23105) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23105 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23106 (hp : Nat.Prime 23106) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23106 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23107 (hp : Nat.Prime 23107) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23107 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23108 (hp : Nat.Prime 23108) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23108 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23109 (hp : Nat.Prime 23109) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23109 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23110 (hp : Nat.Prime 23110) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23110 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23111 (hp : Nat.Prime 23111) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23111 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23112 (hp : Nat.Prime 23112) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23112 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23113 (hp : Nat.Prime 23113) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23113 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23114 (hp : Nat.Prime 23114) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23114 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23115 (hp : Nat.Prime 23115) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23115 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23116 (hp : Nat.Prime 23116) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23116 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23117 (hp : Nat.Prime 23117) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23117 = a * b + c - 1 :=
  ⟨5, 11, 23063, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_23118 (hp : Nat.Prime 23118) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23118 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23119 (hp : Nat.Prime 23119) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23119 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23120 (hp : Nat.Prime 23120) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23120 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23121 (hp : Nat.Prime 23121) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23121 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23122 (hp : Nat.Prime 23122) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23122 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23123 (hp : Nat.Prime 23123) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23123 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23124 (hp : Nat.Prime 23124) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23124 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23125 (hp : Nat.Prime 23125) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23125 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23126 (hp : Nat.Prime 23126) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23126 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23127 (hp : Nat.Prime 23127) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23127 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23128 (hp : Nat.Prime 23128) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23128 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23129 (hp : Nat.Prime 23129) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23129 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23130 (hp : Nat.Prime 23130) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23130 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23131 (hp : Nat.Prime 23131) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23131 = a * b + c - 1 :=
  ⟨3, 5, 23117, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_23132 (hp : Nat.Prime 23132) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23132 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23133 (hp : Nat.Prime 23133) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23133 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23134 (hp : Nat.Prime 23134) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23134 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23135 (hp : Nat.Prime 23135) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23135 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23136 (hp : Nat.Prime 23136) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23136 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23137 (hp : Nat.Prime 23137) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23137 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23138 (hp : Nat.Prime 23138) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23138 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23139 (hp : Nat.Prime 23139) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23139 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23140 (hp : Nat.Prime 23140) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23140 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23141 (hp : Nat.Prime 23141) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23141 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23142 (hp : Nat.Prime 23142) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23142 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23143 (hp : Nat.Prime 23143) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23143 = a * b + c - 1 :=
  ⟨3, 19, 23087, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_23144 (hp : Nat.Prime 23144) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23144 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23145 (hp : Nat.Prime 23145) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23145 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23146 (hp : Nat.Prime 23146) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23146 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23147 (hp : Nat.Prime 23147) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23147 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23148 (hp : Nat.Prime 23148) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23148 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23149 (hp : Nat.Prime 23149) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23149 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_23150 (hp : Nat.Prime 23150) : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 23150 = a * b + c - 1 :=
  absurd hp (by norm_num)
private theorem exists_block_23001_23020 (P : ℕ) (hlo : 23001 ≤ P) (hhi : P ≤ 23020) (hp : P.Prime) :
    ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ P = a * b + c - 1 := by
  interval_cases P
  · exact exists_23001 hp
  · exact exists_23002 hp
  · exact exists_23003 hp
  · exact exists_23004 hp
  · exact exists_23005 hp
  · exact exists_23006 hp
  · exact exists_23007 hp
  · exact exists_23008 hp
  · exact exists_23009 hp
  · exact exists_23010 hp
  · exact exists_23011 hp
  · exact exists_23012 hp
  · exact exists_23013 hp
  · exact exists_23014 hp
  · exact exists_23015 hp
  · exact exists_23016 hp
  · exact exists_23017 hp
  · exact exists_23018 hp
  · exact exists_23019 hp
  · exact exists_23020 hp
private theorem exists_block_23021_23040 (P : ℕ) (hlo : 23021 ≤ P) (hhi : P ≤ 23040) (hp : P.Prime) :
    ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ P = a * b + c - 1 := by
  interval_cases P
  · exact exists_23021 hp
  · exact exists_23022 hp
  · exact exists_23023 hp
  · exact exists_23024 hp
  · exact exists_23025 hp
  · exact exists_23026 hp
  · exact exists_23027 hp
  · exact exists_23028 hp
  · exact exists_23029 hp
  · exact exists_23030 hp
  · exact exists_23031 hp
  · exact exists_23032 hp
  · exact exists_23033 hp
  · exact exists_23034 hp
  · exact exists_23035 hp
  · exact exists_23036 hp
  · exact exists_23037 hp
  · exact exists_23038 hp
  · exact exists_23039 hp
  · exact exists_23040 hp
private theorem exists_block_23041_23060 (P : ℕ) (hlo : 23041 ≤ P) (hhi : P ≤ 23060) (hp : P.Prime) :
    ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ P = a * b + c - 1 := by
  interval_cases P
  · exact exists_23041 hp
  · exact exists_23042 hp
  · exact exists_23043 hp
  · exact exists_23044 hp
  · exact exists_23045 hp
  · exact exists_23046 hp
  · exact exists_23047 hp
  · exact exists_23048 hp
  · exact exists_23049 hp
  · exact exists_23050 hp
  · exact exists_23051 hp
  · exact exists_23052 hp
  · exact exists_23053 hp
  · exact exists_23054 hp
  · exact exists_23055 hp
  · exact exists_23056 hp
  · exact exists_23057 hp
  · exact exists_23058 hp
  · exact exists_23059 hp
  · exact exists_23060 hp
private theorem exists_block_23061_23080 (P : ℕ) (hlo : 23061 ≤ P) (hhi : P ≤ 23080) (hp : P.Prime) :
    ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ P = a * b + c - 1 := by
  interval_cases P
  · exact exists_23061 hp
  · exact exists_23062 hp
  · exact exists_23063 hp
  · exact exists_23064 hp
  · exact exists_23065 hp
  · exact exists_23066 hp
  · exact exists_23067 hp
  · exact exists_23068 hp
  · exact exists_23069 hp
  · exact exists_23070 hp
  · exact exists_23071 hp
  · exact exists_23072 hp
  · exact exists_23073 hp
  · exact exists_23074 hp
  · exact exists_23075 hp
  · exact exists_23076 hp
  · exact exists_23077 hp
  · exact exists_23078 hp
  · exact exists_23079 hp
  · exact exists_23080 hp
private theorem exists_block_23081_23100 (P : ℕ) (hlo : 23081 ≤ P) (hhi : P ≤ 23100) (hp : P.Prime) :
    ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ P = a * b + c - 1 := by
  interval_cases P
  · exact exists_23081 hp
  · exact exists_23082 hp
  · exact exists_23083 hp
  · exact exists_23084 hp
  · exact exists_23085 hp
  · exact exists_23086 hp
  · exact exists_23087 hp
  · exact exists_23088 hp
  · exact exists_23089 hp
  · exact exists_23090 hp
  · exact exists_23091 hp
  · exact exists_23092 hp
  · exact exists_23093 hp
  · exact exists_23094 hp
  · exact exists_23095 hp
  · exact exists_23096 hp
  · exact exists_23097 hp
  · exact exists_23098 hp
  · exact exists_23099 hp
  · exact exists_23100 hp
private theorem exists_block_23101_23120 (P : ℕ) (hlo : 23101 ≤ P) (hhi : P ≤ 23120) (hp : P.Prime) :
    ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ P = a * b + c - 1 := by
  interval_cases P
  · exact exists_23101 hp
  · exact exists_23102 hp
  · exact exists_23103 hp
  · exact exists_23104 hp
  · exact exists_23105 hp
  · exact exists_23106 hp
  · exact exists_23107 hp
  · exact exists_23108 hp
  · exact exists_23109 hp
  · exact exists_23110 hp
  · exact exists_23111 hp
  · exact exists_23112 hp
  · exact exists_23113 hp
  · exact exists_23114 hp
  · exact exists_23115 hp
  · exact exists_23116 hp
  · exact exists_23117 hp
  · exact exists_23118 hp
  · exact exists_23119 hp
  · exact exists_23120 hp
private theorem exists_block_23121_23140 (P : ℕ) (hlo : 23121 ≤ P) (hhi : P ≤ 23140) (hp : P.Prime) :
    ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ P = a * b + c - 1 := by
  interval_cases P
  · exact exists_23121 hp
  · exact exists_23122 hp
  · exact exists_23123 hp
  · exact exists_23124 hp
  · exact exists_23125 hp
  · exact exists_23126 hp
  · exact exists_23127 hp
  · exact exists_23128 hp
  · exact exists_23129 hp
  · exact exists_23130 hp
  · exact exists_23131 hp
  · exact exists_23132 hp
  · exact exists_23133 hp
  · exact exists_23134 hp
  · exact exists_23135 hp
  · exact exists_23136 hp
  · exact exists_23137 hp
  · exact exists_23138 hp
  · exact exists_23139 hp
  · exact exists_23140 hp
private theorem exists_block_23141_23150 (P : ℕ) (hlo : 23141 ≤ P) (hhi : P ≤ 23150) (hp : P.Prime) :
    ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ P = a * b + c - 1 := by
  interval_cases P
  · exact exists_23141 hp
  · exact exists_23142 hp
  · exact exists_23143 hp
  · exact exists_23144 hp
  · exact exists_23145 hp
  · exact exists_23146 hp
  · exact exists_23147 hp
  · exact exists_23148 hp
  · exact exists_23149 hp
  · exact exists_23150 hp

private theorem exists_of_range (P : ℕ) (hn : 23000 < P) (hN : P ≤ 23150) (hp : P.Prime) :
    ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ P = a * b + c - 1 := by
  rcases Nat.lt_or_ge P 23021 with h23021 | h23021
  · exact exists_block_23001_23020 P (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h23021) hp
  rcases Nat.lt_or_ge P 23041 with h23041 | h23041
  · exact exists_block_23021_23040 P h23021 (Nat.lt_succ_iff.mp h23041) hp
  rcases Nat.lt_or_ge P 23061 with h23061 | h23061
  · exact exists_block_23041_23060 P h23041 (Nat.lt_succ_iff.mp h23061) hp
  rcases Nat.lt_or_ge P 23081 with h23081 | h23081
  · exact exists_block_23061_23080 P h23061 (Nat.lt_succ_iff.mp h23081) hp
  rcases Nat.lt_or_ge P 23101 with h23101 | h23101
  · exact exists_block_23081_23100 P h23081 (Nat.lt_succ_iff.mp h23101) hp
  rcases Nat.lt_or_ge P 23121 with h23121 | h23121
  · exact exists_block_23101_23120 P h23101 (Nat.lt_succ_iff.mp h23121) hp
  rcases Nat.lt_or_ge P 23141 with h23141 | h23141
  · exact exists_block_23121_23140 P h23121 (Nat.lt_succ_iff.mp h23141) hp
  exact exists_block_23141_23150 P h23141 hN hp

def H1 : Prop :=
  ∀ P : ℕ, 23000 < P → P ≤ 23150 → P.Prime → ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ P = a * b + c - 1

def H2 : Prop :=
  ∀ P : ℕ, 23150 < P → P.Prime → ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ P = a * b + c - 1

theorem H1_holds : H1 := by
  intro P hn hN hp
  exact exists_of_range P hn hN hp

theorem main : H1 → H2 → OMA.R_mse_5150791_R1.H2 := by
  intro h1 h2 P hp hl
  rcases Nat.lt_or_ge 23150 P with h | h
  · exact h2 P h hp
  · exact h1 P hl h hp

end OMA.R_mse_5150791_R1_H2_R1
