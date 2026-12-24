import OMAReductions.R_oeis_a224908_R1
import Mathlib

/-
  Every p with 25001 ≤ p ≤ 25150: if p is prime some prime q < p has p + q + 1 prime.
  The leftover is every p > 25150.
-/

namespace OMA.R_oeis_a224908_R1_H2_R1

private theorem exists_25001 (hp : Nat.Prime 25001) : ∃ q : ℕ, q.Prime ∧ q < 25001 ∧ (25001 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25002 (hp : Nat.Prime 25002) : ∃ q : ℕ, q.Prime ∧ q < 25002 ∧ (25002 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25003 (hp : Nat.Prime 25003) : ∃ q : ℕ, q.Prime ∧ q < 25003 ∧ (25003 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25004 (hp : Nat.Prime 25004) : ∃ q : ℕ, q.Prime ∧ q < 25004 ∧ (25004 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25005 (hp : Nat.Prime 25005) : ∃ q : ℕ, q.Prime ∧ q < 25005 ∧ (25005 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25006 (hp : Nat.Prime 25006) : ∃ q : ℕ, q.Prime ∧ q < 25006 ∧ (25006 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25007 (hp : Nat.Prime 25007) : ∃ q : ℕ, q.Prime ∧ q < 25007 ∧ (25007 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25008 (hp : Nat.Prime 25008) : ∃ q : ℕ, q.Prime ∧ q < 25008 ∧ (25008 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25009 (hp : Nat.Prime 25009) : ∃ q : ℕ, q.Prime ∧ q < 25009 ∧ (25009 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25010 (hp : Nat.Prime 25010) : ∃ q : ℕ, q.Prime ∧ q < 25010 ∧ (25010 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25011 (hp : Nat.Prime 25011) : ∃ q : ℕ, q.Prime ∧ q < 25011 ∧ (25011 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25012 (hp : Nat.Prime 25012) : ∃ q : ℕ, q.Prime ∧ q < 25012 ∧ (25012 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25013 (hp : Nat.Prime 25013) : ∃ q : ℕ, q.Prime ∧ q < 25013 ∧ (25013 + q + 1).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_25014 (hp : Nat.Prime 25014) : ∃ q : ℕ, q.Prime ∧ q < 25014 ∧ (25014 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25015 (hp : Nat.Prime 25015) : ∃ q : ℕ, q.Prime ∧ q < 25015 ∧ (25015 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25016 (hp : Nat.Prime 25016) : ∃ q : ℕ, q.Prime ∧ q < 25016 ∧ (25016 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25017 (hp : Nat.Prime 25017) : ∃ q : ℕ, q.Prime ∧ q < 25017 ∧ (25017 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25018 (hp : Nat.Prime 25018) : ∃ q : ℕ, q.Prime ∧ q < 25018 ∧ (25018 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25019 (hp : Nat.Prime 25019) : ∃ q : ℕ, q.Prime ∧ q < 25019 ∧ (25019 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25020 (hp : Nat.Prime 25020) : ∃ q : ℕ, q.Prime ∧ q < 25020 ∧ (25020 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25021 (hp : Nat.Prime 25021) : ∃ q : ℕ, q.Prime ∧ q < 25021 ∧ (25021 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25022 (hp : Nat.Prime 25022) : ∃ q : ℕ, q.Prime ∧ q < 25022 ∧ (25022 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25023 (hp : Nat.Prime 25023) : ∃ q : ℕ, q.Prime ∧ q < 25023 ∧ (25023 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25024 (hp : Nat.Prime 25024) : ∃ q : ℕ, q.Prime ∧ q < 25024 ∧ (25024 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25025 (hp : Nat.Prime 25025) : ∃ q : ℕ, q.Prime ∧ q < 25025 ∧ (25025 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25026 (hp : Nat.Prime 25026) : ∃ q : ℕ, q.Prime ∧ q < 25026 ∧ (25026 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25027 (hp : Nat.Prime 25027) : ∃ q : ℕ, q.Prime ∧ q < 25027 ∧ (25027 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25028 (hp : Nat.Prime 25028) : ∃ q : ℕ, q.Prime ∧ q < 25028 ∧ (25028 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25029 (hp : Nat.Prime 25029) : ∃ q : ℕ, q.Prime ∧ q < 25029 ∧ (25029 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25030 (hp : Nat.Prime 25030) : ∃ q : ℕ, q.Prime ∧ q < 25030 ∧ (25030 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25031 (hp : Nat.Prime 25031) : ∃ q : ℕ, q.Prime ∧ q < 25031 ∧ (25031 + q + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_25032 (hp : Nat.Prime 25032) : ∃ q : ℕ, q.Prime ∧ q < 25032 ∧ (25032 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25033 (hp : Nat.Prime 25033) : ∃ q : ℕ, q.Prime ∧ q < 25033 ∧ (25033 + q + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_25034 (hp : Nat.Prime 25034) : ∃ q : ℕ, q.Prime ∧ q < 25034 ∧ (25034 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25035 (hp : Nat.Prime 25035) : ∃ q : ℕ, q.Prime ∧ q < 25035 ∧ (25035 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25036 (hp : Nat.Prime 25036) : ∃ q : ℕ, q.Prime ∧ q < 25036 ∧ (25036 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25037 (hp : Nat.Prime 25037) : ∃ q : ℕ, q.Prime ∧ q < 25037 ∧ (25037 + q + 1).Prime :=
  ⟨19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_25038 (hp : Nat.Prime 25038) : ∃ q : ℕ, q.Prime ∧ q < 25038 ∧ (25038 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25039 (hp : Nat.Prime 25039) : ∃ q : ℕ, q.Prime ∧ q < 25039 ∧ (25039 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25040 (hp : Nat.Prime 25040) : ∃ q : ℕ, q.Prime ∧ q < 25040 ∧ (25040 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25041 (hp : Nat.Prime 25041) : ∃ q : ℕ, q.Prime ∧ q < 25041 ∧ (25041 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25042 (hp : Nat.Prime 25042) : ∃ q : ℕ, q.Prime ∧ q < 25042 ∧ (25042 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25043 (hp : Nat.Prime 25043) : ∃ q : ℕ, q.Prime ∧ q < 25043 ∧ (25043 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25044 (hp : Nat.Prime 25044) : ∃ q : ℕ, q.Prime ∧ q < 25044 ∧ (25044 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25045 (hp : Nat.Prime 25045) : ∃ q : ℕ, q.Prime ∧ q < 25045 ∧ (25045 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25046 (hp : Nat.Prime 25046) : ∃ q : ℕ, q.Prime ∧ q < 25046 ∧ (25046 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25047 (hp : Nat.Prime 25047) : ∃ q : ℕ, q.Prime ∧ q < 25047 ∧ (25047 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25048 (hp : Nat.Prime 25048) : ∃ q : ℕ, q.Prime ∧ q < 25048 ∧ (25048 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25049 (hp : Nat.Prime 25049) : ∃ q : ℕ, q.Prime ∧ q < 25049 ∧ (25049 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25050 (hp : Nat.Prime 25050) : ∃ q : ℕ, q.Prime ∧ q < 25050 ∧ (25050 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25051 (hp : Nat.Prime 25051) : ∃ q : ℕ, q.Prime ∧ q < 25051 ∧ (25051 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25052 (hp : Nat.Prime 25052) : ∃ q : ℕ, q.Prime ∧ q < 25052 ∧ (25052 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25053 (hp : Nat.Prime 25053) : ∃ q : ℕ, q.Prime ∧ q < 25053 ∧ (25053 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25054 (hp : Nat.Prime 25054) : ∃ q : ℕ, q.Prime ∧ q < 25054 ∧ (25054 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25055 (hp : Nat.Prime 25055) : ∃ q : ℕ, q.Prime ∧ q < 25055 ∧ (25055 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25056 (hp : Nat.Prime 25056) : ∃ q : ℕ, q.Prime ∧ q < 25056 ∧ (25056 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25057 (hp : Nat.Prime 25057) : ∃ q : ℕ, q.Prime ∧ q < 25057 ∧ (25057 + q + 1).Prime :=
  ⟨29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_25058 (hp : Nat.Prime 25058) : ∃ q : ℕ, q.Prime ∧ q < 25058 ∧ (25058 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25059 (hp : Nat.Prime 25059) : ∃ q : ℕ, q.Prime ∧ q < 25059 ∧ (25059 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25060 (hp : Nat.Prime 25060) : ∃ q : ℕ, q.Prime ∧ q < 25060 ∧ (25060 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25061 (hp : Nat.Prime 25061) : ∃ q : ℕ, q.Prime ∧ q < 25061 ∧ (25061 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25062 (hp : Nat.Prime 25062) : ∃ q : ℕ, q.Prime ∧ q < 25062 ∧ (25062 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25063 (hp : Nat.Prime 25063) : ∃ q : ℕ, q.Prime ∧ q < 25063 ∧ (25063 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25064 (hp : Nat.Prime 25064) : ∃ q : ℕ, q.Prime ∧ q < 25064 ∧ (25064 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25065 (hp : Nat.Prime 25065) : ∃ q : ℕ, q.Prime ∧ q < 25065 ∧ (25065 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25066 (hp : Nat.Prime 25066) : ∃ q : ℕ, q.Prime ∧ q < 25066 ∧ (25066 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25067 (hp : Nat.Prime 25067) : ∃ q : ℕ, q.Prime ∧ q < 25067 ∧ (25067 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25068 (hp : Nat.Prime 25068) : ∃ q : ℕ, q.Prime ∧ q < 25068 ∧ (25068 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25069 (hp : Nat.Prime 25069) : ∃ q : ℕ, q.Prime ∧ q < 25069 ∧ (25069 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25070 (hp : Nat.Prime 25070) : ∃ q : ℕ, q.Prime ∧ q < 25070 ∧ (25070 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25071 (hp : Nat.Prime 25071) : ∃ q : ℕ, q.Prime ∧ q < 25071 ∧ (25071 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25072 (hp : Nat.Prime 25072) : ∃ q : ℕ, q.Prime ∧ q < 25072 ∧ (25072 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25073 (hp : Nat.Prime 25073) : ∃ q : ℕ, q.Prime ∧ q < 25073 ∧ (25073 + q + 1).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_25074 (hp : Nat.Prime 25074) : ∃ q : ℕ, q.Prime ∧ q < 25074 ∧ (25074 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25075 (hp : Nat.Prime 25075) : ∃ q : ℕ, q.Prime ∧ q < 25075 ∧ (25075 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25076 (hp : Nat.Prime 25076) : ∃ q : ℕ, q.Prime ∧ q < 25076 ∧ (25076 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25077 (hp : Nat.Prime 25077) : ∃ q : ℕ, q.Prime ∧ q < 25077 ∧ (25077 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25078 (hp : Nat.Prime 25078) : ∃ q : ℕ, q.Prime ∧ q < 25078 ∧ (25078 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25079 (hp : Nat.Prime 25079) : ∃ q : ℕ, q.Prime ∧ q < 25079 ∧ (25079 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25080 (hp : Nat.Prime 25080) : ∃ q : ℕ, q.Prime ∧ q < 25080 ∧ (25080 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25081 (hp : Nat.Prime 25081) : ∃ q : ℕ, q.Prime ∧ q < 25081 ∧ (25081 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25082 (hp : Nat.Prime 25082) : ∃ q : ℕ, q.Prime ∧ q < 25082 ∧ (25082 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25083 (hp : Nat.Prime 25083) : ∃ q : ℕ, q.Prime ∧ q < 25083 ∧ (25083 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25084 (hp : Nat.Prime 25084) : ∃ q : ℕ, q.Prime ∧ q < 25084 ∧ (25084 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25085 (hp : Nat.Prime 25085) : ∃ q : ℕ, q.Prime ∧ q < 25085 ∧ (25085 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25086 (hp : Nat.Prime 25086) : ∃ q : ℕ, q.Prime ∧ q < 25086 ∧ (25086 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25087 (hp : Nat.Prime 25087) : ∃ q : ℕ, q.Prime ∧ q < 25087 ∧ (25087 + q + 1).Prime :=
  ⟨23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_25088 (hp : Nat.Prime 25088) : ∃ q : ℕ, q.Prime ∧ q < 25088 ∧ (25088 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25089 (hp : Nat.Prime 25089) : ∃ q : ℕ, q.Prime ∧ q < 25089 ∧ (25089 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25090 (hp : Nat.Prime 25090) : ∃ q : ℕ, q.Prime ∧ q < 25090 ∧ (25090 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25091 (hp : Nat.Prime 25091) : ∃ q : ℕ, q.Prime ∧ q < 25091 ∧ (25091 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25092 (hp : Nat.Prime 25092) : ∃ q : ℕ, q.Prime ∧ q < 25092 ∧ (25092 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25093 (hp : Nat.Prime 25093) : ∃ q : ℕ, q.Prime ∧ q < 25093 ∧ (25093 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25094 (hp : Nat.Prime 25094) : ∃ q : ℕ, q.Prime ∧ q < 25094 ∧ (25094 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25095 (hp : Nat.Prime 25095) : ∃ q : ℕ, q.Prime ∧ q < 25095 ∧ (25095 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25096 (hp : Nat.Prime 25096) : ∃ q : ℕ, q.Prime ∧ q < 25096 ∧ (25096 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25097 (hp : Nat.Prime 25097) : ∃ q : ℕ, q.Prime ∧ q < 25097 ∧ (25097 + q + 1).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_25098 (hp : Nat.Prime 25098) : ∃ q : ℕ, q.Prime ∧ q < 25098 ∧ (25098 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25099 (hp : Nat.Prime 25099) : ∃ q : ℕ, q.Prime ∧ q < 25099 ∧ (25099 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25100 (hp : Nat.Prime 25100) : ∃ q : ℕ, q.Prime ∧ q < 25100 ∧ (25100 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25101 (hp : Nat.Prime 25101) : ∃ q : ℕ, q.Prime ∧ q < 25101 ∧ (25101 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25102 (hp : Nat.Prime 25102) : ∃ q : ℕ, q.Prime ∧ q < 25102 ∧ (25102 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25103 (hp : Nat.Prime 25103) : ∃ q : ℕ, q.Prime ∧ q < 25103 ∧ (25103 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25104 (hp : Nat.Prime 25104) : ∃ q : ℕ, q.Prime ∧ q < 25104 ∧ (25104 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25105 (hp : Nat.Prime 25105) : ∃ q : ℕ, q.Prime ∧ q < 25105 ∧ (25105 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25106 (hp : Nat.Prime 25106) : ∃ q : ℕ, q.Prime ∧ q < 25106 ∧ (25106 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25107 (hp : Nat.Prime 25107) : ∃ q : ℕ, q.Prime ∧ q < 25107 ∧ (25107 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25108 (hp : Nat.Prime 25108) : ∃ q : ℕ, q.Prime ∧ q < 25108 ∧ (25108 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25109 (hp : Nat.Prime 25109) : ∃ q : ℕ, q.Prime ∧ q < 25109 ∧ (25109 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25110 (hp : Nat.Prime 25110) : ∃ q : ℕ, q.Prime ∧ q < 25110 ∧ (25110 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25111 (hp : Nat.Prime 25111) : ∃ q : ℕ, q.Prime ∧ q < 25111 ∧ (25111 + q + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_25112 (hp : Nat.Prime 25112) : ∃ q : ℕ, q.Prime ∧ q < 25112 ∧ (25112 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25113 (hp : Nat.Prime 25113) : ∃ q : ℕ, q.Prime ∧ q < 25113 ∧ (25113 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25114 (hp : Nat.Prime 25114) : ∃ q : ℕ, q.Prime ∧ q < 25114 ∧ (25114 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25115 (hp : Nat.Prime 25115) : ∃ q : ℕ, q.Prime ∧ q < 25115 ∧ (25115 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25116 (hp : Nat.Prime 25116) : ∃ q : ℕ, q.Prime ∧ q < 25116 ∧ (25116 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25117 (hp : Nat.Prime 25117) : ∃ q : ℕ, q.Prime ∧ q < 25117 ∧ (25117 + q + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_25118 (hp : Nat.Prime 25118) : ∃ q : ℕ, q.Prime ∧ q < 25118 ∧ (25118 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25119 (hp : Nat.Prime 25119) : ∃ q : ℕ, q.Prime ∧ q < 25119 ∧ (25119 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25120 (hp : Nat.Prime 25120) : ∃ q : ℕ, q.Prime ∧ q < 25120 ∧ (25120 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25121 (hp : Nat.Prime 25121) : ∃ q : ℕ, q.Prime ∧ q < 25121 ∧ (25121 + q + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_25122 (hp : Nat.Prime 25122) : ∃ q : ℕ, q.Prime ∧ q < 25122 ∧ (25122 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25123 (hp : Nat.Prime 25123) : ∃ q : ℕ, q.Prime ∧ q < 25123 ∧ (25123 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25124 (hp : Nat.Prime 25124) : ∃ q : ℕ, q.Prime ∧ q < 25124 ∧ (25124 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25125 (hp : Nat.Prime 25125) : ∃ q : ℕ, q.Prime ∧ q < 25125 ∧ (25125 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25126 (hp : Nat.Prime 25126) : ∃ q : ℕ, q.Prime ∧ q < 25126 ∧ (25126 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25127 (hp : Nat.Prime 25127) : ∃ q : ℕ, q.Prime ∧ q < 25127 ∧ (25127 + q + 1).Prime :=
  ⟨19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_25128 (hp : Nat.Prime 25128) : ∃ q : ℕ, q.Prime ∧ q < 25128 ∧ (25128 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25129 (hp : Nat.Prime 25129) : ∃ q : ℕ, q.Prime ∧ q < 25129 ∧ (25129 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25130 (hp : Nat.Prime 25130) : ∃ q : ℕ, q.Prime ∧ q < 25130 ∧ (25130 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25131 (hp : Nat.Prime 25131) : ∃ q : ℕ, q.Prime ∧ q < 25131 ∧ (25131 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25132 (hp : Nat.Prime 25132) : ∃ q : ℕ, q.Prime ∧ q < 25132 ∧ (25132 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25133 (hp : Nat.Prime 25133) : ∃ q : ℕ, q.Prime ∧ q < 25133 ∧ (25133 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25134 (hp : Nat.Prime 25134) : ∃ q : ℕ, q.Prime ∧ q < 25134 ∧ (25134 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25135 (hp : Nat.Prime 25135) : ∃ q : ℕ, q.Prime ∧ q < 25135 ∧ (25135 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25136 (hp : Nat.Prime 25136) : ∃ q : ℕ, q.Prime ∧ q < 25136 ∧ (25136 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25137 (hp : Nat.Prime 25137) : ∃ q : ℕ, q.Prime ∧ q < 25137 ∧ (25137 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25138 (hp : Nat.Prime 25138) : ∃ q : ℕ, q.Prime ∧ q < 25138 ∧ (25138 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25139 (hp : Nat.Prime 25139) : ∃ q : ℕ, q.Prime ∧ q < 25139 ∧ (25139 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25140 (hp : Nat.Prime 25140) : ∃ q : ℕ, q.Prime ∧ q < 25140 ∧ (25140 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25141 (hp : Nat.Prime 25141) : ∃ q : ℕ, q.Prime ∧ q < 25141 ∧ (25141 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25142 (hp : Nat.Prime 25142) : ∃ q : ℕ, q.Prime ∧ q < 25142 ∧ (25142 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25143 (hp : Nat.Prime 25143) : ∃ q : ℕ, q.Prime ∧ q < 25143 ∧ (25143 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25144 (hp : Nat.Prime 25144) : ∃ q : ℕ, q.Prime ∧ q < 25144 ∧ (25144 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25145 (hp : Nat.Prime 25145) : ∃ q : ℕ, q.Prime ∧ q < 25145 ∧ (25145 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25146 (hp : Nat.Prime 25146) : ∃ q : ℕ, q.Prime ∧ q < 25146 ∧ (25146 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25147 (hp : Nat.Prime 25147) : ∃ q : ℕ, q.Prime ∧ q < 25147 ∧ (25147 + q + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_25148 (hp : Nat.Prime 25148) : ∃ q : ℕ, q.Prime ∧ q < 25148 ∧ (25148 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25149 (hp : Nat.Prime 25149) : ∃ q : ℕ, q.Prime ∧ q < 25149 ∧ (25149 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25150 (hp : Nat.Prime 25150) : ∃ q : ℕ, q.Prime ∧ q < 25150 ∧ (25150 + q + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_block_25001_25020 (p : ℕ) (hlo : 25001 ≤ p) (hhi : p ≤ 25020) (hp : p.Prime) :
    ∃ q : ℕ, q.Prime ∧ q < p ∧ (p + q + 1).Prime := by
  interval_cases p
  · exact exists_25001 hp
  · exact exists_25002 hp
  · exact exists_25003 hp
  · exact exists_25004 hp
  · exact exists_25005 hp
  · exact exists_25006 hp
  · exact exists_25007 hp
  · exact exists_25008 hp
  · exact exists_25009 hp
  · exact exists_25010 hp
  · exact exists_25011 hp
  · exact exists_25012 hp
  · exact exists_25013 hp
  · exact exists_25014 hp
  · exact exists_25015 hp
  · exact exists_25016 hp
  · exact exists_25017 hp
  · exact exists_25018 hp
  · exact exists_25019 hp
  · exact exists_25020 hp
private theorem exists_block_25021_25040 (p : ℕ) (hlo : 25021 ≤ p) (hhi : p ≤ 25040) (hp : p.Prime) :
    ∃ q : ℕ, q.Prime ∧ q < p ∧ (p + q + 1).Prime := by
  interval_cases p
  · exact exists_25021 hp
  · exact exists_25022 hp
  · exact exists_25023 hp
  · exact exists_25024 hp
  · exact exists_25025 hp
  · exact exists_25026 hp
  · exact exists_25027 hp
  · exact exists_25028 hp
  · exact exists_25029 hp
  · exact exists_25030 hp
  · exact exists_25031 hp
  · exact exists_25032 hp
  · exact exists_25033 hp
  · exact exists_25034 hp
  · exact exists_25035 hp
  · exact exists_25036 hp
  · exact exists_25037 hp
  · exact exists_25038 hp
  · exact exists_25039 hp
  · exact exists_25040 hp
private theorem exists_block_25041_25060 (p : ℕ) (hlo : 25041 ≤ p) (hhi : p ≤ 25060) (hp : p.Prime) :
    ∃ q : ℕ, q.Prime ∧ q < p ∧ (p + q + 1).Prime := by
  interval_cases p
  · exact exists_25041 hp
  · exact exists_25042 hp
  · exact exists_25043 hp
  · exact exists_25044 hp
  · exact exists_25045 hp
  · exact exists_25046 hp
  · exact exists_25047 hp
  · exact exists_25048 hp
  · exact exists_25049 hp
  · exact exists_25050 hp
  · exact exists_25051 hp
  · exact exists_25052 hp
  · exact exists_25053 hp
  · exact exists_25054 hp
  · exact exists_25055 hp
  · exact exists_25056 hp
  · exact exists_25057 hp
  · exact exists_25058 hp
  · exact exists_25059 hp
  · exact exists_25060 hp
private theorem exists_block_25061_25080 (p : ℕ) (hlo : 25061 ≤ p) (hhi : p ≤ 25080) (hp : p.Prime) :
    ∃ q : ℕ, q.Prime ∧ q < p ∧ (p + q + 1).Prime := by
  interval_cases p
  · exact exists_25061 hp
  · exact exists_25062 hp
  · exact exists_25063 hp
  · exact exists_25064 hp
  · exact exists_25065 hp
  · exact exists_25066 hp
  · exact exists_25067 hp
  · exact exists_25068 hp
  · exact exists_25069 hp
  · exact exists_25070 hp
  · exact exists_25071 hp
  · exact exists_25072 hp
  · exact exists_25073 hp
  · exact exists_25074 hp
  · exact exists_25075 hp
  · exact exists_25076 hp
  · exact exists_25077 hp
  · exact exists_25078 hp
  · exact exists_25079 hp
  · exact exists_25080 hp
private theorem exists_block_25081_25100 (p : ℕ) (hlo : 25081 ≤ p) (hhi : p ≤ 25100) (hp : p.Prime) :
    ∃ q : ℕ, q.Prime ∧ q < p ∧ (p + q + 1).Prime := by
  interval_cases p
  · exact exists_25081 hp
  · exact exists_25082 hp
  · exact exists_25083 hp
  · exact exists_25084 hp
  · exact exists_25085 hp
  · exact exists_25086 hp
  · exact exists_25087 hp
  · exact exists_25088 hp
  · exact exists_25089 hp
  · exact exists_25090 hp
  · exact exists_25091 hp
  · exact exists_25092 hp
  · exact exists_25093 hp
  · exact exists_25094 hp
  · exact exists_25095 hp
  · exact exists_25096 hp
  · exact exists_25097 hp
  · exact exists_25098 hp
  · exact exists_25099 hp
  · exact exists_25100 hp
private theorem exists_block_25101_25120 (p : ℕ) (hlo : 25101 ≤ p) (hhi : p ≤ 25120) (hp : p.Prime) :
    ∃ q : ℕ, q.Prime ∧ q < p ∧ (p + q + 1).Prime := by
  interval_cases p
  · exact exists_25101 hp
  · exact exists_25102 hp
  · exact exists_25103 hp
  · exact exists_25104 hp
  · exact exists_25105 hp
  · exact exists_25106 hp
  · exact exists_25107 hp
  · exact exists_25108 hp
  · exact exists_25109 hp
  · exact exists_25110 hp
  · exact exists_25111 hp
  · exact exists_25112 hp
  · exact exists_25113 hp
  · exact exists_25114 hp
  · exact exists_25115 hp
  · exact exists_25116 hp
  · exact exists_25117 hp
  · exact exists_25118 hp
  · exact exists_25119 hp
  · exact exists_25120 hp
private theorem exists_block_25121_25140 (p : ℕ) (hlo : 25121 ≤ p) (hhi : p ≤ 25140) (hp : p.Prime) :
    ∃ q : ℕ, q.Prime ∧ q < p ∧ (p + q + 1).Prime := by
  interval_cases p
  · exact exists_25121 hp
  · exact exists_25122 hp
  · exact exists_25123 hp
  · exact exists_25124 hp
  · exact exists_25125 hp
  · exact exists_25126 hp
  · exact exists_25127 hp
  · exact exists_25128 hp
  · exact exists_25129 hp
  · exact exists_25130 hp
  · exact exists_25131 hp
  · exact exists_25132 hp
  · exact exists_25133 hp
  · exact exists_25134 hp
  · exact exists_25135 hp
  · exact exists_25136 hp
  · exact exists_25137 hp
  · exact exists_25138 hp
  · exact exists_25139 hp
  · exact exists_25140 hp
private theorem exists_block_25141_25150 (p : ℕ) (hlo : 25141 ≤ p) (hhi : p ≤ 25150) (hp : p.Prime) :
    ∃ q : ℕ, q.Prime ∧ q < p ∧ (p + q + 1).Prime := by
  interval_cases p
  · exact exists_25141 hp
  · exact exists_25142 hp
  · exact exists_25143 hp
  · exact exists_25144 hp
  · exact exists_25145 hp
  · exact exists_25146 hp
  · exact exists_25147 hp
  · exact exists_25148 hp
  · exact exists_25149 hp
  · exact exists_25150 hp

private theorem exists_of_range (p : ℕ) (hn : 25000 < p) (hN : p ≤ 25150) (hp : p.Prime) :
    ∃ q : ℕ, q.Prime ∧ q < p ∧ (p + q + 1).Prime := by
  rcases Nat.lt_or_ge p 25021 with h25021 | h25021
  · exact exists_block_25001_25020 p (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h25021) hp
  rcases Nat.lt_or_ge p 25041 with h25041 | h25041
  · exact exists_block_25021_25040 p h25021 (Nat.lt_succ_iff.mp h25041) hp
  rcases Nat.lt_or_ge p 25061 with h25061 | h25061
  · exact exists_block_25041_25060 p h25041 (Nat.lt_succ_iff.mp h25061) hp
  rcases Nat.lt_or_ge p 25081 with h25081 | h25081
  · exact exists_block_25061_25080 p h25061 (Nat.lt_succ_iff.mp h25081) hp
  rcases Nat.lt_or_ge p 25101 with h25101 | h25101
  · exact exists_block_25081_25100 p h25081 (Nat.lt_succ_iff.mp h25101) hp
  rcases Nat.lt_or_ge p 25121 with h25121 | h25121
  · exact exists_block_25101_25120 p h25101 (Nat.lt_succ_iff.mp h25121) hp
  rcases Nat.lt_or_ge p 25141 with h25141 | h25141
  · exact exists_block_25121_25140 p h25121 (Nat.lt_succ_iff.mp h25141) hp
  exact exists_block_25141_25150 p h25141 hN hp

def H1 : Prop :=
  ∀ p : ℕ, 25000 < p → p ≤ 25150 → p.Prime → ∃ q : ℕ, q.Prime ∧ q < p ∧ (p + q + 1).Prime

def H2 : Prop :=
  ∀ p : ℕ, 25150 < p → p.Prime → ∃ q : ℕ, q.Prime ∧ q < p ∧ (p + q + 1).Prime

theorem H1_holds : H1 := by
  intro p hn hN hp
  exact exists_of_range p hn hN hp

theorem main : H1 → H2 → OMA.R_oeis_a224908_R1.H2 := by
  intro h1 h2 p hp hl
  rcases Nat.lt_or_ge 25150 p with h | h
  · exact h2 p h hp
  · exact h1 p hl h hp

end OMA.R_oeis_a224908_R1_H2_R1
