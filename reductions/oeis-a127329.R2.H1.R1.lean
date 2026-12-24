import OMAReductions.R_oeis_a127329_R2
import Mathlib

/-
  Every q with 24000 ≤ q ≤ 24149: if q is a prime ≡ 1 mod 6, some 0 < d < q has q - d and q + d prime.
  The leftover is every q > 24149.
-/

namespace OMA.R_oeis_a127329_R2_H1_R1

private theorem exists_24000 (hp : Nat.Prime 24000) (hm : 24000 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24000 ∧ (24000 - d).Prime ∧ (24000 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24001 (hp : Nat.Prime 24001) (hm : 24001 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24001 ∧ (24001 - d).Prime ∧ (24001 + d).Prime :=
  ⟨90, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_24002 (hp : Nat.Prime 24002) (hm : 24002 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24002 ∧ (24002 - d).Prime ∧ (24002 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24003 (hp : Nat.Prime 24003) (hm : 24003 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24003 ∧ (24003 - d).Prime ∧ (24003 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24004 (hp : Nat.Prime 24004) (hm : 24004 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24004 ∧ (24004 - d).Prime ∧ (24004 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24005 (hp : Nat.Prime 24005) (hm : 24005 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24005 ∧ (24005 - d).Prime ∧ (24005 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24006 (hp : Nat.Prime 24006) (hm : 24006 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24006 ∧ (24006 - d).Prime ∧ (24006 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24007 (hp : Nat.Prime 24007) (hm : 24007 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24007 ∧ (24007 - d).Prime ∧ (24007 + d).Prime :=
  ⟨36, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_24008 (hp : Nat.Prime 24008) (hm : 24008 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24008 ∧ (24008 - d).Prime ∧ (24008 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24009 (hp : Nat.Prime 24009) (hm : 24009 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24009 ∧ (24009 - d).Prime ∧ (24009 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24010 (hp : Nat.Prime 24010) (hm : 24010 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24010 ∧ (24010 - d).Prime ∧ (24010 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24011 (hp : Nat.Prime 24011) (hm : 24011 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24011 ∧ (24011 - d).Prime ∧ (24011 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24012 (hp : Nat.Prime 24012) (hm : 24012 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24012 ∧ (24012 - d).Prime ∧ (24012 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24013 (hp : Nat.Prime 24013) (hm : 24013 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24013 ∧ (24013 - d).Prime ∧ (24013 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24014 (hp : Nat.Prime 24014) (hm : 24014 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24014 ∧ (24014 - d).Prime ∧ (24014 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24015 (hp : Nat.Prime 24015) (hm : 24015 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24015 ∧ (24015 - d).Prime ∧ (24015 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24016 (hp : Nat.Prime 24016) (hm : 24016 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24016 ∧ (24016 - d).Prime ∧ (24016 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24017 (hp : Nat.Prime 24017) (hm : 24017 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24017 ∧ (24017 - d).Prime ∧ (24017 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24018 (hp : Nat.Prime 24018) (hm : 24018 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24018 ∧ (24018 - d).Prime ∧ (24018 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24019 (hp : Nat.Prime 24019) (hm : 24019 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24019 ∧ (24019 - d).Prime ∧ (24019 + d).Prime :=
  ⟨42, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_24020 (hp : Nat.Prime 24020) (hm : 24020 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24020 ∧ (24020 - d).Prime ∧ (24020 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24021 (hp : Nat.Prime 24021) (hm : 24021 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24021 ∧ (24021 - d).Prime ∧ (24021 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24022 (hp : Nat.Prime 24022) (hm : 24022 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24022 ∧ (24022 - d).Prime ∧ (24022 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24023 (hp : Nat.Prime 24023) (hm : 24023 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24023 ∧ (24023 - d).Prime ∧ (24023 + d).Prime :=
  absurd hm (by decide)
private theorem exists_24024 (hp : Nat.Prime 24024) (hm : 24024 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24024 ∧ (24024 - d).Prime ∧ (24024 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24025 (hp : Nat.Prime 24025) (hm : 24025 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24025 ∧ (24025 - d).Prime ∧ (24025 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24026 (hp : Nat.Prime 24026) (hm : 24026 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24026 ∧ (24026 - d).Prime ∧ (24026 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24027 (hp : Nat.Prime 24027) (hm : 24027 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24027 ∧ (24027 - d).Prime ∧ (24027 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24028 (hp : Nat.Prime 24028) (hm : 24028 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24028 ∧ (24028 - d).Prime ∧ (24028 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24029 (hp : Nat.Prime 24029) (hm : 24029 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24029 ∧ (24029 - d).Prime ∧ (24029 + d).Prime :=
  absurd hm (by decide)
private theorem exists_24030 (hp : Nat.Prime 24030) (hm : 24030 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24030 ∧ (24030 - d).Prime ∧ (24030 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24031 (hp : Nat.Prime 24031) (hm : 24031 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24031 ∧ (24031 - d).Prime ∧ (24031 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24032 (hp : Nat.Prime 24032) (hm : 24032 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24032 ∧ (24032 - d).Prime ∧ (24032 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24033 (hp : Nat.Prime 24033) (hm : 24033 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24033 ∧ (24033 - d).Prime ∧ (24033 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24034 (hp : Nat.Prime 24034) (hm : 24034 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24034 ∧ (24034 - d).Prime ∧ (24034 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24035 (hp : Nat.Prime 24035) (hm : 24035 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24035 ∧ (24035 - d).Prime ∧ (24035 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24036 (hp : Nat.Prime 24036) (hm : 24036 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24036 ∧ (24036 - d).Prime ∧ (24036 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24037 (hp : Nat.Prime 24037) (hm : 24037 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24037 ∧ (24037 - d).Prime ∧ (24037 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24038 (hp : Nat.Prime 24038) (hm : 24038 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24038 ∧ (24038 - d).Prime ∧ (24038 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24039 (hp : Nat.Prime 24039) (hm : 24039 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24039 ∧ (24039 - d).Prime ∧ (24039 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24040 (hp : Nat.Prime 24040) (hm : 24040 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24040 ∧ (24040 - d).Prime ∧ (24040 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24041 (hp : Nat.Prime 24041) (hm : 24041 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24041 ∧ (24041 - d).Prime ∧ (24041 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24042 (hp : Nat.Prime 24042) (hm : 24042 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24042 ∧ (24042 - d).Prime ∧ (24042 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24043 (hp : Nat.Prime 24043) (hm : 24043 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24043 ∧ (24043 - d).Prime ∧ (24043 + d).Prime :=
  ⟨66, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_24044 (hp : Nat.Prime 24044) (hm : 24044 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24044 ∧ (24044 - d).Prime ∧ (24044 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24045 (hp : Nat.Prime 24045) (hm : 24045 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24045 ∧ (24045 - d).Prime ∧ (24045 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24046 (hp : Nat.Prime 24046) (hm : 24046 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24046 ∧ (24046 - d).Prime ∧ (24046 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24047 (hp : Nat.Prime 24047) (hm : 24047 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24047 ∧ (24047 - d).Prime ∧ (24047 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24048 (hp : Nat.Prime 24048) (hm : 24048 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24048 ∧ (24048 - d).Prime ∧ (24048 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24049 (hp : Nat.Prime 24049) (hm : 24049 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24049 ∧ (24049 - d).Prime ∧ (24049 + d).Prime :=
  ⟨42, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_24050 (hp : Nat.Prime 24050) (hm : 24050 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24050 ∧ (24050 - d).Prime ∧ (24050 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24051 (hp : Nat.Prime 24051) (hm : 24051 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24051 ∧ (24051 - d).Prime ∧ (24051 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24052 (hp : Nat.Prime 24052) (hm : 24052 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24052 ∧ (24052 - d).Prime ∧ (24052 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24053 (hp : Nat.Prime 24053) (hm : 24053 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24053 ∧ (24053 - d).Prime ∧ (24053 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24054 (hp : Nat.Prime 24054) (hm : 24054 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24054 ∧ (24054 - d).Prime ∧ (24054 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24055 (hp : Nat.Prime 24055) (hm : 24055 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24055 ∧ (24055 - d).Prime ∧ (24055 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24056 (hp : Nat.Prime 24056) (hm : 24056 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24056 ∧ (24056 - d).Prime ∧ (24056 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24057 (hp : Nat.Prime 24057) (hm : 24057 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24057 ∧ (24057 - d).Prime ∧ (24057 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24058 (hp : Nat.Prime 24058) (hm : 24058 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24058 ∧ (24058 - d).Prime ∧ (24058 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24059 (hp : Nat.Prime 24059) (hm : 24059 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24059 ∧ (24059 - d).Prime ∧ (24059 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24060 (hp : Nat.Prime 24060) (hm : 24060 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24060 ∧ (24060 - d).Prime ∧ (24060 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24061 (hp : Nat.Prime 24061) (hm : 24061 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24061 ∧ (24061 - d).Prime ∧ (24061 + d).Prime :=
  ⟨42, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_24062 (hp : Nat.Prime 24062) (hm : 24062 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24062 ∧ (24062 - d).Prime ∧ (24062 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24063 (hp : Nat.Prime 24063) (hm : 24063 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24063 ∧ (24063 - d).Prime ∧ (24063 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24064 (hp : Nat.Prime 24064) (hm : 24064 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24064 ∧ (24064 - d).Prime ∧ (24064 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24065 (hp : Nat.Prime 24065) (hm : 24065 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24065 ∧ (24065 - d).Prime ∧ (24065 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24066 (hp : Nat.Prime 24066) (hm : 24066 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24066 ∧ (24066 - d).Prime ∧ (24066 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24067 (hp : Nat.Prime 24067) (hm : 24067 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24067 ∧ (24067 - d).Prime ∧ (24067 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24068 (hp : Nat.Prime 24068) (hm : 24068 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24068 ∧ (24068 - d).Prime ∧ (24068 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24069 (hp : Nat.Prime 24069) (hm : 24069 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24069 ∧ (24069 - d).Prime ∧ (24069 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24070 (hp : Nat.Prime 24070) (hm : 24070 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24070 ∧ (24070 - d).Prime ∧ (24070 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24071 (hp : Nat.Prime 24071) (hm : 24071 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24071 ∧ (24071 - d).Prime ∧ (24071 + d).Prime :=
  absurd hm (by decide)
private theorem exists_24072 (hp : Nat.Prime 24072) (hm : 24072 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24072 ∧ (24072 - d).Prime ∧ (24072 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24073 (hp : Nat.Prime 24073) (hm : 24073 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24073 ∧ (24073 - d).Prime ∧ (24073 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24074 (hp : Nat.Prime 24074) (hm : 24074 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24074 ∧ (24074 - d).Prime ∧ (24074 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24075 (hp : Nat.Prime 24075) (hm : 24075 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24075 ∧ (24075 - d).Prime ∧ (24075 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24076 (hp : Nat.Prime 24076) (hm : 24076 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24076 ∧ (24076 - d).Prime ∧ (24076 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24077 (hp : Nat.Prime 24077) (hm : 24077 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24077 ∧ (24077 - d).Prime ∧ (24077 + d).Prime :=
  absurd hm (by decide)
private theorem exists_24078 (hp : Nat.Prime 24078) (hm : 24078 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24078 ∧ (24078 - d).Prime ∧ (24078 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24079 (hp : Nat.Prime 24079) (hm : 24079 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24079 ∧ (24079 - d).Prime ∧ (24079 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24080 (hp : Nat.Prime 24080) (hm : 24080 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24080 ∧ (24080 - d).Prime ∧ (24080 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24081 (hp : Nat.Prime 24081) (hm : 24081 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24081 ∧ (24081 - d).Prime ∧ (24081 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24082 (hp : Nat.Prime 24082) (hm : 24082 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24082 ∧ (24082 - d).Prime ∧ (24082 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24083 (hp : Nat.Prime 24083) (hm : 24083 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24083 ∧ (24083 - d).Prime ∧ (24083 + d).Prime :=
  absurd hm (by decide)
private theorem exists_24084 (hp : Nat.Prime 24084) (hm : 24084 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24084 ∧ (24084 - d).Prime ∧ (24084 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24085 (hp : Nat.Prime 24085) (hm : 24085 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24085 ∧ (24085 - d).Prime ∧ (24085 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24086 (hp : Nat.Prime 24086) (hm : 24086 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24086 ∧ (24086 - d).Prime ∧ (24086 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24087 (hp : Nat.Prime 24087) (hm : 24087 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24087 ∧ (24087 - d).Prime ∧ (24087 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24088 (hp : Nat.Prime 24088) (hm : 24088 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24088 ∧ (24088 - d).Prime ∧ (24088 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24089 (hp : Nat.Prime 24089) (hm : 24089 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24089 ∧ (24089 - d).Prime ∧ (24089 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24090 (hp : Nat.Prime 24090) (hm : 24090 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24090 ∧ (24090 - d).Prime ∧ (24090 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24091 (hp : Nat.Prime 24091) (hm : 24091 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24091 ∧ (24091 - d).Prime ∧ (24091 + d).Prime :=
  ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_24092 (hp : Nat.Prime 24092) (hm : 24092 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24092 ∧ (24092 - d).Prime ∧ (24092 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24093 (hp : Nat.Prime 24093) (hm : 24093 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24093 ∧ (24093 - d).Prime ∧ (24093 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24094 (hp : Nat.Prime 24094) (hm : 24094 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24094 ∧ (24094 - d).Prime ∧ (24094 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24095 (hp : Nat.Prime 24095) (hm : 24095 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24095 ∧ (24095 - d).Prime ∧ (24095 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24096 (hp : Nat.Prime 24096) (hm : 24096 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24096 ∧ (24096 - d).Prime ∧ (24096 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24097 (hp : Nat.Prime 24097) (hm : 24097 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24097 ∧ (24097 - d).Prime ∧ (24097 + d).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_24098 (hp : Nat.Prime 24098) (hm : 24098 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24098 ∧ (24098 - d).Prime ∧ (24098 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24099 (hp : Nat.Prime 24099) (hm : 24099 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24099 ∧ (24099 - d).Prime ∧ (24099 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24100 (hp : Nat.Prime 24100) (hm : 24100 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24100 ∧ (24100 - d).Prime ∧ (24100 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24101 (hp : Nat.Prime 24101) (hm : 24101 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24101 ∧ (24101 - d).Prime ∧ (24101 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24102 (hp : Nat.Prime 24102) (hm : 24102 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24102 ∧ (24102 - d).Prime ∧ (24102 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24103 (hp : Nat.Prime 24103) (hm : 24103 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24103 ∧ (24103 - d).Prime ∧ (24103 + d).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_24104 (hp : Nat.Prime 24104) (hm : 24104 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24104 ∧ (24104 - d).Prime ∧ (24104 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24105 (hp : Nat.Prime 24105) (hm : 24105 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24105 ∧ (24105 - d).Prime ∧ (24105 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24106 (hp : Nat.Prime 24106) (hm : 24106 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24106 ∧ (24106 - d).Prime ∧ (24106 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24107 (hp : Nat.Prime 24107) (hm : 24107 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24107 ∧ (24107 - d).Prime ∧ (24107 + d).Prime :=
  absurd hm (by decide)
private theorem exists_24108 (hp : Nat.Prime 24108) (hm : 24108 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24108 ∧ (24108 - d).Prime ∧ (24108 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24109 (hp : Nat.Prime 24109) (hm : 24109 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24109 ∧ (24109 - d).Prime ∧ (24109 + d).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_24110 (hp : Nat.Prime 24110) (hm : 24110 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24110 ∧ (24110 - d).Prime ∧ (24110 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24111 (hp : Nat.Prime 24111) (hm : 24111 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24111 ∧ (24111 - d).Prime ∧ (24111 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24112 (hp : Nat.Prime 24112) (hm : 24112 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24112 ∧ (24112 - d).Prime ∧ (24112 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24113 (hp : Nat.Prime 24113) (hm : 24113 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24113 ∧ (24113 - d).Prime ∧ (24113 + d).Prime :=
  absurd hm (by decide)
private theorem exists_24114 (hp : Nat.Prime 24114) (hm : 24114 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24114 ∧ (24114 - d).Prime ∧ (24114 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24115 (hp : Nat.Prime 24115) (hm : 24115 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24115 ∧ (24115 - d).Prime ∧ (24115 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24116 (hp : Nat.Prime 24116) (hm : 24116 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24116 ∧ (24116 - d).Prime ∧ (24116 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24117 (hp : Nat.Prime 24117) (hm : 24117 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24117 ∧ (24117 - d).Prime ∧ (24117 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24118 (hp : Nat.Prime 24118) (hm : 24118 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24118 ∧ (24118 - d).Prime ∧ (24118 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24119 (hp : Nat.Prime 24119) (hm : 24119 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24119 ∧ (24119 - d).Prime ∧ (24119 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24120 (hp : Nat.Prime 24120) (hm : 24120 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24120 ∧ (24120 - d).Prime ∧ (24120 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24121 (hp : Nat.Prime 24121) (hm : 24121 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24121 ∧ (24121 - d).Prime ∧ (24121 + d).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_24122 (hp : Nat.Prime 24122) (hm : 24122 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24122 ∧ (24122 - d).Prime ∧ (24122 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24123 (hp : Nat.Prime 24123) (hm : 24123 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24123 ∧ (24123 - d).Prime ∧ (24123 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24124 (hp : Nat.Prime 24124) (hm : 24124 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24124 ∧ (24124 - d).Prime ∧ (24124 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24125 (hp : Nat.Prime 24125) (hm : 24125 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24125 ∧ (24125 - d).Prime ∧ (24125 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24126 (hp : Nat.Prime 24126) (hm : 24126 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24126 ∧ (24126 - d).Prime ∧ (24126 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24127 (hp : Nat.Prime 24127) (hm : 24127 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24127 ∧ (24127 - d).Prime ∧ (24127 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24128 (hp : Nat.Prime 24128) (hm : 24128 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24128 ∧ (24128 - d).Prime ∧ (24128 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24129 (hp : Nat.Prime 24129) (hm : 24129 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24129 ∧ (24129 - d).Prime ∧ (24129 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24130 (hp : Nat.Prime 24130) (hm : 24130 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24130 ∧ (24130 - d).Prime ∧ (24130 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24131 (hp : Nat.Prime 24131) (hm : 24131 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24131 ∧ (24131 - d).Prime ∧ (24131 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24132 (hp : Nat.Prime 24132) (hm : 24132 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24132 ∧ (24132 - d).Prime ∧ (24132 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24133 (hp : Nat.Prime 24133) (hm : 24133 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24133 ∧ (24133 - d).Prime ∧ (24133 + d).Prime :=
  ⟨36, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_24134 (hp : Nat.Prime 24134) (hm : 24134 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24134 ∧ (24134 - d).Prime ∧ (24134 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24135 (hp : Nat.Prime 24135) (hm : 24135 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24135 ∧ (24135 - d).Prime ∧ (24135 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24136 (hp : Nat.Prime 24136) (hm : 24136 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24136 ∧ (24136 - d).Prime ∧ (24136 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24137 (hp : Nat.Prime 24137) (hm : 24137 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24137 ∧ (24137 - d).Prime ∧ (24137 + d).Prime :=
  absurd hm (by decide)
private theorem exists_24138 (hp : Nat.Prime 24138) (hm : 24138 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24138 ∧ (24138 - d).Prime ∧ (24138 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24139 (hp : Nat.Prime 24139) (hm : 24139 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24139 ∧ (24139 - d).Prime ∧ (24139 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24140 (hp : Nat.Prime 24140) (hm : 24140 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24140 ∧ (24140 - d).Prime ∧ (24140 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24141 (hp : Nat.Prime 24141) (hm : 24141 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24141 ∧ (24141 - d).Prime ∧ (24141 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24142 (hp : Nat.Prime 24142) (hm : 24142 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24142 ∧ (24142 - d).Prime ∧ (24142 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24143 (hp : Nat.Prime 24143) (hm : 24143 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24143 ∧ (24143 - d).Prime ∧ (24143 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24144 (hp : Nat.Prime 24144) (hm : 24144 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24144 ∧ (24144 - d).Prime ∧ (24144 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24145 (hp : Nat.Prime 24145) (hm : 24145 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24145 ∧ (24145 - d).Prime ∧ (24145 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24146 (hp : Nat.Prime 24146) (hm : 24146 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24146 ∧ (24146 - d).Prime ∧ (24146 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24147 (hp : Nat.Prime 24147) (hm : 24147 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24147 ∧ (24147 - d).Prime ∧ (24147 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24148 (hp : Nat.Prime 24148) (hm : 24148 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24148 ∧ (24148 - d).Prime ∧ (24148 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_24149 (hp : Nat.Prime 24149) (hm : 24149 % 6 = 1) : ∃ d : ℕ, 0 < d ∧ d < 24149 ∧ (24149 - d).Prime ∧ (24149 + d).Prime :=
  absurd hp (by norm_num)
private theorem exists_block_24000_24019 (q : ℕ) (hlo : 24000 ≤ q) (hhi : q ≤ 24019) (hp : q.Prime) (hm : q % 6 = 1) :
    ∃ d : ℕ, 0 < d ∧ d < q ∧ (q - d).Prime ∧ (q + d).Prime := by
  interval_cases q
  · exact exists_24000 hp hm
  · exact exists_24001 hp hm
  · exact exists_24002 hp hm
  · exact exists_24003 hp hm
  · exact exists_24004 hp hm
  · exact exists_24005 hp hm
  · exact exists_24006 hp hm
  · exact exists_24007 hp hm
  · exact exists_24008 hp hm
  · exact exists_24009 hp hm
  · exact exists_24010 hp hm
  · exact exists_24011 hp hm
  · exact exists_24012 hp hm
  · exact exists_24013 hp hm
  · exact exists_24014 hp hm
  · exact exists_24015 hp hm
  · exact exists_24016 hp hm
  · exact exists_24017 hp hm
  · exact exists_24018 hp hm
  · exact exists_24019 hp hm
private theorem exists_block_24020_24039 (q : ℕ) (hlo : 24020 ≤ q) (hhi : q ≤ 24039) (hp : q.Prime) (hm : q % 6 = 1) :
    ∃ d : ℕ, 0 < d ∧ d < q ∧ (q - d).Prime ∧ (q + d).Prime := by
  interval_cases q
  · exact exists_24020 hp hm
  · exact exists_24021 hp hm
  · exact exists_24022 hp hm
  · exact exists_24023 hp hm
  · exact exists_24024 hp hm
  · exact exists_24025 hp hm
  · exact exists_24026 hp hm
  · exact exists_24027 hp hm
  · exact exists_24028 hp hm
  · exact exists_24029 hp hm
  · exact exists_24030 hp hm
  · exact exists_24031 hp hm
  · exact exists_24032 hp hm
  · exact exists_24033 hp hm
  · exact exists_24034 hp hm
  · exact exists_24035 hp hm
  · exact exists_24036 hp hm
  · exact exists_24037 hp hm
  · exact exists_24038 hp hm
  · exact exists_24039 hp hm
private theorem exists_block_24040_24059 (q : ℕ) (hlo : 24040 ≤ q) (hhi : q ≤ 24059) (hp : q.Prime) (hm : q % 6 = 1) :
    ∃ d : ℕ, 0 < d ∧ d < q ∧ (q - d).Prime ∧ (q + d).Prime := by
  interval_cases q
  · exact exists_24040 hp hm
  · exact exists_24041 hp hm
  · exact exists_24042 hp hm
  · exact exists_24043 hp hm
  · exact exists_24044 hp hm
  · exact exists_24045 hp hm
  · exact exists_24046 hp hm
  · exact exists_24047 hp hm
  · exact exists_24048 hp hm
  · exact exists_24049 hp hm
  · exact exists_24050 hp hm
  · exact exists_24051 hp hm
  · exact exists_24052 hp hm
  · exact exists_24053 hp hm
  · exact exists_24054 hp hm
  · exact exists_24055 hp hm
  · exact exists_24056 hp hm
  · exact exists_24057 hp hm
  · exact exists_24058 hp hm
  · exact exists_24059 hp hm
private theorem exists_block_24060_24079 (q : ℕ) (hlo : 24060 ≤ q) (hhi : q ≤ 24079) (hp : q.Prime) (hm : q % 6 = 1) :
    ∃ d : ℕ, 0 < d ∧ d < q ∧ (q - d).Prime ∧ (q + d).Prime := by
  interval_cases q
  · exact exists_24060 hp hm
  · exact exists_24061 hp hm
  · exact exists_24062 hp hm
  · exact exists_24063 hp hm
  · exact exists_24064 hp hm
  · exact exists_24065 hp hm
  · exact exists_24066 hp hm
  · exact exists_24067 hp hm
  · exact exists_24068 hp hm
  · exact exists_24069 hp hm
  · exact exists_24070 hp hm
  · exact exists_24071 hp hm
  · exact exists_24072 hp hm
  · exact exists_24073 hp hm
  · exact exists_24074 hp hm
  · exact exists_24075 hp hm
  · exact exists_24076 hp hm
  · exact exists_24077 hp hm
  · exact exists_24078 hp hm
  · exact exists_24079 hp hm
private theorem exists_block_24080_24099 (q : ℕ) (hlo : 24080 ≤ q) (hhi : q ≤ 24099) (hp : q.Prime) (hm : q % 6 = 1) :
    ∃ d : ℕ, 0 < d ∧ d < q ∧ (q - d).Prime ∧ (q + d).Prime := by
  interval_cases q
  · exact exists_24080 hp hm
  · exact exists_24081 hp hm
  · exact exists_24082 hp hm
  · exact exists_24083 hp hm
  · exact exists_24084 hp hm
  · exact exists_24085 hp hm
  · exact exists_24086 hp hm
  · exact exists_24087 hp hm
  · exact exists_24088 hp hm
  · exact exists_24089 hp hm
  · exact exists_24090 hp hm
  · exact exists_24091 hp hm
  · exact exists_24092 hp hm
  · exact exists_24093 hp hm
  · exact exists_24094 hp hm
  · exact exists_24095 hp hm
  · exact exists_24096 hp hm
  · exact exists_24097 hp hm
  · exact exists_24098 hp hm
  · exact exists_24099 hp hm
private theorem exists_block_24100_24119 (q : ℕ) (hlo : 24100 ≤ q) (hhi : q ≤ 24119) (hp : q.Prime) (hm : q % 6 = 1) :
    ∃ d : ℕ, 0 < d ∧ d < q ∧ (q - d).Prime ∧ (q + d).Prime := by
  interval_cases q
  · exact exists_24100 hp hm
  · exact exists_24101 hp hm
  · exact exists_24102 hp hm
  · exact exists_24103 hp hm
  · exact exists_24104 hp hm
  · exact exists_24105 hp hm
  · exact exists_24106 hp hm
  · exact exists_24107 hp hm
  · exact exists_24108 hp hm
  · exact exists_24109 hp hm
  · exact exists_24110 hp hm
  · exact exists_24111 hp hm
  · exact exists_24112 hp hm
  · exact exists_24113 hp hm
  · exact exists_24114 hp hm
  · exact exists_24115 hp hm
  · exact exists_24116 hp hm
  · exact exists_24117 hp hm
  · exact exists_24118 hp hm
  · exact exists_24119 hp hm
private theorem exists_block_24120_24139 (q : ℕ) (hlo : 24120 ≤ q) (hhi : q ≤ 24139) (hp : q.Prime) (hm : q % 6 = 1) :
    ∃ d : ℕ, 0 < d ∧ d < q ∧ (q - d).Prime ∧ (q + d).Prime := by
  interval_cases q
  · exact exists_24120 hp hm
  · exact exists_24121 hp hm
  · exact exists_24122 hp hm
  · exact exists_24123 hp hm
  · exact exists_24124 hp hm
  · exact exists_24125 hp hm
  · exact exists_24126 hp hm
  · exact exists_24127 hp hm
  · exact exists_24128 hp hm
  · exact exists_24129 hp hm
  · exact exists_24130 hp hm
  · exact exists_24131 hp hm
  · exact exists_24132 hp hm
  · exact exists_24133 hp hm
  · exact exists_24134 hp hm
  · exact exists_24135 hp hm
  · exact exists_24136 hp hm
  · exact exists_24137 hp hm
  · exact exists_24138 hp hm
  · exact exists_24139 hp hm
private theorem exists_block_24140_24149 (q : ℕ) (hlo : 24140 ≤ q) (hhi : q ≤ 24149) (hp : q.Prime) (hm : q % 6 = 1) :
    ∃ d : ℕ, 0 < d ∧ d < q ∧ (q - d).Prime ∧ (q + d).Prime := by
  interval_cases q
  · exact exists_24140 hp hm
  · exact exists_24141 hp hm
  · exact exists_24142 hp hm
  · exact exists_24143 hp hm
  · exact exists_24144 hp hm
  · exact exists_24145 hp hm
  · exact exists_24146 hp hm
  · exact exists_24147 hp hm
  · exact exists_24148 hp hm
  · exact exists_24149 hp hm

private theorem exists_of_range (q : ℕ) (hn : 23999 < q) (hN : q ≤ 24149) (hp : q.Prime) (hm : q % 6 = 1) :
    ∃ d : ℕ, 0 < d ∧ d < q ∧ (q - d).Prime ∧ (q + d).Prime := by
  rcases Nat.lt_or_ge q 24020 with h24020 | h24020
  · exact exists_block_24000_24019 q (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h24020) hp hm
  rcases Nat.lt_or_ge q 24040 with h24040 | h24040
  · exact exists_block_24020_24039 q h24020 (Nat.lt_succ_iff.mp h24040) hp hm
  rcases Nat.lt_or_ge q 24060 with h24060 | h24060
  · exact exists_block_24040_24059 q h24040 (Nat.lt_succ_iff.mp h24060) hp hm
  rcases Nat.lt_or_ge q 24080 with h24080 | h24080
  · exact exists_block_24060_24079 q h24060 (Nat.lt_succ_iff.mp h24080) hp hm
  rcases Nat.lt_or_ge q 24100 with h24100 | h24100
  · exact exists_block_24080_24099 q h24080 (Nat.lt_succ_iff.mp h24100) hp hm
  rcases Nat.lt_or_ge q 24120 with h24120 | h24120
  · exact exists_block_24100_24119 q h24100 (Nat.lt_succ_iff.mp h24120) hp hm
  rcases Nat.lt_or_ge q 24140 with h24140 | h24140
  · exact exists_block_24120_24139 q h24120 (Nat.lt_succ_iff.mp h24140) hp hm
  exact exists_block_24140_24149 q h24140 hN hp hm

def H1 : Prop :=
  ∀ q : ℕ, 23999 < q → q ≤ 24149 → q.Prime → q % 6 = 1 → ∃ d : ℕ, 0 < d ∧ d < q ∧ (q - d).Prime ∧ (q + d).Prime

def H2 : Prop :=
  ∀ q : ℕ, 24149 < q → q.Prime → q % 6 = 1 → ∃ d : ℕ, 0 < d ∧ d < q ∧ (q - d).Prime ∧ (q + d).Prime

theorem H1_holds : H1 := by
  intro q hn hN hp hm
  exact exists_of_range q hn hN hp hm

theorem main : H1 → H2 → OMA.R_oeis_a127329_R2.H1 := by
  intro h1 h2 q hp hl hm
  rcases Nat.lt_or_ge 24149 q with h | h
  · exact h2 q h hp hm
  · exact h1 q hl h hp hm

end OMA.R_oeis_a127329_R2_H1_R1
