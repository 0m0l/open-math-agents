import OMAReductions.R_oeis_a092938_R1_H2_R1_H2_R1
import Mathlib

/-
  Explicit prime witnesses for primes q ≡ 5 (mod 6) with 24000 ≤ q ≤ 24800 of H1 of oeis-a092938.R1.H2.R1.H2.R1.
  The leftover is the same statement for 24800 < q ≤ 2000000000000000000.
-/

namespace OMA.R_oeis_a092938_R1_H2_R1_H2_R1_H1_R1

private theorem exists_24000 (hq : Nat.Prime 24000) (hm : 24000 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24000 :=
  absurd hm (by norm_num)
private theorem exists_24001 (hq : Nat.Prime 24001) (hm : 24001 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24001 :=
  absurd hm (by norm_num)
private theorem exists_24002 (hq : Nat.Prime 24002) (hm : 24002 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24002 :=
  absurd hm (by norm_num)
private theorem exists_24003 (hq : Nat.Prime 24003) (hm : 24003 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24003 :=
  absurd hm (by norm_num)
private theorem exists_24004 (hq : Nat.Prime 24004) (hm : 24004 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24004 :=
  absurd hm (by norm_num)
private theorem exists_24005 (hq : Nat.Prime 24005) (hm : 24005 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24005 :=
  absurd hq (by norm_num)
private theorem exists_24006 (hq : Nat.Prime 24006) (hm : 24006 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24006 :=
  absurd hm (by norm_num)
private theorem exists_24007 (hq : Nat.Prime 24007) (hm : 24007 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24007 :=
  absurd hm (by norm_num)
private theorem exists_24008 (hq : Nat.Prime 24008) (hm : 24008 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24008 :=
  absurd hm (by norm_num)
private theorem exists_24009 (hq : Nat.Prime 24009) (hm : 24009 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24009 :=
  absurd hm (by norm_num)
private theorem exists_24010 (hq : Nat.Prime 24010) (hm : 24010 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24010 :=
  absurd hm (by norm_num)
private theorem exists_24011 (hq : Nat.Prime 24011) (hm : 24011 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24011 :=
  absurd hq (by norm_num)
private theorem exists_24012 (hq : Nat.Prime 24012) (hm : 24012 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24012 :=
  absurd hm (by norm_num)
private theorem exists_24013 (hq : Nat.Prime 24013) (hm : 24013 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24013 :=
  absurd hm (by norm_num)
private theorem exists_24014 (hq : Nat.Prime 24014) (hm : 24014 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24014 :=
  absurd hm (by norm_num)
private theorem exists_24015 (hq : Nat.Prime 24015) (hm : 24015 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24015 :=
  absurd hm (by norm_num)
private theorem exists_24016 (hq : Nat.Prime 24016) (hm : 24016 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24016 :=
  absurd hm (by norm_num)
private theorem exists_24017 (hq : Nat.Prime 24017) (hm : 24017 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24017 :=
  absurd hq (by norm_num)
private theorem exists_24018 (hq : Nat.Prime 24018) (hm : 24018 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24018 :=
  absurd hm (by norm_num)
private theorem exists_24019 (hq : Nat.Prime 24019) (hm : 24019 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24019 :=
  absurd hm (by norm_num)
private theorem exists_24020 (hq : Nat.Prime 24020) (hm : 24020 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24020 :=
  absurd hm (by norm_num)
private theorem exists_24021 (hq : Nat.Prime 24021) (hm : 24021 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24021 :=
  absurd hm (by norm_num)
private theorem exists_24022 (hq : Nat.Prime 24022) (hm : 24022 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24022 :=
  absurd hm (by norm_num)
private theorem exists_24023 (hq : Nat.Prime 24023) (hm : 24023 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24023 :=
  ⟨17, 48029, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_24024 (hq : Nat.Prime 24024) (hm : 24024 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24024 :=
  absurd hm (by norm_num)
private theorem exists_24025 (hq : Nat.Prime 24025) (hm : 24025 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24025 :=
  absurd hm (by norm_num)
private theorem exists_24026 (hq : Nat.Prime 24026) (hm : 24026 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24026 :=
  absurd hm (by norm_num)
private theorem exists_24027 (hq : Nat.Prime 24027) (hm : 24027 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24027 :=
  absurd hm (by norm_num)
private theorem exists_24028 (hq : Nat.Prime 24028) (hm : 24028 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24028 :=
  absurd hm (by norm_num)
private theorem exists_24029 (hq : Nat.Prime 24029) (hm : 24029 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24029 :=
  ⟨29, 48029, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_24030 (hq : Nat.Prime 24030) (hm : 24030 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24030 :=
  absurd hm (by norm_num)
private theorem exists_24031 (hq : Nat.Prime 24031) (hm : 24031 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24031 :=
  absurd hm (by norm_num)
private theorem exists_24032 (hq : Nat.Prime 24032) (hm : 24032 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24032 :=
  absurd hm (by norm_num)
private theorem exists_24033 (hq : Nat.Prime 24033) (hm : 24033 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24033 :=
  absurd hm (by norm_num)
private theorem exists_24034 (hq : Nat.Prime 24034) (hm : 24034 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24034 :=
  absurd hm (by norm_num)
private theorem exists_24035 (hq : Nat.Prime 24035) (hm : 24035 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24035 :=
  absurd hq (by norm_num)
private theorem exists_24036 (hq : Nat.Prime 24036) (hm : 24036 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24036 :=
  absurd hm (by norm_num)
private theorem exists_24037 (hq : Nat.Prime 24037) (hm : 24037 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24037 :=
  absurd hm (by norm_num)
private theorem exists_24038 (hq : Nat.Prime 24038) (hm : 24038 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24038 :=
  absurd hm (by norm_num)
private theorem exists_24039 (hq : Nat.Prime 24039) (hm : 24039 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24039 :=
  absurd hm (by norm_num)
private theorem exists_24040 (hq : Nat.Prime 24040) (hm : 24040 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24040 :=
  absurd hm (by norm_num)
private theorem exists_24041 (hq : Nat.Prime 24041) (hm : 24041 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24041 :=
  absurd hq (by norm_num)
private theorem exists_24042 (hq : Nat.Prime 24042) (hm : 24042 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24042 :=
  absurd hm (by norm_num)
private theorem exists_24043 (hq : Nat.Prime 24043) (hm : 24043 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24043 :=
  absurd hm (by norm_num)
private theorem exists_24044 (hq : Nat.Prime 24044) (hm : 24044 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24044 :=
  absurd hm (by norm_num)
private theorem exists_24045 (hq : Nat.Prime 24045) (hm : 24045 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24045 :=
  absurd hm (by norm_num)
private theorem exists_24046 (hq : Nat.Prime 24046) (hm : 24046 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24046 :=
  absurd hm (by norm_num)
private theorem exists_24047 (hq : Nat.Prime 24047) (hm : 24047 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24047 :=
  absurd hq (by norm_num)
private theorem exists_24048 (hq : Nat.Prime 24048) (hm : 24048 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24048 :=
  absurd hm (by norm_num)
private theorem exists_24049 (hq : Nat.Prime 24049) (hm : 24049 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24049 :=
  absurd hm (by norm_num)
private theorem exists_24050 (hq : Nat.Prime 24050) (hm : 24050 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24050 :=
  absurd hm (by norm_num)
private theorem exists_24051 (hq : Nat.Prime 24051) (hm : 24051 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24051 :=
  absurd hm (by norm_num)
private theorem exists_24052 (hq : Nat.Prime 24052) (hm : 24052 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24052 :=
  absurd hm (by norm_num)
private theorem exists_24053 (hq : Nat.Prime 24053) (hm : 24053 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24053 :=
  absurd hq (by norm_num)
private theorem exists_24054 (hq : Nat.Prime 24054) (hm : 24054 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24054 :=
  absurd hm (by norm_num)
private theorem exists_24055 (hq : Nat.Prime 24055) (hm : 24055 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24055 :=
  absurd hm (by norm_num)
private theorem exists_24056 (hq : Nat.Prime 24056) (hm : 24056 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24056 :=
  absurd hm (by norm_num)
private theorem exists_24057 (hq : Nat.Prime 24057) (hm : 24057 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24057 :=
  absurd hm (by norm_num)
private theorem exists_24058 (hq : Nat.Prime 24058) (hm : 24058 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24058 :=
  absurd hm (by norm_num)
private theorem exists_24059 (hq : Nat.Prime 24059) (hm : 24059 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24059 :=
  absurd hq (by norm_num)
private theorem exists_24060 (hq : Nat.Prime 24060) (hm : 24060 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24060 :=
  absurd hm (by norm_num)
private theorem exists_24061 (hq : Nat.Prime 24061) (hm : 24061 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24061 :=
  absurd hm (by norm_num)
private theorem exists_24062 (hq : Nat.Prime 24062) (hm : 24062 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24062 :=
  absurd hm (by norm_num)
private theorem exists_24063 (hq : Nat.Prime 24063) (hm : 24063 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24063 :=
  absurd hm (by norm_num)
private theorem exists_24064 (hq : Nat.Prime 24064) (hm : 24064 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24064 :=
  absurd hm (by norm_num)
private theorem exists_24065 (hq : Nat.Prime 24065) (hm : 24065 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24065 :=
  absurd hq (by norm_num)
private theorem exists_24066 (hq : Nat.Prime 24066) (hm : 24066 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24066 :=
  absurd hm (by norm_num)
private theorem exists_24067 (hq : Nat.Prime 24067) (hm : 24067 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24067 :=
  absurd hm (by norm_num)
private theorem exists_24068 (hq : Nat.Prime 24068) (hm : 24068 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24068 :=
  absurd hm (by norm_num)
private theorem exists_24069 (hq : Nat.Prime 24069) (hm : 24069 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24069 :=
  absurd hm (by norm_num)
private theorem exists_24070 (hq : Nat.Prime 24070) (hm : 24070 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24070 :=
  absurd hm (by norm_num)
private theorem exists_24071 (hq : Nat.Prime 24071) (hm : 24071 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24071 :=
  ⟨11, 48131, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_24072 (hq : Nat.Prime 24072) (hm : 24072 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24072 :=
  absurd hm (by norm_num)
private theorem exists_24073 (hq : Nat.Prime 24073) (hm : 24073 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24073 :=
  absurd hm (by norm_num)
private theorem exists_24074 (hq : Nat.Prime 24074) (hm : 24074 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24074 :=
  absurd hm (by norm_num)
private theorem exists_24075 (hq : Nat.Prime 24075) (hm : 24075 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24075 :=
  absurd hm (by norm_num)
private theorem exists_24076 (hq : Nat.Prime 24076) (hm : 24076 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24076 :=
  absurd hm (by norm_num)
private theorem exists_24077 (hq : Nat.Prime 24077) (hm : 24077 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24077 :=
  ⟨23, 48131, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_24078 (hq : Nat.Prime 24078) (hm : 24078 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24078 :=
  absurd hm (by norm_num)
private theorem exists_24079 (hq : Nat.Prime 24079) (hm : 24079 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24079 :=
  absurd hm (by norm_num)
private theorem exists_24080 (hq : Nat.Prime 24080) (hm : 24080 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24080 :=
  absurd hm (by norm_num)
private theorem exists_24081 (hq : Nat.Prime 24081) (hm : 24081 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24081 :=
  absurd hm (by norm_num)
private theorem exists_24082 (hq : Nat.Prime 24082) (hm : 24082 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24082 :=
  absurd hm (by norm_num)
private theorem exists_24083 (hq : Nat.Prime 24083) (hm : 24083 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24083 :=
  ⟨3, 48163, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_24084 (hq : Nat.Prime 24084) (hm : 24084 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24084 :=
  absurd hm (by norm_num)
private theorem exists_24085 (hq : Nat.Prime 24085) (hm : 24085 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24085 :=
  absurd hm (by norm_num)
private theorem exists_24086 (hq : Nat.Prime 24086) (hm : 24086 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24086 :=
  absurd hm (by norm_num)
private theorem exists_24087 (hq : Nat.Prime 24087) (hm : 24087 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24087 :=
  absurd hm (by norm_num)
private theorem exists_24088 (hq : Nat.Prime 24088) (hm : 24088 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24088 :=
  absurd hm (by norm_num)
private theorem exists_24089 (hq : Nat.Prime 24089) (hm : 24089 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24089 :=
  absurd hq (by norm_num)
private theorem exists_24090 (hq : Nat.Prime 24090) (hm : 24090 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24090 :=
  absurd hm (by norm_num)
private theorem exists_24091 (hq : Nat.Prime 24091) (hm : 24091 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24091 :=
  absurd hm (by norm_num)
private theorem exists_24092 (hq : Nat.Prime 24092) (hm : 24092 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24092 :=
  absurd hm (by norm_num)
private theorem exists_24093 (hq : Nat.Prime 24093) (hm : 24093 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24093 :=
  absurd hm (by norm_num)
private theorem exists_24094 (hq : Nat.Prime 24094) (hm : 24094 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24094 :=
  absurd hm (by norm_num)
private theorem exists_24095 (hq : Nat.Prime 24095) (hm : 24095 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24095 :=
  absurd hq (by norm_num)
private theorem exists_24096 (hq : Nat.Prime 24096) (hm : 24096 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24096 :=
  absurd hm (by norm_num)
private theorem exists_24097 (hq : Nat.Prime 24097) (hm : 24097 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24097 :=
  absurd hm (by norm_num)
private theorem exists_24098 (hq : Nat.Prime 24098) (hm : 24098 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24098 :=
  absurd hm (by norm_num)
private theorem exists_24099 (hq : Nat.Prime 24099) (hm : 24099 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24099 :=
  absurd hm (by norm_num)
private theorem exists_24100 (hq : Nat.Prime 24100) (hm : 24100 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24100 :=
  absurd hm (by norm_num)
private theorem exists_24101 (hq : Nat.Prime 24101) (hm : 24101 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24101 :=
  absurd hq (by norm_num)
private theorem exists_24102 (hq : Nat.Prime 24102) (hm : 24102 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24102 :=
  absurd hm (by norm_num)
private theorem exists_24103 (hq : Nat.Prime 24103) (hm : 24103 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24103 :=
  absurd hm (by norm_num)
private theorem exists_24104 (hq : Nat.Prime 24104) (hm : 24104 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24104 :=
  absurd hm (by norm_num)
private theorem exists_24105 (hq : Nat.Prime 24105) (hm : 24105 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24105 :=
  absurd hm (by norm_num)
private theorem exists_24106 (hq : Nat.Prime 24106) (hm : 24106 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24106 :=
  absurd hm (by norm_num)
private theorem exists_24107 (hq : Nat.Prime 24107) (hm : 24107 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24107 :=
  ⟨17, 48197, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_24108 (hq : Nat.Prime 24108) (hm : 24108 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24108 :=
  absurd hm (by norm_num)
private theorem exists_24109 (hq : Nat.Prime 24109) (hm : 24109 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24109 :=
  absurd hm (by norm_num)
private theorem exists_24110 (hq : Nat.Prime 24110) (hm : 24110 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24110 :=
  absurd hm (by norm_num)
private theorem exists_24111 (hq : Nat.Prime 24111) (hm : 24111 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24111 :=
  absurd hm (by norm_num)
private theorem exists_24112 (hq : Nat.Prime 24112) (hm : 24112 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24112 :=
  absurd hm (by norm_num)
private theorem exists_24113 (hq : Nat.Prime 24113) (hm : 24113 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24113 :=
  ⟨5, 48221, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_24114 (hq : Nat.Prime 24114) (hm : 24114 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24114 :=
  absurd hm (by norm_num)
private theorem exists_24115 (hq : Nat.Prime 24115) (hm : 24115 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24115 :=
  absurd hm (by norm_num)
private theorem exists_24116 (hq : Nat.Prime 24116) (hm : 24116 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24116 :=
  absurd hm (by norm_num)
private theorem exists_24117 (hq : Nat.Prime 24117) (hm : 24117 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24117 :=
  absurd hm (by norm_num)
private theorem exists_24118 (hq : Nat.Prime 24118) (hm : 24118 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24118 :=
  absurd hm (by norm_num)
private theorem exists_24119 (hq : Nat.Prime 24119) (hm : 24119 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24119 :=
  absurd hq (by norm_num)
private theorem exists_24120 (hq : Nat.Prime 24120) (hm : 24120 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24120 :=
  absurd hm (by norm_num)
private theorem exists_24121 (hq : Nat.Prime 24121) (hm : 24121 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24121 :=
  absurd hm (by norm_num)
private theorem exists_24122 (hq : Nat.Prime 24122) (hm : 24122 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24122 :=
  absurd hm (by norm_num)
private theorem exists_24123 (hq : Nat.Prime 24123) (hm : 24123 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24123 :=
  absurd hm (by norm_num)
private theorem exists_24124 (hq : Nat.Prime 24124) (hm : 24124 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24124 :=
  absurd hm (by norm_num)
private theorem exists_24125 (hq : Nat.Prime 24125) (hm : 24125 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24125 :=
  absurd hq (by norm_num)
private theorem exists_24126 (hq : Nat.Prime 24126) (hm : 24126 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24126 :=
  absurd hm (by norm_num)
private theorem exists_24127 (hq : Nat.Prime 24127) (hm : 24127 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24127 :=
  absurd hm (by norm_num)
private theorem exists_24128 (hq : Nat.Prime 24128) (hm : 24128 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24128 :=
  absurd hm (by norm_num)
private theorem exists_24129 (hq : Nat.Prime 24129) (hm : 24129 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24129 :=
  absurd hm (by norm_num)
private theorem exists_24130 (hq : Nat.Prime 24130) (hm : 24130 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24130 :=
  absurd hm (by norm_num)
private theorem exists_24131 (hq : Nat.Prime 24131) (hm : 24131 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24131 :=
  absurd hq (by norm_num)
private theorem exists_24132 (hq : Nat.Prime 24132) (hm : 24132 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24132 :=
  absurd hm (by norm_num)
private theorem exists_24133 (hq : Nat.Prime 24133) (hm : 24133 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24133 :=
  absurd hm (by norm_num)
private theorem exists_24134 (hq : Nat.Prime 24134) (hm : 24134 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24134 :=
  absurd hm (by norm_num)
private theorem exists_24135 (hq : Nat.Prime 24135) (hm : 24135 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24135 :=
  absurd hm (by norm_num)
private theorem exists_24136 (hq : Nat.Prime 24136) (hm : 24136 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24136 :=
  absurd hm (by norm_num)
private theorem exists_24137 (hq : Nat.Prime 24137) (hm : 24137 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24137 :=
  ⟨3, 48271, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_24138 (hq : Nat.Prime 24138) (hm : 24138 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24138 :=
  absurd hm (by norm_num)
private theorem exists_24139 (hq : Nat.Prime 24139) (hm : 24139 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24139 :=
  absurd hm (by norm_num)
private theorem exists_24140 (hq : Nat.Prime 24140) (hm : 24140 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24140 :=
  absurd hm (by norm_num)
private theorem exists_24141 (hq : Nat.Prime 24141) (hm : 24141 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24141 :=
  absurd hm (by norm_num)
private theorem exists_24142 (hq : Nat.Prime 24142) (hm : 24142 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24142 :=
  absurd hm (by norm_num)
private theorem exists_24143 (hq : Nat.Prime 24143) (hm : 24143 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24143 :=
  absurd hq (by norm_num)
private theorem exists_24144 (hq : Nat.Prime 24144) (hm : 24144 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24144 :=
  absurd hm (by norm_num)
private theorem exists_24145 (hq : Nat.Prime 24145) (hm : 24145 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24145 :=
  absurd hm (by norm_num)
private theorem exists_24146 (hq : Nat.Prime 24146) (hm : 24146 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24146 :=
  absurd hm (by norm_num)
private theorem exists_24147 (hq : Nat.Prime 24147) (hm : 24147 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24147 :=
  absurd hm (by norm_num)
private theorem exists_24148 (hq : Nat.Prime 24148) (hm : 24148 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24148 :=
  absurd hm (by norm_num)
private theorem exists_24149 (hq : Nat.Prime 24149) (hm : 24149 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24149 :=
  absurd hq (by norm_num)
private theorem exists_24150 (hq : Nat.Prime 24150) (hm : 24150 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24150 :=
  absurd hm (by norm_num)
private theorem exists_24151 (hq : Nat.Prime 24151) (hm : 24151 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24151 :=
  absurd hm (by norm_num)
private theorem exists_24152 (hq : Nat.Prime 24152) (hm : 24152 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24152 :=
  absurd hm (by norm_num)
private theorem exists_24153 (hq : Nat.Prime 24153) (hm : 24153 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24153 :=
  absurd hm (by norm_num)
private theorem exists_24154 (hq : Nat.Prime 24154) (hm : 24154 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24154 :=
  absurd hm (by norm_num)
private theorem exists_24155 (hq : Nat.Prime 24155) (hm : 24155 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24155 :=
  absurd hq (by norm_num)
private theorem exists_24156 (hq : Nat.Prime 24156) (hm : 24156 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24156 :=
  absurd hm (by norm_num)
private theorem exists_24157 (hq : Nat.Prime 24157) (hm : 24157 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24157 :=
  absurd hm (by norm_num)
private theorem exists_24158 (hq : Nat.Prime 24158) (hm : 24158 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24158 :=
  absurd hm (by norm_num)
private theorem exists_24159 (hq : Nat.Prime 24159) (hm : 24159 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24159 :=
  absurd hm (by norm_num)
private theorem exists_24160 (hq : Nat.Prime 24160) (hm : 24160 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24160 :=
  absurd hm (by norm_num)
private theorem exists_24161 (hq : Nat.Prime 24161) (hm : 24161 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24161 :=
  absurd hq (by norm_num)
private theorem exists_24162 (hq : Nat.Prime 24162) (hm : 24162 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24162 :=
  absurd hm (by norm_num)
private theorem exists_24163 (hq : Nat.Prime 24163) (hm : 24163 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24163 :=
  absurd hm (by norm_num)
private theorem exists_24164 (hq : Nat.Prime 24164) (hm : 24164 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24164 :=
  absurd hm (by norm_num)
private theorem exists_24165 (hq : Nat.Prime 24165) (hm : 24165 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24165 :=
  absurd hm (by norm_num)
private theorem exists_24166 (hq : Nat.Prime 24166) (hm : 24166 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24166 :=
  absurd hm (by norm_num)
private theorem exists_24167 (hq : Nat.Prime 24167) (hm : 24167 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24167 :=
  absurd hq (by norm_num)
private theorem exists_24168 (hq : Nat.Prime 24168) (hm : 24168 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24168 :=
  absurd hm (by norm_num)
private theorem exists_24169 (hq : Nat.Prime 24169) (hm : 24169 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24169 :=
  absurd hm (by norm_num)
private theorem exists_24170 (hq : Nat.Prime 24170) (hm : 24170 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24170 :=
  absurd hm (by norm_num)
private theorem exists_24171 (hq : Nat.Prime 24171) (hm : 24171 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24171 :=
  absurd hm (by norm_num)
private theorem exists_24172 (hq : Nat.Prime 24172) (hm : 24172 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24172 :=
  absurd hm (by norm_num)
private theorem exists_24173 (hq : Nat.Prime 24173) (hm : 24173 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24173 :=
  absurd hq (by norm_num)
private theorem exists_24174 (hq : Nat.Prime 24174) (hm : 24174 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24174 :=
  absurd hm (by norm_num)
private theorem exists_24175 (hq : Nat.Prime 24175) (hm : 24175 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24175 :=
  absurd hm (by norm_num)
private theorem exists_24176 (hq : Nat.Prime 24176) (hm : 24176 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24176 :=
  absurd hm (by norm_num)
private theorem exists_24177 (hq : Nat.Prime 24177) (hm : 24177 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24177 :=
  absurd hm (by norm_num)
private theorem exists_24178 (hq : Nat.Prime 24178) (hm : 24178 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24178 :=
  absurd hm (by norm_num)
private theorem exists_24179 (hq : Nat.Prime 24179) (hm : 24179 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24179 :=
  ⟨5, 48353, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_24180 (hq : Nat.Prime 24180) (hm : 24180 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24180 :=
  absurd hm (by norm_num)
private theorem exists_24181 (hq : Nat.Prime 24181) (hm : 24181 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24181 :=
  absurd hm (by norm_num)
private theorem exists_24182 (hq : Nat.Prime 24182) (hm : 24182 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24182 :=
  absurd hm (by norm_num)
private theorem exists_24183 (hq : Nat.Prime 24183) (hm : 24183 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24183 :=
  absurd hm (by norm_num)
private theorem exists_24184 (hq : Nat.Prime 24184) (hm : 24184 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24184 :=
  absurd hm (by norm_num)
private theorem exists_24185 (hq : Nat.Prime 24185) (hm : 24185 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24185 :=
  absurd hq (by norm_num)
private theorem exists_24186 (hq : Nat.Prime 24186) (hm : 24186 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24186 :=
  absurd hm (by norm_num)
private theorem exists_24187 (hq : Nat.Prime 24187) (hm : 24187 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24187 :=
  absurd hm (by norm_num)
private theorem exists_24188 (hq : Nat.Prime 24188) (hm : 24188 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24188 :=
  absurd hm (by norm_num)
private theorem exists_24189 (hq : Nat.Prime 24189) (hm : 24189 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24189 :=
  absurd hm (by norm_num)
private theorem exists_24190 (hq : Nat.Prime 24190) (hm : 24190 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24190 :=
  absurd hm (by norm_num)
private theorem exists_24191 (hq : Nat.Prime 24191) (hm : 24191 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24191 :=
  absurd hq (by norm_num)
private theorem exists_24192 (hq : Nat.Prime 24192) (hm : 24192 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24192 :=
  absurd hm (by norm_num)
private theorem exists_24193 (hq : Nat.Prime 24193) (hm : 24193 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24193 :=
  absurd hm (by norm_num)
private theorem exists_24194 (hq : Nat.Prime 24194) (hm : 24194 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24194 :=
  absurd hm (by norm_num)
private theorem exists_24195 (hq : Nat.Prime 24195) (hm : 24195 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24195 :=
  absurd hm (by norm_num)
private theorem exists_24196 (hq : Nat.Prime 24196) (hm : 24196 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24196 :=
  absurd hm (by norm_num)
private theorem exists_24197 (hq : Nat.Prime 24197) (hm : 24197 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24197 :=
  ⟨11, 48383, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_24198 (hq : Nat.Prime 24198) (hm : 24198 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24198 :=
  absurd hm (by norm_num)
private theorem exists_24199 (hq : Nat.Prime 24199) (hm : 24199 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24199 :=
  absurd hm (by norm_num)
private theorem exists_24200 (hq : Nat.Prime 24200) (hm : 24200 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24200 :=
  absurd hm (by norm_num)
private theorem exists_24201 (hq : Nat.Prime 24201) (hm : 24201 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24201 :=
  absurd hm (by norm_num)
private theorem exists_24202 (hq : Nat.Prime 24202) (hm : 24202 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24202 :=
  absurd hm (by norm_num)
private theorem exists_24203 (hq : Nat.Prime 24203) (hm : 24203 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24203 :=
  ⟨23, 48383, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_24204 (hq : Nat.Prime 24204) (hm : 24204 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24204 :=
  absurd hm (by norm_num)
private theorem exists_24205 (hq : Nat.Prime 24205) (hm : 24205 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24205 :=
  absurd hm (by norm_num)
private theorem exists_24206 (hq : Nat.Prime 24206) (hm : 24206 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24206 :=
  absurd hm (by norm_num)
private theorem exists_24207 (hq : Nat.Prime 24207) (hm : 24207 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24207 :=
  absurd hm (by norm_num)
private theorem exists_24208 (hq : Nat.Prime 24208) (hm : 24208 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24208 :=
  absurd hm (by norm_num)
private theorem exists_24209 (hq : Nat.Prime 24209) (hm : 24209 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24209 :=
  absurd hq (by norm_num)
private theorem exists_24210 (hq : Nat.Prime 24210) (hm : 24210 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24210 :=
  absurd hm (by norm_num)
private theorem exists_24211 (hq : Nat.Prime 24211) (hm : 24211 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24211 :=
  absurd hm (by norm_num)
private theorem exists_24212 (hq : Nat.Prime 24212) (hm : 24212 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24212 :=
  absurd hm (by norm_num)
private theorem exists_24213 (hq : Nat.Prime 24213) (hm : 24213 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24213 :=
  absurd hm (by norm_num)
private theorem exists_24214 (hq : Nat.Prime 24214) (hm : 24214 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24214 :=
  absurd hm (by norm_num)
private theorem exists_24215 (hq : Nat.Prime 24215) (hm : 24215 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24215 :=
  absurd hq (by norm_num)
private theorem exists_24216 (hq : Nat.Prime 24216) (hm : 24216 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24216 :=
  absurd hm (by norm_num)
private theorem exists_24217 (hq : Nat.Prime 24217) (hm : 24217 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24217 :=
  absurd hm (by norm_num)
private theorem exists_24218 (hq : Nat.Prime 24218) (hm : 24218 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24218 :=
  absurd hm (by norm_num)
private theorem exists_24219 (hq : Nat.Prime 24219) (hm : 24219 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24219 :=
  absurd hm (by norm_num)
private theorem exists_24220 (hq : Nat.Prime 24220) (hm : 24220 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24220 :=
  absurd hm (by norm_num)
private theorem exists_24221 (hq : Nat.Prime 24221) (hm : 24221 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24221 :=
  absurd hq (by norm_num)
private theorem exists_24222 (hq : Nat.Prime 24222) (hm : 24222 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24222 :=
  absurd hm (by norm_num)
private theorem exists_24223 (hq : Nat.Prime 24223) (hm : 24223 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24223 :=
  absurd hm (by norm_num)
private theorem exists_24224 (hq : Nat.Prime 24224) (hm : 24224 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24224 :=
  absurd hm (by norm_num)
private theorem exists_24225 (hq : Nat.Prime 24225) (hm : 24225 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24225 :=
  absurd hm (by norm_num)
private theorem exists_24226 (hq : Nat.Prime 24226) (hm : 24226 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24226 :=
  absurd hm (by norm_num)
private theorem exists_24227 (hq : Nat.Prime 24227) (hm : 24227 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24227 :=
  absurd hq (by norm_num)
private theorem exists_24228 (hq : Nat.Prime 24228) (hm : 24228 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24228 :=
  absurd hm (by norm_num)
private theorem exists_24229 (hq : Nat.Prime 24229) (hm : 24229 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24229 :=
  absurd hm (by norm_num)
private theorem exists_24230 (hq : Nat.Prime 24230) (hm : 24230 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24230 :=
  absurd hm (by norm_num)
private theorem exists_24231 (hq : Nat.Prime 24231) (hm : 24231 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24231 :=
  absurd hm (by norm_num)
private theorem exists_24232 (hq : Nat.Prime 24232) (hm : 24232 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24232 :=
  absurd hm (by norm_num)
private theorem exists_24233 (hq : Nat.Prime 24233) (hm : 24233 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24233 :=
  absurd hq (by norm_num)
private theorem exists_24234 (hq : Nat.Prime 24234) (hm : 24234 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24234 :=
  absurd hm (by norm_num)
private theorem exists_24235 (hq : Nat.Prime 24235) (hm : 24235 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24235 :=
  absurd hm (by norm_num)
private theorem exists_24236 (hq : Nat.Prime 24236) (hm : 24236 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24236 :=
  absurd hm (by norm_num)
private theorem exists_24237 (hq : Nat.Prime 24237) (hm : 24237 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24237 :=
  absurd hm (by norm_num)
private theorem exists_24238 (hq : Nat.Prime 24238) (hm : 24238 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24238 :=
  absurd hm (by norm_num)
private theorem exists_24239 (hq : Nat.Prime 24239) (hm : 24239 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24239 :=
  ⟨5, 48473, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_24240 (hq : Nat.Prime 24240) (hm : 24240 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24240 :=
  absurd hm (by norm_num)
private theorem exists_24241 (hq : Nat.Prime 24241) (hm : 24241 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24241 :=
  absurd hm (by norm_num)
private theorem exists_24242 (hq : Nat.Prime 24242) (hm : 24242 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24242 :=
  absurd hm (by norm_num)
private theorem exists_24243 (hq : Nat.Prime 24243) (hm : 24243 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24243 :=
  absurd hm (by norm_num)
private theorem exists_24244 (hq : Nat.Prime 24244) (hm : 24244 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24244 :=
  absurd hm (by norm_num)
private theorem exists_24245 (hq : Nat.Prime 24245) (hm : 24245 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24245 :=
  absurd hq (by norm_num)
private theorem exists_24246 (hq : Nat.Prime 24246) (hm : 24246 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24246 :=
  absurd hm (by norm_num)
private theorem exists_24247 (hq : Nat.Prime 24247) (hm : 24247 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24247 :=
  absurd hm (by norm_num)
private theorem exists_24248 (hq : Nat.Prime 24248) (hm : 24248 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24248 :=
  absurd hm (by norm_num)
private theorem exists_24249 (hq : Nat.Prime 24249) (hm : 24249 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24249 :=
  absurd hm (by norm_num)
private theorem exists_24250 (hq : Nat.Prime 24250) (hm : 24250 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24250 :=
  absurd hm (by norm_num)
private theorem exists_24251 (hq : Nat.Prime 24251) (hm : 24251 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24251 :=
  ⟨5, 48497, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_24252 (hq : Nat.Prime 24252) (hm : 24252 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24252 :=
  absurd hm (by norm_num)
private theorem exists_24253 (hq : Nat.Prime 24253) (hm : 24253 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24253 :=
  absurd hm (by norm_num)
private theorem exists_24254 (hq : Nat.Prime 24254) (hm : 24254 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24254 :=
  absurd hm (by norm_num)
private theorem exists_24255 (hq : Nat.Prime 24255) (hm : 24255 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24255 :=
  absurd hm (by norm_num)
private theorem exists_24256 (hq : Nat.Prime 24256) (hm : 24256 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24256 :=
  absurd hm (by norm_num)
private theorem exists_24257 (hq : Nat.Prime 24257) (hm : 24257 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24257 :=
  absurd hq (by norm_num)
private theorem exists_24258 (hq : Nat.Prime 24258) (hm : 24258 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24258 :=
  absurd hm (by norm_num)
private theorem exists_24259 (hq : Nat.Prime 24259) (hm : 24259 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24259 :=
  absurd hm (by norm_num)
private theorem exists_24260 (hq : Nat.Prime 24260) (hm : 24260 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24260 :=
  absurd hm (by norm_num)
private theorem exists_24261 (hq : Nat.Prime 24261) (hm : 24261 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24261 :=
  absurd hm (by norm_num)
private theorem exists_24262 (hq : Nat.Prime 24262) (hm : 24262 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24262 :=
  absurd hm (by norm_num)
private theorem exists_24263 (hq : Nat.Prime 24263) (hm : 24263 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24263 :=
  absurd hq (by norm_num)
private theorem exists_24264 (hq : Nat.Prime 24264) (hm : 24264 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24264 :=
  absurd hm (by norm_num)
private theorem exists_24265 (hq : Nat.Prime 24265) (hm : 24265 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24265 :=
  absurd hm (by norm_num)
private theorem exists_24266 (hq : Nat.Prime 24266) (hm : 24266 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24266 :=
  absurd hm (by norm_num)
private theorem exists_24267 (hq : Nat.Prime 24267) (hm : 24267 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24267 :=
  absurd hm (by norm_num)
private theorem exists_24268 (hq : Nat.Prime 24268) (hm : 24268 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24268 :=
  absurd hm (by norm_num)
private theorem exists_24269 (hq : Nat.Prime 24269) (hm : 24269 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24269 :=
  absurd hq (by norm_num)
private theorem exists_24270 (hq : Nat.Prime 24270) (hm : 24270 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24270 :=
  absurd hm (by norm_num)
private theorem exists_24271 (hq : Nat.Prime 24271) (hm : 24271 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24271 :=
  absurd hm (by norm_num)
private theorem exists_24272 (hq : Nat.Prime 24272) (hm : 24272 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24272 :=
  absurd hm (by norm_num)
private theorem exists_24273 (hq : Nat.Prime 24273) (hm : 24273 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24273 :=
  absurd hm (by norm_num)
private theorem exists_24274 (hq : Nat.Prime 24274) (hm : 24274 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24274 :=
  absurd hm (by norm_num)
private theorem exists_24275 (hq : Nat.Prime 24275) (hm : 24275 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24275 :=
  absurd hq (by norm_num)
private theorem exists_24276 (hq : Nat.Prime 24276) (hm : 24276 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24276 :=
  absurd hm (by norm_num)
private theorem exists_24277 (hq : Nat.Prime 24277) (hm : 24277 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24277 :=
  absurd hm (by norm_num)
private theorem exists_24278 (hq : Nat.Prime 24278) (hm : 24278 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24278 :=
  absurd hm (by norm_num)
private theorem exists_24279 (hq : Nat.Prime 24279) (hm : 24279 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24279 :=
  absurd hm (by norm_num)
private theorem exists_24280 (hq : Nat.Prime 24280) (hm : 24280 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24280 :=
  absurd hm (by norm_num)
private theorem exists_24281 (hq : Nat.Prime 24281) (hm : 24281 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24281 :=
  ⟨23, 48539, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_24282 (hq : Nat.Prime 24282) (hm : 24282 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24282 :=
  absurd hm (by norm_num)
private theorem exists_24283 (hq : Nat.Prime 24283) (hm : 24283 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24283 :=
  absurd hm (by norm_num)
private theorem exists_24284 (hq : Nat.Prime 24284) (hm : 24284 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24284 :=
  absurd hm (by norm_num)
private theorem exists_24285 (hq : Nat.Prime 24285) (hm : 24285 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24285 :=
  absurd hm (by norm_num)
private theorem exists_24286 (hq : Nat.Prime 24286) (hm : 24286 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24286 :=
  absurd hm (by norm_num)
private theorem exists_24287 (hq : Nat.Prime 24287) (hm : 24287 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24287 :=
  absurd hq (by norm_num)
private theorem exists_24288 (hq : Nat.Prime 24288) (hm : 24288 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24288 :=
  absurd hm (by norm_num)
private theorem exists_24289 (hq : Nat.Prime 24289) (hm : 24289 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24289 :=
  absurd hm (by norm_num)
private theorem exists_24290 (hq : Nat.Prime 24290) (hm : 24290 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24290 :=
  absurd hm (by norm_num)
private theorem exists_24291 (hq : Nat.Prime 24291) (hm : 24291 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24291 :=
  absurd hm (by norm_num)
private theorem exists_24292 (hq : Nat.Prime 24292) (hm : 24292 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24292 :=
  absurd hm (by norm_num)
private theorem exists_24293 (hq : Nat.Prime 24293) (hm : 24293 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24293 :=
  absurd hq (by norm_num)
private theorem exists_24294 (hq : Nat.Prime 24294) (hm : 24294 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24294 :=
  absurd hm (by norm_num)
private theorem exists_24295 (hq : Nat.Prime 24295) (hm : 24295 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24295 :=
  absurd hm (by norm_num)
private theorem exists_24296 (hq : Nat.Prime 24296) (hm : 24296 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24296 :=
  absurd hm (by norm_num)
private theorem exists_24297 (hq : Nat.Prime 24297) (hm : 24297 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24297 :=
  absurd hm (by norm_num)
private theorem exists_24298 (hq : Nat.Prime 24298) (hm : 24298 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24298 :=
  absurd hm (by norm_num)
private theorem exists_24299 (hq : Nat.Prime 24299) (hm : 24299 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24299 :=
  absurd hq (by norm_num)
private theorem exists_24300 (hq : Nat.Prime 24300) (hm : 24300 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24300 :=
  absurd hm (by norm_num)
private theorem exists_24301 (hq : Nat.Prime 24301) (hm : 24301 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24301 :=
  absurd hm (by norm_num)
private theorem exists_24302 (hq : Nat.Prime 24302) (hm : 24302 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24302 :=
  absurd hm (by norm_num)
private theorem exists_24303 (hq : Nat.Prime 24303) (hm : 24303 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24303 :=
  absurd hm (by norm_num)
private theorem exists_24304 (hq : Nat.Prime 24304) (hm : 24304 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24304 :=
  absurd hm (by norm_num)
private theorem exists_24305 (hq : Nat.Prime 24305) (hm : 24305 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24305 :=
  absurd hq (by norm_num)
private theorem exists_24306 (hq : Nat.Prime 24306) (hm : 24306 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24306 :=
  absurd hm (by norm_num)
private theorem exists_24307 (hq : Nat.Prime 24307) (hm : 24307 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24307 :=
  absurd hm (by norm_num)
private theorem exists_24308 (hq : Nat.Prime 24308) (hm : 24308 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24308 :=
  absurd hm (by norm_num)
private theorem exists_24309 (hq : Nat.Prime 24309) (hm : 24309 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24309 :=
  absurd hm (by norm_num)
private theorem exists_24310 (hq : Nat.Prime 24310) (hm : 24310 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24310 :=
  absurd hm (by norm_num)
private theorem exists_24311 (hq : Nat.Prime 24311) (hm : 24311 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24311 :=
  absurd hq (by norm_num)
private theorem exists_24312 (hq : Nat.Prime 24312) (hm : 24312 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24312 :=
  absurd hm (by norm_num)
private theorem exists_24313 (hq : Nat.Prime 24313) (hm : 24313 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24313 :=
  absurd hm (by norm_num)
private theorem exists_24314 (hq : Nat.Prime 24314) (hm : 24314 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24314 :=
  absurd hm (by norm_num)
private theorem exists_24315 (hq : Nat.Prime 24315) (hm : 24315 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24315 :=
  absurd hm (by norm_num)
private theorem exists_24316 (hq : Nat.Prime 24316) (hm : 24316 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24316 :=
  absurd hm (by norm_num)
private theorem exists_24317 (hq : Nat.Prime 24317) (hm : 24317 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24317 :=
  ⟨11, 48623, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_24318 (hq : Nat.Prime 24318) (hm : 24318 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24318 :=
  absurd hm (by norm_num)
private theorem exists_24319 (hq : Nat.Prime 24319) (hm : 24319 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24319 :=
  absurd hm (by norm_num)
private theorem exists_24320 (hq : Nat.Prime 24320) (hm : 24320 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24320 :=
  absurd hm (by norm_num)
private theorem exists_24321 (hq : Nat.Prime 24321) (hm : 24321 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24321 :=
  absurd hm (by norm_num)
private theorem exists_24322 (hq : Nat.Prime 24322) (hm : 24322 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24322 :=
  absurd hm (by norm_num)
private theorem exists_24323 (hq : Nat.Prime 24323) (hm : 24323 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24323 :=
  absurd hq (by norm_num)
private theorem exists_24324 (hq : Nat.Prime 24324) (hm : 24324 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24324 :=
  absurd hm (by norm_num)
private theorem exists_24325 (hq : Nat.Prime 24325) (hm : 24325 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24325 :=
  absurd hm (by norm_num)
private theorem exists_24326 (hq : Nat.Prime 24326) (hm : 24326 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24326 :=
  absurd hm (by norm_num)
private theorem exists_24327 (hq : Nat.Prime 24327) (hm : 24327 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24327 :=
  absurd hm (by norm_num)
private theorem exists_24328 (hq : Nat.Prime 24328) (hm : 24328 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24328 :=
  absurd hm (by norm_num)
private theorem exists_24329 (hq : Nat.Prime 24329) (hm : 24329 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24329 :=
  ⟨11, 48647, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_24330 (hq : Nat.Prime 24330) (hm : 24330 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24330 :=
  absurd hm (by norm_num)
private theorem exists_24331 (hq : Nat.Prime 24331) (hm : 24331 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24331 :=
  absurd hm (by norm_num)
private theorem exists_24332 (hq : Nat.Prime 24332) (hm : 24332 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24332 :=
  absurd hm (by norm_num)
private theorem exists_24333 (hq : Nat.Prime 24333) (hm : 24333 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24333 :=
  absurd hm (by norm_num)
private theorem exists_24334 (hq : Nat.Prime 24334) (hm : 24334 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24334 :=
  absurd hm (by norm_num)
private theorem exists_24335 (hq : Nat.Prime 24335) (hm : 24335 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24335 :=
  absurd hq (by norm_num)
private theorem exists_24336 (hq : Nat.Prime 24336) (hm : 24336 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24336 :=
  absurd hm (by norm_num)
private theorem exists_24337 (hq : Nat.Prime 24337) (hm : 24337 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24337 :=
  absurd hm (by norm_num)
private theorem exists_24338 (hq : Nat.Prime 24338) (hm : 24338 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24338 :=
  absurd hm (by norm_num)
private theorem exists_24339 (hq : Nat.Prime 24339) (hm : 24339 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24339 :=
  absurd hm (by norm_num)
private theorem exists_24340 (hq : Nat.Prime 24340) (hm : 24340 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24340 :=
  absurd hm (by norm_num)
private theorem exists_24341 (hq : Nat.Prime 24341) (hm : 24341 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24341 :=
  absurd hq (by norm_num)
private theorem exists_24342 (hq : Nat.Prime 24342) (hm : 24342 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24342 :=
  absurd hm (by norm_num)
private theorem exists_24343 (hq : Nat.Prime 24343) (hm : 24343 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24343 :=
  absurd hm (by norm_num)
private theorem exists_24344 (hq : Nat.Prime 24344) (hm : 24344 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24344 :=
  absurd hm (by norm_num)
private theorem exists_24345 (hq : Nat.Prime 24345) (hm : 24345 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24345 :=
  absurd hm (by norm_num)
private theorem exists_24346 (hq : Nat.Prime 24346) (hm : 24346 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24346 :=
  absurd hm (by norm_num)
private theorem exists_24347 (hq : Nat.Prime 24347) (hm : 24347 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24347 :=
  absurd hq (by norm_num)
private theorem exists_24348 (hq : Nat.Prime 24348) (hm : 24348 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24348 :=
  absurd hm (by norm_num)
private theorem exists_24349 (hq : Nat.Prime 24349) (hm : 24349 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24349 :=
  absurd hm (by norm_num)
private theorem exists_24350 (hq : Nat.Prime 24350) (hm : 24350 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24350 :=
  absurd hm (by norm_num)
private theorem exists_24351 (hq : Nat.Prime 24351) (hm : 24351 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24351 :=
  absurd hm (by norm_num)
private theorem exists_24352 (hq : Nat.Prime 24352) (hm : 24352 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24352 :=
  absurd hm (by norm_num)
private theorem exists_24353 (hq : Nat.Prime 24353) (hm : 24353 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24353 :=
  absurd hq (by norm_num)
private theorem exists_24354 (hq : Nat.Prime 24354) (hm : 24354 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24354 :=
  absurd hm (by norm_num)
private theorem exists_24355 (hq : Nat.Prime 24355) (hm : 24355 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24355 :=
  absurd hm (by norm_num)
private theorem exists_24356 (hq : Nat.Prime 24356) (hm : 24356 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24356 :=
  absurd hm (by norm_num)
private theorem exists_24357 (hq : Nat.Prime 24357) (hm : 24357 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24357 :=
  absurd hm (by norm_num)
private theorem exists_24358 (hq : Nat.Prime 24358) (hm : 24358 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24358 :=
  absurd hm (by norm_num)
private theorem exists_24359 (hq : Nat.Prime 24359) (hm : 24359 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24359 :=
  ⟨41, 48677, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_24360 (hq : Nat.Prime 24360) (hm : 24360 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24360 :=
  absurd hm (by norm_num)
private theorem exists_24361 (hq : Nat.Prime 24361) (hm : 24361 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24361 :=
  absurd hm (by norm_num)
private theorem exists_24362 (hq : Nat.Prime 24362) (hm : 24362 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24362 :=
  absurd hm (by norm_num)
private theorem exists_24363 (hq : Nat.Prime 24363) (hm : 24363 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24363 :=
  absurd hm (by norm_num)
private theorem exists_24364 (hq : Nat.Prime 24364) (hm : 24364 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24364 :=
  absurd hm (by norm_num)
private theorem exists_24365 (hq : Nat.Prime 24365) (hm : 24365 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24365 :=
  absurd hq (by norm_num)
private theorem exists_24366 (hq : Nat.Prime 24366) (hm : 24366 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24366 :=
  absurd hm (by norm_num)
private theorem exists_24367 (hq : Nat.Prime 24367) (hm : 24367 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24367 :=
  absurd hm (by norm_num)
private theorem exists_24368 (hq : Nat.Prime 24368) (hm : 24368 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24368 :=
  absurd hm (by norm_num)
private theorem exists_24369 (hq : Nat.Prime 24369) (hm : 24369 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24369 :=
  absurd hm (by norm_num)
private theorem exists_24370 (hq : Nat.Prime 24370) (hm : 24370 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24370 :=
  absurd hm (by norm_num)
private theorem exists_24371 (hq : Nat.Prime 24371) (hm : 24371 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24371 :=
  ⟨11, 48731, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_24372 (hq : Nat.Prime 24372) (hm : 24372 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24372 :=
  absurd hm (by norm_num)
private theorem exists_24373 (hq : Nat.Prime 24373) (hm : 24373 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24373 :=
  absurd hm (by norm_num)
private theorem exists_24374 (hq : Nat.Prime 24374) (hm : 24374 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24374 :=
  absurd hm (by norm_num)
private theorem exists_24375 (hq : Nat.Prime 24375) (hm : 24375 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24375 :=
  absurd hm (by norm_num)
private theorem exists_24376 (hq : Nat.Prime 24376) (hm : 24376 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24376 :=
  absurd hm (by norm_num)
private theorem exists_24377 (hq : Nat.Prime 24377) (hm : 24377 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24377 :=
  absurd hq (by norm_num)
private theorem exists_24378 (hq : Nat.Prime 24378) (hm : 24378 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24378 :=
  absurd hm (by norm_num)
private theorem exists_24379 (hq : Nat.Prime 24379) (hm : 24379 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24379 :=
  absurd hm (by norm_num)
private theorem exists_24380 (hq : Nat.Prime 24380) (hm : 24380 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24380 :=
  absurd hm (by norm_num)
private theorem exists_24381 (hq : Nat.Prime 24381) (hm : 24381 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24381 :=
  absurd hm (by norm_num)
private theorem exists_24382 (hq : Nat.Prime 24382) (hm : 24382 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24382 :=
  absurd hm (by norm_num)
private theorem exists_24383 (hq : Nat.Prime 24383) (hm : 24383 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24383 :=
  absurd hq (by norm_num)
private theorem exists_24384 (hq : Nat.Prime 24384) (hm : 24384 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24384 :=
  absurd hm (by norm_num)
private theorem exists_24385 (hq : Nat.Prime 24385) (hm : 24385 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24385 :=
  absurd hm (by norm_num)
private theorem exists_24386 (hq : Nat.Prime 24386) (hm : 24386 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24386 :=
  absurd hm (by norm_num)
private theorem exists_24387 (hq : Nat.Prime 24387) (hm : 24387 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24387 :=
  absurd hm (by norm_num)
private theorem exists_24388 (hq : Nat.Prime 24388) (hm : 24388 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24388 :=
  absurd hm (by norm_num)
private theorem exists_24389 (hq : Nat.Prime 24389) (hm : 24389 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24389 :=
  absurd hq (by norm_num)
private theorem exists_24390 (hq : Nat.Prime 24390) (hm : 24390 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24390 :=
  absurd hm (by norm_num)
private theorem exists_24391 (hq : Nat.Prime 24391) (hm : 24391 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24391 :=
  absurd hm (by norm_num)
private theorem exists_24392 (hq : Nat.Prime 24392) (hm : 24392 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24392 :=
  absurd hm (by norm_num)
private theorem exists_24393 (hq : Nat.Prime 24393) (hm : 24393 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24393 :=
  absurd hm (by norm_num)
private theorem exists_24394 (hq : Nat.Prime 24394) (hm : 24394 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24394 :=
  absurd hm (by norm_num)
private theorem exists_24395 (hq : Nat.Prime 24395) (hm : 24395 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24395 :=
  absurd hq (by norm_num)
private theorem exists_24396 (hq : Nat.Prime 24396) (hm : 24396 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24396 :=
  absurd hm (by norm_num)
private theorem exists_24397 (hq : Nat.Prime 24397) (hm : 24397 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24397 :=
  absurd hm (by norm_num)
private theorem exists_24398 (hq : Nat.Prime 24398) (hm : 24398 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24398 :=
  absurd hm (by norm_num)
private theorem exists_24399 (hq : Nat.Prime 24399) (hm : 24399 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24399 :=
  absurd hm (by norm_num)
private theorem exists_24400 (hq : Nat.Prime 24400) (hm : 24400 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24400 :=
  absurd hm (by norm_num)
private theorem exists_24401 (hq : Nat.Prime 24401) (hm : 24401 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24401 :=
  absurd hq (by norm_num)
private theorem exists_24402 (hq : Nat.Prime 24402) (hm : 24402 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24402 :=
  absurd hm (by norm_num)
private theorem exists_24403 (hq : Nat.Prime 24403) (hm : 24403 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24403 :=
  absurd hm (by norm_num)
private theorem exists_24404 (hq : Nat.Prime 24404) (hm : 24404 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24404 :=
  absurd hm (by norm_num)
private theorem exists_24405 (hq : Nat.Prime 24405) (hm : 24405 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24405 :=
  absurd hm (by norm_num)
private theorem exists_24406 (hq : Nat.Prime 24406) (hm : 24406 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24406 :=
  absurd hm (by norm_num)
private theorem exists_24407 (hq : Nat.Prime 24407) (hm : 24407 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24407 :=
  ⟨5, 48809, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_24408 (hq : Nat.Prime 24408) (hm : 24408 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24408 :=
  absurd hm (by norm_num)
private theorem exists_24409 (hq : Nat.Prime 24409) (hm : 24409 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24409 :=
  absurd hm (by norm_num)
private theorem exists_24410 (hq : Nat.Prime 24410) (hm : 24410 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24410 :=
  absurd hm (by norm_num)
private theorem exists_24411 (hq : Nat.Prime 24411) (hm : 24411 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24411 :=
  absurd hm (by norm_num)
private theorem exists_24412 (hq : Nat.Prime 24412) (hm : 24412 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24412 :=
  absurd hm (by norm_num)
private theorem exists_24413 (hq : Nat.Prime 24413) (hm : 24413 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24413 :=
  ⟨3, 48823, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_24414 (hq : Nat.Prime 24414) (hm : 24414 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24414 :=
  absurd hm (by norm_num)
private theorem exists_24415 (hq : Nat.Prime 24415) (hm : 24415 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24415 :=
  absurd hm (by norm_num)
private theorem exists_24416 (hq : Nat.Prime 24416) (hm : 24416 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24416 :=
  absurd hm (by norm_num)
private theorem exists_24417 (hq : Nat.Prime 24417) (hm : 24417 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24417 :=
  absurd hm (by norm_num)
private theorem exists_24418 (hq : Nat.Prime 24418) (hm : 24418 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24418 :=
  absurd hm (by norm_num)
private theorem exists_24419 (hq : Nat.Prime 24419) (hm : 24419 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24419 :=
  ⟨17, 48821, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_24420 (hq : Nat.Prime 24420) (hm : 24420 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24420 :=
  absurd hm (by norm_num)
private theorem exists_24421 (hq : Nat.Prime 24421) (hm : 24421 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24421 :=
  absurd hm (by norm_num)
private theorem exists_24422 (hq : Nat.Prime 24422) (hm : 24422 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24422 :=
  absurd hm (by norm_num)
private theorem exists_24423 (hq : Nat.Prime 24423) (hm : 24423 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24423 :=
  absurd hm (by norm_num)
private theorem exists_24424 (hq : Nat.Prime 24424) (hm : 24424 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24424 :=
  absurd hm (by norm_num)
private theorem exists_24425 (hq : Nat.Prime 24425) (hm : 24425 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24425 :=
  absurd hq (by norm_num)
private theorem exists_24426 (hq : Nat.Prime 24426) (hm : 24426 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24426 :=
  absurd hm (by norm_num)
private theorem exists_24427 (hq : Nat.Prime 24427) (hm : 24427 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24427 :=
  absurd hm (by norm_num)
private theorem exists_24428 (hq : Nat.Prime 24428) (hm : 24428 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24428 :=
  absurd hm (by norm_num)
private theorem exists_24429 (hq : Nat.Prime 24429) (hm : 24429 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24429 :=
  absurd hm (by norm_num)
private theorem exists_24430 (hq : Nat.Prime 24430) (hm : 24430 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24430 :=
  absurd hm (by norm_num)
private theorem exists_24431 (hq : Nat.Prime 24431) (hm : 24431 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24431 :=
  absurd hq (by norm_num)
private theorem exists_24432 (hq : Nat.Prime 24432) (hm : 24432 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24432 :=
  absurd hm (by norm_num)
private theorem exists_24433 (hq : Nat.Prime 24433) (hm : 24433 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24433 :=
  absurd hm (by norm_num)
private theorem exists_24434 (hq : Nat.Prime 24434) (hm : 24434 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24434 :=
  absurd hm (by norm_num)
private theorem exists_24435 (hq : Nat.Prime 24435) (hm : 24435 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24435 :=
  absurd hm (by norm_num)
private theorem exists_24436 (hq : Nat.Prime 24436) (hm : 24436 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24436 :=
  absurd hm (by norm_num)
private theorem exists_24437 (hq : Nat.Prime 24437) (hm : 24437 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24437 :=
  absurd hq (by norm_num)
private theorem exists_24438 (hq : Nat.Prime 24438) (hm : 24438 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24438 :=
  absurd hm (by norm_num)
private theorem exists_24439 (hq : Nat.Prime 24439) (hm : 24439 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24439 :=
  absurd hm (by norm_num)
private theorem exists_24440 (hq : Nat.Prime 24440) (hm : 24440 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24440 :=
  absurd hm (by norm_num)
private theorem exists_24441 (hq : Nat.Prime 24441) (hm : 24441 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24441 :=
  absurd hm (by norm_num)
private theorem exists_24442 (hq : Nat.Prime 24442) (hm : 24442 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24442 :=
  absurd hm (by norm_num)
private theorem exists_24443 (hq : Nat.Prime 24443) (hm : 24443 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24443 :=
  ⟨3, 48883, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_24444 (hq : Nat.Prime 24444) (hm : 24444 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24444 :=
  absurd hm (by norm_num)
private theorem exists_24445 (hq : Nat.Prime 24445) (hm : 24445 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24445 :=
  absurd hm (by norm_num)
private theorem exists_24446 (hq : Nat.Prime 24446) (hm : 24446 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24446 :=
  absurd hm (by norm_num)
private theorem exists_24447 (hq : Nat.Prime 24447) (hm : 24447 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24447 :=
  absurd hm (by norm_num)
private theorem exists_24448 (hq : Nat.Prime 24448) (hm : 24448 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24448 :=
  absurd hm (by norm_num)
private theorem exists_24449 (hq : Nat.Prime 24449) (hm : 24449 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24449 :=
  absurd hq (by norm_num)
private theorem exists_24450 (hq : Nat.Prime 24450) (hm : 24450 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24450 :=
  absurd hm (by norm_num)
private theorem exists_24451 (hq : Nat.Prime 24451) (hm : 24451 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24451 :=
  absurd hm (by norm_num)
private theorem exists_24452 (hq : Nat.Prime 24452) (hm : 24452 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24452 :=
  absurd hm (by norm_num)
private theorem exists_24453 (hq : Nat.Prime 24453) (hm : 24453 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24453 :=
  absurd hm (by norm_num)
private theorem exists_24454 (hq : Nat.Prime 24454) (hm : 24454 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24454 :=
  absurd hm (by norm_num)
private theorem exists_24455 (hq : Nat.Prime 24455) (hm : 24455 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24455 :=
  absurd hq (by norm_num)
private theorem exists_24456 (hq : Nat.Prime 24456) (hm : 24456 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24456 :=
  absurd hm (by norm_num)
private theorem exists_24457 (hq : Nat.Prime 24457) (hm : 24457 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24457 :=
  absurd hm (by norm_num)
private theorem exists_24458 (hq : Nat.Prime 24458) (hm : 24458 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24458 :=
  absurd hm (by norm_num)
private theorem exists_24459 (hq : Nat.Prime 24459) (hm : 24459 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24459 :=
  absurd hm (by norm_num)
private theorem exists_24460 (hq : Nat.Prime 24460) (hm : 24460 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24460 :=
  absurd hm (by norm_num)
private theorem exists_24461 (hq : Nat.Prime 24461) (hm : 24461 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24461 :=
  absurd hq (by norm_num)
private theorem exists_24462 (hq : Nat.Prime 24462) (hm : 24462 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24462 :=
  absurd hm (by norm_num)
private theorem exists_24463 (hq : Nat.Prime 24463) (hm : 24463 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24463 :=
  absurd hm (by norm_num)
private theorem exists_24464 (hq : Nat.Prime 24464) (hm : 24464 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24464 :=
  absurd hm (by norm_num)
private theorem exists_24465 (hq : Nat.Prime 24465) (hm : 24465 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24465 :=
  absurd hm (by norm_num)
private theorem exists_24466 (hq : Nat.Prime 24466) (hm : 24466 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24466 :=
  absurd hm (by norm_num)
private theorem exists_24467 (hq : Nat.Prime 24467) (hm : 24467 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24467 :=
  absurd hq (by norm_num)
private theorem exists_24468 (hq : Nat.Prime 24468) (hm : 24468 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24468 :=
  absurd hm (by norm_num)
private theorem exists_24469 (hq : Nat.Prime 24469) (hm : 24469 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24469 :=
  absurd hm (by norm_num)
private theorem exists_24470 (hq : Nat.Prime 24470) (hm : 24470 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24470 :=
  absurd hm (by norm_num)
private theorem exists_24471 (hq : Nat.Prime 24471) (hm : 24471 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24471 :=
  absurd hm (by norm_num)
private theorem exists_24472 (hq : Nat.Prime 24472) (hm : 24472 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24472 :=
  absurd hm (by norm_num)
private theorem exists_24473 (hq : Nat.Prime 24473) (hm : 24473 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24473 :=
  ⟨89, 48857, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_24474 (hq : Nat.Prime 24474) (hm : 24474 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24474 :=
  absurd hm (by norm_num)
private theorem exists_24475 (hq : Nat.Prime 24475) (hm : 24475 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24475 :=
  absurd hm (by norm_num)
private theorem exists_24476 (hq : Nat.Prime 24476) (hm : 24476 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24476 :=
  absurd hm (by norm_num)
private theorem exists_24477 (hq : Nat.Prime 24477) (hm : 24477 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24477 :=
  absurd hm (by norm_num)
private theorem exists_24478 (hq : Nat.Prime 24478) (hm : 24478 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24478 :=
  absurd hm (by norm_num)
private theorem exists_24479 (hq : Nat.Prime 24479) (hm : 24479 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24479 :=
  absurd hq (by norm_num)
private theorem exists_24480 (hq : Nat.Prime 24480) (hm : 24480 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24480 :=
  absurd hm (by norm_num)
private theorem exists_24481 (hq : Nat.Prime 24481) (hm : 24481 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24481 :=
  absurd hm (by norm_num)
private theorem exists_24482 (hq : Nat.Prime 24482) (hm : 24482 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24482 :=
  absurd hm (by norm_num)
private theorem exists_24483 (hq : Nat.Prime 24483) (hm : 24483 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24483 :=
  absurd hm (by norm_num)
private theorem exists_24484 (hq : Nat.Prime 24484) (hm : 24484 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24484 :=
  absurd hm (by norm_num)
private theorem exists_24485 (hq : Nat.Prime 24485) (hm : 24485 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24485 :=
  absurd hq (by norm_num)
private theorem exists_24486 (hq : Nat.Prime 24486) (hm : 24486 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24486 :=
  absurd hm (by norm_num)
private theorem exists_24487 (hq : Nat.Prime 24487) (hm : 24487 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24487 :=
  absurd hm (by norm_num)
private theorem exists_24488 (hq : Nat.Prime 24488) (hm : 24488 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24488 :=
  absurd hm (by norm_num)
private theorem exists_24489 (hq : Nat.Prime 24489) (hm : 24489 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24489 :=
  absurd hm (by norm_num)
private theorem exists_24490 (hq : Nat.Prime 24490) (hm : 24490 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24490 :=
  absurd hm (by norm_num)
private theorem exists_24491 (hq : Nat.Prime 24491) (hm : 24491 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24491 :=
  absurd hq (by norm_num)
private theorem exists_24492 (hq : Nat.Prime 24492) (hm : 24492 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24492 :=
  absurd hm (by norm_num)
private theorem exists_24493 (hq : Nat.Prime 24493) (hm : 24493 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24493 :=
  absurd hm (by norm_num)
private theorem exists_24494 (hq : Nat.Prime 24494) (hm : 24494 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24494 :=
  absurd hm (by norm_num)
private theorem exists_24495 (hq : Nat.Prime 24495) (hm : 24495 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24495 :=
  absurd hm (by norm_num)
private theorem exists_24496 (hq : Nat.Prime 24496) (hm : 24496 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24496 :=
  absurd hm (by norm_num)
private theorem exists_24497 (hq : Nat.Prime 24497) (hm : 24497 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24497 :=
  absurd hq (by norm_num)
private theorem exists_24498 (hq : Nat.Prime 24498) (hm : 24498 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24498 :=
  absurd hm (by norm_num)
private theorem exists_24499 (hq : Nat.Prime 24499) (hm : 24499 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24499 :=
  absurd hm (by norm_num)
private theorem exists_24500 (hq : Nat.Prime 24500) (hm : 24500 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24500 :=
  absurd hm (by norm_num)
private theorem exists_24501 (hq : Nat.Prime 24501) (hm : 24501 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24501 :=
  absurd hm (by norm_num)
private theorem exists_24502 (hq : Nat.Prime 24502) (hm : 24502 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24502 :=
  absurd hm (by norm_num)
private theorem exists_24503 (hq : Nat.Prime 24503) (hm : 24503 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24503 :=
  absurd hq (by norm_num)
private theorem exists_24504 (hq : Nat.Prime 24504) (hm : 24504 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24504 :=
  absurd hm (by norm_num)
private theorem exists_24505 (hq : Nat.Prime 24505) (hm : 24505 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24505 :=
  absurd hm (by norm_num)
private theorem exists_24506 (hq : Nat.Prime 24506) (hm : 24506 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24506 :=
  absurd hm (by norm_num)
private theorem exists_24507 (hq : Nat.Prime 24507) (hm : 24507 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24507 :=
  absurd hm (by norm_num)
private theorem exists_24508 (hq : Nat.Prime 24508) (hm : 24508 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24508 :=
  absurd hm (by norm_num)
private theorem exists_24509 (hq : Nat.Prime 24509) (hm : 24509 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24509 :=
  ⟨29, 48989, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_24510 (hq : Nat.Prime 24510) (hm : 24510 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24510 :=
  absurd hm (by norm_num)
private theorem exists_24511 (hq : Nat.Prime 24511) (hm : 24511 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24511 :=
  absurd hm (by norm_num)
private theorem exists_24512 (hq : Nat.Prime 24512) (hm : 24512 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24512 :=
  absurd hm (by norm_num)
private theorem exists_24513 (hq : Nat.Prime 24513) (hm : 24513 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24513 :=
  absurd hm (by norm_num)
private theorem exists_24514 (hq : Nat.Prime 24514) (hm : 24514 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24514 :=
  absurd hm (by norm_num)
private theorem exists_24515 (hq : Nat.Prime 24515) (hm : 24515 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24515 :=
  absurd hq (by norm_num)
private theorem exists_24516 (hq : Nat.Prime 24516) (hm : 24516 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24516 :=
  absurd hm (by norm_num)
private theorem exists_24517 (hq : Nat.Prime 24517) (hm : 24517 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24517 :=
  absurd hm (by norm_num)
private theorem exists_24518 (hq : Nat.Prime 24518) (hm : 24518 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24518 :=
  absurd hm (by norm_num)
private theorem exists_24519 (hq : Nat.Prime 24519) (hm : 24519 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24519 :=
  absurd hm (by norm_num)
private theorem exists_24520 (hq : Nat.Prime 24520) (hm : 24520 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24520 :=
  absurd hm (by norm_num)
private theorem exists_24521 (hq : Nat.Prime 24521) (hm : 24521 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24521 :=
  absurd hq (by norm_num)
private theorem exists_24522 (hq : Nat.Prime 24522) (hm : 24522 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24522 :=
  absurd hm (by norm_num)
private theorem exists_24523 (hq : Nat.Prime 24523) (hm : 24523 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24523 :=
  absurd hm (by norm_num)
private theorem exists_24524 (hq : Nat.Prime 24524) (hm : 24524 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24524 :=
  absurd hm (by norm_num)
private theorem exists_24525 (hq : Nat.Prime 24525) (hm : 24525 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24525 :=
  absurd hm (by norm_num)
private theorem exists_24526 (hq : Nat.Prime 24526) (hm : 24526 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24526 :=
  absurd hm (by norm_num)
private theorem exists_24527 (hq : Nat.Prime 24527) (hm : 24527 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24527 :=
  ⟨11, 49043, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_24528 (hq : Nat.Prime 24528) (hm : 24528 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24528 :=
  absurd hm (by norm_num)
private theorem exists_24529 (hq : Nat.Prime 24529) (hm : 24529 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24529 :=
  absurd hm (by norm_num)
private theorem exists_24530 (hq : Nat.Prime 24530) (hm : 24530 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24530 :=
  absurd hm (by norm_num)
private theorem exists_24531 (hq : Nat.Prime 24531) (hm : 24531 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24531 :=
  absurd hm (by norm_num)
private theorem exists_24532 (hq : Nat.Prime 24532) (hm : 24532 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24532 :=
  absurd hm (by norm_num)
private theorem exists_24533 (hq : Nat.Prime 24533) (hm : 24533 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24533 :=
  ⟨23, 49043, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_24534 (hq : Nat.Prime 24534) (hm : 24534 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24534 :=
  absurd hm (by norm_num)
private theorem exists_24535 (hq : Nat.Prime 24535) (hm : 24535 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24535 :=
  absurd hm (by norm_num)
private theorem exists_24536 (hq : Nat.Prime 24536) (hm : 24536 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24536 :=
  absurd hm (by norm_num)
private theorem exists_24537 (hq : Nat.Prime 24537) (hm : 24537 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24537 :=
  absurd hm (by norm_num)
private theorem exists_24538 (hq : Nat.Prime 24538) (hm : 24538 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24538 :=
  absurd hm (by norm_num)
private theorem exists_24539 (hq : Nat.Prime 24539) (hm : 24539 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24539 :=
  absurd hq (by norm_num)
private theorem exists_24540 (hq : Nat.Prime 24540) (hm : 24540 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24540 :=
  absurd hm (by norm_num)
private theorem exists_24541 (hq : Nat.Prime 24541) (hm : 24541 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24541 :=
  absurd hm (by norm_num)
private theorem exists_24542 (hq : Nat.Prime 24542) (hm : 24542 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24542 :=
  absurd hm (by norm_num)
private theorem exists_24543 (hq : Nat.Prime 24543) (hm : 24543 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24543 :=
  absurd hm (by norm_num)
private theorem exists_24544 (hq : Nat.Prime 24544) (hm : 24544 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24544 :=
  absurd hm (by norm_num)
private theorem exists_24545 (hq : Nat.Prime 24545) (hm : 24545 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24545 :=
  absurd hq (by norm_num)
private theorem exists_24546 (hq : Nat.Prime 24546) (hm : 24546 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24546 :=
  absurd hm (by norm_num)
private theorem exists_24547 (hq : Nat.Prime 24547) (hm : 24547 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24547 :=
  absurd hm (by norm_num)
private theorem exists_24548 (hq : Nat.Prime 24548) (hm : 24548 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24548 :=
  absurd hm (by norm_num)
private theorem exists_24549 (hq : Nat.Prime 24549) (hm : 24549 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24549 :=
  absurd hm (by norm_num)
private theorem exists_24550 (hq : Nat.Prime 24550) (hm : 24550 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24550 :=
  absurd hm (by norm_num)
private theorem exists_24551 (hq : Nat.Prime 24551) (hm : 24551 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24551 :=
  ⟨59, 49043, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_24552 (hq : Nat.Prime 24552) (hm : 24552 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24552 :=
  absurd hm (by norm_num)
private theorem exists_24553 (hq : Nat.Prime 24553) (hm : 24553 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24553 :=
  absurd hm (by norm_num)
private theorem exists_24554 (hq : Nat.Prime 24554) (hm : 24554 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24554 :=
  absurd hm (by norm_num)
private theorem exists_24555 (hq : Nat.Prime 24555) (hm : 24555 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24555 :=
  absurd hm (by norm_num)
private theorem exists_24556 (hq : Nat.Prime 24556) (hm : 24556 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24556 :=
  absurd hm (by norm_num)
private theorem exists_24557 (hq : Nat.Prime 24557) (hm : 24557 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24557 :=
  absurd hq (by norm_num)
private theorem exists_24558 (hq : Nat.Prime 24558) (hm : 24558 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24558 :=
  absurd hm (by norm_num)
private theorem exists_24559 (hq : Nat.Prime 24559) (hm : 24559 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24559 :=
  absurd hm (by norm_num)
private theorem exists_24560 (hq : Nat.Prime 24560) (hm : 24560 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24560 :=
  absurd hm (by norm_num)
private theorem exists_24561 (hq : Nat.Prime 24561) (hm : 24561 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24561 :=
  absurd hm (by norm_num)
private theorem exists_24562 (hq : Nat.Prime 24562) (hm : 24562 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24562 :=
  absurd hm (by norm_num)
private theorem exists_24563 (hq : Nat.Prime 24563) (hm : 24563 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24563 :=
  absurd hq (by norm_num)
private theorem exists_24564 (hq : Nat.Prime 24564) (hm : 24564 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24564 :=
  absurd hm (by norm_num)
private theorem exists_24565 (hq : Nat.Prime 24565) (hm : 24565 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24565 :=
  absurd hm (by norm_num)
private theorem exists_24566 (hq : Nat.Prime 24566) (hm : 24566 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24566 :=
  absurd hm (by norm_num)
private theorem exists_24567 (hq : Nat.Prime 24567) (hm : 24567 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24567 :=
  absurd hm (by norm_num)
private theorem exists_24568 (hq : Nat.Prime 24568) (hm : 24568 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24568 :=
  absurd hm (by norm_num)
private theorem exists_24569 (hq : Nat.Prime 24569) (hm : 24569 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24569 :=
  absurd hq (by norm_num)
private theorem exists_24570 (hq : Nat.Prime 24570) (hm : 24570 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24570 :=
  absurd hm (by norm_num)
private theorem exists_24571 (hq : Nat.Prime 24571) (hm : 24571 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24571 :=
  absurd hm (by norm_num)
private theorem exists_24572 (hq : Nat.Prime 24572) (hm : 24572 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24572 :=
  absurd hm (by norm_num)
private theorem exists_24573 (hq : Nat.Prime 24573) (hm : 24573 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24573 :=
  absurd hm (by norm_num)
private theorem exists_24574 (hq : Nat.Prime 24574) (hm : 24574 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24574 :=
  absurd hm (by norm_num)
private theorem exists_24575 (hq : Nat.Prime 24575) (hm : 24575 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24575 :=
  absurd hq (by norm_num)
private theorem exists_24576 (hq : Nat.Prime 24576) (hm : 24576 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24576 :=
  absurd hm (by norm_num)
private theorem exists_24577 (hq : Nat.Prime 24577) (hm : 24577 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24577 :=
  absurd hm (by norm_num)
private theorem exists_24578 (hq : Nat.Prime 24578) (hm : 24578 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24578 :=
  absurd hm (by norm_num)
private theorem exists_24579 (hq : Nat.Prime 24579) (hm : 24579 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24579 :=
  absurd hm (by norm_num)
private theorem exists_24580 (hq : Nat.Prime 24580) (hm : 24580 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24580 :=
  absurd hm (by norm_num)
private theorem exists_24581 (hq : Nat.Prime 24581) (hm : 24581 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24581 :=
  absurd hq (by norm_num)
private theorem exists_24582 (hq : Nat.Prime 24582) (hm : 24582 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24582 :=
  absurd hm (by norm_num)
private theorem exists_24583 (hq : Nat.Prime 24583) (hm : 24583 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24583 :=
  absurd hm (by norm_num)
private theorem exists_24584 (hq : Nat.Prime 24584) (hm : 24584 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24584 :=
  absurd hm (by norm_num)
private theorem exists_24585 (hq : Nat.Prime 24585) (hm : 24585 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24585 :=
  absurd hm (by norm_num)
private theorem exists_24586 (hq : Nat.Prime 24586) (hm : 24586 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24586 :=
  absurd hm (by norm_num)
private theorem exists_24587 (hq : Nat.Prime 24587) (hm : 24587 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24587 :=
  absurd hq (by norm_num)
private theorem exists_24588 (hq : Nat.Prime 24588) (hm : 24588 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24588 :=
  absurd hm (by norm_num)
private theorem exists_24589 (hq : Nat.Prime 24589) (hm : 24589 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24589 :=
  absurd hm (by norm_num)
private theorem exists_24590 (hq : Nat.Prime 24590) (hm : 24590 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24590 :=
  absurd hm (by norm_num)
private theorem exists_24591 (hq : Nat.Prime 24591) (hm : 24591 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24591 :=
  absurd hm (by norm_num)
private theorem exists_24592 (hq : Nat.Prime 24592) (hm : 24592 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24592 :=
  absurd hm (by norm_num)
private theorem exists_24593 (hq : Nat.Prime 24593) (hm : 24593 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24593 :=
  ⟨17, 49169, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_24594 (hq : Nat.Prime 24594) (hm : 24594 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24594 :=
  absurd hm (by norm_num)
private theorem exists_24595 (hq : Nat.Prime 24595) (hm : 24595 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24595 :=
  absurd hm (by norm_num)
private theorem exists_24596 (hq : Nat.Prime 24596) (hm : 24596 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24596 :=
  absurd hm (by norm_num)
private theorem exists_24597 (hq : Nat.Prime 24597) (hm : 24597 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24597 :=
  absurd hm (by norm_num)
private theorem exists_24598 (hq : Nat.Prime 24598) (hm : 24598 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24598 :=
  absurd hm (by norm_num)
private theorem exists_24599 (hq : Nat.Prime 24599) (hm : 24599 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24599 :=
  absurd hq (by norm_num)
private theorem exists_24600 (hq : Nat.Prime 24600) (hm : 24600 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24600 :=
  absurd hm (by norm_num)
private theorem exists_24601 (hq : Nat.Prime 24601) (hm : 24601 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24601 :=
  absurd hm (by norm_num)
private theorem exists_24602 (hq : Nat.Prime 24602) (hm : 24602 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24602 :=
  absurd hm (by norm_num)
private theorem exists_24603 (hq : Nat.Prime 24603) (hm : 24603 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24603 :=
  absurd hm (by norm_num)
private theorem exists_24604 (hq : Nat.Prime 24604) (hm : 24604 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24604 :=
  absurd hm (by norm_num)
private theorem exists_24605 (hq : Nat.Prime 24605) (hm : 24605 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24605 :=
  absurd hq (by norm_num)
private theorem exists_24606 (hq : Nat.Prime 24606) (hm : 24606 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24606 :=
  absurd hm (by norm_num)
private theorem exists_24607 (hq : Nat.Prime 24607) (hm : 24607 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24607 :=
  absurd hm (by norm_num)
private theorem exists_24608 (hq : Nat.Prime 24608) (hm : 24608 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24608 :=
  absurd hm (by norm_num)
private theorem exists_24609 (hq : Nat.Prime 24609) (hm : 24609 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24609 :=
  absurd hm (by norm_num)
private theorem exists_24610 (hq : Nat.Prime 24610) (hm : 24610 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24610 :=
  absurd hm (by norm_num)
private theorem exists_24611 (hq : Nat.Prime 24611) (hm : 24611 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24611 :=
  ⟨11, 49211, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_24612 (hq : Nat.Prime 24612) (hm : 24612 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24612 :=
  absurd hm (by norm_num)
private theorem exists_24613 (hq : Nat.Prime 24613) (hm : 24613 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24613 :=
  absurd hm (by norm_num)
private theorem exists_24614 (hq : Nat.Prime 24614) (hm : 24614 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24614 :=
  absurd hm (by norm_num)
private theorem exists_24615 (hq : Nat.Prime 24615) (hm : 24615 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24615 :=
  absurd hm (by norm_num)
private theorem exists_24616 (hq : Nat.Prime 24616) (hm : 24616 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24616 :=
  absurd hm (by norm_num)
private theorem exists_24617 (hq : Nat.Prime 24617) (hm : 24617 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24617 :=
  absurd hq (by norm_num)
private theorem exists_24618 (hq : Nat.Prime 24618) (hm : 24618 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24618 :=
  absurd hm (by norm_num)
private theorem exists_24619 (hq : Nat.Prime 24619) (hm : 24619 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24619 :=
  absurd hm (by norm_num)
private theorem exists_24620 (hq : Nat.Prime 24620) (hm : 24620 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24620 :=
  absurd hm (by norm_num)
private theorem exists_24621 (hq : Nat.Prime 24621) (hm : 24621 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24621 :=
  absurd hm (by norm_num)
private theorem exists_24622 (hq : Nat.Prime 24622) (hm : 24622 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24622 :=
  absurd hm (by norm_num)
private theorem exists_24623 (hq : Nat.Prime 24623) (hm : 24623 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24623 :=
  ⟨23, 49223, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_24624 (hq : Nat.Prime 24624) (hm : 24624 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24624 :=
  absurd hm (by norm_num)
private theorem exists_24625 (hq : Nat.Prime 24625) (hm : 24625 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24625 :=
  absurd hm (by norm_num)
private theorem exists_24626 (hq : Nat.Prime 24626) (hm : 24626 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24626 :=
  absurd hm (by norm_num)
private theorem exists_24627 (hq : Nat.Prime 24627) (hm : 24627 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24627 :=
  absurd hm (by norm_num)
private theorem exists_24628 (hq : Nat.Prime 24628) (hm : 24628 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24628 :=
  absurd hm (by norm_num)
private theorem exists_24629 (hq : Nat.Prime 24629) (hm : 24629 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24629 :=
  absurd hq (by norm_num)
private theorem exists_24630 (hq : Nat.Prime 24630) (hm : 24630 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24630 :=
  absurd hm (by norm_num)
private theorem exists_24631 (hq : Nat.Prime 24631) (hm : 24631 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24631 :=
  absurd hm (by norm_num)
private theorem exists_24632 (hq : Nat.Prime 24632) (hm : 24632 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24632 :=
  absurd hm (by norm_num)
private theorem exists_24633 (hq : Nat.Prime 24633) (hm : 24633 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24633 :=
  absurd hm (by norm_num)
private theorem exists_24634 (hq : Nat.Prime 24634) (hm : 24634 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24634 :=
  absurd hm (by norm_num)
private theorem exists_24635 (hq : Nat.Prime 24635) (hm : 24635 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24635 :=
  absurd hq (by norm_num)
private theorem exists_24636 (hq : Nat.Prime 24636) (hm : 24636 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24636 :=
  absurd hm (by norm_num)
private theorem exists_24637 (hq : Nat.Prime 24637) (hm : 24637 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24637 :=
  absurd hm (by norm_num)
private theorem exists_24638 (hq : Nat.Prime 24638) (hm : 24638 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24638 :=
  absurd hm (by norm_num)
private theorem exists_24639 (hq : Nat.Prime 24639) (hm : 24639 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24639 :=
  absurd hm (by norm_num)
private theorem exists_24640 (hq : Nat.Prime 24640) (hm : 24640 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24640 :=
  absurd hm (by norm_num)
private theorem exists_24641 (hq : Nat.Prime 24641) (hm : 24641 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24641 :=
  absurd hq (by norm_num)
private theorem exists_24642 (hq : Nat.Prime 24642) (hm : 24642 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24642 :=
  absurd hm (by norm_num)
private theorem exists_24643 (hq : Nat.Prime 24643) (hm : 24643 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24643 :=
  absurd hm (by norm_num)
private theorem exists_24644 (hq : Nat.Prime 24644) (hm : 24644 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24644 :=
  absurd hm (by norm_num)
private theorem exists_24645 (hq : Nat.Prime 24645) (hm : 24645 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24645 :=
  absurd hm (by norm_num)
private theorem exists_24646 (hq : Nat.Prime 24646) (hm : 24646 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24646 :=
  absurd hm (by norm_num)
private theorem exists_24647 (hq : Nat.Prime 24647) (hm : 24647 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24647 :=
  absurd hq (by norm_num)
private theorem exists_24648 (hq : Nat.Prime 24648) (hm : 24648 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24648 :=
  absurd hm (by norm_num)
private theorem exists_24649 (hq : Nat.Prime 24649) (hm : 24649 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24649 :=
  absurd hm (by norm_num)
private theorem exists_24650 (hq : Nat.Prime 24650) (hm : 24650 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24650 :=
  absurd hm (by norm_num)
private theorem exists_24651 (hq : Nat.Prime 24651) (hm : 24651 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24651 :=
  absurd hm (by norm_num)
private theorem exists_24652 (hq : Nat.Prime 24652) (hm : 24652 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24652 :=
  absurd hm (by norm_num)
private theorem exists_24653 (hq : Nat.Prime 24653) (hm : 24653 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24653 :=
  absurd hq (by norm_num)
private theorem exists_24654 (hq : Nat.Prime 24654) (hm : 24654 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24654 :=
  absurd hm (by norm_num)
private theorem exists_24655 (hq : Nat.Prime 24655) (hm : 24655 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24655 :=
  absurd hm (by norm_num)
private theorem exists_24656 (hq : Nat.Prime 24656) (hm : 24656 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24656 :=
  absurd hm (by norm_num)
private theorem exists_24657 (hq : Nat.Prime 24657) (hm : 24657 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24657 :=
  absurd hm (by norm_num)
private theorem exists_24658 (hq : Nat.Prime 24658) (hm : 24658 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24658 :=
  absurd hm (by norm_num)
private theorem exists_24659 (hq : Nat.Prime 24659) (hm : 24659 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24659 :=
  ⟨11, 49307, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_24660 (hq : Nat.Prime 24660) (hm : 24660 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24660 :=
  absurd hm (by norm_num)
private theorem exists_24661 (hq : Nat.Prime 24661) (hm : 24661 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24661 :=
  absurd hm (by norm_num)
private theorem exists_24662 (hq : Nat.Prime 24662) (hm : 24662 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24662 :=
  absurd hm (by norm_num)
private theorem exists_24663 (hq : Nat.Prime 24663) (hm : 24663 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24663 :=
  absurd hm (by norm_num)
private theorem exists_24664 (hq : Nat.Prime 24664) (hm : 24664 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24664 :=
  absurd hm (by norm_num)
private theorem exists_24665 (hq : Nat.Prime 24665) (hm : 24665 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24665 :=
  absurd hq (by norm_num)
private theorem exists_24666 (hq : Nat.Prime 24666) (hm : 24666 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24666 :=
  absurd hm (by norm_num)
private theorem exists_24667 (hq : Nat.Prime 24667) (hm : 24667 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24667 :=
  absurd hm (by norm_num)
private theorem exists_24668 (hq : Nat.Prime 24668) (hm : 24668 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24668 :=
  absurd hm (by norm_num)
private theorem exists_24669 (hq : Nat.Prime 24669) (hm : 24669 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24669 :=
  absurd hm (by norm_num)
private theorem exists_24670 (hq : Nat.Prime 24670) (hm : 24670 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24670 :=
  absurd hm (by norm_num)
private theorem exists_24671 (hq : Nat.Prime 24671) (hm : 24671 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24671 :=
  ⟨3, 49339, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_24672 (hq : Nat.Prime 24672) (hm : 24672 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24672 :=
  absurd hm (by norm_num)
private theorem exists_24673 (hq : Nat.Prime 24673) (hm : 24673 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24673 :=
  absurd hm (by norm_num)
private theorem exists_24674 (hq : Nat.Prime 24674) (hm : 24674 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24674 :=
  absurd hm (by norm_num)
private theorem exists_24675 (hq : Nat.Prime 24675) (hm : 24675 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24675 :=
  absurd hm (by norm_num)
private theorem exists_24676 (hq : Nat.Prime 24676) (hm : 24676 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24676 :=
  absurd hm (by norm_num)
private theorem exists_24677 (hq : Nat.Prime 24677) (hm : 24677 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24677 :=
  ⟨23, 49331, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_24678 (hq : Nat.Prime 24678) (hm : 24678 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24678 :=
  absurd hm (by norm_num)
private theorem exists_24679 (hq : Nat.Prime 24679) (hm : 24679 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24679 :=
  absurd hm (by norm_num)
private theorem exists_24680 (hq : Nat.Prime 24680) (hm : 24680 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24680 :=
  absurd hm (by norm_num)
private theorem exists_24681 (hq : Nat.Prime 24681) (hm : 24681 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24681 :=
  absurd hm (by norm_num)
private theorem exists_24682 (hq : Nat.Prime 24682) (hm : 24682 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24682 :=
  absurd hm (by norm_num)
private theorem exists_24683 (hq : Nat.Prime 24683) (hm : 24683 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24683 :=
  ⟨3, 49363, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_24684 (hq : Nat.Prime 24684) (hm : 24684 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24684 :=
  absurd hm (by norm_num)
private theorem exists_24685 (hq : Nat.Prime 24685) (hm : 24685 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24685 :=
  absurd hm (by norm_num)
private theorem exists_24686 (hq : Nat.Prime 24686) (hm : 24686 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24686 :=
  absurd hm (by norm_num)
private theorem exists_24687 (hq : Nat.Prime 24687) (hm : 24687 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24687 :=
  absurd hm (by norm_num)
private theorem exists_24688 (hq : Nat.Prime 24688) (hm : 24688 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24688 :=
  absurd hm (by norm_num)
private theorem exists_24689 (hq : Nat.Prime 24689) (hm : 24689 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24689 :=
  absurd hq (by norm_num)
private theorem exists_24690 (hq : Nat.Prime 24690) (hm : 24690 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24690 :=
  absurd hm (by norm_num)
private theorem exists_24691 (hq : Nat.Prime 24691) (hm : 24691 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24691 :=
  absurd hm (by norm_num)
private theorem exists_24692 (hq : Nat.Prime 24692) (hm : 24692 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24692 :=
  absurd hm (by norm_num)
private theorem exists_24693 (hq : Nat.Prime 24693) (hm : 24693 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24693 :=
  absurd hm (by norm_num)
private theorem exists_24694 (hq : Nat.Prime 24694) (hm : 24694 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24694 :=
  absurd hm (by norm_num)
private theorem exists_24695 (hq : Nat.Prime 24695) (hm : 24695 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24695 :=
  absurd hq (by norm_num)
private theorem exists_24696 (hq : Nat.Prime 24696) (hm : 24696 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24696 :=
  absurd hm (by norm_num)
private theorem exists_24697 (hq : Nat.Prime 24697) (hm : 24697 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24697 :=
  absurd hm (by norm_num)
private theorem exists_24698 (hq : Nat.Prime 24698) (hm : 24698 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24698 :=
  absurd hm (by norm_num)
private theorem exists_24699 (hq : Nat.Prime 24699) (hm : 24699 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24699 :=
  absurd hm (by norm_num)
private theorem exists_24700 (hq : Nat.Prime 24700) (hm : 24700 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24700 :=
  absurd hm (by norm_num)
private theorem exists_24701 (hq : Nat.Prime 24701) (hm : 24701 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24701 :=
  absurd hq (by norm_num)
private theorem exists_24702 (hq : Nat.Prime 24702) (hm : 24702 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24702 :=
  absurd hm (by norm_num)
private theorem exists_24703 (hq : Nat.Prime 24703) (hm : 24703 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24703 :=
  absurd hm (by norm_num)
private theorem exists_24704 (hq : Nat.Prime 24704) (hm : 24704 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24704 :=
  absurd hm (by norm_num)
private theorem exists_24705 (hq : Nat.Prime 24705) (hm : 24705 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24705 :=
  absurd hm (by norm_num)
private theorem exists_24706 (hq : Nat.Prime 24706) (hm : 24706 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24706 :=
  absurd hm (by norm_num)
private theorem exists_24707 (hq : Nat.Prime 24707) (hm : 24707 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24707 :=
  absurd hq (by norm_num)
private theorem exists_24708 (hq : Nat.Prime 24708) (hm : 24708 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24708 :=
  absurd hm (by norm_num)
private theorem exists_24709 (hq : Nat.Prime 24709) (hm : 24709 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24709 :=
  absurd hm (by norm_num)
private theorem exists_24710 (hq : Nat.Prime 24710) (hm : 24710 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24710 :=
  absurd hm (by norm_num)
private theorem exists_24711 (hq : Nat.Prime 24711) (hm : 24711 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24711 :=
  absurd hm (by norm_num)
private theorem exists_24712 (hq : Nat.Prime 24712) (hm : 24712 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24712 :=
  absurd hm (by norm_num)
private theorem exists_24713 (hq : Nat.Prime 24713) (hm : 24713 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24713 :=
  absurd hq (by norm_num)
private theorem exists_24714 (hq : Nat.Prime 24714) (hm : 24714 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24714 :=
  absurd hm (by norm_num)
private theorem exists_24715 (hq : Nat.Prime 24715) (hm : 24715 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24715 :=
  absurd hm (by norm_num)
private theorem exists_24716 (hq : Nat.Prime 24716) (hm : 24716 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24716 :=
  absurd hm (by norm_num)
private theorem exists_24717 (hq : Nat.Prime 24717) (hm : 24717 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24717 :=
  absurd hm (by norm_num)
private theorem exists_24718 (hq : Nat.Prime 24718) (hm : 24718 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24718 :=
  absurd hm (by norm_num)
private theorem exists_24719 (hq : Nat.Prime 24719) (hm : 24719 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24719 :=
  absurd hq (by norm_num)
private theorem exists_24720 (hq : Nat.Prime 24720) (hm : 24720 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24720 :=
  absurd hm (by norm_num)
private theorem exists_24721 (hq : Nat.Prime 24721) (hm : 24721 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24721 :=
  absurd hm (by norm_num)
private theorem exists_24722 (hq : Nat.Prime 24722) (hm : 24722 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24722 :=
  absurd hm (by norm_num)
private theorem exists_24723 (hq : Nat.Prime 24723) (hm : 24723 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24723 :=
  absurd hm (by norm_num)
private theorem exists_24724 (hq : Nat.Prime 24724) (hm : 24724 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24724 :=
  absurd hm (by norm_num)
private theorem exists_24725 (hq : Nat.Prime 24725) (hm : 24725 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24725 :=
  absurd hq (by norm_num)
private theorem exists_24726 (hq : Nat.Prime 24726) (hm : 24726 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24726 :=
  absurd hm (by norm_num)
private theorem exists_24727 (hq : Nat.Prime 24727) (hm : 24727 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24727 :=
  absurd hm (by norm_num)
private theorem exists_24728 (hq : Nat.Prime 24728) (hm : 24728 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24728 :=
  absurd hm (by norm_num)
private theorem exists_24729 (hq : Nat.Prime 24729) (hm : 24729 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24729 :=
  absurd hm (by norm_num)
private theorem exists_24730 (hq : Nat.Prime 24730) (hm : 24730 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24730 :=
  absurd hm (by norm_num)
private theorem exists_24731 (hq : Nat.Prime 24731) (hm : 24731 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24731 :=
  absurd hq (by norm_num)
private theorem exists_24732 (hq : Nat.Prime 24732) (hm : 24732 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24732 :=
  absurd hm (by norm_num)
private theorem exists_24733 (hq : Nat.Prime 24733) (hm : 24733 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24733 :=
  absurd hm (by norm_num)
private theorem exists_24734 (hq : Nat.Prime 24734) (hm : 24734 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24734 :=
  absurd hm (by norm_num)
private theorem exists_24735 (hq : Nat.Prime 24735) (hm : 24735 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24735 :=
  absurd hm (by norm_num)
private theorem exists_24736 (hq : Nat.Prime 24736) (hm : 24736 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24736 :=
  absurd hm (by norm_num)
private theorem exists_24737 (hq : Nat.Prime 24737) (hm : 24737 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24737 :=
  absurd hq (by norm_num)
private theorem exists_24738 (hq : Nat.Prime 24738) (hm : 24738 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24738 :=
  absurd hm (by norm_num)
private theorem exists_24739 (hq : Nat.Prime 24739) (hm : 24739 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24739 :=
  absurd hm (by norm_num)
private theorem exists_24740 (hq : Nat.Prime 24740) (hm : 24740 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24740 :=
  absurd hm (by norm_num)
private theorem exists_24741 (hq : Nat.Prime 24741) (hm : 24741 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24741 :=
  absurd hm (by norm_num)
private theorem exists_24742 (hq : Nat.Prime 24742) (hm : 24742 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24742 :=
  absurd hm (by norm_num)
private theorem exists_24743 (hq : Nat.Prime 24743) (hm : 24743 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24743 :=
  absurd hq (by norm_num)
private theorem exists_24744 (hq : Nat.Prime 24744) (hm : 24744 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24744 :=
  absurd hm (by norm_num)
private theorem exists_24745 (hq : Nat.Prime 24745) (hm : 24745 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24745 :=
  absurd hm (by norm_num)
private theorem exists_24746 (hq : Nat.Prime 24746) (hm : 24746 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24746 :=
  absurd hm (by norm_num)
private theorem exists_24747 (hq : Nat.Prime 24747) (hm : 24747 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24747 :=
  absurd hm (by norm_num)
private theorem exists_24748 (hq : Nat.Prime 24748) (hm : 24748 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24748 :=
  absurd hm (by norm_num)
private theorem exists_24749 (hq : Nat.Prime 24749) (hm : 24749 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24749 :=
  ⟨17, 49481, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_24750 (hq : Nat.Prime 24750) (hm : 24750 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24750 :=
  absurd hm (by norm_num)
private theorem exists_24751 (hq : Nat.Prime 24751) (hm : 24751 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24751 :=
  absurd hm (by norm_num)
private theorem exists_24752 (hq : Nat.Prime 24752) (hm : 24752 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24752 :=
  absurd hm (by norm_num)
private theorem exists_24753 (hq : Nat.Prime 24753) (hm : 24753 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24753 :=
  absurd hm (by norm_num)
private theorem exists_24754 (hq : Nat.Prime 24754) (hm : 24754 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24754 :=
  absurd hm (by norm_num)
private theorem exists_24755 (hq : Nat.Prime 24755) (hm : 24755 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24755 :=
  absurd hq (by norm_num)
private theorem exists_24756 (hq : Nat.Prime 24756) (hm : 24756 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24756 :=
  absurd hm (by norm_num)
private theorem exists_24757 (hq : Nat.Prime 24757) (hm : 24757 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24757 :=
  absurd hm (by norm_num)
private theorem exists_24758 (hq : Nat.Prime 24758) (hm : 24758 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24758 :=
  absurd hm (by norm_num)
private theorem exists_24759 (hq : Nat.Prime 24759) (hm : 24759 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24759 :=
  absurd hm (by norm_num)
private theorem exists_24760 (hq : Nat.Prime 24760) (hm : 24760 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24760 :=
  absurd hm (by norm_num)
private theorem exists_24761 (hq : Nat.Prime 24761) (hm : 24761 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24761 :=
  absurd hq (by norm_num)
private theorem exists_24762 (hq : Nat.Prime 24762) (hm : 24762 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24762 :=
  absurd hm (by norm_num)
private theorem exists_24763 (hq : Nat.Prime 24763) (hm : 24763 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24763 :=
  absurd hm (by norm_num)
private theorem exists_24764 (hq : Nat.Prime 24764) (hm : 24764 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24764 :=
  absurd hm (by norm_num)
private theorem exists_24765 (hq : Nat.Prime 24765) (hm : 24765 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24765 :=
  absurd hm (by norm_num)
private theorem exists_24766 (hq : Nat.Prime 24766) (hm : 24766 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24766 :=
  absurd hm (by norm_num)
private theorem exists_24767 (hq : Nat.Prime 24767) (hm : 24767 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24767 :=
  ⟨3, 49531, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_24768 (hq : Nat.Prime 24768) (hm : 24768 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24768 :=
  absurd hm (by norm_num)
private theorem exists_24769 (hq : Nat.Prime 24769) (hm : 24769 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24769 :=
  absurd hm (by norm_num)
private theorem exists_24770 (hq : Nat.Prime 24770) (hm : 24770 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24770 :=
  absurd hm (by norm_num)
private theorem exists_24771 (hq : Nat.Prime 24771) (hm : 24771 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24771 :=
  absurd hm (by norm_num)
private theorem exists_24772 (hq : Nat.Prime 24772) (hm : 24772 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24772 :=
  absurd hm (by norm_num)
private theorem exists_24773 (hq : Nat.Prime 24773) (hm : 24773 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24773 :=
  absurd hq (by norm_num)
private theorem exists_24774 (hq : Nat.Prime 24774) (hm : 24774 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24774 :=
  absurd hm (by norm_num)
private theorem exists_24775 (hq : Nat.Prime 24775) (hm : 24775 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24775 :=
  absurd hm (by norm_num)
private theorem exists_24776 (hq : Nat.Prime 24776) (hm : 24776 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24776 :=
  absurd hm (by norm_num)
private theorem exists_24777 (hq : Nat.Prime 24777) (hm : 24777 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24777 :=
  absurd hm (by norm_num)
private theorem exists_24778 (hq : Nat.Prime 24778) (hm : 24778 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24778 :=
  absurd hm (by norm_num)
private theorem exists_24779 (hq : Nat.Prime 24779) (hm : 24779 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24779 :=
  absurd hq (by norm_num)
private theorem exists_24780 (hq : Nat.Prime 24780) (hm : 24780 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24780 :=
  absurd hm (by norm_num)
private theorem exists_24781 (hq : Nat.Prime 24781) (hm : 24781 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24781 :=
  absurd hm (by norm_num)
private theorem exists_24782 (hq : Nat.Prime 24782) (hm : 24782 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24782 :=
  absurd hm (by norm_num)
private theorem exists_24783 (hq : Nat.Prime 24783) (hm : 24783 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24783 :=
  absurd hm (by norm_num)
private theorem exists_24784 (hq : Nat.Prime 24784) (hm : 24784 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24784 :=
  absurd hm (by norm_num)
private theorem exists_24785 (hq : Nat.Prime 24785) (hm : 24785 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24785 :=
  absurd hq (by norm_num)
private theorem exists_24786 (hq : Nat.Prime 24786) (hm : 24786 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24786 :=
  absurd hm (by norm_num)
private theorem exists_24787 (hq : Nat.Prime 24787) (hm : 24787 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24787 :=
  absurd hm (by norm_num)
private theorem exists_24788 (hq : Nat.Prime 24788) (hm : 24788 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24788 :=
  absurd hm (by norm_num)
private theorem exists_24789 (hq : Nat.Prime 24789) (hm : 24789 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24789 :=
  absurd hm (by norm_num)
private theorem exists_24790 (hq : Nat.Prime 24790) (hm : 24790 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24790 :=
  absurd hm (by norm_num)
private theorem exists_24791 (hq : Nat.Prime 24791) (hm : 24791 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24791 :=
  absurd hq (by norm_num)
private theorem exists_24792 (hq : Nat.Prime 24792) (hm : 24792 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24792 :=
  absurd hm (by norm_num)
private theorem exists_24793 (hq : Nat.Prime 24793) (hm : 24793 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24793 :=
  absurd hm (by norm_num)
private theorem exists_24794 (hq : Nat.Prime 24794) (hm : 24794 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24794 :=
  absurd hm (by norm_num)
private theorem exists_24795 (hq : Nat.Prime 24795) (hm : 24795 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24795 :=
  absurd hm (by norm_num)
private theorem exists_24796 (hq : Nat.Prime 24796) (hm : 24796 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24796 :=
  absurd hm (by norm_num)
private theorem exists_24797 (hq : Nat.Prime 24797) (hm : 24797 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24797 :=
  absurd hq (by norm_num)
private theorem exists_24798 (hq : Nat.Prime 24798) (hm : 24798 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24798 :=
  absurd hm (by norm_num)
private theorem exists_24799 (hq : Nat.Prime 24799) (hm : 24799 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24799 :=
  absurd hm (by norm_num)
private theorem exists_24800 (hq : Nat.Prime 24800) (hm : 24800 % 6 = 5) : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * 24800 :=
  absurd hm (by norm_num)
private theorem exists_block_24000_24019 (q : ℕ) (hlo : 24000 ≤ q) (hhi : q ≤ 24019) (hq : Nat.Prime q) (hm : q % 6 = 5) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * q := by
  interval_cases q
  · exact exists_24000 hq hm
  · exact exists_24001 hq hm
  · exact exists_24002 hq hm
  · exact exists_24003 hq hm
  · exact exists_24004 hq hm
  · exact exists_24005 hq hm
  · exact exists_24006 hq hm
  · exact exists_24007 hq hm
  · exact exists_24008 hq hm
  · exact exists_24009 hq hm
  · exact exists_24010 hq hm
  · exact exists_24011 hq hm
  · exact exists_24012 hq hm
  · exact exists_24013 hq hm
  · exact exists_24014 hq hm
  · exact exists_24015 hq hm
  · exact exists_24016 hq hm
  · exact exists_24017 hq hm
  · exact exists_24018 hq hm
  · exact exists_24019 hq hm
private theorem exists_block_24020_24039 (q : ℕ) (hlo : 24020 ≤ q) (hhi : q ≤ 24039) (hq : Nat.Prime q) (hm : q % 6 = 5) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * q := by
  interval_cases q
  · exact exists_24020 hq hm
  · exact exists_24021 hq hm
  · exact exists_24022 hq hm
  · exact exists_24023 hq hm
  · exact exists_24024 hq hm
  · exact exists_24025 hq hm
  · exact exists_24026 hq hm
  · exact exists_24027 hq hm
  · exact exists_24028 hq hm
  · exact exists_24029 hq hm
  · exact exists_24030 hq hm
  · exact exists_24031 hq hm
  · exact exists_24032 hq hm
  · exact exists_24033 hq hm
  · exact exists_24034 hq hm
  · exact exists_24035 hq hm
  · exact exists_24036 hq hm
  · exact exists_24037 hq hm
  · exact exists_24038 hq hm
  · exact exists_24039 hq hm
private theorem exists_block_24040_24059 (q : ℕ) (hlo : 24040 ≤ q) (hhi : q ≤ 24059) (hq : Nat.Prime q) (hm : q % 6 = 5) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * q := by
  interval_cases q
  · exact exists_24040 hq hm
  · exact exists_24041 hq hm
  · exact exists_24042 hq hm
  · exact exists_24043 hq hm
  · exact exists_24044 hq hm
  · exact exists_24045 hq hm
  · exact exists_24046 hq hm
  · exact exists_24047 hq hm
  · exact exists_24048 hq hm
  · exact exists_24049 hq hm
  · exact exists_24050 hq hm
  · exact exists_24051 hq hm
  · exact exists_24052 hq hm
  · exact exists_24053 hq hm
  · exact exists_24054 hq hm
  · exact exists_24055 hq hm
  · exact exists_24056 hq hm
  · exact exists_24057 hq hm
  · exact exists_24058 hq hm
  · exact exists_24059 hq hm
private theorem exists_block_24060_24079 (q : ℕ) (hlo : 24060 ≤ q) (hhi : q ≤ 24079) (hq : Nat.Prime q) (hm : q % 6 = 5) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * q := by
  interval_cases q
  · exact exists_24060 hq hm
  · exact exists_24061 hq hm
  · exact exists_24062 hq hm
  · exact exists_24063 hq hm
  · exact exists_24064 hq hm
  · exact exists_24065 hq hm
  · exact exists_24066 hq hm
  · exact exists_24067 hq hm
  · exact exists_24068 hq hm
  · exact exists_24069 hq hm
  · exact exists_24070 hq hm
  · exact exists_24071 hq hm
  · exact exists_24072 hq hm
  · exact exists_24073 hq hm
  · exact exists_24074 hq hm
  · exact exists_24075 hq hm
  · exact exists_24076 hq hm
  · exact exists_24077 hq hm
  · exact exists_24078 hq hm
  · exact exists_24079 hq hm
private theorem exists_block_24080_24099 (q : ℕ) (hlo : 24080 ≤ q) (hhi : q ≤ 24099) (hq : Nat.Prime q) (hm : q % 6 = 5) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * q := by
  interval_cases q
  · exact exists_24080 hq hm
  · exact exists_24081 hq hm
  · exact exists_24082 hq hm
  · exact exists_24083 hq hm
  · exact exists_24084 hq hm
  · exact exists_24085 hq hm
  · exact exists_24086 hq hm
  · exact exists_24087 hq hm
  · exact exists_24088 hq hm
  · exact exists_24089 hq hm
  · exact exists_24090 hq hm
  · exact exists_24091 hq hm
  · exact exists_24092 hq hm
  · exact exists_24093 hq hm
  · exact exists_24094 hq hm
  · exact exists_24095 hq hm
  · exact exists_24096 hq hm
  · exact exists_24097 hq hm
  · exact exists_24098 hq hm
  · exact exists_24099 hq hm
private theorem exists_block_24100_24119 (q : ℕ) (hlo : 24100 ≤ q) (hhi : q ≤ 24119) (hq : Nat.Prime q) (hm : q % 6 = 5) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * q := by
  interval_cases q
  · exact exists_24100 hq hm
  · exact exists_24101 hq hm
  · exact exists_24102 hq hm
  · exact exists_24103 hq hm
  · exact exists_24104 hq hm
  · exact exists_24105 hq hm
  · exact exists_24106 hq hm
  · exact exists_24107 hq hm
  · exact exists_24108 hq hm
  · exact exists_24109 hq hm
  · exact exists_24110 hq hm
  · exact exists_24111 hq hm
  · exact exists_24112 hq hm
  · exact exists_24113 hq hm
  · exact exists_24114 hq hm
  · exact exists_24115 hq hm
  · exact exists_24116 hq hm
  · exact exists_24117 hq hm
  · exact exists_24118 hq hm
  · exact exists_24119 hq hm
private theorem exists_block_24120_24139 (q : ℕ) (hlo : 24120 ≤ q) (hhi : q ≤ 24139) (hq : Nat.Prime q) (hm : q % 6 = 5) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * q := by
  interval_cases q
  · exact exists_24120 hq hm
  · exact exists_24121 hq hm
  · exact exists_24122 hq hm
  · exact exists_24123 hq hm
  · exact exists_24124 hq hm
  · exact exists_24125 hq hm
  · exact exists_24126 hq hm
  · exact exists_24127 hq hm
  · exact exists_24128 hq hm
  · exact exists_24129 hq hm
  · exact exists_24130 hq hm
  · exact exists_24131 hq hm
  · exact exists_24132 hq hm
  · exact exists_24133 hq hm
  · exact exists_24134 hq hm
  · exact exists_24135 hq hm
  · exact exists_24136 hq hm
  · exact exists_24137 hq hm
  · exact exists_24138 hq hm
  · exact exists_24139 hq hm
private theorem exists_block_24140_24159 (q : ℕ) (hlo : 24140 ≤ q) (hhi : q ≤ 24159) (hq : Nat.Prime q) (hm : q % 6 = 5) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * q := by
  interval_cases q
  · exact exists_24140 hq hm
  · exact exists_24141 hq hm
  · exact exists_24142 hq hm
  · exact exists_24143 hq hm
  · exact exists_24144 hq hm
  · exact exists_24145 hq hm
  · exact exists_24146 hq hm
  · exact exists_24147 hq hm
  · exact exists_24148 hq hm
  · exact exists_24149 hq hm
  · exact exists_24150 hq hm
  · exact exists_24151 hq hm
  · exact exists_24152 hq hm
  · exact exists_24153 hq hm
  · exact exists_24154 hq hm
  · exact exists_24155 hq hm
  · exact exists_24156 hq hm
  · exact exists_24157 hq hm
  · exact exists_24158 hq hm
  · exact exists_24159 hq hm
private theorem exists_block_24160_24179 (q : ℕ) (hlo : 24160 ≤ q) (hhi : q ≤ 24179) (hq : Nat.Prime q) (hm : q % 6 = 5) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * q := by
  interval_cases q
  · exact exists_24160 hq hm
  · exact exists_24161 hq hm
  · exact exists_24162 hq hm
  · exact exists_24163 hq hm
  · exact exists_24164 hq hm
  · exact exists_24165 hq hm
  · exact exists_24166 hq hm
  · exact exists_24167 hq hm
  · exact exists_24168 hq hm
  · exact exists_24169 hq hm
  · exact exists_24170 hq hm
  · exact exists_24171 hq hm
  · exact exists_24172 hq hm
  · exact exists_24173 hq hm
  · exact exists_24174 hq hm
  · exact exists_24175 hq hm
  · exact exists_24176 hq hm
  · exact exists_24177 hq hm
  · exact exists_24178 hq hm
  · exact exists_24179 hq hm
private theorem exists_block_24180_24199 (q : ℕ) (hlo : 24180 ≤ q) (hhi : q ≤ 24199) (hq : Nat.Prime q) (hm : q % 6 = 5) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * q := by
  interval_cases q
  · exact exists_24180 hq hm
  · exact exists_24181 hq hm
  · exact exists_24182 hq hm
  · exact exists_24183 hq hm
  · exact exists_24184 hq hm
  · exact exists_24185 hq hm
  · exact exists_24186 hq hm
  · exact exists_24187 hq hm
  · exact exists_24188 hq hm
  · exact exists_24189 hq hm
  · exact exists_24190 hq hm
  · exact exists_24191 hq hm
  · exact exists_24192 hq hm
  · exact exists_24193 hq hm
  · exact exists_24194 hq hm
  · exact exists_24195 hq hm
  · exact exists_24196 hq hm
  · exact exists_24197 hq hm
  · exact exists_24198 hq hm
  · exact exists_24199 hq hm
private theorem exists_block_24200_24219 (q : ℕ) (hlo : 24200 ≤ q) (hhi : q ≤ 24219) (hq : Nat.Prime q) (hm : q % 6 = 5) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * q := by
  interval_cases q
  · exact exists_24200 hq hm
  · exact exists_24201 hq hm
  · exact exists_24202 hq hm
  · exact exists_24203 hq hm
  · exact exists_24204 hq hm
  · exact exists_24205 hq hm
  · exact exists_24206 hq hm
  · exact exists_24207 hq hm
  · exact exists_24208 hq hm
  · exact exists_24209 hq hm
  · exact exists_24210 hq hm
  · exact exists_24211 hq hm
  · exact exists_24212 hq hm
  · exact exists_24213 hq hm
  · exact exists_24214 hq hm
  · exact exists_24215 hq hm
  · exact exists_24216 hq hm
  · exact exists_24217 hq hm
  · exact exists_24218 hq hm
  · exact exists_24219 hq hm
private theorem exists_block_24220_24239 (q : ℕ) (hlo : 24220 ≤ q) (hhi : q ≤ 24239) (hq : Nat.Prime q) (hm : q % 6 = 5) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * q := by
  interval_cases q
  · exact exists_24220 hq hm
  · exact exists_24221 hq hm
  · exact exists_24222 hq hm
  · exact exists_24223 hq hm
  · exact exists_24224 hq hm
  · exact exists_24225 hq hm
  · exact exists_24226 hq hm
  · exact exists_24227 hq hm
  · exact exists_24228 hq hm
  · exact exists_24229 hq hm
  · exact exists_24230 hq hm
  · exact exists_24231 hq hm
  · exact exists_24232 hq hm
  · exact exists_24233 hq hm
  · exact exists_24234 hq hm
  · exact exists_24235 hq hm
  · exact exists_24236 hq hm
  · exact exists_24237 hq hm
  · exact exists_24238 hq hm
  · exact exists_24239 hq hm
private theorem exists_block_24240_24259 (q : ℕ) (hlo : 24240 ≤ q) (hhi : q ≤ 24259) (hq : Nat.Prime q) (hm : q % 6 = 5) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * q := by
  interval_cases q
  · exact exists_24240 hq hm
  · exact exists_24241 hq hm
  · exact exists_24242 hq hm
  · exact exists_24243 hq hm
  · exact exists_24244 hq hm
  · exact exists_24245 hq hm
  · exact exists_24246 hq hm
  · exact exists_24247 hq hm
  · exact exists_24248 hq hm
  · exact exists_24249 hq hm
  · exact exists_24250 hq hm
  · exact exists_24251 hq hm
  · exact exists_24252 hq hm
  · exact exists_24253 hq hm
  · exact exists_24254 hq hm
  · exact exists_24255 hq hm
  · exact exists_24256 hq hm
  · exact exists_24257 hq hm
  · exact exists_24258 hq hm
  · exact exists_24259 hq hm
private theorem exists_block_24260_24279 (q : ℕ) (hlo : 24260 ≤ q) (hhi : q ≤ 24279) (hq : Nat.Prime q) (hm : q % 6 = 5) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * q := by
  interval_cases q
  · exact exists_24260 hq hm
  · exact exists_24261 hq hm
  · exact exists_24262 hq hm
  · exact exists_24263 hq hm
  · exact exists_24264 hq hm
  · exact exists_24265 hq hm
  · exact exists_24266 hq hm
  · exact exists_24267 hq hm
  · exact exists_24268 hq hm
  · exact exists_24269 hq hm
  · exact exists_24270 hq hm
  · exact exists_24271 hq hm
  · exact exists_24272 hq hm
  · exact exists_24273 hq hm
  · exact exists_24274 hq hm
  · exact exists_24275 hq hm
  · exact exists_24276 hq hm
  · exact exists_24277 hq hm
  · exact exists_24278 hq hm
  · exact exists_24279 hq hm
private theorem exists_block_24280_24299 (q : ℕ) (hlo : 24280 ≤ q) (hhi : q ≤ 24299) (hq : Nat.Prime q) (hm : q % 6 = 5) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * q := by
  interval_cases q
  · exact exists_24280 hq hm
  · exact exists_24281 hq hm
  · exact exists_24282 hq hm
  · exact exists_24283 hq hm
  · exact exists_24284 hq hm
  · exact exists_24285 hq hm
  · exact exists_24286 hq hm
  · exact exists_24287 hq hm
  · exact exists_24288 hq hm
  · exact exists_24289 hq hm
  · exact exists_24290 hq hm
  · exact exists_24291 hq hm
  · exact exists_24292 hq hm
  · exact exists_24293 hq hm
  · exact exists_24294 hq hm
  · exact exists_24295 hq hm
  · exact exists_24296 hq hm
  · exact exists_24297 hq hm
  · exact exists_24298 hq hm
  · exact exists_24299 hq hm
private theorem exists_block_24300_24319 (q : ℕ) (hlo : 24300 ≤ q) (hhi : q ≤ 24319) (hq : Nat.Prime q) (hm : q % 6 = 5) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * q := by
  interval_cases q
  · exact exists_24300 hq hm
  · exact exists_24301 hq hm
  · exact exists_24302 hq hm
  · exact exists_24303 hq hm
  · exact exists_24304 hq hm
  · exact exists_24305 hq hm
  · exact exists_24306 hq hm
  · exact exists_24307 hq hm
  · exact exists_24308 hq hm
  · exact exists_24309 hq hm
  · exact exists_24310 hq hm
  · exact exists_24311 hq hm
  · exact exists_24312 hq hm
  · exact exists_24313 hq hm
  · exact exists_24314 hq hm
  · exact exists_24315 hq hm
  · exact exists_24316 hq hm
  · exact exists_24317 hq hm
  · exact exists_24318 hq hm
  · exact exists_24319 hq hm
private theorem exists_block_24320_24339 (q : ℕ) (hlo : 24320 ≤ q) (hhi : q ≤ 24339) (hq : Nat.Prime q) (hm : q % 6 = 5) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * q := by
  interval_cases q
  · exact exists_24320 hq hm
  · exact exists_24321 hq hm
  · exact exists_24322 hq hm
  · exact exists_24323 hq hm
  · exact exists_24324 hq hm
  · exact exists_24325 hq hm
  · exact exists_24326 hq hm
  · exact exists_24327 hq hm
  · exact exists_24328 hq hm
  · exact exists_24329 hq hm
  · exact exists_24330 hq hm
  · exact exists_24331 hq hm
  · exact exists_24332 hq hm
  · exact exists_24333 hq hm
  · exact exists_24334 hq hm
  · exact exists_24335 hq hm
  · exact exists_24336 hq hm
  · exact exists_24337 hq hm
  · exact exists_24338 hq hm
  · exact exists_24339 hq hm
private theorem exists_block_24340_24359 (q : ℕ) (hlo : 24340 ≤ q) (hhi : q ≤ 24359) (hq : Nat.Prime q) (hm : q % 6 = 5) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * q := by
  interval_cases q
  · exact exists_24340 hq hm
  · exact exists_24341 hq hm
  · exact exists_24342 hq hm
  · exact exists_24343 hq hm
  · exact exists_24344 hq hm
  · exact exists_24345 hq hm
  · exact exists_24346 hq hm
  · exact exists_24347 hq hm
  · exact exists_24348 hq hm
  · exact exists_24349 hq hm
  · exact exists_24350 hq hm
  · exact exists_24351 hq hm
  · exact exists_24352 hq hm
  · exact exists_24353 hq hm
  · exact exists_24354 hq hm
  · exact exists_24355 hq hm
  · exact exists_24356 hq hm
  · exact exists_24357 hq hm
  · exact exists_24358 hq hm
  · exact exists_24359 hq hm
private theorem exists_block_24360_24379 (q : ℕ) (hlo : 24360 ≤ q) (hhi : q ≤ 24379) (hq : Nat.Prime q) (hm : q % 6 = 5) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * q := by
  interval_cases q
  · exact exists_24360 hq hm
  · exact exists_24361 hq hm
  · exact exists_24362 hq hm
  · exact exists_24363 hq hm
  · exact exists_24364 hq hm
  · exact exists_24365 hq hm
  · exact exists_24366 hq hm
  · exact exists_24367 hq hm
  · exact exists_24368 hq hm
  · exact exists_24369 hq hm
  · exact exists_24370 hq hm
  · exact exists_24371 hq hm
  · exact exists_24372 hq hm
  · exact exists_24373 hq hm
  · exact exists_24374 hq hm
  · exact exists_24375 hq hm
  · exact exists_24376 hq hm
  · exact exists_24377 hq hm
  · exact exists_24378 hq hm
  · exact exists_24379 hq hm
private theorem exists_block_24380_24399 (q : ℕ) (hlo : 24380 ≤ q) (hhi : q ≤ 24399) (hq : Nat.Prime q) (hm : q % 6 = 5) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * q := by
  interval_cases q
  · exact exists_24380 hq hm
  · exact exists_24381 hq hm
  · exact exists_24382 hq hm
  · exact exists_24383 hq hm
  · exact exists_24384 hq hm
  · exact exists_24385 hq hm
  · exact exists_24386 hq hm
  · exact exists_24387 hq hm
  · exact exists_24388 hq hm
  · exact exists_24389 hq hm
  · exact exists_24390 hq hm
  · exact exists_24391 hq hm
  · exact exists_24392 hq hm
  · exact exists_24393 hq hm
  · exact exists_24394 hq hm
  · exact exists_24395 hq hm
  · exact exists_24396 hq hm
  · exact exists_24397 hq hm
  · exact exists_24398 hq hm
  · exact exists_24399 hq hm
private theorem exists_block_24400_24419 (q : ℕ) (hlo : 24400 ≤ q) (hhi : q ≤ 24419) (hq : Nat.Prime q) (hm : q % 6 = 5) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * q := by
  interval_cases q
  · exact exists_24400 hq hm
  · exact exists_24401 hq hm
  · exact exists_24402 hq hm
  · exact exists_24403 hq hm
  · exact exists_24404 hq hm
  · exact exists_24405 hq hm
  · exact exists_24406 hq hm
  · exact exists_24407 hq hm
  · exact exists_24408 hq hm
  · exact exists_24409 hq hm
  · exact exists_24410 hq hm
  · exact exists_24411 hq hm
  · exact exists_24412 hq hm
  · exact exists_24413 hq hm
  · exact exists_24414 hq hm
  · exact exists_24415 hq hm
  · exact exists_24416 hq hm
  · exact exists_24417 hq hm
  · exact exists_24418 hq hm
  · exact exists_24419 hq hm
private theorem exists_block_24420_24439 (q : ℕ) (hlo : 24420 ≤ q) (hhi : q ≤ 24439) (hq : Nat.Prime q) (hm : q % 6 = 5) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * q := by
  interval_cases q
  · exact exists_24420 hq hm
  · exact exists_24421 hq hm
  · exact exists_24422 hq hm
  · exact exists_24423 hq hm
  · exact exists_24424 hq hm
  · exact exists_24425 hq hm
  · exact exists_24426 hq hm
  · exact exists_24427 hq hm
  · exact exists_24428 hq hm
  · exact exists_24429 hq hm
  · exact exists_24430 hq hm
  · exact exists_24431 hq hm
  · exact exists_24432 hq hm
  · exact exists_24433 hq hm
  · exact exists_24434 hq hm
  · exact exists_24435 hq hm
  · exact exists_24436 hq hm
  · exact exists_24437 hq hm
  · exact exists_24438 hq hm
  · exact exists_24439 hq hm
private theorem exists_block_24440_24459 (q : ℕ) (hlo : 24440 ≤ q) (hhi : q ≤ 24459) (hq : Nat.Prime q) (hm : q % 6 = 5) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * q := by
  interval_cases q
  · exact exists_24440 hq hm
  · exact exists_24441 hq hm
  · exact exists_24442 hq hm
  · exact exists_24443 hq hm
  · exact exists_24444 hq hm
  · exact exists_24445 hq hm
  · exact exists_24446 hq hm
  · exact exists_24447 hq hm
  · exact exists_24448 hq hm
  · exact exists_24449 hq hm
  · exact exists_24450 hq hm
  · exact exists_24451 hq hm
  · exact exists_24452 hq hm
  · exact exists_24453 hq hm
  · exact exists_24454 hq hm
  · exact exists_24455 hq hm
  · exact exists_24456 hq hm
  · exact exists_24457 hq hm
  · exact exists_24458 hq hm
  · exact exists_24459 hq hm
private theorem exists_block_24460_24479 (q : ℕ) (hlo : 24460 ≤ q) (hhi : q ≤ 24479) (hq : Nat.Prime q) (hm : q % 6 = 5) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * q := by
  interval_cases q
  · exact exists_24460 hq hm
  · exact exists_24461 hq hm
  · exact exists_24462 hq hm
  · exact exists_24463 hq hm
  · exact exists_24464 hq hm
  · exact exists_24465 hq hm
  · exact exists_24466 hq hm
  · exact exists_24467 hq hm
  · exact exists_24468 hq hm
  · exact exists_24469 hq hm
  · exact exists_24470 hq hm
  · exact exists_24471 hq hm
  · exact exists_24472 hq hm
  · exact exists_24473 hq hm
  · exact exists_24474 hq hm
  · exact exists_24475 hq hm
  · exact exists_24476 hq hm
  · exact exists_24477 hq hm
  · exact exists_24478 hq hm
  · exact exists_24479 hq hm
private theorem exists_block_24480_24499 (q : ℕ) (hlo : 24480 ≤ q) (hhi : q ≤ 24499) (hq : Nat.Prime q) (hm : q % 6 = 5) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * q := by
  interval_cases q
  · exact exists_24480 hq hm
  · exact exists_24481 hq hm
  · exact exists_24482 hq hm
  · exact exists_24483 hq hm
  · exact exists_24484 hq hm
  · exact exists_24485 hq hm
  · exact exists_24486 hq hm
  · exact exists_24487 hq hm
  · exact exists_24488 hq hm
  · exact exists_24489 hq hm
  · exact exists_24490 hq hm
  · exact exists_24491 hq hm
  · exact exists_24492 hq hm
  · exact exists_24493 hq hm
  · exact exists_24494 hq hm
  · exact exists_24495 hq hm
  · exact exists_24496 hq hm
  · exact exists_24497 hq hm
  · exact exists_24498 hq hm
  · exact exists_24499 hq hm
private theorem exists_block_24500_24519 (q : ℕ) (hlo : 24500 ≤ q) (hhi : q ≤ 24519) (hq : Nat.Prime q) (hm : q % 6 = 5) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * q := by
  interval_cases q
  · exact exists_24500 hq hm
  · exact exists_24501 hq hm
  · exact exists_24502 hq hm
  · exact exists_24503 hq hm
  · exact exists_24504 hq hm
  · exact exists_24505 hq hm
  · exact exists_24506 hq hm
  · exact exists_24507 hq hm
  · exact exists_24508 hq hm
  · exact exists_24509 hq hm
  · exact exists_24510 hq hm
  · exact exists_24511 hq hm
  · exact exists_24512 hq hm
  · exact exists_24513 hq hm
  · exact exists_24514 hq hm
  · exact exists_24515 hq hm
  · exact exists_24516 hq hm
  · exact exists_24517 hq hm
  · exact exists_24518 hq hm
  · exact exists_24519 hq hm
private theorem exists_block_24520_24539 (q : ℕ) (hlo : 24520 ≤ q) (hhi : q ≤ 24539) (hq : Nat.Prime q) (hm : q % 6 = 5) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * q := by
  interval_cases q
  · exact exists_24520 hq hm
  · exact exists_24521 hq hm
  · exact exists_24522 hq hm
  · exact exists_24523 hq hm
  · exact exists_24524 hq hm
  · exact exists_24525 hq hm
  · exact exists_24526 hq hm
  · exact exists_24527 hq hm
  · exact exists_24528 hq hm
  · exact exists_24529 hq hm
  · exact exists_24530 hq hm
  · exact exists_24531 hq hm
  · exact exists_24532 hq hm
  · exact exists_24533 hq hm
  · exact exists_24534 hq hm
  · exact exists_24535 hq hm
  · exact exists_24536 hq hm
  · exact exists_24537 hq hm
  · exact exists_24538 hq hm
  · exact exists_24539 hq hm
private theorem exists_block_24540_24559 (q : ℕ) (hlo : 24540 ≤ q) (hhi : q ≤ 24559) (hq : Nat.Prime q) (hm : q % 6 = 5) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * q := by
  interval_cases q
  · exact exists_24540 hq hm
  · exact exists_24541 hq hm
  · exact exists_24542 hq hm
  · exact exists_24543 hq hm
  · exact exists_24544 hq hm
  · exact exists_24545 hq hm
  · exact exists_24546 hq hm
  · exact exists_24547 hq hm
  · exact exists_24548 hq hm
  · exact exists_24549 hq hm
  · exact exists_24550 hq hm
  · exact exists_24551 hq hm
  · exact exists_24552 hq hm
  · exact exists_24553 hq hm
  · exact exists_24554 hq hm
  · exact exists_24555 hq hm
  · exact exists_24556 hq hm
  · exact exists_24557 hq hm
  · exact exists_24558 hq hm
  · exact exists_24559 hq hm
private theorem exists_block_24560_24579 (q : ℕ) (hlo : 24560 ≤ q) (hhi : q ≤ 24579) (hq : Nat.Prime q) (hm : q % 6 = 5) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * q := by
  interval_cases q
  · exact exists_24560 hq hm
  · exact exists_24561 hq hm
  · exact exists_24562 hq hm
  · exact exists_24563 hq hm
  · exact exists_24564 hq hm
  · exact exists_24565 hq hm
  · exact exists_24566 hq hm
  · exact exists_24567 hq hm
  · exact exists_24568 hq hm
  · exact exists_24569 hq hm
  · exact exists_24570 hq hm
  · exact exists_24571 hq hm
  · exact exists_24572 hq hm
  · exact exists_24573 hq hm
  · exact exists_24574 hq hm
  · exact exists_24575 hq hm
  · exact exists_24576 hq hm
  · exact exists_24577 hq hm
  · exact exists_24578 hq hm
  · exact exists_24579 hq hm
private theorem exists_block_24580_24599 (q : ℕ) (hlo : 24580 ≤ q) (hhi : q ≤ 24599) (hq : Nat.Prime q) (hm : q % 6 = 5) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * q := by
  interval_cases q
  · exact exists_24580 hq hm
  · exact exists_24581 hq hm
  · exact exists_24582 hq hm
  · exact exists_24583 hq hm
  · exact exists_24584 hq hm
  · exact exists_24585 hq hm
  · exact exists_24586 hq hm
  · exact exists_24587 hq hm
  · exact exists_24588 hq hm
  · exact exists_24589 hq hm
  · exact exists_24590 hq hm
  · exact exists_24591 hq hm
  · exact exists_24592 hq hm
  · exact exists_24593 hq hm
  · exact exists_24594 hq hm
  · exact exists_24595 hq hm
  · exact exists_24596 hq hm
  · exact exists_24597 hq hm
  · exact exists_24598 hq hm
  · exact exists_24599 hq hm
private theorem exists_block_24600_24619 (q : ℕ) (hlo : 24600 ≤ q) (hhi : q ≤ 24619) (hq : Nat.Prime q) (hm : q % 6 = 5) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * q := by
  interval_cases q
  · exact exists_24600 hq hm
  · exact exists_24601 hq hm
  · exact exists_24602 hq hm
  · exact exists_24603 hq hm
  · exact exists_24604 hq hm
  · exact exists_24605 hq hm
  · exact exists_24606 hq hm
  · exact exists_24607 hq hm
  · exact exists_24608 hq hm
  · exact exists_24609 hq hm
  · exact exists_24610 hq hm
  · exact exists_24611 hq hm
  · exact exists_24612 hq hm
  · exact exists_24613 hq hm
  · exact exists_24614 hq hm
  · exact exists_24615 hq hm
  · exact exists_24616 hq hm
  · exact exists_24617 hq hm
  · exact exists_24618 hq hm
  · exact exists_24619 hq hm
private theorem exists_block_24620_24639 (q : ℕ) (hlo : 24620 ≤ q) (hhi : q ≤ 24639) (hq : Nat.Prime q) (hm : q % 6 = 5) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * q := by
  interval_cases q
  · exact exists_24620 hq hm
  · exact exists_24621 hq hm
  · exact exists_24622 hq hm
  · exact exists_24623 hq hm
  · exact exists_24624 hq hm
  · exact exists_24625 hq hm
  · exact exists_24626 hq hm
  · exact exists_24627 hq hm
  · exact exists_24628 hq hm
  · exact exists_24629 hq hm
  · exact exists_24630 hq hm
  · exact exists_24631 hq hm
  · exact exists_24632 hq hm
  · exact exists_24633 hq hm
  · exact exists_24634 hq hm
  · exact exists_24635 hq hm
  · exact exists_24636 hq hm
  · exact exists_24637 hq hm
  · exact exists_24638 hq hm
  · exact exists_24639 hq hm
private theorem exists_block_24640_24659 (q : ℕ) (hlo : 24640 ≤ q) (hhi : q ≤ 24659) (hq : Nat.Prime q) (hm : q % 6 = 5) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * q := by
  interval_cases q
  · exact exists_24640 hq hm
  · exact exists_24641 hq hm
  · exact exists_24642 hq hm
  · exact exists_24643 hq hm
  · exact exists_24644 hq hm
  · exact exists_24645 hq hm
  · exact exists_24646 hq hm
  · exact exists_24647 hq hm
  · exact exists_24648 hq hm
  · exact exists_24649 hq hm
  · exact exists_24650 hq hm
  · exact exists_24651 hq hm
  · exact exists_24652 hq hm
  · exact exists_24653 hq hm
  · exact exists_24654 hq hm
  · exact exists_24655 hq hm
  · exact exists_24656 hq hm
  · exact exists_24657 hq hm
  · exact exists_24658 hq hm
  · exact exists_24659 hq hm
private theorem exists_block_24660_24679 (q : ℕ) (hlo : 24660 ≤ q) (hhi : q ≤ 24679) (hq : Nat.Prime q) (hm : q % 6 = 5) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * q := by
  interval_cases q
  · exact exists_24660 hq hm
  · exact exists_24661 hq hm
  · exact exists_24662 hq hm
  · exact exists_24663 hq hm
  · exact exists_24664 hq hm
  · exact exists_24665 hq hm
  · exact exists_24666 hq hm
  · exact exists_24667 hq hm
  · exact exists_24668 hq hm
  · exact exists_24669 hq hm
  · exact exists_24670 hq hm
  · exact exists_24671 hq hm
  · exact exists_24672 hq hm
  · exact exists_24673 hq hm
  · exact exists_24674 hq hm
  · exact exists_24675 hq hm
  · exact exists_24676 hq hm
  · exact exists_24677 hq hm
  · exact exists_24678 hq hm
  · exact exists_24679 hq hm
private theorem exists_block_24680_24699 (q : ℕ) (hlo : 24680 ≤ q) (hhi : q ≤ 24699) (hq : Nat.Prime q) (hm : q % 6 = 5) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * q := by
  interval_cases q
  · exact exists_24680 hq hm
  · exact exists_24681 hq hm
  · exact exists_24682 hq hm
  · exact exists_24683 hq hm
  · exact exists_24684 hq hm
  · exact exists_24685 hq hm
  · exact exists_24686 hq hm
  · exact exists_24687 hq hm
  · exact exists_24688 hq hm
  · exact exists_24689 hq hm
  · exact exists_24690 hq hm
  · exact exists_24691 hq hm
  · exact exists_24692 hq hm
  · exact exists_24693 hq hm
  · exact exists_24694 hq hm
  · exact exists_24695 hq hm
  · exact exists_24696 hq hm
  · exact exists_24697 hq hm
  · exact exists_24698 hq hm
  · exact exists_24699 hq hm
private theorem exists_block_24700_24719 (q : ℕ) (hlo : 24700 ≤ q) (hhi : q ≤ 24719) (hq : Nat.Prime q) (hm : q % 6 = 5) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * q := by
  interval_cases q
  · exact exists_24700 hq hm
  · exact exists_24701 hq hm
  · exact exists_24702 hq hm
  · exact exists_24703 hq hm
  · exact exists_24704 hq hm
  · exact exists_24705 hq hm
  · exact exists_24706 hq hm
  · exact exists_24707 hq hm
  · exact exists_24708 hq hm
  · exact exists_24709 hq hm
  · exact exists_24710 hq hm
  · exact exists_24711 hq hm
  · exact exists_24712 hq hm
  · exact exists_24713 hq hm
  · exact exists_24714 hq hm
  · exact exists_24715 hq hm
  · exact exists_24716 hq hm
  · exact exists_24717 hq hm
  · exact exists_24718 hq hm
  · exact exists_24719 hq hm
private theorem exists_block_24720_24739 (q : ℕ) (hlo : 24720 ≤ q) (hhi : q ≤ 24739) (hq : Nat.Prime q) (hm : q % 6 = 5) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * q := by
  interval_cases q
  · exact exists_24720 hq hm
  · exact exists_24721 hq hm
  · exact exists_24722 hq hm
  · exact exists_24723 hq hm
  · exact exists_24724 hq hm
  · exact exists_24725 hq hm
  · exact exists_24726 hq hm
  · exact exists_24727 hq hm
  · exact exists_24728 hq hm
  · exact exists_24729 hq hm
  · exact exists_24730 hq hm
  · exact exists_24731 hq hm
  · exact exists_24732 hq hm
  · exact exists_24733 hq hm
  · exact exists_24734 hq hm
  · exact exists_24735 hq hm
  · exact exists_24736 hq hm
  · exact exists_24737 hq hm
  · exact exists_24738 hq hm
  · exact exists_24739 hq hm
private theorem exists_block_24740_24759 (q : ℕ) (hlo : 24740 ≤ q) (hhi : q ≤ 24759) (hq : Nat.Prime q) (hm : q % 6 = 5) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * q := by
  interval_cases q
  · exact exists_24740 hq hm
  · exact exists_24741 hq hm
  · exact exists_24742 hq hm
  · exact exists_24743 hq hm
  · exact exists_24744 hq hm
  · exact exists_24745 hq hm
  · exact exists_24746 hq hm
  · exact exists_24747 hq hm
  · exact exists_24748 hq hm
  · exact exists_24749 hq hm
  · exact exists_24750 hq hm
  · exact exists_24751 hq hm
  · exact exists_24752 hq hm
  · exact exists_24753 hq hm
  · exact exists_24754 hq hm
  · exact exists_24755 hq hm
  · exact exists_24756 hq hm
  · exact exists_24757 hq hm
  · exact exists_24758 hq hm
  · exact exists_24759 hq hm
private theorem exists_block_24760_24779 (q : ℕ) (hlo : 24760 ≤ q) (hhi : q ≤ 24779) (hq : Nat.Prime q) (hm : q % 6 = 5) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * q := by
  interval_cases q
  · exact exists_24760 hq hm
  · exact exists_24761 hq hm
  · exact exists_24762 hq hm
  · exact exists_24763 hq hm
  · exact exists_24764 hq hm
  · exact exists_24765 hq hm
  · exact exists_24766 hq hm
  · exact exists_24767 hq hm
  · exact exists_24768 hq hm
  · exact exists_24769 hq hm
  · exact exists_24770 hq hm
  · exact exists_24771 hq hm
  · exact exists_24772 hq hm
  · exact exists_24773 hq hm
  · exact exists_24774 hq hm
  · exact exists_24775 hq hm
  · exact exists_24776 hq hm
  · exact exists_24777 hq hm
  · exact exists_24778 hq hm
  · exact exists_24779 hq hm
private theorem exists_block_24780_24799 (q : ℕ) (hlo : 24780 ≤ q) (hhi : q ≤ 24799) (hq : Nat.Prime q) (hm : q % 6 = 5) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * q := by
  interval_cases q
  · exact exists_24780 hq hm
  · exact exists_24781 hq hm
  · exact exists_24782 hq hm
  · exact exists_24783 hq hm
  · exact exists_24784 hq hm
  · exact exists_24785 hq hm
  · exact exists_24786 hq hm
  · exact exists_24787 hq hm
  · exact exists_24788 hq hm
  · exact exists_24789 hq hm
  · exact exists_24790 hq hm
  · exact exists_24791 hq hm
  · exact exists_24792 hq hm
  · exact exists_24793 hq hm
  · exact exists_24794 hq hm
  · exact exists_24795 hq hm
  · exact exists_24796 hq hm
  · exact exists_24797 hq hm
  · exact exists_24798 hq hm
  · exact exists_24799 hq hm
private theorem exists_block_24800_24800 (q : ℕ) (hlo : 24800 ≤ q) (hhi : q ≤ 24800) (hq : Nat.Prime q) (hm : q % 6 = 5) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * q := by
  interval_cases q
  · exact exists_24800 hq hm

private theorem exists_of_range (q : ℕ) (hlo : 24000 ≤ q) (hN : q ≤ 24800) (hq : Nat.Prime q) (hm : q % 6 = 5) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * q := by
  rcases Nat.lt_or_ge q 24020 with h24020 | h24020
  · exact exists_block_24000_24019 q hlo (Nat.lt_succ_iff.mp h24020) hq hm
  rcases Nat.lt_or_ge q 24040 with h24040 | h24040
  · exact exists_block_24020_24039 q h24020 (Nat.lt_succ_iff.mp h24040) hq hm
  rcases Nat.lt_or_ge q 24060 with h24060 | h24060
  · exact exists_block_24040_24059 q h24040 (Nat.lt_succ_iff.mp h24060) hq hm
  rcases Nat.lt_or_ge q 24080 with h24080 | h24080
  · exact exists_block_24060_24079 q h24060 (Nat.lt_succ_iff.mp h24080) hq hm
  rcases Nat.lt_or_ge q 24100 with h24100 | h24100
  · exact exists_block_24080_24099 q h24080 (Nat.lt_succ_iff.mp h24100) hq hm
  rcases Nat.lt_or_ge q 24120 with h24120 | h24120
  · exact exists_block_24100_24119 q h24100 (Nat.lt_succ_iff.mp h24120) hq hm
  rcases Nat.lt_or_ge q 24140 with h24140 | h24140
  · exact exists_block_24120_24139 q h24120 (Nat.lt_succ_iff.mp h24140) hq hm
  rcases Nat.lt_or_ge q 24160 with h24160 | h24160
  · exact exists_block_24140_24159 q h24140 (Nat.lt_succ_iff.mp h24160) hq hm
  rcases Nat.lt_or_ge q 24180 with h24180 | h24180
  · exact exists_block_24160_24179 q h24160 (Nat.lt_succ_iff.mp h24180) hq hm
  rcases Nat.lt_or_ge q 24200 with h24200 | h24200
  · exact exists_block_24180_24199 q h24180 (Nat.lt_succ_iff.mp h24200) hq hm
  rcases Nat.lt_or_ge q 24220 with h24220 | h24220
  · exact exists_block_24200_24219 q h24200 (Nat.lt_succ_iff.mp h24220) hq hm
  rcases Nat.lt_or_ge q 24240 with h24240 | h24240
  · exact exists_block_24220_24239 q h24220 (Nat.lt_succ_iff.mp h24240) hq hm
  rcases Nat.lt_or_ge q 24260 with h24260 | h24260
  · exact exists_block_24240_24259 q h24240 (Nat.lt_succ_iff.mp h24260) hq hm
  rcases Nat.lt_or_ge q 24280 with h24280 | h24280
  · exact exists_block_24260_24279 q h24260 (Nat.lt_succ_iff.mp h24280) hq hm
  rcases Nat.lt_or_ge q 24300 with h24300 | h24300
  · exact exists_block_24280_24299 q h24280 (Nat.lt_succ_iff.mp h24300) hq hm
  rcases Nat.lt_or_ge q 24320 with h24320 | h24320
  · exact exists_block_24300_24319 q h24300 (Nat.lt_succ_iff.mp h24320) hq hm
  rcases Nat.lt_or_ge q 24340 with h24340 | h24340
  · exact exists_block_24320_24339 q h24320 (Nat.lt_succ_iff.mp h24340) hq hm
  rcases Nat.lt_or_ge q 24360 with h24360 | h24360
  · exact exists_block_24340_24359 q h24340 (Nat.lt_succ_iff.mp h24360) hq hm
  rcases Nat.lt_or_ge q 24380 with h24380 | h24380
  · exact exists_block_24360_24379 q h24360 (Nat.lt_succ_iff.mp h24380) hq hm
  rcases Nat.lt_or_ge q 24400 with h24400 | h24400
  · exact exists_block_24380_24399 q h24380 (Nat.lt_succ_iff.mp h24400) hq hm
  rcases Nat.lt_or_ge q 24420 with h24420 | h24420
  · exact exists_block_24400_24419 q h24400 (Nat.lt_succ_iff.mp h24420) hq hm
  rcases Nat.lt_or_ge q 24440 with h24440 | h24440
  · exact exists_block_24420_24439 q h24420 (Nat.lt_succ_iff.mp h24440) hq hm
  rcases Nat.lt_or_ge q 24460 with h24460 | h24460
  · exact exists_block_24440_24459 q h24440 (Nat.lt_succ_iff.mp h24460) hq hm
  rcases Nat.lt_or_ge q 24480 with h24480 | h24480
  · exact exists_block_24460_24479 q h24460 (Nat.lt_succ_iff.mp h24480) hq hm
  rcases Nat.lt_or_ge q 24500 with h24500 | h24500
  · exact exists_block_24480_24499 q h24480 (Nat.lt_succ_iff.mp h24500) hq hm
  rcases Nat.lt_or_ge q 24520 with h24520 | h24520
  · exact exists_block_24500_24519 q h24500 (Nat.lt_succ_iff.mp h24520) hq hm
  rcases Nat.lt_or_ge q 24540 with h24540 | h24540
  · exact exists_block_24520_24539 q h24520 (Nat.lt_succ_iff.mp h24540) hq hm
  rcases Nat.lt_or_ge q 24560 with h24560 | h24560
  · exact exists_block_24540_24559 q h24540 (Nat.lt_succ_iff.mp h24560) hq hm
  rcases Nat.lt_or_ge q 24580 with h24580 | h24580
  · exact exists_block_24560_24579 q h24560 (Nat.lt_succ_iff.mp h24580) hq hm
  rcases Nat.lt_or_ge q 24600 with h24600 | h24600
  · exact exists_block_24580_24599 q h24580 (Nat.lt_succ_iff.mp h24600) hq hm
  rcases Nat.lt_or_ge q 24620 with h24620 | h24620
  · exact exists_block_24600_24619 q h24600 (Nat.lt_succ_iff.mp h24620) hq hm
  rcases Nat.lt_or_ge q 24640 with h24640 | h24640
  · exact exists_block_24620_24639 q h24620 (Nat.lt_succ_iff.mp h24640) hq hm
  rcases Nat.lt_or_ge q 24660 with h24660 | h24660
  · exact exists_block_24640_24659 q h24640 (Nat.lt_succ_iff.mp h24660) hq hm
  rcases Nat.lt_or_ge q 24680 with h24680 | h24680
  · exact exists_block_24660_24679 q h24660 (Nat.lt_succ_iff.mp h24680) hq hm
  rcases Nat.lt_or_ge q 24700 with h24700 | h24700
  · exact exists_block_24680_24699 q h24680 (Nat.lt_succ_iff.mp h24700) hq hm
  rcases Nat.lt_or_ge q 24720 with h24720 | h24720
  · exact exists_block_24700_24719 q h24700 (Nat.lt_succ_iff.mp h24720) hq hm
  rcases Nat.lt_or_ge q 24740 with h24740 | h24740
  · exact exists_block_24720_24739 q h24720 (Nat.lt_succ_iff.mp h24740) hq hm
  rcases Nat.lt_or_ge q 24760 with h24760 | h24760
  · exact exists_block_24740_24759 q h24740 (Nat.lt_succ_iff.mp h24760) hq hm
  rcases Nat.lt_or_ge q 24780 with h24780 | h24780
  · exact exists_block_24760_24779 q h24760 (Nat.lt_succ_iff.mp h24780) hq hm
  rcases Nat.lt_or_ge q 24800 with h24800 | h24800
  · exact exists_block_24780_24799 q h24780 (Nat.lt_succ_iff.mp h24800) hq hm
  exact exists_block_24800_24800 q h24800 hN hq hm

def H1 : Prop :=
  ∀ q : ℕ, q.Prime → 23999 < q → q ≤ 24800 → q % 6 = 5 → ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * q

def H2 : Prop :=
  ∀ q : ℕ, q.Prime → 24800 < q → q ≤ 2000000000000000000 → q % 6 = 5 → ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * q

theorem H1_holds : H1 := by
  intro q hq hlo hhi hm
  exact exists_of_range q (by omega) hhi hq hm

theorem main : H1 → H2 → OMA.R_oeis_a092938_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 q hq hlo htop hm
  rcases Nat.lt_or_ge 24800 q with h | h
  · exact h2 q hq h htop hm
  · exact h1 q hq hlo h hm

end OMA.R_oeis_a092938_R1_H2_R1_H2_R1_H1_R1
