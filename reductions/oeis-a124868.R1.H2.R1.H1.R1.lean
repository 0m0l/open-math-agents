import OMAReductions.R_oeis_a124868_R1_H2_R1
import Mathlib

/-
  Every m with 10001 ≤ m ≤ 10150: if m is even, m = a + b with primes a ≤ b.
  The leftover is every m > 10150.
-/

namespace OMA.R_oeis_a124868_R1_H2_R1_H1_R1

private theorem exists_10001 (hE : Even 10001) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10001 :=
  absurd hE (by decide)
private theorem exists_10002 (hE : Even 10002) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10002 :=
  ⟨29, 9973, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10003 (hE : Even 10003) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10003 :=
  absurd hE (by decide)
private theorem exists_10004 (hE : Even 10004) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10004 :=
  ⟨31, 9973, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10005 (hE : Even 10005) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10005 :=
  absurd hE (by decide)
private theorem exists_10006 (hE : Even 10006) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10006 :=
  ⟨83, 9923, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10007 (hE : Even 10007) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10007 :=
  absurd hE (by decide)
private theorem exists_10008 (hE : Even 10008) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10008 :=
  ⟨41, 9967, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10009 (hE : Even 10009) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10009 :=
  absurd hE (by decide)
private theorem exists_10010 (hE : Even 10010) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10010 :=
  ⟨3, 10007, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10011 (hE : Even 10011) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10011 :=
  absurd hE (by decide)
private theorem exists_10012 (hE : Even 10012) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10012 :=
  ⟨3, 10009, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10013 (hE : Even 10013) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10013 :=
  absurd hE (by decide)
private theorem exists_10014 (hE : Even 10014) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10014 :=
  ⟨5, 10009, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10015 (hE : Even 10015) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10015 :=
  absurd hE (by decide)
private theorem exists_10016 (hE : Even 10016) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10016 :=
  ⟨7, 10009, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10017 (hE : Even 10017) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10017 :=
  absurd hE (by decide)
private theorem exists_10018 (hE : Even 10018) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10018 :=
  ⟨11, 10007, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10019 (hE : Even 10019) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10019 :=
  absurd hE (by decide)
private theorem exists_10020 (hE : Even 10020) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10020 :=
  ⟨11, 10009, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10021 (hE : Even 10021) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10021 :=
  absurd hE (by decide)
private theorem exists_10022 (hE : Even 10022) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10022 :=
  ⟨13, 10009, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10023 (hE : Even 10023) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10023 :=
  absurd hE (by decide)
private theorem exists_10024 (hE : Even 10024) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10024 :=
  ⟨17, 10007, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10025 (hE : Even 10025) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10025 :=
  absurd hE (by decide)
private theorem exists_10026 (hE : Even 10026) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10026 :=
  ⟨17, 10009, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10027 (hE : Even 10027) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10027 :=
  absurd hE (by decide)
private theorem exists_10028 (hE : Even 10028) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10028 :=
  ⟨19, 10009, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10029 (hE : Even 10029) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10029 :=
  absurd hE (by decide)
private theorem exists_10030 (hE : Even 10030) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10030 :=
  ⟨23, 10007, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10031 (hE : Even 10031) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10031 :=
  absurd hE (by decide)
private theorem exists_10032 (hE : Even 10032) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10032 :=
  ⟨23, 10009, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10033 (hE : Even 10033) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10033 :=
  absurd hE (by decide)
private theorem exists_10034 (hE : Even 10034) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10034 :=
  ⟨61, 9973, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10035 (hE : Even 10035) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10035 :=
  absurd hE (by decide)
private theorem exists_10036 (hE : Even 10036) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10036 :=
  ⟨29, 10007, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10037 (hE : Even 10037) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10037 :=
  absurd hE (by decide)
private theorem exists_10038 (hE : Even 10038) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10038 :=
  ⟨29, 10009, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10039 (hE : Even 10039) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10039 :=
  absurd hE (by decide)
private theorem exists_10040 (hE : Even 10040) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10040 :=
  ⟨3, 10037, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10041 (hE : Even 10041) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10041 :=
  absurd hE (by decide)
private theorem exists_10042 (hE : Even 10042) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10042 :=
  ⟨3, 10039, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10043 (hE : Even 10043) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10043 :=
  absurd hE (by decide)
private theorem exists_10044 (hE : Even 10044) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10044 :=
  ⟨5, 10039, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10045 (hE : Even 10045) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10045 :=
  absurd hE (by decide)
private theorem exists_10046 (hE : Even 10046) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10046 :=
  ⟨7, 10039, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10047 (hE : Even 10047) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10047 :=
  absurd hE (by decide)
private theorem exists_10048 (hE : Even 10048) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10048 :=
  ⟨11, 10037, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10049 (hE : Even 10049) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10049 :=
  absurd hE (by decide)
private theorem exists_10050 (hE : Even 10050) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10050 :=
  ⟨11, 10039, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10051 (hE : Even 10051) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10051 :=
  absurd hE (by decide)
private theorem exists_10052 (hE : Even 10052) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10052 :=
  ⟨13, 10039, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10053 (hE : Even 10053) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10053 :=
  absurd hE (by decide)
private theorem exists_10054 (hE : Even 10054) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10054 :=
  ⟨17, 10037, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10055 (hE : Even 10055) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10055 :=
  absurd hE (by decide)
private theorem exists_10056 (hE : Even 10056) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10056 :=
  ⟨17, 10039, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10057 (hE : Even 10057) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10057 :=
  absurd hE (by decide)
private theorem exists_10058 (hE : Even 10058) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10058 :=
  ⟨19, 10039, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10059 (hE : Even 10059) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10059 :=
  absurd hE (by decide)
private theorem exists_10060 (hE : Even 10060) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10060 :=
  ⟨23, 10037, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10061 (hE : Even 10061) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10061 :=
  absurd hE (by decide)
private theorem exists_10062 (hE : Even 10062) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10062 :=
  ⟨23, 10039, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10063 (hE : Even 10063) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10063 :=
  absurd hE (by decide)
private theorem exists_10064 (hE : Even 10064) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10064 :=
  ⟨3, 10061, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10065 (hE : Even 10065) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10065 :=
  absurd hE (by decide)
private theorem exists_10066 (hE : Even 10066) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10066 :=
  ⟨5, 10061, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10067 (hE : Even 10067) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10067 :=
  absurd hE (by decide)
private theorem exists_10068 (hE : Even 10068) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10068 :=
  ⟨7, 10061, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10069 (hE : Even 10069) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10069 :=
  absurd hE (by decide)
private theorem exists_10070 (hE : Even 10070) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10070 :=
  ⟨3, 10067, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10071 (hE : Even 10071) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10071 :=
  absurd hE (by decide)
private theorem exists_10072 (hE : Even 10072) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10072 :=
  ⟨3, 10069, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10073 (hE : Even 10073) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10073 :=
  absurd hE (by decide)
private theorem exists_10074 (hE : Even 10074) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10074 :=
  ⟨5, 10069, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10075 (hE : Even 10075) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10075 :=
  absurd hE (by decide)
private theorem exists_10076 (hE : Even 10076) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10076 :=
  ⟨7, 10069, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10077 (hE : Even 10077) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10077 :=
  absurd hE (by decide)
private theorem exists_10078 (hE : Even 10078) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10078 :=
  ⟨11, 10067, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10079 (hE : Even 10079) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10079 :=
  absurd hE (by decide)
private theorem exists_10080 (hE : Even 10080) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10080 :=
  ⟨11, 10069, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10081 (hE : Even 10081) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10081 :=
  absurd hE (by decide)
private theorem exists_10082 (hE : Even 10082) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10082 :=
  ⟨3, 10079, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10083 (hE : Even 10083) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10083 :=
  absurd hE (by decide)
private theorem exists_10084 (hE : Even 10084) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10084 :=
  ⟨5, 10079, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10085 (hE : Even 10085) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10085 :=
  absurd hE (by decide)
private theorem exists_10086 (hE : Even 10086) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10086 :=
  ⟨7, 10079, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10087 (hE : Even 10087) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10087 :=
  absurd hE (by decide)
private theorem exists_10088 (hE : Even 10088) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10088 :=
  ⟨19, 10069, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10089 (hE : Even 10089) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10089 :=
  absurd hE (by decide)
private theorem exists_10090 (hE : Even 10090) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10090 :=
  ⟨11, 10079, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10091 (hE : Even 10091) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10091 :=
  absurd hE (by decide)
private theorem exists_10092 (hE : Even 10092) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10092 :=
  ⟨13, 10079, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10093 (hE : Even 10093) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10093 :=
  absurd hE (by decide)
private theorem exists_10094 (hE : Even 10094) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10094 :=
  ⟨3, 10091, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10095 (hE : Even 10095) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10095 :=
  absurd hE (by decide)
private theorem exists_10096 (hE : Even 10096) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10096 :=
  ⟨3, 10093, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10097 (hE : Even 10097) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10097 :=
  absurd hE (by decide)
private theorem exists_10098 (hE : Even 10098) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10098 :=
  ⟨5, 10093, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10099 (hE : Even 10099) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10099 :=
  absurd hE (by decide)
private theorem exists_10100 (hE : Even 10100) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10100 :=
  ⟨7, 10093, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10101 (hE : Even 10101) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10101 :=
  absurd hE (by decide)
private theorem exists_10102 (hE : Even 10102) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10102 :=
  ⟨3, 10099, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10103 (hE : Even 10103) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10103 :=
  absurd hE (by decide)
private theorem exists_10104 (hE : Even 10104) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10104 :=
  ⟨5, 10099, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10105 (hE : Even 10105) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10105 :=
  absurd hE (by decide)
private theorem exists_10106 (hE : Even 10106) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10106 :=
  ⟨3, 10103, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10107 (hE : Even 10107) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10107 :=
  absurd hE (by decide)
private theorem exists_10108 (hE : Even 10108) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10108 :=
  ⟨5, 10103, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10109 (hE : Even 10109) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10109 :=
  absurd hE (by decide)
private theorem exists_10110 (hE : Even 10110) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10110 :=
  ⟨7, 10103, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10111 (hE : Even 10111) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10111 :=
  absurd hE (by decide)
private theorem exists_10112 (hE : Even 10112) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10112 :=
  ⟨13, 10099, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10113 (hE : Even 10113) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10113 :=
  absurd hE (by decide)
private theorem exists_10114 (hE : Even 10114) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10114 :=
  ⟨3, 10111, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10115 (hE : Even 10115) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10115 :=
  absurd hE (by decide)
private theorem exists_10116 (hE : Even 10116) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10116 :=
  ⟨5, 10111, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10117 (hE : Even 10117) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10117 :=
  absurd hE (by decide)
private theorem exists_10118 (hE : Even 10118) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10118 :=
  ⟨7, 10111, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10119 (hE : Even 10119) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10119 :=
  absurd hE (by decide)
private theorem exists_10120 (hE : Even 10120) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10120 :=
  ⟨17, 10103, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10121 (hE : Even 10121) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10121 :=
  absurd hE (by decide)
private theorem exists_10122 (hE : Even 10122) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10122 :=
  ⟨11, 10111, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10123 (hE : Even 10123) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10123 :=
  absurd hE (by decide)
private theorem exists_10124 (hE : Even 10124) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10124 :=
  ⟨13, 10111, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10125 (hE : Even 10125) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10125 :=
  absurd hE (by decide)
private theorem exists_10126 (hE : Even 10126) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10126 :=
  ⟨23, 10103, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10127 (hE : Even 10127) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10127 :=
  absurd hE (by decide)
private theorem exists_10128 (hE : Even 10128) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10128 :=
  ⟨17, 10111, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10129 (hE : Even 10129) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10129 :=
  absurd hE (by decide)
private theorem exists_10130 (hE : Even 10130) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10130 :=
  ⟨19, 10111, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10131 (hE : Even 10131) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10131 :=
  absurd hE (by decide)
private theorem exists_10132 (hE : Even 10132) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10132 :=
  ⟨29, 10103, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10133 (hE : Even 10133) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10133 :=
  absurd hE (by decide)
private theorem exists_10134 (hE : Even 10134) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10134 :=
  ⟨23, 10111, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10135 (hE : Even 10135) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10135 :=
  absurd hE (by decide)
private theorem exists_10136 (hE : Even 10136) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10136 :=
  ⟨3, 10133, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10137 (hE : Even 10137) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10137 :=
  absurd hE (by decide)
private theorem exists_10138 (hE : Even 10138) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10138 :=
  ⟨5, 10133, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10139 (hE : Even 10139) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10139 :=
  absurd hE (by decide)
private theorem exists_10140 (hE : Even 10140) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10140 :=
  ⟨7, 10133, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10141 (hE : Even 10141) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10141 :=
  absurd hE (by decide)
private theorem exists_10142 (hE : Even 10142) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10142 :=
  ⟨3, 10139, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10143 (hE : Even 10143) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10143 :=
  absurd hE (by decide)
private theorem exists_10144 (hE : Even 10144) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10144 :=
  ⟨3, 10141, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10145 (hE : Even 10145) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10145 :=
  absurd hE (by decide)
private theorem exists_10146 (hE : Even 10146) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10146 :=
  ⟨5, 10141, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10147 (hE : Even 10147) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10147 :=
  absurd hE (by decide)
private theorem exists_10148 (hE : Even 10148) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10148 :=
  ⟨7, 10141, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10149 (hE : Even 10149) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10149 :=
  absurd hE (by decide)
private theorem exists_10150 (hE : Even 10150) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = 10150 :=
  ⟨11, 10139, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_10001_10020 (m : ℕ) (hlo : 10001 ≤ m) (hhi : m ≤ 10020) (hE : Even m) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = m := by
  interval_cases m
  · exact exists_10001 hE
  · exact exists_10002 hE
  · exact exists_10003 hE
  · exact exists_10004 hE
  · exact exists_10005 hE
  · exact exists_10006 hE
  · exact exists_10007 hE
  · exact exists_10008 hE
  · exact exists_10009 hE
  · exact exists_10010 hE
  · exact exists_10011 hE
  · exact exists_10012 hE
  · exact exists_10013 hE
  · exact exists_10014 hE
  · exact exists_10015 hE
  · exact exists_10016 hE
  · exact exists_10017 hE
  · exact exists_10018 hE
  · exact exists_10019 hE
  · exact exists_10020 hE
private theorem exists_block_10021_10040 (m : ℕ) (hlo : 10021 ≤ m) (hhi : m ≤ 10040) (hE : Even m) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = m := by
  interval_cases m
  · exact exists_10021 hE
  · exact exists_10022 hE
  · exact exists_10023 hE
  · exact exists_10024 hE
  · exact exists_10025 hE
  · exact exists_10026 hE
  · exact exists_10027 hE
  · exact exists_10028 hE
  · exact exists_10029 hE
  · exact exists_10030 hE
  · exact exists_10031 hE
  · exact exists_10032 hE
  · exact exists_10033 hE
  · exact exists_10034 hE
  · exact exists_10035 hE
  · exact exists_10036 hE
  · exact exists_10037 hE
  · exact exists_10038 hE
  · exact exists_10039 hE
  · exact exists_10040 hE
private theorem exists_block_10041_10060 (m : ℕ) (hlo : 10041 ≤ m) (hhi : m ≤ 10060) (hE : Even m) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = m := by
  interval_cases m
  · exact exists_10041 hE
  · exact exists_10042 hE
  · exact exists_10043 hE
  · exact exists_10044 hE
  · exact exists_10045 hE
  · exact exists_10046 hE
  · exact exists_10047 hE
  · exact exists_10048 hE
  · exact exists_10049 hE
  · exact exists_10050 hE
  · exact exists_10051 hE
  · exact exists_10052 hE
  · exact exists_10053 hE
  · exact exists_10054 hE
  · exact exists_10055 hE
  · exact exists_10056 hE
  · exact exists_10057 hE
  · exact exists_10058 hE
  · exact exists_10059 hE
  · exact exists_10060 hE
private theorem exists_block_10061_10080 (m : ℕ) (hlo : 10061 ≤ m) (hhi : m ≤ 10080) (hE : Even m) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = m := by
  interval_cases m
  · exact exists_10061 hE
  · exact exists_10062 hE
  · exact exists_10063 hE
  · exact exists_10064 hE
  · exact exists_10065 hE
  · exact exists_10066 hE
  · exact exists_10067 hE
  · exact exists_10068 hE
  · exact exists_10069 hE
  · exact exists_10070 hE
  · exact exists_10071 hE
  · exact exists_10072 hE
  · exact exists_10073 hE
  · exact exists_10074 hE
  · exact exists_10075 hE
  · exact exists_10076 hE
  · exact exists_10077 hE
  · exact exists_10078 hE
  · exact exists_10079 hE
  · exact exists_10080 hE
private theorem exists_block_10081_10100 (m : ℕ) (hlo : 10081 ≤ m) (hhi : m ≤ 10100) (hE : Even m) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = m := by
  interval_cases m
  · exact exists_10081 hE
  · exact exists_10082 hE
  · exact exists_10083 hE
  · exact exists_10084 hE
  · exact exists_10085 hE
  · exact exists_10086 hE
  · exact exists_10087 hE
  · exact exists_10088 hE
  · exact exists_10089 hE
  · exact exists_10090 hE
  · exact exists_10091 hE
  · exact exists_10092 hE
  · exact exists_10093 hE
  · exact exists_10094 hE
  · exact exists_10095 hE
  · exact exists_10096 hE
  · exact exists_10097 hE
  · exact exists_10098 hE
  · exact exists_10099 hE
  · exact exists_10100 hE
private theorem exists_block_10101_10120 (m : ℕ) (hlo : 10101 ≤ m) (hhi : m ≤ 10120) (hE : Even m) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = m := by
  interval_cases m
  · exact exists_10101 hE
  · exact exists_10102 hE
  · exact exists_10103 hE
  · exact exists_10104 hE
  · exact exists_10105 hE
  · exact exists_10106 hE
  · exact exists_10107 hE
  · exact exists_10108 hE
  · exact exists_10109 hE
  · exact exists_10110 hE
  · exact exists_10111 hE
  · exact exists_10112 hE
  · exact exists_10113 hE
  · exact exists_10114 hE
  · exact exists_10115 hE
  · exact exists_10116 hE
  · exact exists_10117 hE
  · exact exists_10118 hE
  · exact exists_10119 hE
  · exact exists_10120 hE
private theorem exists_block_10121_10140 (m : ℕ) (hlo : 10121 ≤ m) (hhi : m ≤ 10140) (hE : Even m) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = m := by
  interval_cases m
  · exact exists_10121 hE
  · exact exists_10122 hE
  · exact exists_10123 hE
  · exact exists_10124 hE
  · exact exists_10125 hE
  · exact exists_10126 hE
  · exact exists_10127 hE
  · exact exists_10128 hE
  · exact exists_10129 hE
  · exact exists_10130 hE
  · exact exists_10131 hE
  · exact exists_10132 hE
  · exact exists_10133 hE
  · exact exists_10134 hE
  · exact exists_10135 hE
  · exact exists_10136 hE
  · exact exists_10137 hE
  · exact exists_10138 hE
  · exact exists_10139 hE
  · exact exists_10140 hE
private theorem exists_block_10141_10150 (m : ℕ) (hlo : 10141 ≤ m) (hhi : m ≤ 10150) (hE : Even m) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = m := by
  interval_cases m
  · exact exists_10141 hE
  · exact exists_10142 hE
  · exact exists_10143 hE
  · exact exists_10144 hE
  · exact exists_10145 hE
  · exact exists_10146 hE
  · exact exists_10147 hE
  · exact exists_10148 hE
  · exact exists_10149 hE
  · exact exists_10150 hE

private theorem exists_of_range (m : ℕ) (hn : 10000 < m) (hN : m ≤ 10150) (hE : Even m) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = m := by
  rcases Nat.lt_or_ge m 10021 with h10021 | h10021
  · exact exists_block_10001_10020 m (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h10021) hE
  rcases Nat.lt_or_ge m 10041 with h10041 | h10041
  · exact exists_block_10021_10040 m h10021 (Nat.lt_succ_iff.mp h10041) hE
  rcases Nat.lt_or_ge m 10061 with h10061 | h10061
  · exact exists_block_10041_10060 m h10041 (Nat.lt_succ_iff.mp h10061) hE
  rcases Nat.lt_or_ge m 10081 with h10081 | h10081
  · exact exists_block_10061_10080 m h10061 (Nat.lt_succ_iff.mp h10081) hE
  rcases Nat.lt_or_ge m 10101 with h10101 | h10101
  · exact exists_block_10081_10100 m h10081 (Nat.lt_succ_iff.mp h10101) hE
  rcases Nat.lt_or_ge m 10121 with h10121 | h10121
  · exact exists_block_10101_10120 m h10101 (Nat.lt_succ_iff.mp h10121) hE
  rcases Nat.lt_or_ge m 10141 with h10141 | h10141
  · exact exists_block_10121_10140 m h10121 (Nat.lt_succ_iff.mp h10141) hE
  exact exists_block_10141_10150 m h10141 hN hE

def H1 : Prop :=
  ∀ m : ℕ, 10000 < m → m ≤ 10150 → Even m → ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = m

def H2 : Prop :=
  ∀ m : ℕ, 10150 < m → Even m → ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = m

theorem H1_holds : H1 := by
  intro m hn hN hE
  exact exists_of_range m hn hN hE

theorem main : H1 → H2 → OMA.R_oeis_a124868_R1_H2_R1.H1 := by
  intro h1 h2 m hE hl
  rcases Nat.lt_or_ge 10150 m with h | h
  · exact h2 m h hE
  · exact h1 m hl h hE

end OMA.R_oeis_a124868_R1_H2_R1_H1_R1
