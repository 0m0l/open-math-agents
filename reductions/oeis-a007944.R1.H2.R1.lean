import OMAReductions.R_oeis_a007944_R1
import Mathlib

/-
  Every even m with 10000 < m ≤ 10150 is a sum of two primes.
  The leftover is every even m > 10150.
-/

namespace OMA.R_oeis_a007944_R1_H2_R1

private theorem exists_10001 (he : Even 10001) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10001 :=
  absurd he (by decide)
private theorem exists_10002 (he : Even 10002) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10002 :=
  ⟨29, 9973, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10003 (he : Even 10003) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10003 :=
  absurd he (by decide)
private theorem exists_10004 (he : Even 10004) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10004 :=
  ⟨31, 9973, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10005 (he : Even 10005) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10005 :=
  absurd he (by decide)
private theorem exists_10006 (he : Even 10006) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10006 :=
  ⟨83, 9923, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10007 (he : Even 10007) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10007 :=
  absurd he (by decide)
private theorem exists_10008 (he : Even 10008) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10008 :=
  ⟨41, 9967, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10009 (he : Even 10009) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10009 :=
  absurd he (by decide)
private theorem exists_10010 (he : Even 10010) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10010 :=
  ⟨3, 10007, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10011 (he : Even 10011) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10011 :=
  absurd he (by decide)
private theorem exists_10012 (he : Even 10012) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10012 :=
  ⟨3, 10009, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10013 (he : Even 10013) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10013 :=
  absurd he (by decide)
private theorem exists_10014 (he : Even 10014) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10014 :=
  ⟨5, 10009, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10015 (he : Even 10015) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10015 :=
  absurd he (by decide)
private theorem exists_10016 (he : Even 10016) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10016 :=
  ⟨7, 10009, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10017 (he : Even 10017) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10017 :=
  absurd he (by decide)
private theorem exists_10018 (he : Even 10018) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10018 :=
  ⟨11, 10007, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10019 (he : Even 10019) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10019 :=
  absurd he (by decide)
private theorem exists_10020 (he : Even 10020) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10020 :=
  ⟨11, 10009, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10021 (he : Even 10021) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10021 :=
  absurd he (by decide)
private theorem exists_10022 (he : Even 10022) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10022 :=
  ⟨13, 10009, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10023 (he : Even 10023) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10023 :=
  absurd he (by decide)
private theorem exists_10024 (he : Even 10024) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10024 :=
  ⟨17, 10007, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10025 (he : Even 10025) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10025 :=
  absurd he (by decide)
private theorem exists_10026 (he : Even 10026) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10026 :=
  ⟨17, 10009, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10027 (he : Even 10027) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10027 :=
  absurd he (by decide)
private theorem exists_10028 (he : Even 10028) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10028 :=
  ⟨19, 10009, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10029 (he : Even 10029) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10029 :=
  absurd he (by decide)
private theorem exists_10030 (he : Even 10030) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10030 :=
  ⟨23, 10007, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10031 (he : Even 10031) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10031 :=
  absurd he (by decide)
private theorem exists_10032 (he : Even 10032) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10032 :=
  ⟨23, 10009, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10033 (he : Even 10033) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10033 :=
  absurd he (by decide)
private theorem exists_10034 (he : Even 10034) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10034 :=
  ⟨61, 9973, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10035 (he : Even 10035) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10035 :=
  absurd he (by decide)
private theorem exists_10036 (he : Even 10036) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10036 :=
  ⟨29, 10007, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10037 (he : Even 10037) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10037 :=
  absurd he (by decide)
private theorem exists_10038 (he : Even 10038) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10038 :=
  ⟨29, 10009, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10039 (he : Even 10039) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10039 :=
  absurd he (by decide)
private theorem exists_10040 (he : Even 10040) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10040 :=
  ⟨3, 10037, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10041 (he : Even 10041) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10041 :=
  absurd he (by decide)
private theorem exists_10042 (he : Even 10042) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10042 :=
  ⟨3, 10039, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10043 (he : Even 10043) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10043 :=
  absurd he (by decide)
private theorem exists_10044 (he : Even 10044) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10044 :=
  ⟨5, 10039, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10045 (he : Even 10045) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10045 :=
  absurd he (by decide)
private theorem exists_10046 (he : Even 10046) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10046 :=
  ⟨7, 10039, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10047 (he : Even 10047) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10047 :=
  absurd he (by decide)
private theorem exists_10048 (he : Even 10048) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10048 :=
  ⟨11, 10037, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10049 (he : Even 10049) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10049 :=
  absurd he (by decide)
private theorem exists_10050 (he : Even 10050) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10050 :=
  ⟨11, 10039, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10051 (he : Even 10051) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10051 :=
  absurd he (by decide)
private theorem exists_10052 (he : Even 10052) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10052 :=
  ⟨13, 10039, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10053 (he : Even 10053) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10053 :=
  absurd he (by decide)
private theorem exists_10054 (he : Even 10054) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10054 :=
  ⟨17, 10037, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10055 (he : Even 10055) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10055 :=
  absurd he (by decide)
private theorem exists_10056 (he : Even 10056) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10056 :=
  ⟨17, 10039, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10057 (he : Even 10057) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10057 :=
  absurd he (by decide)
private theorem exists_10058 (he : Even 10058) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10058 :=
  ⟨19, 10039, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10059 (he : Even 10059) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10059 :=
  absurd he (by decide)
private theorem exists_10060 (he : Even 10060) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10060 :=
  ⟨23, 10037, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10061 (he : Even 10061) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10061 :=
  absurd he (by decide)
private theorem exists_10062 (he : Even 10062) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10062 :=
  ⟨23, 10039, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10063 (he : Even 10063) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10063 :=
  absurd he (by decide)
private theorem exists_10064 (he : Even 10064) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10064 :=
  ⟨3, 10061, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10065 (he : Even 10065) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10065 :=
  absurd he (by decide)
private theorem exists_10066 (he : Even 10066) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10066 :=
  ⟨5, 10061, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10067 (he : Even 10067) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10067 :=
  absurd he (by decide)
private theorem exists_10068 (he : Even 10068) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10068 :=
  ⟨7, 10061, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10069 (he : Even 10069) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10069 :=
  absurd he (by decide)
private theorem exists_10070 (he : Even 10070) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10070 :=
  ⟨3, 10067, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10071 (he : Even 10071) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10071 :=
  absurd he (by decide)
private theorem exists_10072 (he : Even 10072) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10072 :=
  ⟨3, 10069, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10073 (he : Even 10073) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10073 :=
  absurd he (by decide)
private theorem exists_10074 (he : Even 10074) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10074 :=
  ⟨5, 10069, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10075 (he : Even 10075) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10075 :=
  absurd he (by decide)
private theorem exists_10076 (he : Even 10076) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10076 :=
  ⟨7, 10069, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10077 (he : Even 10077) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10077 :=
  absurd he (by decide)
private theorem exists_10078 (he : Even 10078) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10078 :=
  ⟨11, 10067, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10079 (he : Even 10079) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10079 :=
  absurd he (by decide)
private theorem exists_10080 (he : Even 10080) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10080 :=
  ⟨11, 10069, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10081 (he : Even 10081) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10081 :=
  absurd he (by decide)
private theorem exists_10082 (he : Even 10082) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10082 :=
  ⟨3, 10079, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10083 (he : Even 10083) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10083 :=
  absurd he (by decide)
private theorem exists_10084 (he : Even 10084) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10084 :=
  ⟨5, 10079, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10085 (he : Even 10085) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10085 :=
  absurd he (by decide)
private theorem exists_10086 (he : Even 10086) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10086 :=
  ⟨7, 10079, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10087 (he : Even 10087) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10087 :=
  absurd he (by decide)
private theorem exists_10088 (he : Even 10088) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10088 :=
  ⟨19, 10069, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10089 (he : Even 10089) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10089 :=
  absurd he (by decide)
private theorem exists_10090 (he : Even 10090) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10090 :=
  ⟨11, 10079, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10091 (he : Even 10091) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10091 :=
  absurd he (by decide)
private theorem exists_10092 (he : Even 10092) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10092 :=
  ⟨13, 10079, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10093 (he : Even 10093) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10093 :=
  absurd he (by decide)
private theorem exists_10094 (he : Even 10094) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10094 :=
  ⟨3, 10091, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10095 (he : Even 10095) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10095 :=
  absurd he (by decide)
private theorem exists_10096 (he : Even 10096) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10096 :=
  ⟨3, 10093, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10097 (he : Even 10097) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10097 :=
  absurd he (by decide)
private theorem exists_10098 (he : Even 10098) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10098 :=
  ⟨5, 10093, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10099 (he : Even 10099) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10099 :=
  absurd he (by decide)
private theorem exists_10100 (he : Even 10100) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10100 :=
  ⟨7, 10093, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10101 (he : Even 10101) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10101 :=
  absurd he (by decide)
private theorem exists_10102 (he : Even 10102) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10102 :=
  ⟨3, 10099, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10103 (he : Even 10103) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10103 :=
  absurd he (by decide)
private theorem exists_10104 (he : Even 10104) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10104 :=
  ⟨5, 10099, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10105 (he : Even 10105) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10105 :=
  absurd he (by decide)
private theorem exists_10106 (he : Even 10106) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10106 :=
  ⟨3, 10103, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10107 (he : Even 10107) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10107 :=
  absurd he (by decide)
private theorem exists_10108 (he : Even 10108) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10108 :=
  ⟨5, 10103, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10109 (he : Even 10109) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10109 :=
  absurd he (by decide)
private theorem exists_10110 (he : Even 10110) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10110 :=
  ⟨7, 10103, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10111 (he : Even 10111) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10111 :=
  absurd he (by decide)
private theorem exists_10112 (he : Even 10112) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10112 :=
  ⟨13, 10099, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10113 (he : Even 10113) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10113 :=
  absurd he (by decide)
private theorem exists_10114 (he : Even 10114) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10114 :=
  ⟨3, 10111, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10115 (he : Even 10115) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10115 :=
  absurd he (by decide)
private theorem exists_10116 (he : Even 10116) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10116 :=
  ⟨5, 10111, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10117 (he : Even 10117) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10117 :=
  absurd he (by decide)
private theorem exists_10118 (he : Even 10118) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10118 :=
  ⟨7, 10111, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10119 (he : Even 10119) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10119 :=
  absurd he (by decide)
private theorem exists_10120 (he : Even 10120) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10120 :=
  ⟨17, 10103, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10121 (he : Even 10121) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10121 :=
  absurd he (by decide)
private theorem exists_10122 (he : Even 10122) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10122 :=
  ⟨11, 10111, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10123 (he : Even 10123) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10123 :=
  absurd he (by decide)
private theorem exists_10124 (he : Even 10124) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10124 :=
  ⟨13, 10111, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10125 (he : Even 10125) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10125 :=
  absurd he (by decide)
private theorem exists_10126 (he : Even 10126) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10126 :=
  ⟨23, 10103, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10127 (he : Even 10127) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10127 :=
  absurd he (by decide)
private theorem exists_10128 (he : Even 10128) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10128 :=
  ⟨17, 10111, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10129 (he : Even 10129) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10129 :=
  absurd he (by decide)
private theorem exists_10130 (he : Even 10130) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10130 :=
  ⟨19, 10111, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10131 (he : Even 10131) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10131 :=
  absurd he (by decide)
private theorem exists_10132 (he : Even 10132) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10132 :=
  ⟨29, 10103, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10133 (he : Even 10133) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10133 :=
  absurd he (by decide)
private theorem exists_10134 (he : Even 10134) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10134 :=
  ⟨23, 10111, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10135 (he : Even 10135) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10135 :=
  absurd he (by decide)
private theorem exists_10136 (he : Even 10136) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10136 :=
  ⟨3, 10133, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10137 (he : Even 10137) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10137 :=
  absurd he (by decide)
private theorem exists_10138 (he : Even 10138) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10138 :=
  ⟨5, 10133, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10139 (he : Even 10139) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10139 :=
  absurd he (by decide)
private theorem exists_10140 (he : Even 10140) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10140 :=
  ⟨7, 10133, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10141 (he : Even 10141) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10141 :=
  absurd he (by decide)
private theorem exists_10142 (he : Even 10142) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10142 :=
  ⟨3, 10139, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10143 (he : Even 10143) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10143 :=
  absurd he (by decide)
private theorem exists_10144 (he : Even 10144) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10144 :=
  ⟨3, 10141, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10145 (he : Even 10145) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10145 :=
  absurd he (by decide)
private theorem exists_10146 (he : Even 10146) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10146 :=
  ⟨5, 10141, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10147 (he : Even 10147) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10147 :=
  absurd he (by decide)
private theorem exists_10148 (he : Even 10148) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10148 :=
  ⟨7, 10141, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10149 (he : Even 10149) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10149 :=
  absurd he (by decide)
private theorem exists_10150 (he : Even 10150) : ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = 10150 :=
  ⟨11, 10139, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_10001_10020 (n : ℕ) (hlo : 10001 ≤ n) (hhi : n ≤ 10020) (he : Even n) :
    ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = n := by
  interval_cases n
  · exact exists_10001 he
  · exact exists_10002 he
  · exact exists_10003 he
  · exact exists_10004 he
  · exact exists_10005 he
  · exact exists_10006 he
  · exact exists_10007 he
  · exact exists_10008 he
  · exact exists_10009 he
  · exact exists_10010 he
  · exact exists_10011 he
  · exact exists_10012 he
  · exact exists_10013 he
  · exact exists_10014 he
  · exact exists_10015 he
  · exact exists_10016 he
  · exact exists_10017 he
  · exact exists_10018 he
  · exact exists_10019 he
  · exact exists_10020 he
private theorem exists_block_10021_10040 (n : ℕ) (hlo : 10021 ≤ n) (hhi : n ≤ 10040) (he : Even n) :
    ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = n := by
  interval_cases n
  · exact exists_10021 he
  · exact exists_10022 he
  · exact exists_10023 he
  · exact exists_10024 he
  · exact exists_10025 he
  · exact exists_10026 he
  · exact exists_10027 he
  · exact exists_10028 he
  · exact exists_10029 he
  · exact exists_10030 he
  · exact exists_10031 he
  · exact exists_10032 he
  · exact exists_10033 he
  · exact exists_10034 he
  · exact exists_10035 he
  · exact exists_10036 he
  · exact exists_10037 he
  · exact exists_10038 he
  · exact exists_10039 he
  · exact exists_10040 he
private theorem exists_block_10041_10060 (n : ℕ) (hlo : 10041 ≤ n) (hhi : n ≤ 10060) (he : Even n) :
    ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = n := by
  interval_cases n
  · exact exists_10041 he
  · exact exists_10042 he
  · exact exists_10043 he
  · exact exists_10044 he
  · exact exists_10045 he
  · exact exists_10046 he
  · exact exists_10047 he
  · exact exists_10048 he
  · exact exists_10049 he
  · exact exists_10050 he
  · exact exists_10051 he
  · exact exists_10052 he
  · exact exists_10053 he
  · exact exists_10054 he
  · exact exists_10055 he
  · exact exists_10056 he
  · exact exists_10057 he
  · exact exists_10058 he
  · exact exists_10059 he
  · exact exists_10060 he
private theorem exists_block_10061_10080 (n : ℕ) (hlo : 10061 ≤ n) (hhi : n ≤ 10080) (he : Even n) :
    ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = n := by
  interval_cases n
  · exact exists_10061 he
  · exact exists_10062 he
  · exact exists_10063 he
  · exact exists_10064 he
  · exact exists_10065 he
  · exact exists_10066 he
  · exact exists_10067 he
  · exact exists_10068 he
  · exact exists_10069 he
  · exact exists_10070 he
  · exact exists_10071 he
  · exact exists_10072 he
  · exact exists_10073 he
  · exact exists_10074 he
  · exact exists_10075 he
  · exact exists_10076 he
  · exact exists_10077 he
  · exact exists_10078 he
  · exact exists_10079 he
  · exact exists_10080 he
private theorem exists_block_10081_10100 (n : ℕ) (hlo : 10081 ≤ n) (hhi : n ≤ 10100) (he : Even n) :
    ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = n := by
  interval_cases n
  · exact exists_10081 he
  · exact exists_10082 he
  · exact exists_10083 he
  · exact exists_10084 he
  · exact exists_10085 he
  · exact exists_10086 he
  · exact exists_10087 he
  · exact exists_10088 he
  · exact exists_10089 he
  · exact exists_10090 he
  · exact exists_10091 he
  · exact exists_10092 he
  · exact exists_10093 he
  · exact exists_10094 he
  · exact exists_10095 he
  · exact exists_10096 he
  · exact exists_10097 he
  · exact exists_10098 he
  · exact exists_10099 he
  · exact exists_10100 he
private theorem exists_block_10101_10120 (n : ℕ) (hlo : 10101 ≤ n) (hhi : n ≤ 10120) (he : Even n) :
    ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = n := by
  interval_cases n
  · exact exists_10101 he
  · exact exists_10102 he
  · exact exists_10103 he
  · exact exists_10104 he
  · exact exists_10105 he
  · exact exists_10106 he
  · exact exists_10107 he
  · exact exists_10108 he
  · exact exists_10109 he
  · exact exists_10110 he
  · exact exists_10111 he
  · exact exists_10112 he
  · exact exists_10113 he
  · exact exists_10114 he
  · exact exists_10115 he
  · exact exists_10116 he
  · exact exists_10117 he
  · exact exists_10118 he
  · exact exists_10119 he
  · exact exists_10120 he
private theorem exists_block_10121_10140 (n : ℕ) (hlo : 10121 ≤ n) (hhi : n ≤ 10140) (he : Even n) :
    ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = n := by
  interval_cases n
  · exact exists_10121 he
  · exact exists_10122 he
  · exact exists_10123 he
  · exact exists_10124 he
  · exact exists_10125 he
  · exact exists_10126 he
  · exact exists_10127 he
  · exact exists_10128 he
  · exact exists_10129 he
  · exact exists_10130 he
  · exact exists_10131 he
  · exact exists_10132 he
  · exact exists_10133 he
  · exact exists_10134 he
  · exact exists_10135 he
  · exact exists_10136 he
  · exact exists_10137 he
  · exact exists_10138 he
  · exact exists_10139 he
  · exact exists_10140 he
private theorem exists_block_10141_10150 (n : ℕ) (hlo : 10141 ≤ n) (hhi : n ≤ 10150) (he : Even n) :
    ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = n := by
  interval_cases n
  · exact exists_10141 he
  · exact exists_10142 he
  · exact exists_10143 he
  · exact exists_10144 he
  · exact exists_10145 he
  · exact exists_10146 he
  · exact exists_10147 he
  · exact exists_10148 he
  · exact exists_10149 he
  · exact exists_10150 he

private theorem exists_of_range (n : ℕ) (hn : 10000 < n) (hN : n ≤ 10150) (he : Even n) :
    ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = n := by
  rcases Nat.lt_or_ge n 10021 with h10021 | h10021
  · exact exists_block_10001_10020 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h10021) he
  rcases Nat.lt_or_ge n 10041 with h10041 | h10041
  · exact exists_block_10021_10040 n h10021 (Nat.lt_succ_iff.mp h10041) he
  rcases Nat.lt_or_ge n 10061 with h10061 | h10061
  · exact exists_block_10041_10060 n h10041 (Nat.lt_succ_iff.mp h10061) he
  rcases Nat.lt_or_ge n 10081 with h10081 | h10081
  · exact exists_block_10061_10080 n h10061 (Nat.lt_succ_iff.mp h10081) he
  rcases Nat.lt_or_ge n 10101 with h10101 | h10101
  · exact exists_block_10081_10100 n h10081 (Nat.lt_succ_iff.mp h10101) he
  rcases Nat.lt_or_ge n 10121 with h10121 | h10121
  · exact exists_block_10101_10120 n h10101 (Nat.lt_succ_iff.mp h10121) he
  rcases Nat.lt_or_ge n 10141 with h10141 | h10141
  · exact exists_block_10121_10140 n h10121 (Nat.lt_succ_iff.mp h10141) he
  exact exists_block_10141_10150 n h10141 hN he

def H1 : Prop :=
  ∀ n : ℕ, 10000 < n → n ≤ 10150 → Even n → ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = n

def H2 : Prop :=
  ∀ n : ℕ, 10150 < n → Even n → ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = n

theorem H1_holds : H1 := by
  intro n hn hN he
  exact exists_of_range n hn hN he

theorem main : H1 → H2 → OMA.R_oeis_a007944_R1.H2 := by
  intro h1 h2 n hn he
  rcases Nat.lt_or_ge 10150 n with h | h
  · exact h2 n h he
  · exact h1 n hn h he

end OMA.R_oeis_a007944_R1_H2_R1
