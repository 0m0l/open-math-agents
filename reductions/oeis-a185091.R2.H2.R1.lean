import OMAReductions.R_oeis_a185091_R2
import Mathlib

/-
  Every odd N with 3 ∣ N and 10001 < N ≤ 10151 is p + 2q with p, q prime.
  The leftover is every such N > 10151.
-/

namespace OMA.R_oeis_a185091_R2_H2_R1

private theorem exists_10002 (ho : Odd 10002) (h3 : 3 ∣ 10002) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10002 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_10003 (ho : Odd 10003) (h3 : 3 ∣ 10003) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10003 = p + 2 * q :=
  absurd h3 (by norm_num)
private theorem exists_10004 (ho : Odd 10004) (h3 : 3 ∣ 10004) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10004 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_10005 (ho : Odd 10005) (h3 : 3 ∣ 10005) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10005 = p + 2 * q :=
  ⟨9967, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10006 (ho : Odd 10006) (h3 : 3 ∣ 10006) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10006 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_10007 (ho : Odd 10007) (h3 : 3 ∣ 10007) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10007 = p + 2 * q :=
  absurd h3 (by norm_num)
private theorem exists_10008 (ho : Odd 10008) (h3 : 3 ∣ 10008) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10008 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_10009 (ho : Odd 10009) (h3 : 3 ∣ 10009) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10009 = p + 2 * q :=
  absurd h3 (by norm_num)
private theorem exists_10010 (ho : Odd 10010) (h3 : 3 ∣ 10010) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10010 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_10011 (ho : Odd 10011) (h3 : 3 ∣ 10011) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10011 = p + 2 * q :=
  ⟨10007, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10012 (ho : Odd 10012) (h3 : 3 ∣ 10012) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10012 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_10013 (ho : Odd 10013) (h3 : 3 ∣ 10013) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10013 = p + 2 * q :=
  absurd h3 (by norm_num)
private theorem exists_10014 (ho : Odd 10014) (h3 : 3 ∣ 10014) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10014 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_10015 (ho : Odd 10015) (h3 : 3 ∣ 10015) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10015 = p + 2 * q :=
  absurd h3 (by norm_num)
private theorem exists_10016 (ho : Odd 10016) (h3 : 3 ∣ 10016) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10016 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_10017 (ho : Odd 10017) (h3 : 3 ∣ 10017) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10017 = p + 2 * q :=
  ⟨10007, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10018 (ho : Odd 10018) (h3 : 3 ∣ 10018) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10018 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_10019 (ho : Odd 10019) (h3 : 3 ∣ 10019) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10019 = p + 2 * q :=
  absurd h3 (by norm_num)
private theorem exists_10020 (ho : Odd 10020) (h3 : 3 ∣ 10020) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10020 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_10021 (ho : Odd 10021) (h3 : 3 ∣ 10021) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10021 = p + 2 * q :=
  absurd h3 (by norm_num)
private theorem exists_10022 (ho : Odd 10022) (h3 : 3 ∣ 10022) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10022 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_10023 (ho : Odd 10023) (h3 : 3 ∣ 10023) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10023 = p + 2 * q :=
  ⟨10009, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10024 (ho : Odd 10024) (h3 : 3 ∣ 10024) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10024 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_10025 (ho : Odd 10025) (h3 : 3 ∣ 10025) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10025 = p + 2 * q :=
  absurd h3 (by norm_num)
private theorem exists_10026 (ho : Odd 10026) (h3 : 3 ∣ 10026) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10026 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_10027 (ho : Odd 10027) (h3 : 3 ∣ 10027) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10027 = p + 2 * q :=
  absurd h3 (by norm_num)
private theorem exists_10028 (ho : Odd 10028) (h3 : 3 ∣ 10028) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10028 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_10029 (ho : Odd 10029) (h3 : 3 ∣ 10029) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10029 = p + 2 * q :=
  ⟨10007, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10030 (ho : Odd 10030) (h3 : 3 ∣ 10030) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10030 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_10031 (ho : Odd 10031) (h3 : 3 ∣ 10031) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10031 = p + 2 * q :=
  absurd h3 (by norm_num)
private theorem exists_10032 (ho : Odd 10032) (h3 : 3 ∣ 10032) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10032 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_10033 (ho : Odd 10033) (h3 : 3 ∣ 10033) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10033 = p + 2 * q :=
  absurd h3 (by norm_num)
private theorem exists_10034 (ho : Odd 10034) (h3 : 3 ∣ 10034) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10034 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_10035 (ho : Odd 10035) (h3 : 3 ∣ 10035) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10035 = p + 2 * q :=
  ⟨10009, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10036 (ho : Odd 10036) (h3 : 3 ∣ 10036) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10036 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_10037 (ho : Odd 10037) (h3 : 3 ∣ 10037) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10037 = p + 2 * q :=
  absurd h3 (by norm_num)
private theorem exists_10038 (ho : Odd 10038) (h3 : 3 ∣ 10038) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10038 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_10039 (ho : Odd 10039) (h3 : 3 ∣ 10039) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10039 = p + 2 * q :=
  absurd h3 (by norm_num)
private theorem exists_10040 (ho : Odd 10040) (h3 : 3 ∣ 10040) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10040 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_10041 (ho : Odd 10041) (h3 : 3 ∣ 10041) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10041 = p + 2 * q :=
  ⟨10037, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10042 (ho : Odd 10042) (h3 : 3 ∣ 10042) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10042 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_10043 (ho : Odd 10043) (h3 : 3 ∣ 10043) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10043 = p + 2 * q :=
  absurd h3 (by norm_num)
private theorem exists_10044 (ho : Odd 10044) (h3 : 3 ∣ 10044) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10044 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_10045 (ho : Odd 10045) (h3 : 3 ∣ 10045) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10045 = p + 2 * q :=
  absurd h3 (by norm_num)
private theorem exists_10046 (ho : Odd 10046) (h3 : 3 ∣ 10046) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10046 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_10047 (ho : Odd 10047) (h3 : 3 ∣ 10047) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10047 = p + 2 * q :=
  ⟨10037, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10048 (ho : Odd 10048) (h3 : 3 ∣ 10048) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10048 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_10049 (ho : Odd 10049) (h3 : 3 ∣ 10049) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10049 = p + 2 * q :=
  absurd h3 (by norm_num)
private theorem exists_10050 (ho : Odd 10050) (h3 : 3 ∣ 10050) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10050 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_10051 (ho : Odd 10051) (h3 : 3 ∣ 10051) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10051 = p + 2 * q :=
  absurd h3 (by norm_num)
private theorem exists_10052 (ho : Odd 10052) (h3 : 3 ∣ 10052) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10052 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_10053 (ho : Odd 10053) (h3 : 3 ∣ 10053) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10053 = p + 2 * q :=
  ⟨10039, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10054 (ho : Odd 10054) (h3 : 3 ∣ 10054) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10054 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_10055 (ho : Odd 10055) (h3 : 3 ∣ 10055) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10055 = p + 2 * q :=
  absurd h3 (by norm_num)
private theorem exists_10056 (ho : Odd 10056) (h3 : 3 ∣ 10056) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10056 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_10057 (ho : Odd 10057) (h3 : 3 ∣ 10057) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10057 = p + 2 * q :=
  absurd h3 (by norm_num)
private theorem exists_10058 (ho : Odd 10058) (h3 : 3 ∣ 10058) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10058 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_10059 (ho : Odd 10059) (h3 : 3 ∣ 10059) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10059 = p + 2 * q :=
  ⟨10037, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10060 (ho : Odd 10060) (h3 : 3 ∣ 10060) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10060 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_10061 (ho : Odd 10061) (h3 : 3 ∣ 10061) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10061 = p + 2 * q :=
  absurd h3 (by norm_num)
private theorem exists_10062 (ho : Odd 10062) (h3 : 3 ∣ 10062) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10062 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_10063 (ho : Odd 10063) (h3 : 3 ∣ 10063) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10063 = p + 2 * q :=
  absurd h3 (by norm_num)
private theorem exists_10064 (ho : Odd 10064) (h3 : 3 ∣ 10064) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10064 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_10065 (ho : Odd 10065) (h3 : 3 ∣ 10065) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10065 = p + 2 * q :=
  ⟨10061, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10066 (ho : Odd 10066) (h3 : 3 ∣ 10066) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10066 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_10067 (ho : Odd 10067) (h3 : 3 ∣ 10067) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10067 = p + 2 * q :=
  absurd h3 (by norm_num)
private theorem exists_10068 (ho : Odd 10068) (h3 : 3 ∣ 10068) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10068 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_10069 (ho : Odd 10069) (h3 : 3 ∣ 10069) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10069 = p + 2 * q :=
  absurd h3 (by norm_num)
private theorem exists_10070 (ho : Odd 10070) (h3 : 3 ∣ 10070) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10070 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_10071 (ho : Odd 10071) (h3 : 3 ∣ 10071) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10071 = p + 2 * q :=
  ⟨10067, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10072 (ho : Odd 10072) (h3 : 3 ∣ 10072) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10072 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_10073 (ho : Odd 10073) (h3 : 3 ∣ 10073) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10073 = p + 2 * q :=
  absurd h3 (by norm_num)
private theorem exists_10074 (ho : Odd 10074) (h3 : 3 ∣ 10074) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10074 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_10075 (ho : Odd 10075) (h3 : 3 ∣ 10075) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10075 = p + 2 * q :=
  absurd h3 (by norm_num)
private theorem exists_10076 (ho : Odd 10076) (h3 : 3 ∣ 10076) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10076 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_10077 (ho : Odd 10077) (h3 : 3 ∣ 10077) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10077 = p + 2 * q :=
  ⟨10067, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10078 (ho : Odd 10078) (h3 : 3 ∣ 10078) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10078 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_10079 (ho : Odd 10079) (h3 : 3 ∣ 10079) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10079 = p + 2 * q :=
  absurd h3 (by norm_num)
private theorem exists_10080 (ho : Odd 10080) (h3 : 3 ∣ 10080) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10080 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_10081 (ho : Odd 10081) (h3 : 3 ∣ 10081) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10081 = p + 2 * q :=
  absurd h3 (by norm_num)
private theorem exists_10082 (ho : Odd 10082) (h3 : 3 ∣ 10082) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10082 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_10083 (ho : Odd 10083) (h3 : 3 ∣ 10083) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10083 = p + 2 * q :=
  ⟨10079, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10084 (ho : Odd 10084) (h3 : 3 ∣ 10084) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10084 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_10085 (ho : Odd 10085) (h3 : 3 ∣ 10085) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10085 = p + 2 * q :=
  absurd h3 (by norm_num)
private theorem exists_10086 (ho : Odd 10086) (h3 : 3 ∣ 10086) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10086 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_10087 (ho : Odd 10087) (h3 : 3 ∣ 10087) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10087 = p + 2 * q :=
  absurd h3 (by norm_num)
private theorem exists_10088 (ho : Odd 10088) (h3 : 3 ∣ 10088) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10088 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_10089 (ho : Odd 10089) (h3 : 3 ∣ 10089) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10089 = p + 2 * q :=
  ⟨10079, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10090 (ho : Odd 10090) (h3 : 3 ∣ 10090) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10090 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_10091 (ho : Odd 10091) (h3 : 3 ∣ 10091) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10091 = p + 2 * q :=
  absurd h3 (by norm_num)
private theorem exists_10092 (ho : Odd 10092) (h3 : 3 ∣ 10092) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10092 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_10093 (ho : Odd 10093) (h3 : 3 ∣ 10093) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10093 = p + 2 * q :=
  absurd h3 (by norm_num)
private theorem exists_10094 (ho : Odd 10094) (h3 : 3 ∣ 10094) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10094 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_10095 (ho : Odd 10095) (h3 : 3 ∣ 10095) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10095 = p + 2 * q :=
  ⟨10091, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10096 (ho : Odd 10096) (h3 : 3 ∣ 10096) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10096 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_10097 (ho : Odd 10097) (h3 : 3 ∣ 10097) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10097 = p + 2 * q :=
  absurd h3 (by norm_num)
private theorem exists_10098 (ho : Odd 10098) (h3 : 3 ∣ 10098) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10098 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_10099 (ho : Odd 10099) (h3 : 3 ∣ 10099) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10099 = p + 2 * q :=
  absurd h3 (by norm_num)
private theorem exists_10100 (ho : Odd 10100) (h3 : 3 ∣ 10100) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10100 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_10101 (ho : Odd 10101) (h3 : 3 ∣ 10101) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10101 = p + 2 * q :=
  ⟨10091, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10102 (ho : Odd 10102) (h3 : 3 ∣ 10102) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10102 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_10103 (ho : Odd 10103) (h3 : 3 ∣ 10103) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10103 = p + 2 * q :=
  absurd h3 (by norm_num)
private theorem exists_10104 (ho : Odd 10104) (h3 : 3 ∣ 10104) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10104 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_10105 (ho : Odd 10105) (h3 : 3 ∣ 10105) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10105 = p + 2 * q :=
  absurd h3 (by norm_num)
private theorem exists_10106 (ho : Odd 10106) (h3 : 3 ∣ 10106) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10106 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_10107 (ho : Odd 10107) (h3 : 3 ∣ 10107) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10107 = p + 2 * q :=
  ⟨10103, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10108 (ho : Odd 10108) (h3 : 3 ∣ 10108) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10108 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_10109 (ho : Odd 10109) (h3 : 3 ∣ 10109) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10109 = p + 2 * q :=
  absurd h3 (by norm_num)
private theorem exists_10110 (ho : Odd 10110) (h3 : 3 ∣ 10110) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10110 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_10111 (ho : Odd 10111) (h3 : 3 ∣ 10111) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10111 = p + 2 * q :=
  absurd h3 (by norm_num)
private theorem exists_10112 (ho : Odd 10112) (h3 : 3 ∣ 10112) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10112 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_10113 (ho : Odd 10113) (h3 : 3 ∣ 10113) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10113 = p + 2 * q :=
  ⟨10103, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10114 (ho : Odd 10114) (h3 : 3 ∣ 10114) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10114 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_10115 (ho : Odd 10115) (h3 : 3 ∣ 10115) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10115 = p + 2 * q :=
  absurd h3 (by norm_num)
private theorem exists_10116 (ho : Odd 10116) (h3 : 3 ∣ 10116) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10116 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_10117 (ho : Odd 10117) (h3 : 3 ∣ 10117) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10117 = p + 2 * q :=
  absurd h3 (by norm_num)
private theorem exists_10118 (ho : Odd 10118) (h3 : 3 ∣ 10118) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10118 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_10119 (ho : Odd 10119) (h3 : 3 ∣ 10119) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10119 = p + 2 * q :=
  ⟨10093, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10120 (ho : Odd 10120) (h3 : 3 ∣ 10120) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10120 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_10121 (ho : Odd 10121) (h3 : 3 ∣ 10121) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10121 = p + 2 * q :=
  absurd h3 (by norm_num)
private theorem exists_10122 (ho : Odd 10122) (h3 : 3 ∣ 10122) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10122 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_10123 (ho : Odd 10123) (h3 : 3 ∣ 10123) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10123 = p + 2 * q :=
  absurd h3 (by norm_num)
private theorem exists_10124 (ho : Odd 10124) (h3 : 3 ∣ 10124) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10124 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_10125 (ho : Odd 10125) (h3 : 3 ∣ 10125) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10125 = p + 2 * q :=
  ⟨10111, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10126 (ho : Odd 10126) (h3 : 3 ∣ 10126) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10126 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_10127 (ho : Odd 10127) (h3 : 3 ∣ 10127) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10127 = p + 2 * q :=
  absurd h3 (by norm_num)
private theorem exists_10128 (ho : Odd 10128) (h3 : 3 ∣ 10128) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10128 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_10129 (ho : Odd 10129) (h3 : 3 ∣ 10129) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10129 = p + 2 * q :=
  absurd h3 (by norm_num)
private theorem exists_10130 (ho : Odd 10130) (h3 : 3 ∣ 10130) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10130 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_10131 (ho : Odd 10131) (h3 : 3 ∣ 10131) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10131 = p + 2 * q :=
  ⟨10093, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10132 (ho : Odd 10132) (h3 : 3 ∣ 10132) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10132 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_10133 (ho : Odd 10133) (h3 : 3 ∣ 10133) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10133 = p + 2 * q :=
  absurd h3 (by norm_num)
private theorem exists_10134 (ho : Odd 10134) (h3 : 3 ∣ 10134) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10134 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_10135 (ho : Odd 10135) (h3 : 3 ∣ 10135) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10135 = p + 2 * q :=
  absurd h3 (by norm_num)
private theorem exists_10136 (ho : Odd 10136) (h3 : 3 ∣ 10136) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10136 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_10137 (ho : Odd 10137) (h3 : 3 ∣ 10137) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10137 = p + 2 * q :=
  ⟨10133, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10138 (ho : Odd 10138) (h3 : 3 ∣ 10138) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10138 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_10139 (ho : Odd 10139) (h3 : 3 ∣ 10139) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10139 = p + 2 * q :=
  absurd h3 (by norm_num)
private theorem exists_10140 (ho : Odd 10140) (h3 : 3 ∣ 10140) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10140 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_10141 (ho : Odd 10141) (h3 : 3 ∣ 10141) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10141 = p + 2 * q :=
  absurd h3 (by norm_num)
private theorem exists_10142 (ho : Odd 10142) (h3 : 3 ∣ 10142) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10142 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_10143 (ho : Odd 10143) (h3 : 3 ∣ 10143) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10143 = p + 2 * q :=
  ⟨10139, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10144 (ho : Odd 10144) (h3 : 3 ∣ 10144) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10144 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_10145 (ho : Odd 10145) (h3 : 3 ∣ 10145) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10145 = p + 2 * q :=
  absurd h3 (by norm_num)
private theorem exists_10146 (ho : Odd 10146) (h3 : 3 ∣ 10146) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10146 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_10147 (ho : Odd 10147) (h3 : 3 ∣ 10147) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10147 = p + 2 * q :=
  absurd h3 (by norm_num)
private theorem exists_10148 (ho : Odd 10148) (h3 : 3 ∣ 10148) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10148 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_10149 (ho : Odd 10149) (h3 : 3 ∣ 10149) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10149 = p + 2 * q :=
  ⟨10139, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10150 (ho : Odd 10150) (h3 : 3 ∣ 10150) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10150 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_10151 (ho : Odd 10151) (h3 : 3 ∣ 10151) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 10151 = p + 2 * q :=
  absurd h3 (by norm_num)
private theorem exists_block_10002_10021 (N : ℕ) (hlo : 10002 ≤ N) (hhi : N ≤ 10021) (ho : Odd N) (h3 : 3 ∣ N) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  interval_cases N
  · exact exists_10002 ho h3
  · exact exists_10003 ho h3
  · exact exists_10004 ho h3
  · exact exists_10005 ho h3
  · exact exists_10006 ho h3
  · exact exists_10007 ho h3
  · exact exists_10008 ho h3
  · exact exists_10009 ho h3
  · exact exists_10010 ho h3
  · exact exists_10011 ho h3
  · exact exists_10012 ho h3
  · exact exists_10013 ho h3
  · exact exists_10014 ho h3
  · exact exists_10015 ho h3
  · exact exists_10016 ho h3
  · exact exists_10017 ho h3
  · exact exists_10018 ho h3
  · exact exists_10019 ho h3
  · exact exists_10020 ho h3
  · exact exists_10021 ho h3
private theorem exists_block_10022_10041 (N : ℕ) (hlo : 10022 ≤ N) (hhi : N ≤ 10041) (ho : Odd N) (h3 : 3 ∣ N) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  interval_cases N
  · exact exists_10022 ho h3
  · exact exists_10023 ho h3
  · exact exists_10024 ho h3
  · exact exists_10025 ho h3
  · exact exists_10026 ho h3
  · exact exists_10027 ho h3
  · exact exists_10028 ho h3
  · exact exists_10029 ho h3
  · exact exists_10030 ho h3
  · exact exists_10031 ho h3
  · exact exists_10032 ho h3
  · exact exists_10033 ho h3
  · exact exists_10034 ho h3
  · exact exists_10035 ho h3
  · exact exists_10036 ho h3
  · exact exists_10037 ho h3
  · exact exists_10038 ho h3
  · exact exists_10039 ho h3
  · exact exists_10040 ho h3
  · exact exists_10041 ho h3
private theorem exists_block_10042_10061 (N : ℕ) (hlo : 10042 ≤ N) (hhi : N ≤ 10061) (ho : Odd N) (h3 : 3 ∣ N) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  interval_cases N
  · exact exists_10042 ho h3
  · exact exists_10043 ho h3
  · exact exists_10044 ho h3
  · exact exists_10045 ho h3
  · exact exists_10046 ho h3
  · exact exists_10047 ho h3
  · exact exists_10048 ho h3
  · exact exists_10049 ho h3
  · exact exists_10050 ho h3
  · exact exists_10051 ho h3
  · exact exists_10052 ho h3
  · exact exists_10053 ho h3
  · exact exists_10054 ho h3
  · exact exists_10055 ho h3
  · exact exists_10056 ho h3
  · exact exists_10057 ho h3
  · exact exists_10058 ho h3
  · exact exists_10059 ho h3
  · exact exists_10060 ho h3
  · exact exists_10061 ho h3
private theorem exists_block_10062_10081 (N : ℕ) (hlo : 10062 ≤ N) (hhi : N ≤ 10081) (ho : Odd N) (h3 : 3 ∣ N) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  interval_cases N
  · exact exists_10062 ho h3
  · exact exists_10063 ho h3
  · exact exists_10064 ho h3
  · exact exists_10065 ho h3
  · exact exists_10066 ho h3
  · exact exists_10067 ho h3
  · exact exists_10068 ho h3
  · exact exists_10069 ho h3
  · exact exists_10070 ho h3
  · exact exists_10071 ho h3
  · exact exists_10072 ho h3
  · exact exists_10073 ho h3
  · exact exists_10074 ho h3
  · exact exists_10075 ho h3
  · exact exists_10076 ho h3
  · exact exists_10077 ho h3
  · exact exists_10078 ho h3
  · exact exists_10079 ho h3
  · exact exists_10080 ho h3
  · exact exists_10081 ho h3
private theorem exists_block_10082_10101 (N : ℕ) (hlo : 10082 ≤ N) (hhi : N ≤ 10101) (ho : Odd N) (h3 : 3 ∣ N) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  interval_cases N
  · exact exists_10082 ho h3
  · exact exists_10083 ho h3
  · exact exists_10084 ho h3
  · exact exists_10085 ho h3
  · exact exists_10086 ho h3
  · exact exists_10087 ho h3
  · exact exists_10088 ho h3
  · exact exists_10089 ho h3
  · exact exists_10090 ho h3
  · exact exists_10091 ho h3
  · exact exists_10092 ho h3
  · exact exists_10093 ho h3
  · exact exists_10094 ho h3
  · exact exists_10095 ho h3
  · exact exists_10096 ho h3
  · exact exists_10097 ho h3
  · exact exists_10098 ho h3
  · exact exists_10099 ho h3
  · exact exists_10100 ho h3
  · exact exists_10101 ho h3
private theorem exists_block_10102_10121 (N : ℕ) (hlo : 10102 ≤ N) (hhi : N ≤ 10121) (ho : Odd N) (h3 : 3 ∣ N) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  interval_cases N
  · exact exists_10102 ho h3
  · exact exists_10103 ho h3
  · exact exists_10104 ho h3
  · exact exists_10105 ho h3
  · exact exists_10106 ho h3
  · exact exists_10107 ho h3
  · exact exists_10108 ho h3
  · exact exists_10109 ho h3
  · exact exists_10110 ho h3
  · exact exists_10111 ho h3
  · exact exists_10112 ho h3
  · exact exists_10113 ho h3
  · exact exists_10114 ho h3
  · exact exists_10115 ho h3
  · exact exists_10116 ho h3
  · exact exists_10117 ho h3
  · exact exists_10118 ho h3
  · exact exists_10119 ho h3
  · exact exists_10120 ho h3
  · exact exists_10121 ho h3
private theorem exists_block_10122_10141 (N : ℕ) (hlo : 10122 ≤ N) (hhi : N ≤ 10141) (ho : Odd N) (h3 : 3 ∣ N) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  interval_cases N
  · exact exists_10122 ho h3
  · exact exists_10123 ho h3
  · exact exists_10124 ho h3
  · exact exists_10125 ho h3
  · exact exists_10126 ho h3
  · exact exists_10127 ho h3
  · exact exists_10128 ho h3
  · exact exists_10129 ho h3
  · exact exists_10130 ho h3
  · exact exists_10131 ho h3
  · exact exists_10132 ho h3
  · exact exists_10133 ho h3
  · exact exists_10134 ho h3
  · exact exists_10135 ho h3
  · exact exists_10136 ho h3
  · exact exists_10137 ho h3
  · exact exists_10138 ho h3
  · exact exists_10139 ho h3
  · exact exists_10140 ho h3
  · exact exists_10141 ho h3
private theorem exists_block_10142_10151 (N : ℕ) (hlo : 10142 ≤ N) (hhi : N ≤ 10151) (ho : Odd N) (h3 : 3 ∣ N) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  interval_cases N
  · exact exists_10142 ho h3
  · exact exists_10143 ho h3
  · exact exists_10144 ho h3
  · exact exists_10145 ho h3
  · exact exists_10146 ho h3
  · exact exists_10147 ho h3
  · exact exists_10148 ho h3
  · exact exists_10149 ho h3
  · exact exists_10150 ho h3
  · exact exists_10151 ho h3

private theorem exists_of_range (N : ℕ) (hn : 10001 < N) (hN : N ≤ 10151) (ho : Odd N) (h3 : 3 ∣ N) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  rcases Nat.lt_or_ge N 10022 with h10022 | h10022
  · exact exists_block_10002_10021 N (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h10022) ho h3
  rcases Nat.lt_or_ge N 10042 with h10042 | h10042
  · exact exists_block_10022_10041 N h10022 (Nat.lt_succ_iff.mp h10042) ho h3
  rcases Nat.lt_or_ge N 10062 with h10062 | h10062
  · exact exists_block_10042_10061 N h10042 (Nat.lt_succ_iff.mp h10062) ho h3
  rcases Nat.lt_or_ge N 10082 with h10082 | h10082
  · exact exists_block_10062_10081 N h10062 (Nat.lt_succ_iff.mp h10082) ho h3
  rcases Nat.lt_or_ge N 10102 with h10102 | h10102
  · exact exists_block_10082_10101 N h10082 (Nat.lt_succ_iff.mp h10102) ho h3
  rcases Nat.lt_or_ge N 10122 with h10122 | h10122
  · exact exists_block_10102_10121 N h10102 (Nat.lt_succ_iff.mp h10122) ho h3
  rcases Nat.lt_or_ge N 10142 with h10142 | h10142
  · exact exists_block_10122_10141 N h10122 (Nat.lt_succ_iff.mp h10142) ho h3
  exact exists_block_10142_10151 N h10142 hN ho h3

def H1 : Prop :=
  ∀ N : ℕ, 10001 < N → N ≤ 10151 → Odd N → 3 ∣ N → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q

def H2 : Prop :=
  ∀ N : ℕ, 10151 < N → Odd N → 3 ∣ N → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q

theorem H1_holds : H1 := by
  intro N hn hN ho h3
  exact exists_of_range N hn hN ho h3

theorem main : H1 → H2 → OMA.R_oeis_a185091_R2.H2 := by
  intro h1 h2 N hN0 ho h3
  rcases Nat.lt_or_ge 10151 N with h | h
  · exact h2 N h ho h3
  · exact h1 N hN0 h ho h3

end OMA.R_oeis_a185091_R2_H2_R1
