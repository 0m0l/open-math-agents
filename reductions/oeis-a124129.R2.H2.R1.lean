import OMAReductions.R_oeis_a124129_R2
import Mathlib

/-
  Every p with 10001 ≤ p ≤ 10150: if p is prime there is a prime q > p with (q - p)^2 < p.
  The leftover is every p > 10150.
-/

namespace OMA.R_oeis_a124129_R2_H2_R1

private theorem exists_10001 (hp : Nat.Prime 10001) : ∃ q : ℕ, q.Prime ∧ 10001 < q ∧ (q - 10001) ^ 2 < 10001 :=
  absurd hp (by norm_num)
private theorem exists_10002 (hp : Nat.Prime 10002) : ∃ q : ℕ, q.Prime ∧ 10002 < q ∧ (q - 10002) ^ 2 < 10002 :=
  absurd hp (by norm_num)
private theorem exists_10003 (hp : Nat.Prime 10003) : ∃ q : ℕ, q.Prime ∧ 10003 < q ∧ (q - 10003) ^ 2 < 10003 :=
  absurd hp (by norm_num)
private theorem exists_10004 (hp : Nat.Prime 10004) : ∃ q : ℕ, q.Prime ∧ 10004 < q ∧ (q - 10004) ^ 2 < 10004 :=
  absurd hp (by norm_num)
private theorem exists_10005 (hp : Nat.Prime 10005) : ∃ q : ℕ, q.Prime ∧ 10005 < q ∧ (q - 10005) ^ 2 < 10005 :=
  absurd hp (by norm_num)
private theorem exists_10006 (hp : Nat.Prime 10006) : ∃ q : ℕ, q.Prime ∧ 10006 < q ∧ (q - 10006) ^ 2 < 10006 :=
  absurd hp (by norm_num)
private theorem exists_10007 (hp : Nat.Prime 10007) : ∃ q : ℕ, q.Prime ∧ 10007 < q ∧ (q - 10007) ^ 2 < 10007 :=
  ⟨10009, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10008 (hp : Nat.Prime 10008) : ∃ q : ℕ, q.Prime ∧ 10008 < q ∧ (q - 10008) ^ 2 < 10008 :=
  absurd hp (by norm_num)
private theorem exists_10009 (hp : Nat.Prime 10009) : ∃ q : ℕ, q.Prime ∧ 10009 < q ∧ (q - 10009) ^ 2 < 10009 :=
  ⟨10037, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10010 (hp : Nat.Prime 10010) : ∃ q : ℕ, q.Prime ∧ 10010 < q ∧ (q - 10010) ^ 2 < 10010 :=
  absurd hp (by norm_num)
private theorem exists_10011 (hp : Nat.Prime 10011) : ∃ q : ℕ, q.Prime ∧ 10011 < q ∧ (q - 10011) ^ 2 < 10011 :=
  absurd hp (by norm_num)
private theorem exists_10012 (hp : Nat.Prime 10012) : ∃ q : ℕ, q.Prime ∧ 10012 < q ∧ (q - 10012) ^ 2 < 10012 :=
  absurd hp (by norm_num)
private theorem exists_10013 (hp : Nat.Prime 10013) : ∃ q : ℕ, q.Prime ∧ 10013 < q ∧ (q - 10013) ^ 2 < 10013 :=
  absurd hp (by norm_num)
private theorem exists_10014 (hp : Nat.Prime 10014) : ∃ q : ℕ, q.Prime ∧ 10014 < q ∧ (q - 10014) ^ 2 < 10014 :=
  absurd hp (by norm_num)
private theorem exists_10015 (hp : Nat.Prime 10015) : ∃ q : ℕ, q.Prime ∧ 10015 < q ∧ (q - 10015) ^ 2 < 10015 :=
  absurd hp (by norm_num)
private theorem exists_10016 (hp : Nat.Prime 10016) : ∃ q : ℕ, q.Prime ∧ 10016 < q ∧ (q - 10016) ^ 2 < 10016 :=
  absurd hp (by norm_num)
private theorem exists_10017 (hp : Nat.Prime 10017) : ∃ q : ℕ, q.Prime ∧ 10017 < q ∧ (q - 10017) ^ 2 < 10017 :=
  absurd hp (by norm_num)
private theorem exists_10018 (hp : Nat.Prime 10018) : ∃ q : ℕ, q.Prime ∧ 10018 < q ∧ (q - 10018) ^ 2 < 10018 :=
  absurd hp (by norm_num)
private theorem exists_10019 (hp : Nat.Prime 10019) : ∃ q : ℕ, q.Prime ∧ 10019 < q ∧ (q - 10019) ^ 2 < 10019 :=
  absurd hp (by norm_num)
private theorem exists_10020 (hp : Nat.Prime 10020) : ∃ q : ℕ, q.Prime ∧ 10020 < q ∧ (q - 10020) ^ 2 < 10020 :=
  absurd hp (by norm_num)
private theorem exists_10021 (hp : Nat.Prime 10021) : ∃ q : ℕ, q.Prime ∧ 10021 < q ∧ (q - 10021) ^ 2 < 10021 :=
  absurd hp (by norm_num)
private theorem exists_10022 (hp : Nat.Prime 10022) : ∃ q : ℕ, q.Prime ∧ 10022 < q ∧ (q - 10022) ^ 2 < 10022 :=
  absurd hp (by norm_num)
private theorem exists_10023 (hp : Nat.Prime 10023) : ∃ q : ℕ, q.Prime ∧ 10023 < q ∧ (q - 10023) ^ 2 < 10023 :=
  absurd hp (by norm_num)
private theorem exists_10024 (hp : Nat.Prime 10024) : ∃ q : ℕ, q.Prime ∧ 10024 < q ∧ (q - 10024) ^ 2 < 10024 :=
  absurd hp (by norm_num)
private theorem exists_10025 (hp : Nat.Prime 10025) : ∃ q : ℕ, q.Prime ∧ 10025 < q ∧ (q - 10025) ^ 2 < 10025 :=
  absurd hp (by norm_num)
private theorem exists_10026 (hp : Nat.Prime 10026) : ∃ q : ℕ, q.Prime ∧ 10026 < q ∧ (q - 10026) ^ 2 < 10026 :=
  absurd hp (by norm_num)
private theorem exists_10027 (hp : Nat.Prime 10027) : ∃ q : ℕ, q.Prime ∧ 10027 < q ∧ (q - 10027) ^ 2 < 10027 :=
  absurd hp (by norm_num)
private theorem exists_10028 (hp : Nat.Prime 10028) : ∃ q : ℕ, q.Prime ∧ 10028 < q ∧ (q - 10028) ^ 2 < 10028 :=
  absurd hp (by norm_num)
private theorem exists_10029 (hp : Nat.Prime 10029) : ∃ q : ℕ, q.Prime ∧ 10029 < q ∧ (q - 10029) ^ 2 < 10029 :=
  absurd hp (by norm_num)
private theorem exists_10030 (hp : Nat.Prime 10030) : ∃ q : ℕ, q.Prime ∧ 10030 < q ∧ (q - 10030) ^ 2 < 10030 :=
  absurd hp (by norm_num)
private theorem exists_10031 (hp : Nat.Prime 10031) : ∃ q : ℕ, q.Prime ∧ 10031 < q ∧ (q - 10031) ^ 2 < 10031 :=
  absurd hp (by norm_num)
private theorem exists_10032 (hp : Nat.Prime 10032) : ∃ q : ℕ, q.Prime ∧ 10032 < q ∧ (q - 10032) ^ 2 < 10032 :=
  absurd hp (by norm_num)
private theorem exists_10033 (hp : Nat.Prime 10033) : ∃ q : ℕ, q.Prime ∧ 10033 < q ∧ (q - 10033) ^ 2 < 10033 :=
  absurd hp (by norm_num)
private theorem exists_10034 (hp : Nat.Prime 10034) : ∃ q : ℕ, q.Prime ∧ 10034 < q ∧ (q - 10034) ^ 2 < 10034 :=
  absurd hp (by norm_num)
private theorem exists_10035 (hp : Nat.Prime 10035) : ∃ q : ℕ, q.Prime ∧ 10035 < q ∧ (q - 10035) ^ 2 < 10035 :=
  absurd hp (by norm_num)
private theorem exists_10036 (hp : Nat.Prime 10036) : ∃ q : ℕ, q.Prime ∧ 10036 < q ∧ (q - 10036) ^ 2 < 10036 :=
  absurd hp (by norm_num)
private theorem exists_10037 (hp : Nat.Prime 10037) : ∃ q : ℕ, q.Prime ∧ 10037 < q ∧ (q - 10037) ^ 2 < 10037 :=
  ⟨10039, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10038 (hp : Nat.Prime 10038) : ∃ q : ℕ, q.Prime ∧ 10038 < q ∧ (q - 10038) ^ 2 < 10038 :=
  absurd hp (by norm_num)
private theorem exists_10039 (hp : Nat.Prime 10039) : ∃ q : ℕ, q.Prime ∧ 10039 < q ∧ (q - 10039) ^ 2 < 10039 :=
  ⟨10061, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10040 (hp : Nat.Prime 10040) : ∃ q : ℕ, q.Prime ∧ 10040 < q ∧ (q - 10040) ^ 2 < 10040 :=
  absurd hp (by norm_num)
private theorem exists_10041 (hp : Nat.Prime 10041) : ∃ q : ℕ, q.Prime ∧ 10041 < q ∧ (q - 10041) ^ 2 < 10041 :=
  absurd hp (by norm_num)
private theorem exists_10042 (hp : Nat.Prime 10042) : ∃ q : ℕ, q.Prime ∧ 10042 < q ∧ (q - 10042) ^ 2 < 10042 :=
  absurd hp (by norm_num)
private theorem exists_10043 (hp : Nat.Prime 10043) : ∃ q : ℕ, q.Prime ∧ 10043 < q ∧ (q - 10043) ^ 2 < 10043 :=
  absurd hp (by norm_num)
private theorem exists_10044 (hp : Nat.Prime 10044) : ∃ q : ℕ, q.Prime ∧ 10044 < q ∧ (q - 10044) ^ 2 < 10044 :=
  absurd hp (by norm_num)
private theorem exists_10045 (hp : Nat.Prime 10045) : ∃ q : ℕ, q.Prime ∧ 10045 < q ∧ (q - 10045) ^ 2 < 10045 :=
  absurd hp (by norm_num)
private theorem exists_10046 (hp : Nat.Prime 10046) : ∃ q : ℕ, q.Prime ∧ 10046 < q ∧ (q - 10046) ^ 2 < 10046 :=
  absurd hp (by norm_num)
private theorem exists_10047 (hp : Nat.Prime 10047) : ∃ q : ℕ, q.Prime ∧ 10047 < q ∧ (q - 10047) ^ 2 < 10047 :=
  absurd hp (by norm_num)
private theorem exists_10048 (hp : Nat.Prime 10048) : ∃ q : ℕ, q.Prime ∧ 10048 < q ∧ (q - 10048) ^ 2 < 10048 :=
  absurd hp (by norm_num)
private theorem exists_10049 (hp : Nat.Prime 10049) : ∃ q : ℕ, q.Prime ∧ 10049 < q ∧ (q - 10049) ^ 2 < 10049 :=
  absurd hp (by norm_num)
private theorem exists_10050 (hp : Nat.Prime 10050) : ∃ q : ℕ, q.Prime ∧ 10050 < q ∧ (q - 10050) ^ 2 < 10050 :=
  absurd hp (by norm_num)
private theorem exists_10051 (hp : Nat.Prime 10051) : ∃ q : ℕ, q.Prime ∧ 10051 < q ∧ (q - 10051) ^ 2 < 10051 :=
  absurd hp (by norm_num)
private theorem exists_10052 (hp : Nat.Prime 10052) : ∃ q : ℕ, q.Prime ∧ 10052 < q ∧ (q - 10052) ^ 2 < 10052 :=
  absurd hp (by norm_num)
private theorem exists_10053 (hp : Nat.Prime 10053) : ∃ q : ℕ, q.Prime ∧ 10053 < q ∧ (q - 10053) ^ 2 < 10053 :=
  absurd hp (by norm_num)
private theorem exists_10054 (hp : Nat.Prime 10054) : ∃ q : ℕ, q.Prime ∧ 10054 < q ∧ (q - 10054) ^ 2 < 10054 :=
  absurd hp (by norm_num)
private theorem exists_10055 (hp : Nat.Prime 10055) : ∃ q : ℕ, q.Prime ∧ 10055 < q ∧ (q - 10055) ^ 2 < 10055 :=
  absurd hp (by norm_num)
private theorem exists_10056 (hp : Nat.Prime 10056) : ∃ q : ℕ, q.Prime ∧ 10056 < q ∧ (q - 10056) ^ 2 < 10056 :=
  absurd hp (by norm_num)
private theorem exists_10057 (hp : Nat.Prime 10057) : ∃ q : ℕ, q.Prime ∧ 10057 < q ∧ (q - 10057) ^ 2 < 10057 :=
  absurd hp (by norm_num)
private theorem exists_10058 (hp : Nat.Prime 10058) : ∃ q : ℕ, q.Prime ∧ 10058 < q ∧ (q - 10058) ^ 2 < 10058 :=
  absurd hp (by norm_num)
private theorem exists_10059 (hp : Nat.Prime 10059) : ∃ q : ℕ, q.Prime ∧ 10059 < q ∧ (q - 10059) ^ 2 < 10059 :=
  absurd hp (by norm_num)
private theorem exists_10060 (hp : Nat.Prime 10060) : ∃ q : ℕ, q.Prime ∧ 10060 < q ∧ (q - 10060) ^ 2 < 10060 :=
  absurd hp (by norm_num)
private theorem exists_10061 (hp : Nat.Prime 10061) : ∃ q : ℕ, q.Prime ∧ 10061 < q ∧ (q - 10061) ^ 2 < 10061 :=
  ⟨10067, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10062 (hp : Nat.Prime 10062) : ∃ q : ℕ, q.Prime ∧ 10062 < q ∧ (q - 10062) ^ 2 < 10062 :=
  absurd hp (by norm_num)
private theorem exists_10063 (hp : Nat.Prime 10063) : ∃ q : ℕ, q.Prime ∧ 10063 < q ∧ (q - 10063) ^ 2 < 10063 :=
  absurd hp (by norm_num)
private theorem exists_10064 (hp : Nat.Prime 10064) : ∃ q : ℕ, q.Prime ∧ 10064 < q ∧ (q - 10064) ^ 2 < 10064 :=
  absurd hp (by norm_num)
private theorem exists_10065 (hp : Nat.Prime 10065) : ∃ q : ℕ, q.Prime ∧ 10065 < q ∧ (q - 10065) ^ 2 < 10065 :=
  absurd hp (by norm_num)
private theorem exists_10066 (hp : Nat.Prime 10066) : ∃ q : ℕ, q.Prime ∧ 10066 < q ∧ (q - 10066) ^ 2 < 10066 :=
  absurd hp (by norm_num)
private theorem exists_10067 (hp : Nat.Prime 10067) : ∃ q : ℕ, q.Prime ∧ 10067 < q ∧ (q - 10067) ^ 2 < 10067 :=
  ⟨10069, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10068 (hp : Nat.Prime 10068) : ∃ q : ℕ, q.Prime ∧ 10068 < q ∧ (q - 10068) ^ 2 < 10068 :=
  absurd hp (by norm_num)
private theorem exists_10069 (hp : Nat.Prime 10069) : ∃ q : ℕ, q.Prime ∧ 10069 < q ∧ (q - 10069) ^ 2 < 10069 :=
  ⟨10079, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10070 (hp : Nat.Prime 10070) : ∃ q : ℕ, q.Prime ∧ 10070 < q ∧ (q - 10070) ^ 2 < 10070 :=
  absurd hp (by norm_num)
private theorem exists_10071 (hp : Nat.Prime 10071) : ∃ q : ℕ, q.Prime ∧ 10071 < q ∧ (q - 10071) ^ 2 < 10071 :=
  absurd hp (by norm_num)
private theorem exists_10072 (hp : Nat.Prime 10072) : ∃ q : ℕ, q.Prime ∧ 10072 < q ∧ (q - 10072) ^ 2 < 10072 :=
  absurd hp (by norm_num)
private theorem exists_10073 (hp : Nat.Prime 10073) : ∃ q : ℕ, q.Prime ∧ 10073 < q ∧ (q - 10073) ^ 2 < 10073 :=
  absurd hp (by norm_num)
private theorem exists_10074 (hp : Nat.Prime 10074) : ∃ q : ℕ, q.Prime ∧ 10074 < q ∧ (q - 10074) ^ 2 < 10074 :=
  absurd hp (by norm_num)
private theorem exists_10075 (hp : Nat.Prime 10075) : ∃ q : ℕ, q.Prime ∧ 10075 < q ∧ (q - 10075) ^ 2 < 10075 :=
  absurd hp (by norm_num)
private theorem exists_10076 (hp : Nat.Prime 10076) : ∃ q : ℕ, q.Prime ∧ 10076 < q ∧ (q - 10076) ^ 2 < 10076 :=
  absurd hp (by norm_num)
private theorem exists_10077 (hp : Nat.Prime 10077) : ∃ q : ℕ, q.Prime ∧ 10077 < q ∧ (q - 10077) ^ 2 < 10077 :=
  absurd hp (by norm_num)
private theorem exists_10078 (hp : Nat.Prime 10078) : ∃ q : ℕ, q.Prime ∧ 10078 < q ∧ (q - 10078) ^ 2 < 10078 :=
  absurd hp (by norm_num)
private theorem exists_10079 (hp : Nat.Prime 10079) : ∃ q : ℕ, q.Prime ∧ 10079 < q ∧ (q - 10079) ^ 2 < 10079 :=
  ⟨10091, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10080 (hp : Nat.Prime 10080) : ∃ q : ℕ, q.Prime ∧ 10080 < q ∧ (q - 10080) ^ 2 < 10080 :=
  absurd hp (by norm_num)
private theorem exists_10081 (hp : Nat.Prime 10081) : ∃ q : ℕ, q.Prime ∧ 10081 < q ∧ (q - 10081) ^ 2 < 10081 :=
  absurd hp (by norm_num)
private theorem exists_10082 (hp : Nat.Prime 10082) : ∃ q : ℕ, q.Prime ∧ 10082 < q ∧ (q - 10082) ^ 2 < 10082 :=
  absurd hp (by norm_num)
private theorem exists_10083 (hp : Nat.Prime 10083) : ∃ q : ℕ, q.Prime ∧ 10083 < q ∧ (q - 10083) ^ 2 < 10083 :=
  absurd hp (by norm_num)
private theorem exists_10084 (hp : Nat.Prime 10084) : ∃ q : ℕ, q.Prime ∧ 10084 < q ∧ (q - 10084) ^ 2 < 10084 :=
  absurd hp (by norm_num)
private theorem exists_10085 (hp : Nat.Prime 10085) : ∃ q : ℕ, q.Prime ∧ 10085 < q ∧ (q - 10085) ^ 2 < 10085 :=
  absurd hp (by norm_num)
private theorem exists_10086 (hp : Nat.Prime 10086) : ∃ q : ℕ, q.Prime ∧ 10086 < q ∧ (q - 10086) ^ 2 < 10086 :=
  absurd hp (by norm_num)
private theorem exists_10087 (hp : Nat.Prime 10087) : ∃ q : ℕ, q.Prime ∧ 10087 < q ∧ (q - 10087) ^ 2 < 10087 :=
  absurd hp (by norm_num)
private theorem exists_10088 (hp : Nat.Prime 10088) : ∃ q : ℕ, q.Prime ∧ 10088 < q ∧ (q - 10088) ^ 2 < 10088 :=
  absurd hp (by norm_num)
private theorem exists_10089 (hp : Nat.Prime 10089) : ∃ q : ℕ, q.Prime ∧ 10089 < q ∧ (q - 10089) ^ 2 < 10089 :=
  absurd hp (by norm_num)
private theorem exists_10090 (hp : Nat.Prime 10090) : ∃ q : ℕ, q.Prime ∧ 10090 < q ∧ (q - 10090) ^ 2 < 10090 :=
  absurd hp (by norm_num)
private theorem exists_10091 (hp : Nat.Prime 10091) : ∃ q : ℕ, q.Prime ∧ 10091 < q ∧ (q - 10091) ^ 2 < 10091 :=
  ⟨10093, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10092 (hp : Nat.Prime 10092) : ∃ q : ℕ, q.Prime ∧ 10092 < q ∧ (q - 10092) ^ 2 < 10092 :=
  absurd hp (by norm_num)
private theorem exists_10093 (hp : Nat.Prime 10093) : ∃ q : ℕ, q.Prime ∧ 10093 < q ∧ (q - 10093) ^ 2 < 10093 :=
  ⟨10099, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10094 (hp : Nat.Prime 10094) : ∃ q : ℕ, q.Prime ∧ 10094 < q ∧ (q - 10094) ^ 2 < 10094 :=
  absurd hp (by norm_num)
private theorem exists_10095 (hp : Nat.Prime 10095) : ∃ q : ℕ, q.Prime ∧ 10095 < q ∧ (q - 10095) ^ 2 < 10095 :=
  absurd hp (by norm_num)
private theorem exists_10096 (hp : Nat.Prime 10096) : ∃ q : ℕ, q.Prime ∧ 10096 < q ∧ (q - 10096) ^ 2 < 10096 :=
  absurd hp (by norm_num)
private theorem exists_10097 (hp : Nat.Prime 10097) : ∃ q : ℕ, q.Prime ∧ 10097 < q ∧ (q - 10097) ^ 2 < 10097 :=
  absurd hp (by norm_num)
private theorem exists_10098 (hp : Nat.Prime 10098) : ∃ q : ℕ, q.Prime ∧ 10098 < q ∧ (q - 10098) ^ 2 < 10098 :=
  absurd hp (by norm_num)
private theorem exists_10099 (hp : Nat.Prime 10099) : ∃ q : ℕ, q.Prime ∧ 10099 < q ∧ (q - 10099) ^ 2 < 10099 :=
  ⟨10103, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10100 (hp : Nat.Prime 10100) : ∃ q : ℕ, q.Prime ∧ 10100 < q ∧ (q - 10100) ^ 2 < 10100 :=
  absurd hp (by norm_num)
private theorem exists_10101 (hp : Nat.Prime 10101) : ∃ q : ℕ, q.Prime ∧ 10101 < q ∧ (q - 10101) ^ 2 < 10101 :=
  absurd hp (by norm_num)
private theorem exists_10102 (hp : Nat.Prime 10102) : ∃ q : ℕ, q.Prime ∧ 10102 < q ∧ (q - 10102) ^ 2 < 10102 :=
  absurd hp (by norm_num)
private theorem exists_10103 (hp : Nat.Prime 10103) : ∃ q : ℕ, q.Prime ∧ 10103 < q ∧ (q - 10103) ^ 2 < 10103 :=
  ⟨10111, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10104 (hp : Nat.Prime 10104) : ∃ q : ℕ, q.Prime ∧ 10104 < q ∧ (q - 10104) ^ 2 < 10104 :=
  absurd hp (by norm_num)
private theorem exists_10105 (hp : Nat.Prime 10105) : ∃ q : ℕ, q.Prime ∧ 10105 < q ∧ (q - 10105) ^ 2 < 10105 :=
  absurd hp (by norm_num)
private theorem exists_10106 (hp : Nat.Prime 10106) : ∃ q : ℕ, q.Prime ∧ 10106 < q ∧ (q - 10106) ^ 2 < 10106 :=
  absurd hp (by norm_num)
private theorem exists_10107 (hp : Nat.Prime 10107) : ∃ q : ℕ, q.Prime ∧ 10107 < q ∧ (q - 10107) ^ 2 < 10107 :=
  absurd hp (by norm_num)
private theorem exists_10108 (hp : Nat.Prime 10108) : ∃ q : ℕ, q.Prime ∧ 10108 < q ∧ (q - 10108) ^ 2 < 10108 :=
  absurd hp (by norm_num)
private theorem exists_10109 (hp : Nat.Prime 10109) : ∃ q : ℕ, q.Prime ∧ 10109 < q ∧ (q - 10109) ^ 2 < 10109 :=
  absurd hp (by norm_num)
private theorem exists_10110 (hp : Nat.Prime 10110) : ∃ q : ℕ, q.Prime ∧ 10110 < q ∧ (q - 10110) ^ 2 < 10110 :=
  absurd hp (by norm_num)
private theorem exists_10111 (hp : Nat.Prime 10111) : ∃ q : ℕ, q.Prime ∧ 10111 < q ∧ (q - 10111) ^ 2 < 10111 :=
  ⟨10133, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10112 (hp : Nat.Prime 10112) : ∃ q : ℕ, q.Prime ∧ 10112 < q ∧ (q - 10112) ^ 2 < 10112 :=
  absurd hp (by norm_num)
private theorem exists_10113 (hp : Nat.Prime 10113) : ∃ q : ℕ, q.Prime ∧ 10113 < q ∧ (q - 10113) ^ 2 < 10113 :=
  absurd hp (by norm_num)
private theorem exists_10114 (hp : Nat.Prime 10114) : ∃ q : ℕ, q.Prime ∧ 10114 < q ∧ (q - 10114) ^ 2 < 10114 :=
  absurd hp (by norm_num)
private theorem exists_10115 (hp : Nat.Prime 10115) : ∃ q : ℕ, q.Prime ∧ 10115 < q ∧ (q - 10115) ^ 2 < 10115 :=
  absurd hp (by norm_num)
private theorem exists_10116 (hp : Nat.Prime 10116) : ∃ q : ℕ, q.Prime ∧ 10116 < q ∧ (q - 10116) ^ 2 < 10116 :=
  absurd hp (by norm_num)
private theorem exists_10117 (hp : Nat.Prime 10117) : ∃ q : ℕ, q.Prime ∧ 10117 < q ∧ (q - 10117) ^ 2 < 10117 :=
  absurd hp (by norm_num)
private theorem exists_10118 (hp : Nat.Prime 10118) : ∃ q : ℕ, q.Prime ∧ 10118 < q ∧ (q - 10118) ^ 2 < 10118 :=
  absurd hp (by norm_num)
private theorem exists_10119 (hp : Nat.Prime 10119) : ∃ q : ℕ, q.Prime ∧ 10119 < q ∧ (q - 10119) ^ 2 < 10119 :=
  absurd hp (by norm_num)
private theorem exists_10120 (hp : Nat.Prime 10120) : ∃ q : ℕ, q.Prime ∧ 10120 < q ∧ (q - 10120) ^ 2 < 10120 :=
  absurd hp (by norm_num)
private theorem exists_10121 (hp : Nat.Prime 10121) : ∃ q : ℕ, q.Prime ∧ 10121 < q ∧ (q - 10121) ^ 2 < 10121 :=
  absurd hp (by norm_num)
private theorem exists_10122 (hp : Nat.Prime 10122) : ∃ q : ℕ, q.Prime ∧ 10122 < q ∧ (q - 10122) ^ 2 < 10122 :=
  absurd hp (by norm_num)
private theorem exists_10123 (hp : Nat.Prime 10123) : ∃ q : ℕ, q.Prime ∧ 10123 < q ∧ (q - 10123) ^ 2 < 10123 :=
  absurd hp (by norm_num)
private theorem exists_10124 (hp : Nat.Prime 10124) : ∃ q : ℕ, q.Prime ∧ 10124 < q ∧ (q - 10124) ^ 2 < 10124 :=
  absurd hp (by norm_num)
private theorem exists_10125 (hp : Nat.Prime 10125) : ∃ q : ℕ, q.Prime ∧ 10125 < q ∧ (q - 10125) ^ 2 < 10125 :=
  absurd hp (by norm_num)
private theorem exists_10126 (hp : Nat.Prime 10126) : ∃ q : ℕ, q.Prime ∧ 10126 < q ∧ (q - 10126) ^ 2 < 10126 :=
  absurd hp (by norm_num)
private theorem exists_10127 (hp : Nat.Prime 10127) : ∃ q : ℕ, q.Prime ∧ 10127 < q ∧ (q - 10127) ^ 2 < 10127 :=
  absurd hp (by norm_num)
private theorem exists_10128 (hp : Nat.Prime 10128) : ∃ q : ℕ, q.Prime ∧ 10128 < q ∧ (q - 10128) ^ 2 < 10128 :=
  absurd hp (by norm_num)
private theorem exists_10129 (hp : Nat.Prime 10129) : ∃ q : ℕ, q.Prime ∧ 10129 < q ∧ (q - 10129) ^ 2 < 10129 :=
  absurd hp (by norm_num)
private theorem exists_10130 (hp : Nat.Prime 10130) : ∃ q : ℕ, q.Prime ∧ 10130 < q ∧ (q - 10130) ^ 2 < 10130 :=
  absurd hp (by norm_num)
private theorem exists_10131 (hp : Nat.Prime 10131) : ∃ q : ℕ, q.Prime ∧ 10131 < q ∧ (q - 10131) ^ 2 < 10131 :=
  absurd hp (by norm_num)
private theorem exists_10132 (hp : Nat.Prime 10132) : ∃ q : ℕ, q.Prime ∧ 10132 < q ∧ (q - 10132) ^ 2 < 10132 :=
  absurd hp (by norm_num)
private theorem exists_10133 (hp : Nat.Prime 10133) : ∃ q : ℕ, q.Prime ∧ 10133 < q ∧ (q - 10133) ^ 2 < 10133 :=
  ⟨10139, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10134 (hp : Nat.Prime 10134) : ∃ q : ℕ, q.Prime ∧ 10134 < q ∧ (q - 10134) ^ 2 < 10134 :=
  absurd hp (by norm_num)
private theorem exists_10135 (hp : Nat.Prime 10135) : ∃ q : ℕ, q.Prime ∧ 10135 < q ∧ (q - 10135) ^ 2 < 10135 :=
  absurd hp (by norm_num)
private theorem exists_10136 (hp : Nat.Prime 10136) : ∃ q : ℕ, q.Prime ∧ 10136 < q ∧ (q - 10136) ^ 2 < 10136 :=
  absurd hp (by norm_num)
private theorem exists_10137 (hp : Nat.Prime 10137) : ∃ q : ℕ, q.Prime ∧ 10137 < q ∧ (q - 10137) ^ 2 < 10137 :=
  absurd hp (by norm_num)
private theorem exists_10138 (hp : Nat.Prime 10138) : ∃ q : ℕ, q.Prime ∧ 10138 < q ∧ (q - 10138) ^ 2 < 10138 :=
  absurd hp (by norm_num)
private theorem exists_10139 (hp : Nat.Prime 10139) : ∃ q : ℕ, q.Prime ∧ 10139 < q ∧ (q - 10139) ^ 2 < 10139 :=
  ⟨10141, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10140 (hp : Nat.Prime 10140) : ∃ q : ℕ, q.Prime ∧ 10140 < q ∧ (q - 10140) ^ 2 < 10140 :=
  absurd hp (by norm_num)
private theorem exists_10141 (hp : Nat.Prime 10141) : ∃ q : ℕ, q.Prime ∧ 10141 < q ∧ (q - 10141) ^ 2 < 10141 :=
  ⟨10151, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10142 (hp : Nat.Prime 10142) : ∃ q : ℕ, q.Prime ∧ 10142 < q ∧ (q - 10142) ^ 2 < 10142 :=
  absurd hp (by norm_num)
private theorem exists_10143 (hp : Nat.Prime 10143) : ∃ q : ℕ, q.Prime ∧ 10143 < q ∧ (q - 10143) ^ 2 < 10143 :=
  absurd hp (by norm_num)
private theorem exists_10144 (hp : Nat.Prime 10144) : ∃ q : ℕ, q.Prime ∧ 10144 < q ∧ (q - 10144) ^ 2 < 10144 :=
  absurd hp (by norm_num)
private theorem exists_10145 (hp : Nat.Prime 10145) : ∃ q : ℕ, q.Prime ∧ 10145 < q ∧ (q - 10145) ^ 2 < 10145 :=
  absurd hp (by norm_num)
private theorem exists_10146 (hp : Nat.Prime 10146) : ∃ q : ℕ, q.Prime ∧ 10146 < q ∧ (q - 10146) ^ 2 < 10146 :=
  absurd hp (by norm_num)
private theorem exists_10147 (hp : Nat.Prime 10147) : ∃ q : ℕ, q.Prime ∧ 10147 < q ∧ (q - 10147) ^ 2 < 10147 :=
  absurd hp (by norm_num)
private theorem exists_10148 (hp : Nat.Prime 10148) : ∃ q : ℕ, q.Prime ∧ 10148 < q ∧ (q - 10148) ^ 2 < 10148 :=
  absurd hp (by norm_num)
private theorem exists_10149 (hp : Nat.Prime 10149) : ∃ q : ℕ, q.Prime ∧ 10149 < q ∧ (q - 10149) ^ 2 < 10149 :=
  absurd hp (by norm_num)
private theorem exists_10150 (hp : Nat.Prime 10150) : ∃ q : ℕ, q.Prime ∧ 10150 < q ∧ (q - 10150) ^ 2 < 10150 :=
  absurd hp (by norm_num)
private theorem exists_block_10001_10020 (p : ℕ) (hlo : 10001 ≤ p) (hhi : p ≤ 10020) (hp : p.Prime) :
    ∃ q : ℕ, q.Prime ∧ p < q ∧ (q - p) ^ 2 < p := by
  interval_cases p
  · exact exists_10001 hp
  · exact exists_10002 hp
  · exact exists_10003 hp
  · exact exists_10004 hp
  · exact exists_10005 hp
  · exact exists_10006 hp
  · exact exists_10007 hp
  · exact exists_10008 hp
  · exact exists_10009 hp
  · exact exists_10010 hp
  · exact exists_10011 hp
  · exact exists_10012 hp
  · exact exists_10013 hp
  · exact exists_10014 hp
  · exact exists_10015 hp
  · exact exists_10016 hp
  · exact exists_10017 hp
  · exact exists_10018 hp
  · exact exists_10019 hp
  · exact exists_10020 hp
private theorem exists_block_10021_10040 (p : ℕ) (hlo : 10021 ≤ p) (hhi : p ≤ 10040) (hp : p.Prime) :
    ∃ q : ℕ, q.Prime ∧ p < q ∧ (q - p) ^ 2 < p := by
  interval_cases p
  · exact exists_10021 hp
  · exact exists_10022 hp
  · exact exists_10023 hp
  · exact exists_10024 hp
  · exact exists_10025 hp
  · exact exists_10026 hp
  · exact exists_10027 hp
  · exact exists_10028 hp
  · exact exists_10029 hp
  · exact exists_10030 hp
  · exact exists_10031 hp
  · exact exists_10032 hp
  · exact exists_10033 hp
  · exact exists_10034 hp
  · exact exists_10035 hp
  · exact exists_10036 hp
  · exact exists_10037 hp
  · exact exists_10038 hp
  · exact exists_10039 hp
  · exact exists_10040 hp
private theorem exists_block_10041_10060 (p : ℕ) (hlo : 10041 ≤ p) (hhi : p ≤ 10060) (hp : p.Prime) :
    ∃ q : ℕ, q.Prime ∧ p < q ∧ (q - p) ^ 2 < p := by
  interval_cases p
  · exact exists_10041 hp
  · exact exists_10042 hp
  · exact exists_10043 hp
  · exact exists_10044 hp
  · exact exists_10045 hp
  · exact exists_10046 hp
  · exact exists_10047 hp
  · exact exists_10048 hp
  · exact exists_10049 hp
  · exact exists_10050 hp
  · exact exists_10051 hp
  · exact exists_10052 hp
  · exact exists_10053 hp
  · exact exists_10054 hp
  · exact exists_10055 hp
  · exact exists_10056 hp
  · exact exists_10057 hp
  · exact exists_10058 hp
  · exact exists_10059 hp
  · exact exists_10060 hp
private theorem exists_block_10061_10080 (p : ℕ) (hlo : 10061 ≤ p) (hhi : p ≤ 10080) (hp : p.Prime) :
    ∃ q : ℕ, q.Prime ∧ p < q ∧ (q - p) ^ 2 < p := by
  interval_cases p
  · exact exists_10061 hp
  · exact exists_10062 hp
  · exact exists_10063 hp
  · exact exists_10064 hp
  · exact exists_10065 hp
  · exact exists_10066 hp
  · exact exists_10067 hp
  · exact exists_10068 hp
  · exact exists_10069 hp
  · exact exists_10070 hp
  · exact exists_10071 hp
  · exact exists_10072 hp
  · exact exists_10073 hp
  · exact exists_10074 hp
  · exact exists_10075 hp
  · exact exists_10076 hp
  · exact exists_10077 hp
  · exact exists_10078 hp
  · exact exists_10079 hp
  · exact exists_10080 hp
private theorem exists_block_10081_10100 (p : ℕ) (hlo : 10081 ≤ p) (hhi : p ≤ 10100) (hp : p.Prime) :
    ∃ q : ℕ, q.Prime ∧ p < q ∧ (q - p) ^ 2 < p := by
  interval_cases p
  · exact exists_10081 hp
  · exact exists_10082 hp
  · exact exists_10083 hp
  · exact exists_10084 hp
  · exact exists_10085 hp
  · exact exists_10086 hp
  · exact exists_10087 hp
  · exact exists_10088 hp
  · exact exists_10089 hp
  · exact exists_10090 hp
  · exact exists_10091 hp
  · exact exists_10092 hp
  · exact exists_10093 hp
  · exact exists_10094 hp
  · exact exists_10095 hp
  · exact exists_10096 hp
  · exact exists_10097 hp
  · exact exists_10098 hp
  · exact exists_10099 hp
  · exact exists_10100 hp
private theorem exists_block_10101_10120 (p : ℕ) (hlo : 10101 ≤ p) (hhi : p ≤ 10120) (hp : p.Prime) :
    ∃ q : ℕ, q.Prime ∧ p < q ∧ (q - p) ^ 2 < p := by
  interval_cases p
  · exact exists_10101 hp
  · exact exists_10102 hp
  · exact exists_10103 hp
  · exact exists_10104 hp
  · exact exists_10105 hp
  · exact exists_10106 hp
  · exact exists_10107 hp
  · exact exists_10108 hp
  · exact exists_10109 hp
  · exact exists_10110 hp
  · exact exists_10111 hp
  · exact exists_10112 hp
  · exact exists_10113 hp
  · exact exists_10114 hp
  · exact exists_10115 hp
  · exact exists_10116 hp
  · exact exists_10117 hp
  · exact exists_10118 hp
  · exact exists_10119 hp
  · exact exists_10120 hp
private theorem exists_block_10121_10140 (p : ℕ) (hlo : 10121 ≤ p) (hhi : p ≤ 10140) (hp : p.Prime) :
    ∃ q : ℕ, q.Prime ∧ p < q ∧ (q - p) ^ 2 < p := by
  interval_cases p
  · exact exists_10121 hp
  · exact exists_10122 hp
  · exact exists_10123 hp
  · exact exists_10124 hp
  · exact exists_10125 hp
  · exact exists_10126 hp
  · exact exists_10127 hp
  · exact exists_10128 hp
  · exact exists_10129 hp
  · exact exists_10130 hp
  · exact exists_10131 hp
  · exact exists_10132 hp
  · exact exists_10133 hp
  · exact exists_10134 hp
  · exact exists_10135 hp
  · exact exists_10136 hp
  · exact exists_10137 hp
  · exact exists_10138 hp
  · exact exists_10139 hp
  · exact exists_10140 hp
private theorem exists_block_10141_10150 (p : ℕ) (hlo : 10141 ≤ p) (hhi : p ≤ 10150) (hp : p.Prime) :
    ∃ q : ℕ, q.Prime ∧ p < q ∧ (q - p) ^ 2 < p := by
  interval_cases p
  · exact exists_10141 hp
  · exact exists_10142 hp
  · exact exists_10143 hp
  · exact exists_10144 hp
  · exact exists_10145 hp
  · exact exists_10146 hp
  · exact exists_10147 hp
  · exact exists_10148 hp
  · exact exists_10149 hp
  · exact exists_10150 hp

private theorem exists_of_range (p : ℕ) (hn : 10000 < p) (hN : p ≤ 10150) (hp : p.Prime) :
    ∃ q : ℕ, q.Prime ∧ p < q ∧ (q - p) ^ 2 < p := by
  rcases Nat.lt_or_ge p 10021 with h10021 | h10021
  · exact exists_block_10001_10020 p (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h10021) hp
  rcases Nat.lt_or_ge p 10041 with h10041 | h10041
  · exact exists_block_10021_10040 p h10021 (Nat.lt_succ_iff.mp h10041) hp
  rcases Nat.lt_or_ge p 10061 with h10061 | h10061
  · exact exists_block_10041_10060 p h10041 (Nat.lt_succ_iff.mp h10061) hp
  rcases Nat.lt_or_ge p 10081 with h10081 | h10081
  · exact exists_block_10061_10080 p h10061 (Nat.lt_succ_iff.mp h10081) hp
  rcases Nat.lt_or_ge p 10101 with h10101 | h10101
  · exact exists_block_10081_10100 p h10081 (Nat.lt_succ_iff.mp h10101) hp
  rcases Nat.lt_or_ge p 10121 with h10121 | h10121
  · exact exists_block_10101_10120 p h10101 (Nat.lt_succ_iff.mp h10121) hp
  rcases Nat.lt_or_ge p 10141 with h10141 | h10141
  · exact exists_block_10121_10140 p h10121 (Nat.lt_succ_iff.mp h10141) hp
  exact exists_block_10141_10150 p h10141 hN hp

def H1 : Prop :=
  ∀ p : ℕ, 10000 < p → p ≤ 10150 → p.Prime → ∃ q : ℕ, q.Prime ∧ p < q ∧ (q - p) ^ 2 < p

def H2 : Prop :=
  ∀ p : ℕ, 10150 < p → p.Prime → ∃ q : ℕ, q.Prime ∧ p < q ∧ (q - p) ^ 2 < p

theorem H1_holds : H1 := by
  intro p hn hN hp
  exact exists_of_range p hn hN hp

theorem main : H1 → H2 → OMA.R_oeis_a124129_R2.H2 := by
  intro h1 h2 p hp hl
  rcases Nat.lt_or_ge 10150 p with h | h
  · exact h2 p h hp
  · exact h1 p hl h hp

end OMA.R_oeis_a124129_R2_H2_R1
