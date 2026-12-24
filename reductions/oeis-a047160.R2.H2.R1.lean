import OMAReductions.R_oeis_a047160_R2
import Mathlib

/-
  Every n with 10001 < n ≤ 10151 has m ≤ n with n - m and n + m prime.
  The leftover is every n > 10151.
-/

namespace OMA.R_oeis_a047160_R2_H2_R1

private theorem exists_10002 : ∃ m : ℕ, m ≤ 10002 ∧ (10002 - m).Prime ∧ (10002 + m).Prime :=
  ⟨35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10003 : ∃ m : ℕ, m ≤ 10003 ∧ (10003 - m).Prime ∧ (10003 + m).Prime :=
  ⟨36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10004 : ∃ m : ℕ, m ≤ 10004 ∧ (10004 - m).Prime ∧ (10004 + m).Prime :=
  ⟨63, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10005 : ∃ m : ℕ, m ≤ 10005 ∧ (10005 - m).Prime ∧ (10005 + m).Prime :=
  ⟨32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10006 : ∃ m : ℕ, m ≤ 10006 ∧ (10006 - m).Prime ∧ (10006 + m).Prime :=
  ⟨33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10007 : ∃ m : ℕ, m ≤ 10007 ∧ (10007 - m).Prime ∧ (10007 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10008 : ∃ m : ℕ, m ≤ 10008 ∧ (10008 - m).Prime ∧ (10008 + m).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10009 : ∃ m : ℕ, m ≤ 10009 ∧ (10009 - m).Prime ∧ (10009 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10010 : ∃ m : ℕ, m ≤ 10010 ∧ (10010 - m).Prime ∧ (10010 + m).Prime :=
  ⟨69, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10011 : ∃ m : ℕ, m ≤ 10011 ∧ (10011 - m).Prime ∧ (10011 + m).Prime :=
  ⟨80, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10012 : ∃ m : ℕ, m ≤ 10012 ∧ (10012 - m).Prime ∧ (10012 + m).Prime :=
  ⟨81, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10013 : ∃ m : ℕ, m ≤ 10013 ∧ (10013 - m).Prime ∧ (10013 + m).Prime :=
  ⟨90, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10014 : ∃ m : ℕ, m ≤ 10014 ∧ (10014 - m).Prime ∧ (10014 + m).Prime :=
  ⟨47, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10015 : ∃ m : ℕ, m ≤ 10015 ∧ (10015 - m).Prime ∧ (10015 + m).Prime :=
  ⟨84, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10016 : ∃ m : ℕ, m ≤ 10016 ∧ (10016 - m).Prime ∧ (10016 + m).Prime :=
  ⟨75, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10017 : ∃ m : ℕ, m ≤ 10017 ∧ (10017 - m).Prime ∧ (10017 + m).Prime :=
  ⟨44, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10018 : ∃ m : ℕ, m ≤ 10018 ∧ (10018 - m).Prime ∧ (10018 + m).Prime :=
  ⟨51, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10019 : ∃ m : ℕ, m ≤ 10019 ∧ (10019 - m).Prime ∧ (10019 + m).Prime :=
  ⟨132, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10020 : ∃ m : ℕ, m ≤ 10020 ∧ (10020 - m).Prime ∧ (10020 + m).Prime :=
  ⟨47, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10021 : ∃ m : ℕ, m ≤ 10021 ∧ (10021 - m).Prime ∧ (10021 + m).Prime :=
  ⟨48, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10022 : ∃ m : ℕ, m ≤ 10022 ∧ (10022 - m).Prime ∧ (10022 + m).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10023 : ∃ m : ℕ, m ≤ 10023 ∧ (10023 - m).Prime ∧ (10023 + m).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10024 : ∃ m : ℕ, m ≤ 10024 ∧ (10024 - m).Prime ∧ (10024 + m).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10025 : ∃ m : ℕ, m ≤ 10025 ∧ (10025 - m).Prime ∧ (10025 + m).Prime :=
  ⟨138, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10026 : ∃ m : ℕ, m ≤ 10026 ∧ (10026 - m).Prime ∧ (10026 + m).Prime :=
  ⟨53, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10027 : ∃ m : ℕ, m ≤ 10027 ∧ (10027 - m).Prime ∧ (10027 + m).Prime :=
  ⟨216, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10028 : ∃ m : ℕ, m ≤ 10028 ∧ (10028 - m).Prime ∧ (10028 + m).Prime :=
  ⟨105, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10029 : ∃ m : ℕ, m ≤ 10029 ∧ (10029 - m).Prime ∧ (10029 + m).Prime :=
  ⟨62, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10030 : ∃ m : ℕ, m ≤ 10030 ∧ (10030 - m).Prime ∧ (10030 + m).Prime :=
  ⟨63, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10031 : ∃ m : ℕ, m ≤ 10031 ∧ (10031 - m).Prime ∧ (10031 + m).Prime :=
  ⟨102, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10032 : ∃ m : ℕ, m ≤ 10032 ∧ (10032 - m).Prime ∧ (10032 + m).Prime :=
  ⟨59, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10033 : ∃ m : ℕ, m ≤ 10033 ∧ (10033 - m).Prime ∧ (10033 + m).Prime :=
  ⟨60, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10034 : ∃ m : ℕ, m ≤ 10034 ∧ (10034 - m).Prime ∧ (10034 + m).Prime :=
  ⟨27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10035 : ∃ m : ℕ, m ≤ 10035 ∧ (10035 - m).Prime ∧ (10035 + m).Prime :=
  ⟨26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10036 : ∃ m : ℕ, m ≤ 10036 ∧ (10036 - m).Prime ∧ (10036 + m).Prime :=
  ⟨63, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10037 : ∃ m : ℕ, m ≤ 10037 ∧ (10037 - m).Prime ∧ (10037 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10038 : ∃ m : ℕ, m ≤ 10038 ∧ (10038 - m).Prime ∧ (10038 + m).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10039 : ∃ m : ℕ, m ≤ 10039 ∧ (10039 - m).Prime ∧ (10039 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10040 : ∃ m : ℕ, m ≤ 10040 ∧ (10040 - m).Prime ∧ (10040 + m).Prime :=
  ⟨99, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10041 : ∃ m : ℕ, m ≤ 10041 ∧ (10041 - m).Prime ∧ (10041 + m).Prime :=
  ⟨92, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10042 : ∃ m : ℕ, m ≤ 10042 ∧ (10042 - m).Prime ∧ (10042 + m).Prime :=
  ⟨69, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10043 : ∃ m : ℕ, m ≤ 10043 ∧ (10043 - m).Prime ∧ (10043 + m).Prime :=
  ⟨36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10044 : ∃ m : ℕ, m ≤ 10044 ∧ (10044 - m).Prime ∧ (10044 + m).Prime :=
  ⟨35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10045 : ∃ m : ℕ, m ≤ 10045 ∧ (10045 - m).Prime ∧ (10045 + m).Prime :=
  ⟨96, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10046 : ∃ m : ℕ, m ≤ 10046 ∧ (10046 - m).Prime ∧ (10046 + m).Prime :=
  ⟨105, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10047 : ∃ m : ℕ, m ≤ 10047 ∧ (10047 - m).Prime ∧ (10047 + m).Prime :=
  ⟨116, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10048 : ∃ m : ℕ, m ≤ 10048 ∧ (10048 - m).Prime ∧ (10048 + m).Prime :=
  ⟨219, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10049 : ∃ m : ℕ, m ≤ 10049 ∧ (10049 - m).Prime ∧ (10049 + m).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10050 : ∃ m : ℕ, m ≤ 10050 ∧ (10050 - m).Prime ∧ (10050 + m).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10051 : ∃ m : ℕ, m ≤ 10051 ∧ (10051 - m).Prime ∧ (10051 + m).Prime :=
  ⟨42, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10052 : ∃ m : ℕ, m ≤ 10052 ∧ (10052 - m).Prime ∧ (10052 + m).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10053 : ∃ m : ℕ, m ≤ 10053 ∧ (10053 - m).Prime ∧ (10053 + m).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10054 : ∃ m : ℕ, m ≤ 10054 ∧ (10054 - m).Prime ∧ (10054 + m).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10055 : ∃ m : ℕ, m ≤ 10055 ∧ (10055 - m).Prime ∧ (10055 + m).Prime :=
  ⟨48, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10056 : ∃ m : ℕ, m ≤ 10056 ∧ (10056 - m).Prime ∧ (10056 + m).Prime :=
  ⟨47, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10057 : ∃ m : ℕ, m ≤ 10057 ∧ (10057 - m).Prime ∧ (10057 + m).Prime :=
  ⟨84, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10058 : ∃ m : ℕ, m ≤ 10058 ∧ (10058 - m).Prime ∧ (10058 + m).Prime :=
  ⟨21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10059 : ∃ m : ℕ, m ≤ 10059 ∧ (10059 - m).Prime ∧ (10059 + m).Prime :=
  ⟨20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10060 : ∃ m : ℕ, m ≤ 10060 ∧ (10060 - m).Prime ∧ (10060 + m).Prime :=
  ⟨51, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10061 : ∃ m : ℕ, m ≤ 10061 ∧ (10061 - m).Prime ∧ (10061 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10062 : ∃ m : ℕ, m ≤ 10062 ∧ (10062 - m).Prime ∧ (10062 + m).Prime :=
  ⟨89, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10063 : ∃ m : ℕ, m ≤ 10063 ∧ (10063 - m).Prime ∧ (10063 + m).Prime :=
  ⟨96, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10064 : ∃ m : ℕ, m ≤ 10064 ∧ (10064 - m).Prime ∧ (10064 + m).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10065 : ∃ m : ℕ, m ≤ 10065 ∧ (10065 - m).Prime ∧ (10065 + m).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10066 : ∃ m : ℕ, m ≤ 10066 ∧ (10066 - m).Prime ∧ (10066 + m).Prime :=
  ⟨27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10067 : ∃ m : ℕ, m ≤ 10067 ∧ (10067 - m).Prime ∧ (10067 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10068 : ∃ m : ℕ, m ≤ 10068 ∧ (10068 - m).Prime ∧ (10068 + m).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10069 : ∃ m : ℕ, m ≤ 10069 ∧ (10069 - m).Prime ∧ (10069 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10070 : ∃ m : ℕ, m ≤ 10070 ∧ (10070 - m).Prime ∧ (10070 + m).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10071 : ∃ m : ℕ, m ≤ 10071 ∧ (10071 - m).Prime ∧ (10071 + m).Prime :=
  ⟨32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10072 : ∃ m : ℕ, m ≤ 10072 ∧ (10072 - m).Prime ∧ (10072 + m).Prime :=
  ⟨105, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10073 : ∃ m : ℕ, m ≤ 10073 ∧ (10073 - m).Prime ∧ (10073 + m).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10074 : ∃ m : ℕ, m ≤ 10074 ∧ (10074 - m).Prime ∧ (10074 + m).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10075 : ∃ m : ℕ, m ≤ 10075 ∧ (10075 - m).Prime ∧ (10075 + m).Prime :=
  ⟨36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10076 : ∃ m : ℕ, m ≤ 10076 ∧ (10076 - m).Prime ∧ (10076 + m).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10077 : ∃ m : ℕ, m ≤ 10077 ∧ (10077 - m).Prime ∧ (10077 + m).Prime :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10078 : ∃ m : ℕ, m ≤ 10078 ∧ (10078 - m).Prime ∧ (10078 + m).Prime :=
  ⟨195, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10079 : ∃ m : ℕ, m ≤ 10079 ∧ (10079 - m).Prime ∧ (10079 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10080 : ∃ m : ℕ, m ≤ 10080 ∧ (10080 - m).Prime ∧ (10080 + m).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10081 : ∃ m : ℕ, m ≤ 10081 ∧ (10081 - m).Prime ∧ (10081 + m).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10082 : ∃ m : ℕ, m ≤ 10082 ∧ (10082 - m).Prime ∧ (10082 + m).Prime :=
  ⟨21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10083 : ∃ m : ℕ, m ≤ 10083 ∧ (10083 - m).Prime ∧ (10083 + m).Prime :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10084 : ∃ m : ℕ, m ≤ 10084 ∧ (10084 - m).Prime ∧ (10084 + m).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10085 : ∃ m : ℕ, m ≤ 10085 ∧ (10085 - m).Prime ∧ (10085 + m).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10086 : ∃ m : ℕ, m ≤ 10086 ∧ (10086 - m).Prime ∧ (10086 + m).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10087 : ∃ m : ℕ, m ≤ 10087 ∧ (10087 - m).Prime ∧ (10087 + m).Prime :=
  ⟨156, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10088 : ∃ m : ℕ, m ≤ 10088 ∧ (10088 - m).Prime ∧ (10088 + m).Prime :=
  ⟨51, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10089 : ∃ m : ℕ, m ≤ 10089 ∧ (10089 - m).Prime ∧ (10089 + m).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10090 : ∃ m : ℕ, m ≤ 10090 ∧ (10090 - m).Prime ∧ (10090 + m).Prime :=
  ⟨21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10091 : ∃ m : ℕ, m ≤ 10091 ∧ (10091 - m).Prime ∧ (10091 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10092 : ∃ m : ℕ, m ≤ 10092 ∧ (10092 - m).Prime ∧ (10092 + m).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10093 : ∃ m : ℕ, m ≤ 10093 ∧ (10093 - m).Prime ∧ (10093 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10094 : ∃ m : ℕ, m ≤ 10094 ∧ (10094 - m).Prime ∧ (10094 + m).Prime :=
  ⟨57, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10095 : ∃ m : ℕ, m ≤ 10095 ∧ (10095 - m).Prime ∧ (10095 + m).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10096 : ∃ m : ℕ, m ≤ 10096 ∧ (10096 - m).Prime ∧ (10096 + m).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10097 : ∃ m : ℕ, m ≤ 10097 ∧ (10097 - m).Prime ∧ (10097 + m).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10098 : ∃ m : ℕ, m ≤ 10098 ∧ (10098 - m).Prime ∧ (10098 + m).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10099 : ∃ m : ℕ, m ≤ 10099 ∧ (10099 - m).Prime ∧ (10099 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10100 : ∃ m : ℕ, m ≤ 10100 ∧ (10100 - m).Prime ∧ (10100 + m).Prime :=
  ⟨33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10101 : ∃ m : ℕ, m ≤ 10101 ∧ (10101 - m).Prime ∧ (10101 + m).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10102 : ∃ m : ℕ, m ≤ 10102 ∧ (10102 - m).Prime ∧ (10102 + m).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10103 : ∃ m : ℕ, m ≤ 10103 ∧ (10103 - m).Prime ∧ (10103 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10104 : ∃ m : ℕ, m ≤ 10104 ∧ (10104 - m).Prime ∧ (10104 + m).Prime :=
  ⟨35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10105 : ∃ m : ℕ, m ≤ 10105 ∧ (10105 - m).Prime ∧ (10105 + m).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10106 : ∃ m : ℕ, m ≤ 10106 ∧ (10106 - m).Prime ∧ (10106 + m).Prime :=
  ⟨27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10107 : ∃ m : ℕ, m ≤ 10107 ∧ (10107 - m).Prime ∧ (10107 + m).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10108 : ∃ m : ℕ, m ≤ 10108 ∧ (10108 - m).Prime ∧ (10108 + m).Prime :=
  ⟨69, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10109 : ∃ m : ℕ, m ≤ 10109 ∧ (10109 - m).Prime ∧ (10109 + m).Prime :=
  ⟨30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10110 : ∃ m : ℕ, m ≤ 10110 ∧ (10110 - m).Prime ∧ (10110 + m).Prime :=
  ⟨31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10111 : ∃ m : ℕ, m ≤ 10111 ∧ (10111 - m).Prime ∧ (10111 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10112 : ∃ m : ℕ, m ≤ 10112 ∧ (10112 - m).Prime ∧ (10112 + m).Prime :=
  ⟨21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10113 : ∃ m : ℕ, m ≤ 10113 ∧ (10113 - m).Prime ∧ (10113 + m).Prime :=
  ⟨20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10114 : ∃ m : ℕ, m ≤ 10114 ∧ (10114 - m).Prime ∧ (10114 + m).Prime :=
  ⟨45, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10115 : ∃ m : ℕ, m ≤ 10115 ∧ (10115 - m).Prime ∧ (10115 + m).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10116 : ∃ m : ℕ, m ≤ 10116 ∧ (10116 - m).Prime ∧ (10116 + m).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10117 : ∃ m : ℕ, m ≤ 10117 ∧ (10117 - m).Prime ∧ (10117 + m).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10118 : ∃ m : ℕ, m ≤ 10118 ∧ (10118 - m).Prime ∧ (10118 + m).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10119 : ∃ m : ℕ, m ≤ 10119 ∧ (10119 - m).Prime ∧ (10119 + m).Prime :=
  ⟨20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10120 : ∃ m : ℕ, m ≤ 10120 ∧ (10120 - m).Prime ∧ (10120 + m).Prime :=
  ⟨21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10121 : ∃ m : ℕ, m ≤ 10121 ∧ (10121 - m).Prime ∧ (10121 + m).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10122 : ∃ m : ℕ, m ≤ 10122 ∧ (10122 - m).Prime ∧ (10122 + m).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10123 : ∃ m : ℕ, m ≤ 10123 ∧ (10123 - m).Prime ∧ (10123 + m).Prime :=
  ⟨54, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10124 : ∃ m : ℕ, m ≤ 10124 ∧ (10124 - m).Prime ∧ (10124 + m).Prime :=
  ⟨45, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10125 : ∃ m : ℕ, m ≤ 10125 ∧ (10125 - m).Prime ∧ (10125 + m).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10126 : ∃ m : ℕ, m ≤ 10126 ∧ (10126 - m).Prime ∧ (10126 + m).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10127 : ∃ m : ℕ, m ≤ 10127 ∧ (10127 - m).Prime ∧ (10127 + m).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10128 : ∃ m : ℕ, m ≤ 10128 ∧ (10128 - m).Prime ∧ (10128 + m).Prime :=
  ⟨35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10129 : ∃ m : ℕ, m ≤ 10129 ∧ (10129 - m).Prime ∧ (10129 + m).Prime :=
  ⟨30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10130 : ∃ m : ℕ, m ≤ 10130 ∧ (10130 - m).Prime ∧ (10130 + m).Prime :=
  ⟨39, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10131 : ∃ m : ℕ, m ≤ 10131 ∧ (10131 - m).Prime ∧ (10131 + m).Prime :=
  ⟨20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10132 : ∃ m : ℕ, m ≤ 10132 ∧ (10132 - m).Prime ∧ (10132 + m).Prime :=
  ⟨201, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10133 : ∃ m : ℕ, m ≤ 10133 ∧ (10133 - m).Prime ∧ (10133 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10134 : ∃ m : ℕ, m ≤ 10134 ∧ (10134 - m).Prime ∧ (10134 + m).Prime :=
  ⟨35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10135 : ∃ m : ℕ, m ≤ 10135 ∧ (10135 - m).Prime ∧ (10135 + m).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10136 : ∃ m : ℕ, m ≤ 10136 ∧ (10136 - m).Prime ∧ (10136 + m).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10137 : ∃ m : ℕ, m ≤ 10137 ∧ (10137 - m).Prime ∧ (10137 + m).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10138 : ∃ m : ℕ, m ≤ 10138 ∧ (10138 - m).Prime ∧ (10138 + m).Prime :=
  ⟨39, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10139 : ∃ m : ℕ, m ≤ 10139 ∧ (10139 - m).Prime ∧ (10139 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10140 : ∃ m : ℕ, m ≤ 10140 ∧ (10140 - m).Prime ∧ (10140 + m).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10141 : ∃ m : ℕ, m ≤ 10141 ∧ (10141 - m).Prime ∧ (10141 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10142 : ∃ m : ℕ, m ≤ 10142 ∧ (10142 - m).Prime ∧ (10142 + m).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10143 : ∃ m : ℕ, m ≤ 10143 ∧ (10143 - m).Prime ∧ (10143 + m).Prime :=
  ⟨50, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10144 : ∃ m : ℕ, m ≤ 10144 ∧ (10144 - m).Prime ∧ (10144 + m).Prime :=
  ⟨33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10145 : ∃ m : ℕ, m ≤ 10145 ∧ (10145 - m).Prime ∧ (10145 + m).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10146 : ∃ m : ℕ, m ≤ 10146 ∧ (10146 - m).Prime ∧ (10146 + m).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10147 : ∃ m : ℕ, m ≤ 10147 ∧ (10147 - m).Prime ∧ (10147 + m).Prime :=
  ⟨174, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10148 : ∃ m : ℕ, m ≤ 10148 ∧ (10148 - m).Prime ∧ (10148 + m).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10149 : ∃ m : ℕ, m ≤ 10149 ∧ (10149 - m).Prime ∧ (10149 + m).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10150 : ∃ m : ℕ, m ≤ 10150 ∧ (10150 - m).Prime ∧ (10150 + m).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10151 : ∃ m : ℕ, m ≤ 10151 ∧ (10151 - m).Prime ∧ (10151 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_10002_10021 (n : ℕ) (hlo : 10002 ≤ n) (hhi : n ≤ 10021) :
    ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime := by
  interval_cases n
  · exact exists_10002
  · exact exists_10003
  · exact exists_10004
  · exact exists_10005
  · exact exists_10006
  · exact exists_10007
  · exact exists_10008
  · exact exists_10009
  · exact exists_10010
  · exact exists_10011
  · exact exists_10012
  · exact exists_10013
  · exact exists_10014
  · exact exists_10015
  · exact exists_10016
  · exact exists_10017
  · exact exists_10018
  · exact exists_10019
  · exact exists_10020
  · exact exists_10021
private theorem exists_block_10022_10041 (n : ℕ) (hlo : 10022 ≤ n) (hhi : n ≤ 10041) :
    ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime := by
  interval_cases n
  · exact exists_10022
  · exact exists_10023
  · exact exists_10024
  · exact exists_10025
  · exact exists_10026
  · exact exists_10027
  · exact exists_10028
  · exact exists_10029
  · exact exists_10030
  · exact exists_10031
  · exact exists_10032
  · exact exists_10033
  · exact exists_10034
  · exact exists_10035
  · exact exists_10036
  · exact exists_10037
  · exact exists_10038
  · exact exists_10039
  · exact exists_10040
  · exact exists_10041
private theorem exists_block_10042_10061 (n : ℕ) (hlo : 10042 ≤ n) (hhi : n ≤ 10061) :
    ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime := by
  interval_cases n
  · exact exists_10042
  · exact exists_10043
  · exact exists_10044
  · exact exists_10045
  · exact exists_10046
  · exact exists_10047
  · exact exists_10048
  · exact exists_10049
  · exact exists_10050
  · exact exists_10051
  · exact exists_10052
  · exact exists_10053
  · exact exists_10054
  · exact exists_10055
  · exact exists_10056
  · exact exists_10057
  · exact exists_10058
  · exact exists_10059
  · exact exists_10060
  · exact exists_10061
private theorem exists_block_10062_10081 (n : ℕ) (hlo : 10062 ≤ n) (hhi : n ≤ 10081) :
    ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime := by
  interval_cases n
  · exact exists_10062
  · exact exists_10063
  · exact exists_10064
  · exact exists_10065
  · exact exists_10066
  · exact exists_10067
  · exact exists_10068
  · exact exists_10069
  · exact exists_10070
  · exact exists_10071
  · exact exists_10072
  · exact exists_10073
  · exact exists_10074
  · exact exists_10075
  · exact exists_10076
  · exact exists_10077
  · exact exists_10078
  · exact exists_10079
  · exact exists_10080
  · exact exists_10081
private theorem exists_block_10082_10101 (n : ℕ) (hlo : 10082 ≤ n) (hhi : n ≤ 10101) :
    ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime := by
  interval_cases n
  · exact exists_10082
  · exact exists_10083
  · exact exists_10084
  · exact exists_10085
  · exact exists_10086
  · exact exists_10087
  · exact exists_10088
  · exact exists_10089
  · exact exists_10090
  · exact exists_10091
  · exact exists_10092
  · exact exists_10093
  · exact exists_10094
  · exact exists_10095
  · exact exists_10096
  · exact exists_10097
  · exact exists_10098
  · exact exists_10099
  · exact exists_10100
  · exact exists_10101
private theorem exists_block_10102_10121 (n : ℕ) (hlo : 10102 ≤ n) (hhi : n ≤ 10121) :
    ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime := by
  interval_cases n
  · exact exists_10102
  · exact exists_10103
  · exact exists_10104
  · exact exists_10105
  · exact exists_10106
  · exact exists_10107
  · exact exists_10108
  · exact exists_10109
  · exact exists_10110
  · exact exists_10111
  · exact exists_10112
  · exact exists_10113
  · exact exists_10114
  · exact exists_10115
  · exact exists_10116
  · exact exists_10117
  · exact exists_10118
  · exact exists_10119
  · exact exists_10120
  · exact exists_10121
private theorem exists_block_10122_10141 (n : ℕ) (hlo : 10122 ≤ n) (hhi : n ≤ 10141) :
    ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime := by
  interval_cases n
  · exact exists_10122
  · exact exists_10123
  · exact exists_10124
  · exact exists_10125
  · exact exists_10126
  · exact exists_10127
  · exact exists_10128
  · exact exists_10129
  · exact exists_10130
  · exact exists_10131
  · exact exists_10132
  · exact exists_10133
  · exact exists_10134
  · exact exists_10135
  · exact exists_10136
  · exact exists_10137
  · exact exists_10138
  · exact exists_10139
  · exact exists_10140
  · exact exists_10141
private theorem exists_block_10142_10151 (n : ℕ) (hlo : 10142 ≤ n) (hhi : n ≤ 10151) :
    ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime := by
  interval_cases n
  · exact exists_10142
  · exact exists_10143
  · exact exists_10144
  · exact exists_10145
  · exact exists_10146
  · exact exists_10147
  · exact exists_10148
  · exact exists_10149
  · exact exists_10150
  · exact exists_10151

private theorem exists_of_range (n : ℕ) (hn : 10001 < n) (hN : n ≤ 10151) :
    ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime := by
  rcases Nat.lt_or_ge n 10022 with h10022 | h10022
  · exact exists_block_10002_10021 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h10022)
  rcases Nat.lt_or_ge n 10042 with h10042 | h10042
  · exact exists_block_10022_10041 n h10022 (Nat.lt_succ_iff.mp h10042)
  rcases Nat.lt_or_ge n 10062 with h10062 | h10062
  · exact exists_block_10042_10061 n h10042 (Nat.lt_succ_iff.mp h10062)
  rcases Nat.lt_or_ge n 10082 with h10082 | h10082
  · exact exists_block_10062_10081 n h10062 (Nat.lt_succ_iff.mp h10082)
  rcases Nat.lt_or_ge n 10102 with h10102 | h10102
  · exact exists_block_10082_10101 n h10082 (Nat.lt_succ_iff.mp h10102)
  rcases Nat.lt_or_ge n 10122 with h10122 | h10122
  · exact exists_block_10102_10121 n h10102 (Nat.lt_succ_iff.mp h10122)
  rcases Nat.lt_or_ge n 10142 with h10142 | h10142
  · exact exists_block_10122_10141 n h10122 (Nat.lt_succ_iff.mp h10142)
  exact exists_block_10142_10151 n h10142 hN

def H1 : Prop :=
  ∀ n : ℕ, 10001 < n → n ≤ 10151 → ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime

def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → 10151 < n → ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a047160_R2.H2 := by
  intro h1 h2 n h2n hn
  rcases Nat.lt_or_ge 10151 n with h | h
  · exact h2 n h2n h
  · exact h1 n hn h

end OMA.R_oeis_a047160_R2_H2_R1
