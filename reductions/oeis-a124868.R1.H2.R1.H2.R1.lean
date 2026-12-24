import OMAReductions.R_oeis_a124868_R1_H2_R1
import Mathlib

/-
  Every r with 9998 ≤ r ≤ 10147: if r is prime, 3 + r = a + b with primes a ≤ b, a ≠ 3.
  The leftover is every r > 10147.
-/

namespace OMA.R_oeis_a124868_R1_H2_R1_H2_R1

private theorem exists_9998 (hp : Nat.Prime 9998) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 9998 :=
  absurd hp (by norm_num)
private theorem exists_9999 (hp : Nat.Prime 9999) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 9999 :=
  absurd hp (by norm_num)
private theorem exists_10000 (hp : Nat.Prime 10000) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10000 :=
  absurd hp (by norm_num)
private theorem exists_10001 (hp : Nat.Prime 10001) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10001 :=
  absurd hp (by norm_num)
private theorem exists_10002 (hp : Nat.Prime 10002) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10002 :=
  absurd hp (by norm_num)
private theorem exists_10003 (hp : Nat.Prime 10003) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10003 :=
  absurd hp (by norm_num)
private theorem exists_10004 (hp : Nat.Prime 10004) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10004 :=
  absurd hp (by norm_num)
private theorem exists_10005 (hp : Nat.Prime 10005) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10005 :=
  absurd hp (by norm_num)
private theorem exists_10006 (hp : Nat.Prime 10006) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10006 :=
  absurd hp (by norm_num)
private theorem exists_10007 (hp : Nat.Prime 10007) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10007 :=
  ⟨37, 9973, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10008 (hp : Nat.Prime 10008) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10008 :=
  absurd hp (by norm_num)
private theorem exists_10009 (hp : Nat.Prime 10009) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10009 :=
  ⟨5, 10007, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10010 (hp : Nat.Prime 10010) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10010 :=
  absurd hp (by norm_num)
private theorem exists_10011 (hp : Nat.Prime 10011) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10011 :=
  absurd hp (by norm_num)
private theorem exists_10012 (hp : Nat.Prime 10012) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10012 :=
  absurd hp (by norm_num)
private theorem exists_10013 (hp : Nat.Prime 10013) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10013 :=
  absurd hp (by norm_num)
private theorem exists_10014 (hp : Nat.Prime 10014) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10014 :=
  absurd hp (by norm_num)
private theorem exists_10015 (hp : Nat.Prime 10015) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10015 :=
  absurd hp (by norm_num)
private theorem exists_10016 (hp : Nat.Prime 10016) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10016 :=
  absurd hp (by norm_num)
private theorem exists_10017 (hp : Nat.Prime 10017) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10017 :=
  absurd hp (by norm_num)
private theorem exists_10018 (hp : Nat.Prime 10018) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10018 :=
  absurd hp (by norm_num)
private theorem exists_10019 (hp : Nat.Prime 10019) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10019 :=
  absurd hp (by norm_num)
private theorem exists_10020 (hp : Nat.Prime 10020) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10020 :=
  absurd hp (by norm_num)
private theorem exists_10021 (hp : Nat.Prime 10021) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10021 :=
  absurd hp (by norm_num)
private theorem exists_10022 (hp : Nat.Prime 10022) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10022 :=
  absurd hp (by norm_num)
private theorem exists_10023 (hp : Nat.Prime 10023) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10023 :=
  absurd hp (by norm_num)
private theorem exists_10024 (hp : Nat.Prime 10024) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10024 :=
  absurd hp (by norm_num)
private theorem exists_10025 (hp : Nat.Prime 10025) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10025 :=
  absurd hp (by norm_num)
private theorem exists_10026 (hp : Nat.Prime 10026) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10026 :=
  absurd hp (by norm_num)
private theorem exists_10027 (hp : Nat.Prime 10027) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10027 :=
  absurd hp (by norm_num)
private theorem exists_10028 (hp : Nat.Prime 10028) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10028 :=
  absurd hp (by norm_num)
private theorem exists_10029 (hp : Nat.Prime 10029) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10029 :=
  absurd hp (by norm_num)
private theorem exists_10030 (hp : Nat.Prime 10030) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10030 :=
  absurd hp (by norm_num)
private theorem exists_10031 (hp : Nat.Prime 10031) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10031 :=
  absurd hp (by norm_num)
private theorem exists_10032 (hp : Nat.Prime 10032) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10032 :=
  absurd hp (by norm_num)
private theorem exists_10033 (hp : Nat.Prime 10033) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10033 :=
  absurd hp (by norm_num)
private theorem exists_10034 (hp : Nat.Prime 10034) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10034 :=
  absurd hp (by norm_num)
private theorem exists_10035 (hp : Nat.Prime 10035) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10035 :=
  absurd hp (by norm_num)
private theorem exists_10036 (hp : Nat.Prime 10036) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10036 :=
  absurd hp (by norm_num)
private theorem exists_10037 (hp : Nat.Prime 10037) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10037 :=
  ⟨31, 10009, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10038 (hp : Nat.Prime 10038) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10038 :=
  absurd hp (by norm_num)
private theorem exists_10039 (hp : Nat.Prime 10039) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10039 :=
  ⟨5, 10037, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10040 (hp : Nat.Prime 10040) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10040 :=
  absurd hp (by norm_num)
private theorem exists_10041 (hp : Nat.Prime 10041) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10041 :=
  absurd hp (by norm_num)
private theorem exists_10042 (hp : Nat.Prime 10042) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10042 :=
  absurd hp (by norm_num)
private theorem exists_10043 (hp : Nat.Prime 10043) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10043 :=
  absurd hp (by norm_num)
private theorem exists_10044 (hp : Nat.Prime 10044) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10044 :=
  absurd hp (by norm_num)
private theorem exists_10045 (hp : Nat.Prime 10045) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10045 :=
  absurd hp (by norm_num)
private theorem exists_10046 (hp : Nat.Prime 10046) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10046 :=
  absurd hp (by norm_num)
private theorem exists_10047 (hp : Nat.Prime 10047) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10047 :=
  absurd hp (by norm_num)
private theorem exists_10048 (hp : Nat.Prime 10048) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10048 :=
  absurd hp (by norm_num)
private theorem exists_10049 (hp : Nat.Prime 10049) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10049 :=
  absurd hp (by norm_num)
private theorem exists_10050 (hp : Nat.Prime 10050) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10050 :=
  absurd hp (by norm_num)
private theorem exists_10051 (hp : Nat.Prime 10051) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10051 :=
  absurd hp (by norm_num)
private theorem exists_10052 (hp : Nat.Prime 10052) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10052 :=
  absurd hp (by norm_num)
private theorem exists_10053 (hp : Nat.Prime 10053) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10053 :=
  absurd hp (by norm_num)
private theorem exists_10054 (hp : Nat.Prime 10054) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10054 :=
  absurd hp (by norm_num)
private theorem exists_10055 (hp : Nat.Prime 10055) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10055 :=
  absurd hp (by norm_num)
private theorem exists_10056 (hp : Nat.Prime 10056) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10056 :=
  absurd hp (by norm_num)
private theorem exists_10057 (hp : Nat.Prime 10057) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10057 :=
  absurd hp (by norm_num)
private theorem exists_10058 (hp : Nat.Prime 10058) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10058 :=
  absurd hp (by norm_num)
private theorem exists_10059 (hp : Nat.Prime 10059) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10059 :=
  absurd hp (by norm_num)
private theorem exists_10060 (hp : Nat.Prime 10060) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10060 :=
  absurd hp (by norm_num)
private theorem exists_10061 (hp : Nat.Prime 10061) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10061 :=
  ⟨97, 9967, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10062 (hp : Nat.Prime 10062) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10062 :=
  absurd hp (by norm_num)
private theorem exists_10063 (hp : Nat.Prime 10063) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10063 :=
  absurd hp (by norm_num)
private theorem exists_10064 (hp : Nat.Prime 10064) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10064 :=
  absurd hp (by norm_num)
private theorem exists_10065 (hp : Nat.Prime 10065) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10065 :=
  absurd hp (by norm_num)
private theorem exists_10066 (hp : Nat.Prime 10066) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10066 :=
  absurd hp (by norm_num)
private theorem exists_10067 (hp : Nat.Prime 10067) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10067 :=
  ⟨31, 10039, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10068 (hp : Nat.Prime 10068) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10068 :=
  absurd hp (by norm_num)
private theorem exists_10069 (hp : Nat.Prime 10069) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10069 :=
  ⟨5, 10067, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10070 (hp : Nat.Prime 10070) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10070 :=
  absurd hp (by norm_num)
private theorem exists_10071 (hp : Nat.Prime 10071) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10071 :=
  absurd hp (by norm_num)
private theorem exists_10072 (hp : Nat.Prime 10072) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10072 :=
  absurd hp (by norm_num)
private theorem exists_10073 (hp : Nat.Prime 10073) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10073 :=
  absurd hp (by norm_num)
private theorem exists_10074 (hp : Nat.Prime 10074) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10074 :=
  absurd hp (by norm_num)
private theorem exists_10075 (hp : Nat.Prime 10075) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10075 :=
  absurd hp (by norm_num)
private theorem exists_10076 (hp : Nat.Prime 10076) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10076 :=
  absurd hp (by norm_num)
private theorem exists_10077 (hp : Nat.Prime 10077) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10077 :=
  absurd hp (by norm_num)
private theorem exists_10078 (hp : Nat.Prime 10078) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10078 :=
  absurd hp (by norm_num)
private theorem exists_10079 (hp : Nat.Prime 10079) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10079 :=
  ⟨13, 10069, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10080 (hp : Nat.Prime 10080) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10080 :=
  absurd hp (by norm_num)
private theorem exists_10081 (hp : Nat.Prime 10081) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10081 :=
  absurd hp (by norm_num)
private theorem exists_10082 (hp : Nat.Prime 10082) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10082 :=
  absurd hp (by norm_num)
private theorem exists_10083 (hp : Nat.Prime 10083) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10083 :=
  absurd hp (by norm_num)
private theorem exists_10084 (hp : Nat.Prime 10084) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10084 :=
  absurd hp (by norm_num)
private theorem exists_10085 (hp : Nat.Prime 10085) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10085 :=
  absurd hp (by norm_num)
private theorem exists_10086 (hp : Nat.Prime 10086) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10086 :=
  absurd hp (by norm_num)
private theorem exists_10087 (hp : Nat.Prime 10087) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10087 :=
  absurd hp (by norm_num)
private theorem exists_10088 (hp : Nat.Prime 10088) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10088 :=
  absurd hp (by norm_num)
private theorem exists_10089 (hp : Nat.Prime 10089) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10089 :=
  absurd hp (by norm_num)
private theorem exists_10090 (hp : Nat.Prime 10090) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10090 :=
  absurd hp (by norm_num)
private theorem exists_10091 (hp : Nat.Prime 10091) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10091 :=
  ⟨127, 9967, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10092 (hp : Nat.Prime 10092) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10092 :=
  absurd hp (by norm_num)
private theorem exists_10093 (hp : Nat.Prime 10093) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10093 :=
  ⟨5, 10091, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10094 (hp : Nat.Prime 10094) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10094 :=
  absurd hp (by norm_num)
private theorem exists_10095 (hp : Nat.Prime 10095) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10095 :=
  absurd hp (by norm_num)
private theorem exists_10096 (hp : Nat.Prime 10096) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10096 :=
  absurd hp (by norm_num)
private theorem exists_10097 (hp : Nat.Prime 10097) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10097 :=
  absurd hp (by norm_num)
private theorem exists_10098 (hp : Nat.Prime 10098) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10098 :=
  absurd hp (by norm_num)
private theorem exists_10099 (hp : Nat.Prime 10099) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10099 :=
  ⟨11, 10091, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10100 (hp : Nat.Prime 10100) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10100 :=
  absurd hp (by norm_num)
private theorem exists_10101 (hp : Nat.Prime 10101) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10101 :=
  absurd hp (by norm_num)
private theorem exists_10102 (hp : Nat.Prime 10102) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10102 :=
  absurd hp (by norm_num)
private theorem exists_10103 (hp : Nat.Prime 10103) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10103 :=
  ⟨7, 10099, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10104 (hp : Nat.Prime 10104) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10104 :=
  absurd hp (by norm_num)
private theorem exists_10105 (hp : Nat.Prime 10105) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10105 :=
  absurd hp (by norm_num)
private theorem exists_10106 (hp : Nat.Prime 10106) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10106 :=
  absurd hp (by norm_num)
private theorem exists_10107 (hp : Nat.Prime 10107) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10107 :=
  absurd hp (by norm_num)
private theorem exists_10108 (hp : Nat.Prime 10108) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10108 :=
  absurd hp (by norm_num)
private theorem exists_10109 (hp : Nat.Prime 10109) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10109 :=
  absurd hp (by norm_num)
private theorem exists_10110 (hp : Nat.Prime 10110) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10110 :=
  absurd hp (by norm_num)
private theorem exists_10111 (hp : Nat.Prime 10111) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10111 :=
  ⟨11, 10103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10112 (hp : Nat.Prime 10112) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10112 :=
  absurd hp (by norm_num)
private theorem exists_10113 (hp : Nat.Prime 10113) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10113 :=
  absurd hp (by norm_num)
private theorem exists_10114 (hp : Nat.Prime 10114) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10114 :=
  absurd hp (by norm_num)
private theorem exists_10115 (hp : Nat.Prime 10115) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10115 :=
  absurd hp (by norm_num)
private theorem exists_10116 (hp : Nat.Prime 10116) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10116 :=
  absurd hp (by norm_num)
private theorem exists_10117 (hp : Nat.Prime 10117) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10117 :=
  absurd hp (by norm_num)
private theorem exists_10118 (hp : Nat.Prime 10118) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10118 :=
  absurd hp (by norm_num)
private theorem exists_10119 (hp : Nat.Prime 10119) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10119 :=
  absurd hp (by norm_num)
private theorem exists_10120 (hp : Nat.Prime 10120) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10120 :=
  absurd hp (by norm_num)
private theorem exists_10121 (hp : Nat.Prime 10121) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10121 :=
  absurd hp (by norm_num)
private theorem exists_10122 (hp : Nat.Prime 10122) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10122 :=
  absurd hp (by norm_num)
private theorem exists_10123 (hp : Nat.Prime 10123) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10123 :=
  absurd hp (by norm_num)
private theorem exists_10124 (hp : Nat.Prime 10124) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10124 :=
  absurd hp (by norm_num)
private theorem exists_10125 (hp : Nat.Prime 10125) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10125 :=
  absurd hp (by norm_num)
private theorem exists_10126 (hp : Nat.Prime 10126) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10126 :=
  absurd hp (by norm_num)
private theorem exists_10127 (hp : Nat.Prime 10127) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10127 :=
  absurd hp (by norm_num)
private theorem exists_10128 (hp : Nat.Prime 10128) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10128 :=
  absurd hp (by norm_num)
private theorem exists_10129 (hp : Nat.Prime 10129) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10129 :=
  absurd hp (by norm_num)
private theorem exists_10130 (hp : Nat.Prime 10130) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10130 :=
  absurd hp (by norm_num)
private theorem exists_10131 (hp : Nat.Prime 10131) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10131 :=
  absurd hp (by norm_num)
private theorem exists_10132 (hp : Nat.Prime 10132) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10132 :=
  absurd hp (by norm_num)
private theorem exists_10133 (hp : Nat.Prime 10133) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10133 :=
  ⟨37, 10099, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10134 (hp : Nat.Prime 10134) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10134 :=
  absurd hp (by norm_num)
private theorem exists_10135 (hp : Nat.Prime 10135) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10135 :=
  absurd hp (by norm_num)
private theorem exists_10136 (hp : Nat.Prime 10136) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10136 :=
  absurd hp (by norm_num)
private theorem exists_10137 (hp : Nat.Prime 10137) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10137 :=
  absurd hp (by norm_num)
private theorem exists_10138 (hp : Nat.Prime 10138) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10138 :=
  absurd hp (by norm_num)
private theorem exists_10139 (hp : Nat.Prime 10139) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10139 :=
  ⟨31, 10111, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10140 (hp : Nat.Prime 10140) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10140 :=
  absurd hp (by norm_num)
private theorem exists_10141 (hp : Nat.Prime 10141) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10141 :=
  ⟨5, 10139, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10142 (hp : Nat.Prime 10142) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10142 :=
  absurd hp (by norm_num)
private theorem exists_10143 (hp : Nat.Prime 10143) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10143 :=
  absurd hp (by norm_num)
private theorem exists_10144 (hp : Nat.Prime 10144) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10144 :=
  absurd hp (by norm_num)
private theorem exists_10145 (hp : Nat.Prime 10145) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10145 :=
  absurd hp (by norm_num)
private theorem exists_10146 (hp : Nat.Prime 10146) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10146 :=
  absurd hp (by norm_num)
private theorem exists_10147 (hp : Nat.Prime 10147) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + 10147 :=
  absurd hp (by norm_num)
private theorem exists_block_9998_10017 (r : ℕ) (hlo : 9998 ≤ r) (hhi : r ≤ 10017) (hp : r.Prime) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + r := by
  interval_cases r
  · exact exists_9998 hp
  · exact exists_9999 hp
  · exact exists_10000 hp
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
private theorem exists_block_10018_10037 (r : ℕ) (hlo : 10018 ≤ r) (hhi : r ≤ 10037) (hp : r.Prime) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + r := by
  interval_cases r
  · exact exists_10018 hp
  · exact exists_10019 hp
  · exact exists_10020 hp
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
private theorem exists_block_10038_10057 (r : ℕ) (hlo : 10038 ≤ r) (hhi : r ≤ 10057) (hp : r.Prime) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + r := by
  interval_cases r
  · exact exists_10038 hp
  · exact exists_10039 hp
  · exact exists_10040 hp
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
private theorem exists_block_10058_10077 (r : ℕ) (hlo : 10058 ≤ r) (hhi : r ≤ 10077) (hp : r.Prime) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + r := by
  interval_cases r
  · exact exists_10058 hp
  · exact exists_10059 hp
  · exact exists_10060 hp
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
private theorem exists_block_10078_10097 (r : ℕ) (hlo : 10078 ≤ r) (hhi : r ≤ 10097) (hp : r.Prime) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + r := by
  interval_cases r
  · exact exists_10078 hp
  · exact exists_10079 hp
  · exact exists_10080 hp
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
private theorem exists_block_10098_10117 (r : ℕ) (hlo : 10098 ≤ r) (hhi : r ≤ 10117) (hp : r.Prime) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + r := by
  interval_cases r
  · exact exists_10098 hp
  · exact exists_10099 hp
  · exact exists_10100 hp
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
private theorem exists_block_10118_10137 (r : ℕ) (hlo : 10118 ≤ r) (hhi : r ≤ 10137) (hp : r.Prime) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + r := by
  interval_cases r
  · exact exists_10118 hp
  · exact exists_10119 hp
  · exact exists_10120 hp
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
private theorem exists_block_10138_10147 (r : ℕ) (hlo : 10138 ≤ r) (hhi : r ≤ 10147) (hp : r.Prime) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + r := by
  interval_cases r
  · exact exists_10138 hp
  · exact exists_10139 hp
  · exact exists_10140 hp
  · exact exists_10141 hp
  · exact exists_10142 hp
  · exact exists_10143 hp
  · exact exists_10144 hp
  · exact exists_10145 hp
  · exact exists_10146 hp
  · exact exists_10147 hp

private theorem exists_of_range (r : ℕ) (hn : 9997 < r) (hN : r ≤ 10147) (hp : r.Prime) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + r := by
  rcases Nat.lt_or_ge r 10018 with h10018 | h10018
  · exact exists_block_9998_10017 r (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h10018) hp
  rcases Nat.lt_or_ge r 10038 with h10038 | h10038
  · exact exists_block_10018_10037 r h10018 (Nat.lt_succ_iff.mp h10038) hp
  rcases Nat.lt_or_ge r 10058 with h10058 | h10058
  · exact exists_block_10038_10057 r h10038 (Nat.lt_succ_iff.mp h10058) hp
  rcases Nat.lt_or_ge r 10078 with h10078 | h10078
  · exact exists_block_10058_10077 r h10058 (Nat.lt_succ_iff.mp h10078) hp
  rcases Nat.lt_or_ge r 10098 with h10098 | h10098
  · exact exists_block_10078_10097 r h10078 (Nat.lt_succ_iff.mp h10098) hp
  rcases Nat.lt_or_ge r 10118 with h10118 | h10118
  · exact exists_block_10098_10117 r h10098 (Nat.lt_succ_iff.mp h10118) hp
  rcases Nat.lt_or_ge r 10138 with h10138 | h10138
  · exact exists_block_10118_10137 r h10118 (Nat.lt_succ_iff.mp h10138) hp
  exact exists_block_10138_10147 r h10138 hN hp

def H1 : Prop :=
  ∀ r : ℕ, 9997 < r → r ≤ 10147 → r.Prime → ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + r

def H2 : Prop :=
  ∀ r : ℕ, 10147 < r → r.Prime → ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + r

theorem H1_holds : H1 := by
  intro r hn hN hp
  exact exists_of_range r hn hN hp

theorem main : H1 → H2 → OMA.R_oeis_a124868_R1_H2_R1.H2 := by
  intro h1 h2 r hp hl
  rcases Nat.lt_or_ge 10147 r with h | h
  · exact h2 r h hp
  · exact h1 r hl h hp

end OMA.R_oeis_a124868_R1_H2_R1_H2_R1
