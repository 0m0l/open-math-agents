import OMAReductions.R_oeis_a005278_R1
import Mathlib

/-
  Every k with 10001 ≤ k ≤ 10150: if k is odd and composite, k + 1 = p + q with primes p < q.
  The leftover is every k > 10150.
-/

namespace OMA.R_oeis_a005278_R1_H2_R1

private theorem exists_10001 (ho : Odd 10001) (hnp : ¬ Nat.Prime 10001) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10001 + 1 :=
  ⟨29, 9973, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10002 (ho : Odd 10002) (hnp : ¬ Nat.Prime 10002) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10002 + 1 :=
  absurd ho (by decide)
private theorem exists_10003 (ho : Odd 10003) (hnp : ¬ Nat.Prime 10003) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10003 + 1 :=
  ⟨31, 9973, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10004 (ho : Odd 10004) (hnp : ¬ Nat.Prime 10004) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10004 + 1 :=
  absurd ho (by decide)
private theorem exists_10005 (ho : Odd 10005) (hnp : ¬ Nat.Prime 10005) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10005 + 1 :=
  ⟨83, 9923, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10006 (ho : Odd 10006) (hnp : ¬ Nat.Prime 10006) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10006 + 1 :=
  absurd ho (by decide)
private theorem exists_10007 (ho : Odd 10007) (hnp : ¬ Nat.Prime 10007) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10007 + 1 :=
  absurd hnp (by norm_num)
private theorem exists_10008 (ho : Odd 10008) (hnp : ¬ Nat.Prime 10008) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10008 + 1 :=
  absurd ho (by decide)
private theorem exists_10009 (ho : Odd 10009) (hnp : ¬ Nat.Prime 10009) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10009 + 1 :=
  absurd hnp (by norm_num)
private theorem exists_10010 (ho : Odd 10010) (hnp : ¬ Nat.Prime 10010) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10010 + 1 :=
  absurd ho (by decide)
private theorem exists_10011 (ho : Odd 10011) (hnp : ¬ Nat.Prime 10011) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10011 + 1 :=
  ⟨3, 10009, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10012 (ho : Odd 10012) (hnp : ¬ Nat.Prime 10012) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10012 + 1 :=
  absurd ho (by decide)
private theorem exists_10013 (ho : Odd 10013) (hnp : ¬ Nat.Prime 10013) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10013 + 1 :=
  ⟨5, 10009, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10014 (ho : Odd 10014) (hnp : ¬ Nat.Prime 10014) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10014 + 1 :=
  absurd ho (by decide)
private theorem exists_10015 (ho : Odd 10015) (hnp : ¬ Nat.Prime 10015) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10015 + 1 :=
  ⟨7, 10009, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10016 (ho : Odd 10016) (hnp : ¬ Nat.Prime 10016) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10016 + 1 :=
  absurd ho (by decide)
private theorem exists_10017 (ho : Odd 10017) (hnp : ¬ Nat.Prime 10017) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10017 + 1 :=
  ⟨11, 10007, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10018 (ho : Odd 10018) (hnp : ¬ Nat.Prime 10018) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10018 + 1 :=
  absurd ho (by decide)
private theorem exists_10019 (ho : Odd 10019) (hnp : ¬ Nat.Prime 10019) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10019 + 1 :=
  ⟨11, 10009, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10020 (ho : Odd 10020) (hnp : ¬ Nat.Prime 10020) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10020 + 1 :=
  absurd ho (by decide)
private theorem exists_10021 (ho : Odd 10021) (hnp : ¬ Nat.Prime 10021) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10021 + 1 :=
  ⟨13, 10009, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10022 (ho : Odd 10022) (hnp : ¬ Nat.Prime 10022) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10022 + 1 :=
  absurd ho (by decide)
private theorem exists_10023 (ho : Odd 10023) (hnp : ¬ Nat.Prime 10023) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10023 + 1 :=
  ⟨17, 10007, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10024 (ho : Odd 10024) (hnp : ¬ Nat.Prime 10024) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10024 + 1 :=
  absurd ho (by decide)
private theorem exists_10025 (ho : Odd 10025) (hnp : ¬ Nat.Prime 10025) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10025 + 1 :=
  ⟨17, 10009, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10026 (ho : Odd 10026) (hnp : ¬ Nat.Prime 10026) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10026 + 1 :=
  absurd ho (by decide)
private theorem exists_10027 (ho : Odd 10027) (hnp : ¬ Nat.Prime 10027) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10027 + 1 :=
  ⟨19, 10009, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10028 (ho : Odd 10028) (hnp : ¬ Nat.Prime 10028) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10028 + 1 :=
  absurd ho (by decide)
private theorem exists_10029 (ho : Odd 10029) (hnp : ¬ Nat.Prime 10029) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10029 + 1 :=
  ⟨23, 10007, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10030 (ho : Odd 10030) (hnp : ¬ Nat.Prime 10030) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10030 + 1 :=
  absurd ho (by decide)
private theorem exists_10031 (ho : Odd 10031) (hnp : ¬ Nat.Prime 10031) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10031 + 1 :=
  ⟨23, 10009, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10032 (ho : Odd 10032) (hnp : ¬ Nat.Prime 10032) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10032 + 1 :=
  absurd ho (by decide)
private theorem exists_10033 (ho : Odd 10033) (hnp : ¬ Nat.Prime 10033) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10033 + 1 :=
  ⟨61, 9973, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10034 (ho : Odd 10034) (hnp : ¬ Nat.Prime 10034) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10034 + 1 :=
  absurd ho (by decide)
private theorem exists_10035 (ho : Odd 10035) (hnp : ¬ Nat.Prime 10035) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10035 + 1 :=
  ⟨29, 10007, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10036 (ho : Odd 10036) (hnp : ¬ Nat.Prime 10036) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10036 + 1 :=
  absurd ho (by decide)
private theorem exists_10037 (ho : Odd 10037) (hnp : ¬ Nat.Prime 10037) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10037 + 1 :=
  absurd hnp (by norm_num)
private theorem exists_10038 (ho : Odd 10038) (hnp : ¬ Nat.Prime 10038) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10038 + 1 :=
  absurd ho (by decide)
private theorem exists_10039 (ho : Odd 10039) (hnp : ¬ Nat.Prime 10039) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10039 + 1 :=
  absurd hnp (by norm_num)
private theorem exists_10040 (ho : Odd 10040) (hnp : ¬ Nat.Prime 10040) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10040 + 1 :=
  absurd ho (by decide)
private theorem exists_10041 (ho : Odd 10041) (hnp : ¬ Nat.Prime 10041) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10041 + 1 :=
  ⟨3, 10039, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10042 (ho : Odd 10042) (hnp : ¬ Nat.Prime 10042) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10042 + 1 :=
  absurd ho (by decide)
private theorem exists_10043 (ho : Odd 10043) (hnp : ¬ Nat.Prime 10043) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10043 + 1 :=
  ⟨5, 10039, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10044 (ho : Odd 10044) (hnp : ¬ Nat.Prime 10044) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10044 + 1 :=
  absurd ho (by decide)
private theorem exists_10045 (ho : Odd 10045) (hnp : ¬ Nat.Prime 10045) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10045 + 1 :=
  ⟨7, 10039, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10046 (ho : Odd 10046) (hnp : ¬ Nat.Prime 10046) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10046 + 1 :=
  absurd ho (by decide)
private theorem exists_10047 (ho : Odd 10047) (hnp : ¬ Nat.Prime 10047) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10047 + 1 :=
  ⟨11, 10037, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10048 (ho : Odd 10048) (hnp : ¬ Nat.Prime 10048) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10048 + 1 :=
  absurd ho (by decide)
private theorem exists_10049 (ho : Odd 10049) (hnp : ¬ Nat.Prime 10049) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10049 + 1 :=
  ⟨11, 10039, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10050 (ho : Odd 10050) (hnp : ¬ Nat.Prime 10050) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10050 + 1 :=
  absurd ho (by decide)
private theorem exists_10051 (ho : Odd 10051) (hnp : ¬ Nat.Prime 10051) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10051 + 1 :=
  ⟨13, 10039, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10052 (ho : Odd 10052) (hnp : ¬ Nat.Prime 10052) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10052 + 1 :=
  absurd ho (by decide)
private theorem exists_10053 (ho : Odd 10053) (hnp : ¬ Nat.Prime 10053) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10053 + 1 :=
  ⟨17, 10037, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10054 (ho : Odd 10054) (hnp : ¬ Nat.Prime 10054) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10054 + 1 :=
  absurd ho (by decide)
private theorem exists_10055 (ho : Odd 10055) (hnp : ¬ Nat.Prime 10055) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10055 + 1 :=
  ⟨17, 10039, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10056 (ho : Odd 10056) (hnp : ¬ Nat.Prime 10056) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10056 + 1 :=
  absurd ho (by decide)
private theorem exists_10057 (ho : Odd 10057) (hnp : ¬ Nat.Prime 10057) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10057 + 1 :=
  ⟨19, 10039, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10058 (ho : Odd 10058) (hnp : ¬ Nat.Prime 10058) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10058 + 1 :=
  absurd ho (by decide)
private theorem exists_10059 (ho : Odd 10059) (hnp : ¬ Nat.Prime 10059) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10059 + 1 :=
  ⟨23, 10037, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10060 (ho : Odd 10060) (hnp : ¬ Nat.Prime 10060) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10060 + 1 :=
  absurd ho (by decide)
private theorem exists_10061 (ho : Odd 10061) (hnp : ¬ Nat.Prime 10061) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10061 + 1 :=
  absurd hnp (by norm_num)
private theorem exists_10062 (ho : Odd 10062) (hnp : ¬ Nat.Prime 10062) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10062 + 1 :=
  absurd ho (by decide)
private theorem exists_10063 (ho : Odd 10063) (hnp : ¬ Nat.Prime 10063) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10063 + 1 :=
  ⟨3, 10061, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10064 (ho : Odd 10064) (hnp : ¬ Nat.Prime 10064) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10064 + 1 :=
  absurd ho (by decide)
private theorem exists_10065 (ho : Odd 10065) (hnp : ¬ Nat.Prime 10065) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10065 + 1 :=
  ⟨5, 10061, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10066 (ho : Odd 10066) (hnp : ¬ Nat.Prime 10066) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10066 + 1 :=
  absurd ho (by decide)
private theorem exists_10067 (ho : Odd 10067) (hnp : ¬ Nat.Prime 10067) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10067 + 1 :=
  absurd hnp (by norm_num)
private theorem exists_10068 (ho : Odd 10068) (hnp : ¬ Nat.Prime 10068) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10068 + 1 :=
  absurd ho (by decide)
private theorem exists_10069 (ho : Odd 10069) (hnp : ¬ Nat.Prime 10069) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10069 + 1 :=
  absurd hnp (by norm_num)
private theorem exists_10070 (ho : Odd 10070) (hnp : ¬ Nat.Prime 10070) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10070 + 1 :=
  absurd ho (by decide)
private theorem exists_10071 (ho : Odd 10071) (hnp : ¬ Nat.Prime 10071) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10071 + 1 :=
  ⟨3, 10069, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10072 (ho : Odd 10072) (hnp : ¬ Nat.Prime 10072) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10072 + 1 :=
  absurd ho (by decide)
private theorem exists_10073 (ho : Odd 10073) (hnp : ¬ Nat.Prime 10073) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10073 + 1 :=
  ⟨5, 10069, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10074 (ho : Odd 10074) (hnp : ¬ Nat.Prime 10074) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10074 + 1 :=
  absurd ho (by decide)
private theorem exists_10075 (ho : Odd 10075) (hnp : ¬ Nat.Prime 10075) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10075 + 1 :=
  ⟨7, 10069, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10076 (ho : Odd 10076) (hnp : ¬ Nat.Prime 10076) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10076 + 1 :=
  absurd ho (by decide)
private theorem exists_10077 (ho : Odd 10077) (hnp : ¬ Nat.Prime 10077) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10077 + 1 :=
  ⟨11, 10067, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10078 (ho : Odd 10078) (hnp : ¬ Nat.Prime 10078) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10078 + 1 :=
  absurd ho (by decide)
private theorem exists_10079 (ho : Odd 10079) (hnp : ¬ Nat.Prime 10079) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10079 + 1 :=
  absurd hnp (by norm_num)
private theorem exists_10080 (ho : Odd 10080) (hnp : ¬ Nat.Prime 10080) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10080 + 1 :=
  absurd ho (by decide)
private theorem exists_10081 (ho : Odd 10081) (hnp : ¬ Nat.Prime 10081) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10081 + 1 :=
  ⟨3, 10079, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10082 (ho : Odd 10082) (hnp : ¬ Nat.Prime 10082) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10082 + 1 :=
  absurd ho (by decide)
private theorem exists_10083 (ho : Odd 10083) (hnp : ¬ Nat.Prime 10083) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10083 + 1 :=
  ⟨5, 10079, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10084 (ho : Odd 10084) (hnp : ¬ Nat.Prime 10084) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10084 + 1 :=
  absurd ho (by decide)
private theorem exists_10085 (ho : Odd 10085) (hnp : ¬ Nat.Prime 10085) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10085 + 1 :=
  ⟨7, 10079, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10086 (ho : Odd 10086) (hnp : ¬ Nat.Prime 10086) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10086 + 1 :=
  absurd ho (by decide)
private theorem exists_10087 (ho : Odd 10087) (hnp : ¬ Nat.Prime 10087) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10087 + 1 :=
  ⟨19, 10069, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10088 (ho : Odd 10088) (hnp : ¬ Nat.Prime 10088) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10088 + 1 :=
  absurd ho (by decide)
private theorem exists_10089 (ho : Odd 10089) (hnp : ¬ Nat.Prime 10089) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10089 + 1 :=
  ⟨11, 10079, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10090 (ho : Odd 10090) (hnp : ¬ Nat.Prime 10090) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10090 + 1 :=
  absurd ho (by decide)
private theorem exists_10091 (ho : Odd 10091) (hnp : ¬ Nat.Prime 10091) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10091 + 1 :=
  absurd hnp (by norm_num)
private theorem exists_10092 (ho : Odd 10092) (hnp : ¬ Nat.Prime 10092) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10092 + 1 :=
  absurd ho (by decide)
private theorem exists_10093 (ho : Odd 10093) (hnp : ¬ Nat.Prime 10093) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10093 + 1 :=
  absurd hnp (by norm_num)
private theorem exists_10094 (ho : Odd 10094) (hnp : ¬ Nat.Prime 10094) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10094 + 1 :=
  absurd ho (by decide)
private theorem exists_10095 (ho : Odd 10095) (hnp : ¬ Nat.Prime 10095) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10095 + 1 :=
  ⟨3, 10093, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10096 (ho : Odd 10096) (hnp : ¬ Nat.Prime 10096) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10096 + 1 :=
  absurd ho (by decide)
private theorem exists_10097 (ho : Odd 10097) (hnp : ¬ Nat.Prime 10097) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10097 + 1 :=
  ⟨5, 10093, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10098 (ho : Odd 10098) (hnp : ¬ Nat.Prime 10098) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10098 + 1 :=
  absurd ho (by decide)
private theorem exists_10099 (ho : Odd 10099) (hnp : ¬ Nat.Prime 10099) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10099 + 1 :=
  absurd hnp (by norm_num)
private theorem exists_10100 (ho : Odd 10100) (hnp : ¬ Nat.Prime 10100) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10100 + 1 :=
  absurd ho (by decide)
private theorem exists_10101 (ho : Odd 10101) (hnp : ¬ Nat.Prime 10101) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10101 + 1 :=
  ⟨3, 10099, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10102 (ho : Odd 10102) (hnp : ¬ Nat.Prime 10102) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10102 + 1 :=
  absurd ho (by decide)
private theorem exists_10103 (ho : Odd 10103) (hnp : ¬ Nat.Prime 10103) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10103 + 1 :=
  absurd hnp (by norm_num)
private theorem exists_10104 (ho : Odd 10104) (hnp : ¬ Nat.Prime 10104) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10104 + 1 :=
  absurd ho (by decide)
private theorem exists_10105 (ho : Odd 10105) (hnp : ¬ Nat.Prime 10105) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10105 + 1 :=
  ⟨3, 10103, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10106 (ho : Odd 10106) (hnp : ¬ Nat.Prime 10106) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10106 + 1 :=
  absurd ho (by decide)
private theorem exists_10107 (ho : Odd 10107) (hnp : ¬ Nat.Prime 10107) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10107 + 1 :=
  ⟨5, 10103, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10108 (ho : Odd 10108) (hnp : ¬ Nat.Prime 10108) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10108 + 1 :=
  absurd ho (by decide)
private theorem exists_10109 (ho : Odd 10109) (hnp : ¬ Nat.Prime 10109) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10109 + 1 :=
  ⟨7, 10103, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10110 (ho : Odd 10110) (hnp : ¬ Nat.Prime 10110) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10110 + 1 :=
  absurd ho (by decide)
private theorem exists_10111 (ho : Odd 10111) (hnp : ¬ Nat.Prime 10111) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10111 + 1 :=
  absurd hnp (by norm_num)
private theorem exists_10112 (ho : Odd 10112) (hnp : ¬ Nat.Prime 10112) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10112 + 1 :=
  absurd ho (by decide)
private theorem exists_10113 (ho : Odd 10113) (hnp : ¬ Nat.Prime 10113) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10113 + 1 :=
  ⟨3, 10111, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10114 (ho : Odd 10114) (hnp : ¬ Nat.Prime 10114) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10114 + 1 :=
  absurd ho (by decide)
private theorem exists_10115 (ho : Odd 10115) (hnp : ¬ Nat.Prime 10115) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10115 + 1 :=
  ⟨5, 10111, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10116 (ho : Odd 10116) (hnp : ¬ Nat.Prime 10116) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10116 + 1 :=
  absurd ho (by decide)
private theorem exists_10117 (ho : Odd 10117) (hnp : ¬ Nat.Prime 10117) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10117 + 1 :=
  ⟨7, 10111, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10118 (ho : Odd 10118) (hnp : ¬ Nat.Prime 10118) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10118 + 1 :=
  absurd ho (by decide)
private theorem exists_10119 (ho : Odd 10119) (hnp : ¬ Nat.Prime 10119) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10119 + 1 :=
  ⟨17, 10103, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10120 (ho : Odd 10120) (hnp : ¬ Nat.Prime 10120) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10120 + 1 :=
  absurd ho (by decide)
private theorem exists_10121 (ho : Odd 10121) (hnp : ¬ Nat.Prime 10121) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10121 + 1 :=
  ⟨11, 10111, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10122 (ho : Odd 10122) (hnp : ¬ Nat.Prime 10122) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10122 + 1 :=
  absurd ho (by decide)
private theorem exists_10123 (ho : Odd 10123) (hnp : ¬ Nat.Prime 10123) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10123 + 1 :=
  ⟨13, 10111, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10124 (ho : Odd 10124) (hnp : ¬ Nat.Prime 10124) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10124 + 1 :=
  absurd ho (by decide)
private theorem exists_10125 (ho : Odd 10125) (hnp : ¬ Nat.Prime 10125) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10125 + 1 :=
  ⟨23, 10103, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10126 (ho : Odd 10126) (hnp : ¬ Nat.Prime 10126) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10126 + 1 :=
  absurd ho (by decide)
private theorem exists_10127 (ho : Odd 10127) (hnp : ¬ Nat.Prime 10127) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10127 + 1 :=
  ⟨17, 10111, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10128 (ho : Odd 10128) (hnp : ¬ Nat.Prime 10128) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10128 + 1 :=
  absurd ho (by decide)
private theorem exists_10129 (ho : Odd 10129) (hnp : ¬ Nat.Prime 10129) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10129 + 1 :=
  ⟨19, 10111, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10130 (ho : Odd 10130) (hnp : ¬ Nat.Prime 10130) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10130 + 1 :=
  absurd ho (by decide)
private theorem exists_10131 (ho : Odd 10131) (hnp : ¬ Nat.Prime 10131) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10131 + 1 :=
  ⟨29, 10103, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10132 (ho : Odd 10132) (hnp : ¬ Nat.Prime 10132) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10132 + 1 :=
  absurd ho (by decide)
private theorem exists_10133 (ho : Odd 10133) (hnp : ¬ Nat.Prime 10133) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10133 + 1 :=
  absurd hnp (by norm_num)
private theorem exists_10134 (ho : Odd 10134) (hnp : ¬ Nat.Prime 10134) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10134 + 1 :=
  absurd ho (by decide)
private theorem exists_10135 (ho : Odd 10135) (hnp : ¬ Nat.Prime 10135) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10135 + 1 :=
  ⟨3, 10133, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10136 (ho : Odd 10136) (hnp : ¬ Nat.Prime 10136) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10136 + 1 :=
  absurd ho (by decide)
private theorem exists_10137 (ho : Odd 10137) (hnp : ¬ Nat.Prime 10137) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10137 + 1 :=
  ⟨5, 10133, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10138 (ho : Odd 10138) (hnp : ¬ Nat.Prime 10138) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10138 + 1 :=
  absurd ho (by decide)
private theorem exists_10139 (ho : Odd 10139) (hnp : ¬ Nat.Prime 10139) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10139 + 1 :=
  absurd hnp (by norm_num)
private theorem exists_10140 (ho : Odd 10140) (hnp : ¬ Nat.Prime 10140) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10140 + 1 :=
  absurd ho (by decide)
private theorem exists_10141 (ho : Odd 10141) (hnp : ¬ Nat.Prime 10141) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10141 + 1 :=
  absurd hnp (by norm_num)
private theorem exists_10142 (ho : Odd 10142) (hnp : ¬ Nat.Prime 10142) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10142 + 1 :=
  absurd ho (by decide)
private theorem exists_10143 (ho : Odd 10143) (hnp : ¬ Nat.Prime 10143) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10143 + 1 :=
  ⟨3, 10141, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10144 (ho : Odd 10144) (hnp : ¬ Nat.Prime 10144) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10144 + 1 :=
  absurd ho (by decide)
private theorem exists_10145 (ho : Odd 10145) (hnp : ¬ Nat.Prime 10145) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10145 + 1 :=
  ⟨5, 10141, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10146 (ho : Odd 10146) (hnp : ¬ Nat.Prime 10146) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10146 + 1 :=
  absurd ho (by decide)
private theorem exists_10147 (ho : Odd 10147) (hnp : ¬ Nat.Prime 10147) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10147 + 1 :=
  ⟨7, 10141, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10148 (ho : Odd 10148) (hnp : ¬ Nat.Prime 10148) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10148 + 1 :=
  absurd ho (by decide)
private theorem exists_10149 (ho : Odd 10149) (hnp : ¬ Nat.Prime 10149) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10149 + 1 :=
  ⟨11, 10139, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10150 (ho : Odd 10150) (hnp : ¬ Nat.Prime 10150) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 10150 + 1 :=
  absurd ho (by decide)
private theorem exists_block_10001_10020 (k : ℕ) (hlo : 10001 ≤ k) (hhi : k ≤ 10020) (ho : Odd k) (hnp : ¬ k.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = k + 1 := by
  interval_cases k
  · exact exists_10001 ho hnp
  · exact exists_10002 ho hnp
  · exact exists_10003 ho hnp
  · exact exists_10004 ho hnp
  · exact exists_10005 ho hnp
  · exact exists_10006 ho hnp
  · exact exists_10007 ho hnp
  · exact exists_10008 ho hnp
  · exact exists_10009 ho hnp
  · exact exists_10010 ho hnp
  · exact exists_10011 ho hnp
  · exact exists_10012 ho hnp
  · exact exists_10013 ho hnp
  · exact exists_10014 ho hnp
  · exact exists_10015 ho hnp
  · exact exists_10016 ho hnp
  · exact exists_10017 ho hnp
  · exact exists_10018 ho hnp
  · exact exists_10019 ho hnp
  · exact exists_10020 ho hnp
private theorem exists_block_10021_10040 (k : ℕ) (hlo : 10021 ≤ k) (hhi : k ≤ 10040) (ho : Odd k) (hnp : ¬ k.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = k + 1 := by
  interval_cases k
  · exact exists_10021 ho hnp
  · exact exists_10022 ho hnp
  · exact exists_10023 ho hnp
  · exact exists_10024 ho hnp
  · exact exists_10025 ho hnp
  · exact exists_10026 ho hnp
  · exact exists_10027 ho hnp
  · exact exists_10028 ho hnp
  · exact exists_10029 ho hnp
  · exact exists_10030 ho hnp
  · exact exists_10031 ho hnp
  · exact exists_10032 ho hnp
  · exact exists_10033 ho hnp
  · exact exists_10034 ho hnp
  · exact exists_10035 ho hnp
  · exact exists_10036 ho hnp
  · exact exists_10037 ho hnp
  · exact exists_10038 ho hnp
  · exact exists_10039 ho hnp
  · exact exists_10040 ho hnp
private theorem exists_block_10041_10060 (k : ℕ) (hlo : 10041 ≤ k) (hhi : k ≤ 10060) (ho : Odd k) (hnp : ¬ k.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = k + 1 := by
  interval_cases k
  · exact exists_10041 ho hnp
  · exact exists_10042 ho hnp
  · exact exists_10043 ho hnp
  · exact exists_10044 ho hnp
  · exact exists_10045 ho hnp
  · exact exists_10046 ho hnp
  · exact exists_10047 ho hnp
  · exact exists_10048 ho hnp
  · exact exists_10049 ho hnp
  · exact exists_10050 ho hnp
  · exact exists_10051 ho hnp
  · exact exists_10052 ho hnp
  · exact exists_10053 ho hnp
  · exact exists_10054 ho hnp
  · exact exists_10055 ho hnp
  · exact exists_10056 ho hnp
  · exact exists_10057 ho hnp
  · exact exists_10058 ho hnp
  · exact exists_10059 ho hnp
  · exact exists_10060 ho hnp
private theorem exists_block_10061_10080 (k : ℕ) (hlo : 10061 ≤ k) (hhi : k ≤ 10080) (ho : Odd k) (hnp : ¬ k.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = k + 1 := by
  interval_cases k
  · exact exists_10061 ho hnp
  · exact exists_10062 ho hnp
  · exact exists_10063 ho hnp
  · exact exists_10064 ho hnp
  · exact exists_10065 ho hnp
  · exact exists_10066 ho hnp
  · exact exists_10067 ho hnp
  · exact exists_10068 ho hnp
  · exact exists_10069 ho hnp
  · exact exists_10070 ho hnp
  · exact exists_10071 ho hnp
  · exact exists_10072 ho hnp
  · exact exists_10073 ho hnp
  · exact exists_10074 ho hnp
  · exact exists_10075 ho hnp
  · exact exists_10076 ho hnp
  · exact exists_10077 ho hnp
  · exact exists_10078 ho hnp
  · exact exists_10079 ho hnp
  · exact exists_10080 ho hnp
private theorem exists_block_10081_10100 (k : ℕ) (hlo : 10081 ≤ k) (hhi : k ≤ 10100) (ho : Odd k) (hnp : ¬ k.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = k + 1 := by
  interval_cases k
  · exact exists_10081 ho hnp
  · exact exists_10082 ho hnp
  · exact exists_10083 ho hnp
  · exact exists_10084 ho hnp
  · exact exists_10085 ho hnp
  · exact exists_10086 ho hnp
  · exact exists_10087 ho hnp
  · exact exists_10088 ho hnp
  · exact exists_10089 ho hnp
  · exact exists_10090 ho hnp
  · exact exists_10091 ho hnp
  · exact exists_10092 ho hnp
  · exact exists_10093 ho hnp
  · exact exists_10094 ho hnp
  · exact exists_10095 ho hnp
  · exact exists_10096 ho hnp
  · exact exists_10097 ho hnp
  · exact exists_10098 ho hnp
  · exact exists_10099 ho hnp
  · exact exists_10100 ho hnp
private theorem exists_block_10101_10120 (k : ℕ) (hlo : 10101 ≤ k) (hhi : k ≤ 10120) (ho : Odd k) (hnp : ¬ k.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = k + 1 := by
  interval_cases k
  · exact exists_10101 ho hnp
  · exact exists_10102 ho hnp
  · exact exists_10103 ho hnp
  · exact exists_10104 ho hnp
  · exact exists_10105 ho hnp
  · exact exists_10106 ho hnp
  · exact exists_10107 ho hnp
  · exact exists_10108 ho hnp
  · exact exists_10109 ho hnp
  · exact exists_10110 ho hnp
  · exact exists_10111 ho hnp
  · exact exists_10112 ho hnp
  · exact exists_10113 ho hnp
  · exact exists_10114 ho hnp
  · exact exists_10115 ho hnp
  · exact exists_10116 ho hnp
  · exact exists_10117 ho hnp
  · exact exists_10118 ho hnp
  · exact exists_10119 ho hnp
  · exact exists_10120 ho hnp
private theorem exists_block_10121_10140 (k : ℕ) (hlo : 10121 ≤ k) (hhi : k ≤ 10140) (ho : Odd k) (hnp : ¬ k.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = k + 1 := by
  interval_cases k
  · exact exists_10121 ho hnp
  · exact exists_10122 ho hnp
  · exact exists_10123 ho hnp
  · exact exists_10124 ho hnp
  · exact exists_10125 ho hnp
  · exact exists_10126 ho hnp
  · exact exists_10127 ho hnp
  · exact exists_10128 ho hnp
  · exact exists_10129 ho hnp
  · exact exists_10130 ho hnp
  · exact exists_10131 ho hnp
  · exact exists_10132 ho hnp
  · exact exists_10133 ho hnp
  · exact exists_10134 ho hnp
  · exact exists_10135 ho hnp
  · exact exists_10136 ho hnp
  · exact exists_10137 ho hnp
  · exact exists_10138 ho hnp
  · exact exists_10139 ho hnp
  · exact exists_10140 ho hnp
private theorem exists_block_10141_10150 (k : ℕ) (hlo : 10141 ≤ k) (hhi : k ≤ 10150) (ho : Odd k) (hnp : ¬ k.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = k + 1 := by
  interval_cases k
  · exact exists_10141 ho hnp
  · exact exists_10142 ho hnp
  · exact exists_10143 ho hnp
  · exact exists_10144 ho hnp
  · exact exists_10145 ho hnp
  · exact exists_10146 ho hnp
  · exact exists_10147 ho hnp
  · exact exists_10148 ho hnp
  · exact exists_10149 ho hnp
  · exact exists_10150 ho hnp

private theorem exists_of_range (k : ℕ) (hn : 10000 < k) (hN : k ≤ 10150) (ho : Odd k) (hnp : ¬ k.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = k + 1 := by
  rcases Nat.lt_or_ge k 10021 with h10021 | h10021
  · exact exists_block_10001_10020 k (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h10021) ho hnp
  rcases Nat.lt_or_ge k 10041 with h10041 | h10041
  · exact exists_block_10021_10040 k h10021 (Nat.lt_succ_iff.mp h10041) ho hnp
  rcases Nat.lt_or_ge k 10061 with h10061 | h10061
  · exact exists_block_10041_10060 k h10041 (Nat.lt_succ_iff.mp h10061) ho hnp
  rcases Nat.lt_or_ge k 10081 with h10081 | h10081
  · exact exists_block_10061_10080 k h10061 (Nat.lt_succ_iff.mp h10081) ho hnp
  rcases Nat.lt_or_ge k 10101 with h10101 | h10101
  · exact exists_block_10081_10100 k h10081 (Nat.lt_succ_iff.mp h10101) ho hnp
  rcases Nat.lt_or_ge k 10121 with h10121 | h10121
  · exact exists_block_10101_10120 k h10101 (Nat.lt_succ_iff.mp h10121) ho hnp
  rcases Nat.lt_or_ge k 10141 with h10141 | h10141
  · exact exists_block_10121_10140 k h10121 (Nat.lt_succ_iff.mp h10141) ho hnp
  exact exists_block_10141_10150 k h10141 hN ho hnp

def H1 : Prop :=
  ∀ k : ℕ, 10000 < k → k ≤ 10150 → Odd k → ¬ k.Prime → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = k + 1

def H2 : Prop :=
  ∀ k : ℕ, 10150 < k → Odd k → ¬ k.Prime → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = k + 1

theorem H1_holds : H1 := by
  intro k hn hN ho hnp
  exact exists_of_range k hn hN ho hnp

theorem main : H1 → H2 → OMA.R_oeis_a005278_R1.H2 := by
  intro h1 h2 k ho hnp hl
  rcases Nat.lt_or_ge 10150 k with h | h
  · exact h2 k h ho hnp
  · exact h1 k hl h ho hnp

end OMA.R_oeis_a005278_R1_H2_R1
