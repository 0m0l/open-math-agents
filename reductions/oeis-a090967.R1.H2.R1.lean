import OMAReductions.R_oeis_a090967_R1
import Mathlib

/-
  Every n with 10001 ≤ n ≤ 10150: 2n = p + q with p, q prime.
  The leftover is every n > 10150.
-/

namespace OMA.R_oeis_a090967_R1_H2_R1

private theorem exists_10001 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10001 :=
  ⟨5, 19997, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10002 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10002 :=
  ⟨7, 19997, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10003 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10003 :=
  ⟨13, 19993, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10004 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10004 :=
  ⟨11, 19997, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10005 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10005 :=
  ⟨13, 19997, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10006 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10006 :=
  ⟨19, 19993, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10007 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10007 :=
  ⟨3, 20011, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10008 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10008 :=
  ⟨5, 20011, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10009 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10009 :=
  ⟨7, 20011, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10010 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10010 :=
  ⟨23, 19997, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10011 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10011 :=
  ⟨11, 20011, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10012 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10012 :=
  ⟨3, 20021, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10013 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10013 :=
  ⟨3, 20023, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10014 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10014 :=
  ⟨5, 20023, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10015 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10015 :=
  ⟨7, 20023, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10016 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10016 :=
  ⟨3, 20029, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10017 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10017 :=
  ⟨5, 20029, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10018 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10018 :=
  ⟨7, 20029, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10019 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10019 :=
  ⟨17, 20021, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10020 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10020 :=
  ⟨11, 20029, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10021 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10021 :=
  ⟨13, 20029, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10022 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10022 :=
  ⟨23, 20021, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10023 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10023 :=
  ⟨17, 20029, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10024 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10024 :=
  ⟨19, 20029, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10025 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10025 :=
  ⟨3, 20047, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10026 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10026 :=
  ⟨5, 20047, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10027 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10027 :=
  ⟨3, 20051, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10028 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10028 :=
  ⟨5, 20051, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10029 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10029 :=
  ⟨7, 20051, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10030 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10030 :=
  ⟨13, 20047, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10031 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10031 :=
  ⟨11, 20051, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10032 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10032 :=
  ⟨13, 20051, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10033 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10033 :=
  ⟨3, 20063, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10034 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10034 :=
  ⟨5, 20063, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10035 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10035 :=
  ⟨7, 20063, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10036 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10036 :=
  ⟨43, 20029, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10037 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10037 :=
  ⟨3, 20071, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10038 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10038 :=
  ⟨5, 20071, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10039 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10039 :=
  ⟨7, 20071, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10040 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10040 :=
  ⟨17, 20063, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10041 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10041 :=
  ⟨11, 20071, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10042 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10042 :=
  ⟨13, 20071, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10043 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10043 :=
  ⟨23, 20063, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10044 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10044 :=
  ⟨17, 20071, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10045 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10045 :=
  ⟨19, 20071, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10046 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10046 :=
  ⟨3, 20089, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10047 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10047 :=
  ⟨5, 20089, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10048 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10048 :=
  ⟨7, 20089, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10049 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10049 :=
  ⟨47, 20051, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10050 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10050 :=
  ⟨11, 20089, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10051 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10051 :=
  ⟨13, 20089, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10052 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10052 :=
  ⟨3, 20101, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10053 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10053 :=
  ⟨5, 20101, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10054 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10054 :=
  ⟨7, 20101, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10055 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10055 :=
  ⟨3, 20107, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10056 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10056 :=
  ⟨5, 20107, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10057 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10057 :=
  ⟨7, 20107, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10058 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10058 :=
  ⟨3, 20113, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10059 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10059 :=
  ⟨5, 20113, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10060 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10060 :=
  ⟨3, 20117, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10061 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10061 :=
  ⟨5, 20117, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10062 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10062 :=
  ⟨7, 20117, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10063 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10063 :=
  ⟨3, 20123, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10064 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10064 :=
  ⟨5, 20123, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10065 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10065 :=
  ⟨7, 20123, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10066 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10066 :=
  ⟨3, 20129, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10067 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10067 :=
  ⟨5, 20129, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10068 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10068 :=
  ⟨7, 20129, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10069 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10069 :=
  ⟨31, 20107, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10070 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10070 :=
  ⟨11, 20129, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10071 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10071 :=
  ⟨13, 20129, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10072 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10072 :=
  ⟨31, 20113, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10073 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10073 :=
  ⟨3, 20143, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10074 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10074 :=
  ⟨5, 20143, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10075 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10075 :=
  ⟨3, 20147, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10076 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10076 :=
  ⟨3, 20149, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10077 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10077 :=
  ⟨5, 20149, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10078 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10078 :=
  ⟨7, 20149, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10079 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10079 :=
  ⟨11, 20147, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10080 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10080 :=
  ⟨11, 20149, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10081 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10081 :=
  ⟨13, 20149, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10082 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10082 :=
  ⟨3, 20161, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10083 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10083 :=
  ⟨5, 20161, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10084 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10084 :=
  ⟨7, 20161, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10085 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10085 :=
  ⟨23, 20147, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10086 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10086 :=
  ⟨11, 20161, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10087 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10087 :=
  ⟨13, 20161, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10088 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10088 :=
  ⟨3, 20173, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10089 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10089 :=
  ⟨5, 20173, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10090 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10090 :=
  ⟨3, 20177, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10091 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10091 :=
  ⟨5, 20177, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10092 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10092 :=
  ⟨7, 20177, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10093 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10093 :=
  ⟨3, 20183, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10094 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10094 :=
  ⟨5, 20183, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10095 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10095 :=
  ⟨7, 20183, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10096 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10096 :=
  ⟨19, 20173, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10097 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10097 :=
  ⟨11, 20183, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10098 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10098 :=
  ⟨13, 20183, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10099 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10099 :=
  ⟨37, 20161, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10100 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10100 :=
  ⟨17, 20183, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10101 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10101 :=
  ⟨19, 20183, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10102 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10102 :=
  ⟨3, 20201, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10103 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10103 :=
  ⟨5, 20201, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10104 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10104 :=
  ⟨7, 20201, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10105 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10105 :=
  ⟨37, 20173, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10106 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10106 :=
  ⟨11, 20201, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10107 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10107 :=
  ⟨13, 20201, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10108 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10108 :=
  ⟨43, 20173, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10109 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10109 :=
  ⟨17, 20201, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10110 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10110 :=
  ⟨19, 20201, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10111 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10111 :=
  ⟨3, 20219, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10112 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10112 :=
  ⟨5, 20219, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10113 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10113 :=
  ⟨7, 20219, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10114 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10114 :=
  ⟨67, 20161, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10115 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10115 :=
  ⟨11, 20219, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10116 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10116 :=
  ⟨13, 20219, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10117 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10117 :=
  ⟨3, 20231, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10118 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10118 :=
  ⟨3, 20233, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10119 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10119 :=
  ⟨5, 20233, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10120 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10120 :=
  ⟨7, 20233, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10121 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10121 :=
  ⟨11, 20231, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10122 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10122 :=
  ⟨11, 20233, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10123 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10123 :=
  ⟨13, 20233, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10124 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10124 :=
  ⟨17, 20231, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10125 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10125 :=
  ⟨17, 20233, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10126 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10126 :=
  ⟨3, 20249, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10127 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10127 :=
  ⟨5, 20249, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10128 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10128 :=
  ⟨7, 20249, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10129 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10129 :=
  ⟨97, 20161, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10130 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10130 :=
  ⟨11, 20249, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10131 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10131 :=
  ⟨13, 20249, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10132 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10132 :=
  ⟨3, 20261, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10133 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10133 :=
  ⟨5, 20261, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10134 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10134 :=
  ⟨7, 20261, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10135 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10135 :=
  ⟨37, 20233, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10136 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10136 :=
  ⟨3, 20269, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10137 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10137 :=
  ⟨5, 20269, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10138 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10138 :=
  ⟨7, 20269, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10139 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10139 :=
  ⟨17, 20261, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10140 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10140 :=
  ⟨11, 20269, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10141 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10141 :=
  ⟨13, 20269, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10142 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10142 :=
  ⟨23, 20261, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10143 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10143 :=
  ⟨17, 20269, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10144 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10144 :=
  ⟨19, 20269, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10145 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10145 :=
  ⟨3, 20287, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10146 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10146 :=
  ⟨5, 20287, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10147 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10147 :=
  ⟨7, 20287, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10148 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10148 :=
  ⟨47, 20249, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10149 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10149 :=
  ⟨11, 20287, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10150 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 10150 :=
  ⟨3, 20297, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_10001_10020 (n : ℕ) (hlo : 10001 ≤ n) (hhi : n ≤ 10020) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * n := by
  interval_cases n
  · exact exists_10001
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
private theorem exists_block_10021_10040 (n : ℕ) (hlo : 10021 ≤ n) (hhi : n ≤ 10040) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * n := by
  interval_cases n
  · exact exists_10021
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
private theorem exists_block_10041_10060 (n : ℕ) (hlo : 10041 ≤ n) (hhi : n ≤ 10060) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * n := by
  interval_cases n
  · exact exists_10041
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
private theorem exists_block_10061_10080 (n : ℕ) (hlo : 10061 ≤ n) (hhi : n ≤ 10080) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * n := by
  interval_cases n
  · exact exists_10061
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
private theorem exists_block_10081_10100 (n : ℕ) (hlo : 10081 ≤ n) (hhi : n ≤ 10100) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * n := by
  interval_cases n
  · exact exists_10081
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
private theorem exists_block_10101_10120 (n : ℕ) (hlo : 10101 ≤ n) (hhi : n ≤ 10120) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * n := by
  interval_cases n
  · exact exists_10101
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
private theorem exists_block_10121_10140 (n : ℕ) (hlo : 10121 ≤ n) (hhi : n ≤ 10140) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * n := by
  interval_cases n
  · exact exists_10121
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
private theorem exists_block_10141_10150 (n : ℕ) (hlo : 10141 ≤ n) (hhi : n ≤ 10150) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * n := by
  interval_cases n
  · exact exists_10141
  · exact exists_10142
  · exact exists_10143
  · exact exists_10144
  · exact exists_10145
  · exact exists_10146
  · exact exists_10147
  · exact exists_10148
  · exact exists_10149
  · exact exists_10150

private theorem exists_of_range (n : ℕ) (hn : 10000 < n) (hN : n ≤ 10150) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * n := by
  rcases Nat.lt_or_ge n 10021 with h10021 | h10021
  · exact exists_block_10001_10020 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h10021)
  rcases Nat.lt_or_ge n 10041 with h10041 | h10041
  · exact exists_block_10021_10040 n h10021 (Nat.lt_succ_iff.mp h10041)
  rcases Nat.lt_or_ge n 10061 with h10061 | h10061
  · exact exists_block_10041_10060 n h10041 (Nat.lt_succ_iff.mp h10061)
  rcases Nat.lt_or_ge n 10081 with h10081 | h10081
  · exact exists_block_10061_10080 n h10061 (Nat.lt_succ_iff.mp h10081)
  rcases Nat.lt_or_ge n 10101 with h10101 | h10101
  · exact exists_block_10081_10100 n h10081 (Nat.lt_succ_iff.mp h10101)
  rcases Nat.lt_or_ge n 10121 with h10121 | h10121
  · exact exists_block_10101_10120 n h10101 (Nat.lt_succ_iff.mp h10121)
  rcases Nat.lt_or_ge n 10141 with h10141 | h10141
  · exact exists_block_10121_10140 n h10121 (Nat.lt_succ_iff.mp h10141)
  exact exists_block_10141_10150 n h10141 hN

def H1 : Prop :=
  ∀ n : ℕ, 10000 < n → n ≤ 10150 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * n

def H2 : Prop :=
  ∀ n : ℕ, 10150 < n → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * n

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a090967_R1.H2 := by
  intro h1 h2 n hl
  rcases Nat.lt_or_ge 10150 n with h | h
  · exact h2 n h
  · exact h1 n hl h

end OMA.R_oeis_a090967_R1_H2_R1
