import OMAReductions.R_oeis_a133802_R1
import Mathlib

/-
  Every even n with 10000 < n ≤ 10400 is a sum of two cousin primes.
  The leftover is every even n > 10400.
-/

namespace OMA.R_oeis_a133802_R1_H2_R1

open OMA.S_oeis_a133802

private theorem exists_10001 (he : Even 10001) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10001 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10002 (_ : Even 10002) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10002 = p + q :=
  ⟨379, 9623, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10003 (he : Even 10003) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10003 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10004 (_ : Even 10004) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10004 = p + q :=
  ⟨457, 9547, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num⟩
private theorem exists_10005 (he : Even 10005) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10005 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10006 (_ : Even 10006) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10006 = p + q :=
  ⟨383, 9623, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10007 (he : Even 10007) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10007 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10008 (_ : Even 10008) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10008 = p + q :=
  ⟨457, 9551, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10009 (he : Even 10009) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10009 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10010 (_ : Even 10010) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10010 = p + q :=
  ⟨127, 9883, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num⟩
private theorem exists_10011 (he : Even 10011) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10011 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10012 (_ : Even 10012) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10012 = p + q :=
  ⟨461, 9551, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10013 (he : Even 10013) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10013 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10014 (_ : Even 10014) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10014 = p + q :=
  ⟨127, 9887, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10015 (he : Even 10015) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10015 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10016 (_ : Even 10016) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10016 = p + q :=
  ⟨229, 9787, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num⟩
private theorem exists_10017 (he : Even 10017) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10017 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10018 (_ : Even 10018) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10018 = p + q :=
  ⟨131, 9887, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10019 (he : Even 10019) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10019 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10020 (_ : Even 10020) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10020 = p + q :=
  ⟨229, 9791, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10021 (he : Even 10021) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10021 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10022 (_ : Even 10022) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10022 = p + q :=
  ⟨193, 9829, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num⟩
private theorem exists_10023 (he : Even 10023) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10023 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10024 (_ : Even 10024) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10024 = p + q :=
  ⟨233, 9791, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10025 (he : Even 10025) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10025 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10026 (_ : Even 10026) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10026 = p + q :=
  ⟨193, 9833, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10027 (he : Even 10027) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10027 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10028 (_ : Even 10028) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10028 = p + q :=
  ⟨1489, 8539, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num⟩
private theorem exists_10029 (he : Even 10029) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10029 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10030 (_ : Even 10030) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10030 = p + q :=
  ⟨197, 9833, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10031 (he : Even 10031) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10031 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10032 (_ : Even 10032) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10032 = p + q :=
  ⟨1489, 8543, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10033 (he : Even 10033) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10033 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10034 (_ : Even 10034) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10034 = p + q :=
  ⟨487, 9547, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num⟩
private theorem exists_10035 (he : Even 10035) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10035 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10036 (_ : Even 10036) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10036 = p + q :=
  ⟨1493, 8543, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10037 (he : Even 10037) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10037 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10038 (_ : Even 10038) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10038 = p + q :=
  ⟨487, 9551, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10039 (he : Even 10039) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10039 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10040 (_ : Even 10040) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10040 = p + q :=
  ⟨883, 9157, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num⟩
private theorem exists_10041 (he : Even 10041) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10041 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10042 (_ : Even 10042) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10042 = p + q :=
  ⟨491, 9551, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10043 (he : Even 10043) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10043 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10044 (_ : Even 10044) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10044 = p + q :=
  ⟨883, 9161, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10045 (he : Even 10045) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10045 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10046 (_ : Even 10046) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10046 = p + q :=
  ⟨163, 9883, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num⟩
private theorem exists_10047 (he : Even 10047) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10047 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10048 (_ : Even 10048) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10048 = p + q :=
  ⟨887, 9161, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10049 (he : Even 10049) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10049 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10050 (_ : Even 10050) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10050 = p + q :=
  ⟨163, 9887, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10051 (he : Even 10051) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10051 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10052 (_ : Even 10052) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10052 = p + q :=
  ⟨223, 9829, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num⟩
private theorem exists_10053 (he : Even 10053) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10053 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10054 (_ : Even 10054) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10054 = p + q :=
  ⟨167, 9887, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10055 (he : Even 10055) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10055 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10056 (_ : Even 10056) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10056 = p + q :=
  ⟨223, 9833, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10057 (he : Even 10057) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10057 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10058 (_ : Even 10058) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10058 = p + q :=
  ⟨229, 9829, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num⟩
private theorem exists_10059 (he : Even 10059) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10059 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10060 (_ : Even 10060) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10060 = p + q :=
  ⟨227, 9833, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10061 (he : Even 10061) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10061 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10062 (_ : Even 10062) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10062 = p + q :=
  ⟨229, 9833, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10063 (he : Even 10063) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10063 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10064 (_ : Even 10064) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10064 = p + q :=
  ⟨277, 9787, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num⟩
private theorem exists_10065 (he : Even 10065) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10065 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10066 (_ : Even 10066) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10066 = p + q :=
  ⟨233, 9833, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10067 (he : Even 10067) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10067 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10068 (_ : Even 10068) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10068 = p + q :=
  ⟨277, 9791, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10069 (he : Even 10069) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10069 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10070 (_ : Even 10070) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10070 = p + q :=
  ⟨937, 9133, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num⟩
private theorem exists_10071 (he : Even 10071) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10071 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10072 (_ : Even 10072) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10072 = p + q :=
  ⟨281, 9791, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10073 (he : Even 10073) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10073 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10074 (_ : Even 10074) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10074 = p + q :=
  ⟨937, 9137, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10075 (he : Even 10075) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10075 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10076 (_ : Even 10076) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10076 = p + q :=
  ⟨193, 9883, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num⟩
private theorem exists_10077 (he : Even 10077) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10077 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10078 (_ : Even 10078) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10078 = p + q :=
  ⟨941, 9137, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10079 (he : Even 10079) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10079 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10080 (_ : Even 10080) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10080 = p + q :=
  ⟨193, 9887, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10081 (he : Even 10081) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10081 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10082 (_ : Even 10082) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10082 = p + q :=
  ⟨463, 9619, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num⟩
private theorem exists_10083 (he : Even 10083) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10083 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10084 (_ : Even 10084) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10084 = p + q :=
  ⟨197, 9887, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10085 (he : Even 10085) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10085 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10086 (_ : Even 10086) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10086 = p + q :=
  ⟨463, 9623, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10087 (he : Even 10087) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10087 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10088 (_ : Even 10088) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10088 = p + q :=
  ⟨349, 9739, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num⟩
private theorem exists_10089 (he : Even 10089) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10089 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10090 (_ : Even 10090) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10090 = p + q :=
  ⟨467, 9623, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10091 (he : Even 10091) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10091 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10092 (_ : Even 10092) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10092 = p + q :=
  ⟨349, 9743, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10093 (he : Even 10093) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10093 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10094 (_ : Even 10094) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10094 = p + q :=
  ⟨307, 9787, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num⟩
private theorem exists_10095 (he : Even 10095) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10095 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10096 (_ : Even 10096) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10096 = p + q :=
  ⟨353, 9743, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10097 (he : Even 10097) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10097 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10098 (_ : Even 10098) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10098 = p + q :=
  ⟨307, 9791, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10099 (he : Even 10099) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10099 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10100 (_ : Even 10100) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10100 = p + q :=
  ⟨313, 9787, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num⟩
private theorem exists_10101 (he : Even 10101) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10101 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10102 (_ : Even 10102) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10102 = p + q :=
  ⟨3, 10099, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num⟩
private theorem exists_10103 (he : Even 10103) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10103 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10104 (_ : Even 10104) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10104 = p + q :=
  ⟨313, 9791, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10105 (he : Even 10105) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10105 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10106 (_ : Even 10106) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10106 = p + q :=
  ⟨3, 10103, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10107 (he : Even 10107) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10107 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10108 (_ : Even 10108) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10108 = p + q :=
  ⟨317, 9791, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10109 (he : Even 10109) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10109 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10110 (_ : Even 10110) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10110 = p + q :=
  ⟨7, 10103, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10111 (he : Even 10111) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10111 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10112 (_ : Even 10112) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10112 = p + q :=
  ⟨13, 10099, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num⟩
private theorem exists_10113 (he : Even 10113) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10113 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10114 (_ : Even 10114) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10114 = p + q :=
  ⟨11, 10103, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10115 (he : Even 10115) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10115 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10116 (_ : Even 10116) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10116 = p + q :=
  ⟨13, 10103, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10117 (he : Even 10117) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10117 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10118 (_ : Even 10118) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10118 = p + q :=
  ⟨19, 10099, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num⟩
private theorem exists_10119 (he : Even 10119) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10119 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10120 (_ : Even 10120) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10120 = p + q :=
  ⟨17, 10103, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10121 (he : Even 10121) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10121 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10122 (_ : Even 10122) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10122 = p + q :=
  ⟨19, 10103, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10123 (he : Even 10123) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10123 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10124 (_ : Even 10124) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10124 = p + q :=
  ⟨967, 9157, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num⟩
private theorem exists_10125 (he : Even 10125) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10125 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10126 (_ : Even 10126) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10126 = p + q :=
  ⟨23, 10103, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10127 (he : Even 10127) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10127 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10128 (_ : Even 10128) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10128 = p + q :=
  ⟨967, 9161, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10129 (he : Even 10129) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10129 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10130 (_ : Even 10130) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10130 = p + q :=
  ⟨853, 9277, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num⟩
private theorem exists_10131 (he : Even 10131) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10131 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10132 (_ : Even 10132) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10132 = p + q :=
  ⟨971, 9161, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10133 (he : Even 10133) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10133 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10134 (_ : Even 10134) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10134 = p + q :=
  ⟨853, 9281, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10135 (he : Even 10135) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10135 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10136 (_ : Even 10136) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10136 = p + q :=
  ⟨37, 10099, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num⟩
private theorem exists_10137 (he : Even 10137) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10137 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10138 (_ : Even 10138) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10138 = p + q :=
  ⟨857, 9281, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10139 (he : Even 10139) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10139 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10140 (_ : Even 10140) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10140 = p + q :=
  ⟨37, 10103, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10141 (he : Even 10141) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10141 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10142 (_ : Even 10142) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10142 = p + q :=
  ⟨43, 10099, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num⟩
private theorem exists_10143 (he : Even 10143) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10143 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10144 (_ : Even 10144) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10144 = p + q :=
  ⟨41, 10103, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10145 (he : Even 10145) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10145 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10146 (_ : Even 10146) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10146 = p + q :=
  ⟨43, 10103, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10147 (he : Even 10147) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10147 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10148 (_ : Even 10148) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10148 = p + q :=
  ⟨1609, 8539, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num⟩
private theorem exists_10149 (he : Even 10149) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10149 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10150 (_ : Even 10150) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10150 = p + q :=
  ⟨47, 10103, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10151 (he : Even 10151) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10151 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10152 (_ : Even 10152) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10152 = p + q :=
  ⟨1609, 8543, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10153 (he : Even 10153) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10153 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10154 (_ : Even 10154) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10154 = p + q :=
  ⟨877, 9277, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num⟩
private theorem exists_10155 (he : Even 10155) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10155 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10156 (_ : Even 10156) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10156 = p + q :=
  ⟨1613, 8543, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10157 (he : Even 10157) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10157 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10158 (_ : Even 10158) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10158 = p + q :=
  ⟨877, 9281, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10159 (he : Even 10159) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10159 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10160 (_ : Even 10160) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10160 = p + q :=
  ⟨277, 9883, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num⟩
private theorem exists_10161 (he : Even 10161) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10161 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10162 (_ : Even 10162) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10162 = p + q :=
  ⟨3, 10159, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num⟩
private theorem exists_10163 (he : Even 10163) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10163 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10164 (_ : Even 10164) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10164 = p + q :=
  ⟨277, 9887, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10165 (he : Even 10165) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10165 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10166 (_ : Even 10166) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10166 = p + q :=
  ⟨3, 10163, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10167 (he : Even 10167) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10167 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10168 (_ : Even 10168) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10168 = p + q :=
  ⟨281, 9887, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10169 (he : Even 10169) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10169 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10170 (_ : Even 10170) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10170 = p + q :=
  ⟨7, 10163, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10171 (he : Even 10171) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10171 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10172 (_ : Even 10172) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10172 = p + q :=
  ⟨13, 10159, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num⟩
private theorem exists_10173 (he : Even 10173) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10173 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10174 (_ : Even 10174) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10174 = p + q :=
  ⟨11, 10163, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10175 (he : Even 10175) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10175 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10176 (_ : Even 10176) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10176 = p + q :=
  ⟨13, 10163, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10177 (he : Even 10177) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10177 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10178 (_ : Even 10178) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10178 = p + q :=
  ⟨19, 10159, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num⟩
private theorem exists_10179 (he : Even 10179) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10179 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10180 (_ : Even 10180) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10180 = p + q :=
  ⟨3, 10177, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num⟩
private theorem exists_10181 (he : Even 10181) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10181 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10182 (_ : Even 10182) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10182 = p + q :=
  ⟨19, 10163, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10183 (he : Even 10183) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10183 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10184 (_ : Even 10184) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10184 = p + q :=
  ⟨3, 10181, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10185 (he : Even 10185) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10185 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10186 (_ : Even 10186) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10186 = p + q :=
  ⟨23, 10163, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10187 (he : Even 10187) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10187 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10188 (_ : Even 10188) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10188 = p + q :=
  ⟨7, 10181, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10189 (he : Even 10189) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10189 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10190 (_ : Even 10190) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10190 = p + q :=
  ⟨13, 10177, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num⟩
private theorem exists_10191 (he : Even 10191) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10191 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10192 (_ : Even 10192) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10192 = p + q :=
  ⟨11, 10181, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10193 (he : Even 10193) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10193 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10194 (_ : Even 10194) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10194 = p + q :=
  ⟨13, 10181, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10195 (he : Even 10195) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10195 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10196 (_ : Even 10196) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10196 = p + q :=
  ⟨19, 10177, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num⟩
private theorem exists_10197 (he : Even 10197) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10197 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10198 (_ : Even 10198) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10198 = p + q :=
  ⟨17, 10181, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10199 (he : Even 10199) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10199 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10200 (_ : Even 10200) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10200 = p + q :=
  ⟨19, 10181, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10201 (he : Even 10201) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10201 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10202 (_ : Even 10202) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10202 = p + q :=
  ⟨43, 10159, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num⟩
private theorem exists_10203 (he : Even 10203) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10203 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10204 (_ : Even 10204) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10204 = p + q :=
  ⟨23, 10181, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10205 (he : Even 10205) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10205 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10206 (_ : Even 10206) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10206 = p + q :=
  ⟨43, 10163, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10207 (he : Even 10207) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10207 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10208 (_ : Even 10208) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10208 = p + q :=
  ⟨109, 10099, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num⟩
private theorem exists_10209 (he : Even 10209) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10209 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10210 (_ : Even 10210) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10210 = p + q :=
  ⟨47, 10163, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10211 (he : Even 10211) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10211 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10212 (_ : Even 10212) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10212 = p + q :=
  ⟨109, 10103, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10213 (he : Even 10213) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10213 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10214 (_ : Even 10214) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10214 = p + q :=
  ⟨37, 10177, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num⟩
private theorem exists_10215 (he : Even 10215) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10215 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10216 (_ : Even 10216) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10216 = p + q :=
  ⟨113, 10103, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10217 (he : Even 10217) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10217 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10218 (_ : Even 10218) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10218 = p + q :=
  ⟨37, 10181, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10219 (he : Even 10219) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10219 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10220 (_ : Even 10220) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10220 = p + q :=
  ⟨43, 10177, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num⟩
private theorem exists_10221 (he : Even 10221) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10221 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10222 (_ : Even 10222) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10222 = p + q :=
  ⟨41, 10181, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10223 (he : Even 10223) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10223 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10224 (_ : Even 10224) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10224 = p + q :=
  ⟨43, 10181, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10225 (he : Even 10225) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10225 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10226 (_ : Even 10226) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10226 = p + q :=
  ⟨67, 10159, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num⟩
private theorem exists_10227 (he : Even 10227) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10227 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10228 (_ : Even 10228) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10228 = p + q :=
  ⟨47, 10181, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10229 (he : Even 10229) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10229 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10230 (_ : Even 10230) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10230 = p + q :=
  ⟨67, 10163, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10231 (he : Even 10231) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10231 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10232 (_ : Even 10232) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10232 = p + q :=
  ⟨349, 9883, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num⟩
private theorem exists_10233 (he : Even 10233) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10233 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10234 (_ : Even 10234) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10234 = p + q :=
  ⟨71, 10163, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10235 (he : Even 10235) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10235 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10236 (_ : Even 10236) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10236 = p + q :=
  ⟨349, 9887, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10237 (he : Even 10237) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10237 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10238 (_ : Even 10238) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10238 = p + q :=
  ⟨79, 10159, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num⟩
private theorem exists_10239 (he : Even 10239) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10239 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10240 (_ : Even 10240) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10240 = p + q :=
  ⟨353, 9887, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10241 (he : Even 10241) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10241 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10242 (_ : Even 10242) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10242 = p + q :=
  ⟨79, 10163, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10243 (he : Even 10243) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10243 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10244 (_ : Even 10244) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10244 = p + q :=
  ⟨67, 10177, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num⟩
private theorem exists_10245 (he : Even 10245) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10245 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10246 (_ : Even 10246) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10246 = p + q :=
  ⟨3, 10243, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num⟩
private theorem exists_10247 (he : Even 10247) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10247 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10248 (_ : Even 10248) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10248 = p + q :=
  ⟨67, 10181, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10249 (he : Even 10249) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10249 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10250 (_ : Even 10250) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10250 = p + q :=
  ⟨3, 10247, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10251 (he : Even 10251) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10251 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10252 (_ : Even 10252) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10252 = p + q :=
  ⟨71, 10181, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10253 (he : Even 10253) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10253 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10254 (_ : Even 10254) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10254 = p + q :=
  ⟨7, 10247, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10255 (he : Even 10255) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10255 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10256 (_ : Even 10256) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10256 = p + q :=
  ⟨13, 10243, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num⟩
private theorem exists_10257 (he : Even 10257) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10257 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10258 (_ : Even 10258) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10258 = p + q :=
  ⟨11, 10247, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10259 (he : Even 10259) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10259 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10260 (_ : Even 10260) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10260 = p + q :=
  ⟨13, 10247, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10261 (he : Even 10261) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10261 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10262 (_ : Even 10262) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10262 = p + q :=
  ⟨19, 10243, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num⟩
private theorem exists_10263 (he : Even 10263) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10263 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10264 (_ : Even 10264) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10264 = p + q :=
  ⟨17, 10247, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10265 (he : Even 10265) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10265 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10266 (_ : Even 10266) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10266 = p + q :=
  ⟨19, 10247, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10267 (he : Even 10267) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10267 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10268 (_ : Even 10268) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10268 = p + q :=
  ⟨109, 10159, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num⟩
private theorem exists_10269 (he : Even 10269) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10269 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10270 (_ : Even 10270) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10270 = p + q :=
  ⟨3, 10267, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num⟩
private theorem exists_10271 (he : Even 10271) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10271 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10272 (_ : Even 10272) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10272 = p + q :=
  ⟨109, 10163, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10273 (he : Even 10273) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10273 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10274 (_ : Even 10274) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10274 = p + q :=
  ⟨3, 10271, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10275 (he : Even 10275) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10275 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10276 (_ : Even 10276) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10276 = p + q :=
  ⟨113, 10163, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10277 (he : Even 10277) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10277 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10278 (_ : Even 10278) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10278 = p + q :=
  ⟨7, 10271, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10279 (he : Even 10279) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10279 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10280 (_ : Even 10280) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10280 = p + q :=
  ⟨13, 10267, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num⟩
private theorem exists_10281 (he : Even 10281) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10281 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10282 (_ : Even 10282) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10282 = p + q :=
  ⟨11, 10271, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10283 (he : Even 10283) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10283 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10284 (_ : Even 10284) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10284 = p + q :=
  ⟨13, 10271, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10285 (he : Even 10285) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10285 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10286 (_ : Even 10286) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10286 = p + q :=
  ⟨19, 10267, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num⟩
private theorem exists_10287 (he : Even 10287) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10287 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10288 (_ : Even 10288) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10288 = p + q :=
  ⟨17, 10271, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10289 (he : Even 10289) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10289 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10290 (_ : Even 10290) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10290 = p + q :=
  ⟨19, 10271, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10291 (he : Even 10291) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10291 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10292 (_ : Even 10292) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10292 = p + q :=
  ⟨193, 10099, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num⟩
private theorem exists_10293 (he : Even 10293) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10293 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10294 (_ : Even 10294) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10294 = p + q :=
  ⟨23, 10271, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10295 (he : Even 10295) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10295 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10296 (_ : Even 10296) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10296 = p + q :=
  ⟨193, 10103, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10297 (he : Even 10297) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10297 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10298 (_ : Even 10298) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10298 = p + q :=
  ⟨1609, 8689, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num⟩
private theorem exists_10299 (he : Even 10299) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10299 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10300 (_ : Even 10300) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10300 = p + q :=
  ⟨197, 10103, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10301 (he : Even 10301) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10301 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10302 (_ : Even 10302) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10302 = p + q :=
  ⟨1609, 8693, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10303 (he : Even 10303) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10303 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10304 (_ : Even 10304) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10304 = p + q :=
  ⟨37, 10267, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num⟩
private theorem exists_10305 (he : Even 10305) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10305 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10306 (_ : Even 10306) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10306 = p + q :=
  ⟨1613, 8693, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10307 (he : Even 10307) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10307 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10308 (_ : Even 10308) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10308 = p + q :=
  ⟨37, 10271, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10309 (he : Even 10309) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10309 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10310 (_ : Even 10310) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10310 = p + q :=
  ⟨43, 10267, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num⟩
private theorem exists_10311 (he : Even 10311) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10311 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10312 (_ : Even 10312) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10312 = p + q :=
  ⟨41, 10271, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10313 (he : Even 10313) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10313 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10314 (_ : Even 10314) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10314 = p + q :=
  ⟨43, 10271, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10315 (he : Even 10315) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10315 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10316 (_ : Even 10316) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10316 = p + q :=
  ⟨487, 9829, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num⟩
private theorem exists_10317 (he : Even 10317) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10317 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10318 (_ : Even 10318) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10318 = p + q :=
  ⟨47, 10271, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10319 (he : Even 10319) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10319 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10320 (_ : Even 10320) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10320 = p + q :=
  ⟨487, 9833, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10321 (he : Even 10321) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10321 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10322 (_ : Even 10322) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10322 = p + q :=
  ⟨79, 10243, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num⟩
private theorem exists_10323 (he : Even 10323) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10323 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10324 (_ : Even 10324) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10324 = p + q :=
  ⟨491, 9833, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10325 (he : Even 10325) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10325 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10326 (_ : Even 10326) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10326 = p + q :=
  ⟨79, 10247, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10327 (he : Even 10327) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10327 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10328 (_ : Even 10328) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10328 = p + q :=
  ⟨229, 10099, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num⟩
private theorem exists_10329 (he : Even 10329) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10329 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10330 (_ : Even 10330) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10330 = p + q :=
  ⟨83, 10247, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10331 (he : Even 10331) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10331 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10332 (_ : Even 10332) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10332 = p + q :=
  ⟨229, 10103, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10333 (he : Even 10333) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10333 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10334 (_ : Even 10334) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10334 = p + q :=
  ⟨67, 10267, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num⟩
private theorem exists_10335 (he : Even 10335) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10335 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10336 (_ : Even 10336) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10336 = p + q :=
  ⟨3, 10333, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num⟩
private theorem exists_10337 (he : Even 10337) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10337 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10338 (_ : Even 10338) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10338 = p + q :=
  ⟨67, 10271, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10339 (he : Even 10339) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10339 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10340 (_ : Even 10340) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10340 = p + q :=
  ⟨3, 10337, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10341 (he : Even 10341) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10341 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10342 (_ : Even 10342) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10342 = p + q :=
  ⟨71, 10271, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10343 (he : Even 10343) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10343 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10344 (_ : Even 10344) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10344 = p + q :=
  ⟨7, 10337, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10345 (he : Even 10345) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10345 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10346 (_ : Even 10346) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10346 = p + q :=
  ⟨13, 10333, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num⟩
private theorem exists_10347 (he : Even 10347) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10347 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10348 (_ : Even 10348) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10348 = p + q :=
  ⟨11, 10337, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10349 (he : Even 10349) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10349 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10350 (_ : Even 10350) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10350 = p + q :=
  ⟨13, 10337, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10351 (he : Even 10351) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10351 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10352 (_ : Even 10352) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10352 = p + q :=
  ⟨19, 10333, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num⟩
private theorem exists_10353 (he : Even 10353) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10353 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10354 (_ : Even 10354) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10354 = p + q :=
  ⟨17, 10337, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10355 (he : Even 10355) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10355 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10356 (_ : Even 10356) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10356 = p + q :=
  ⟨19, 10337, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10357 (he : Even 10357) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10357 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10358 (_ : Even 10358) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10358 = p + q :=
  ⟨739, 9619, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num⟩
private theorem exists_10359 (he : Even 10359) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10359 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10360 (_ : Even 10360) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10360 = p + q :=
  ⟨23, 10337, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10361 (he : Even 10361) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10361 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10362 (_ : Even 10362) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10362 = p + q :=
  ⟨739, 9623, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10363 (he : Even 10363) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10363 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10364 (_ : Even 10364) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10364 = p + q :=
  ⟨97, 10267, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num⟩
private theorem exists_10365 (he : Even 10365) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10365 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10366 (_ : Even 10366) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10366 = p + q :=
  ⟨743, 9623, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10367 (he : Even 10367) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10367 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10368 (_ : Even 10368) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10368 = p + q :=
  ⟨97, 10271, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10369 (he : Even 10369) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10369 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10370 (_ : Even 10370) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10370 = p + q :=
  ⟨37, 10333, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num⟩
private theorem exists_10371 (he : Even 10371) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10371 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10372 (_ : Even 10372) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10372 = p + q :=
  ⟨101, 10271, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10373 (he : Even 10373) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10373 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10374 (_ : Even 10374) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10374 = p + q :=
  ⟨37, 10337, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10375 (he : Even 10375) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10375 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10376 (_ : Even 10376) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10376 = p + q :=
  ⟨43, 10333, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num⟩
private theorem exists_10377 (he : Even 10377) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10377 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10378 (_ : Even 10378) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10378 = p + q :=
  ⟨41, 10337, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10379 (he : Even 10379) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10379 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10380 (_ : Even 10380) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10380 = p + q :=
  ⟨43, 10337, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10381 (he : Even 10381) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10381 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10382 (_ : Even 10382) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10382 = p + q :=
  ⟨223, 10159, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num⟩
private theorem exists_10383 (he : Even 10383) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10383 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10384 (_ : Even 10384) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10384 = p + q :=
  ⟨47, 10337, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10385 (he : Even 10385) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10385 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10386 (_ : Even 10386) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10386 = p + q :=
  ⟨223, 10163, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10387 (he : Even 10387) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10387 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10388 (_ : Even 10388) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10388 = p + q :=
  ⟨229, 10159, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num⟩
private theorem exists_10389 (he : Even 10389) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10389 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10390 (_ : Even 10390) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10390 = p + q :=
  ⟨227, 10163, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10391 (he : Even 10391) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10391 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10392 (_ : Even 10392) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10392 = p + q :=
  ⟨229, 10163, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10393 (he : Even 10393) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10393 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10394 (_ : Even 10394) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10394 = p + q :=
  ⟨127, 10267, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num⟩
private theorem exists_10395 (he : Even 10395) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10395 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10396 (_ : Even 10396) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10396 = p + q :=
  ⟨233, 10163, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10397 (he : Even 10397) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10397 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10398 (_ : Even 10398) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10398 = p + q :=
  ⟨127, 10271, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩
private theorem exists_10399 (he : Even 10399) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10399 = p + q := by
  rcases he with ⟨k, hk⟩; omega
private theorem exists_10400 (_ : Even 10400) : ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 10400 = p + q :=
  ⟨67, 10333, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num⟩
private theorem exists_block_10001_10020 (n : ℕ) (hlo : 10001 ≤ n) (hhi : n ≤ 10020) (he : Even n) :
    ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ n = p + q := by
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
    ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ n = p + q := by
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
    ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ n = p + q := by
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
    ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ n = p + q := by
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
    ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ n = p + q := by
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
    ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ n = p + q := by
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
    ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ n = p + q := by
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
private theorem exists_block_10141_10160 (n : ℕ) (hlo : 10141 ≤ n) (hhi : n ≤ 10160) (he : Even n) :
    ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ n = p + q := by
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
  · exact exists_10151 he
  · exact exists_10152 he
  · exact exists_10153 he
  · exact exists_10154 he
  · exact exists_10155 he
  · exact exists_10156 he
  · exact exists_10157 he
  · exact exists_10158 he
  · exact exists_10159 he
  · exact exists_10160 he
private theorem exists_block_10161_10180 (n : ℕ) (hlo : 10161 ≤ n) (hhi : n ≤ 10180) (he : Even n) :
    ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ n = p + q := by
  interval_cases n
  · exact exists_10161 he
  · exact exists_10162 he
  · exact exists_10163 he
  · exact exists_10164 he
  · exact exists_10165 he
  · exact exists_10166 he
  · exact exists_10167 he
  · exact exists_10168 he
  · exact exists_10169 he
  · exact exists_10170 he
  · exact exists_10171 he
  · exact exists_10172 he
  · exact exists_10173 he
  · exact exists_10174 he
  · exact exists_10175 he
  · exact exists_10176 he
  · exact exists_10177 he
  · exact exists_10178 he
  · exact exists_10179 he
  · exact exists_10180 he
private theorem exists_block_10181_10200 (n : ℕ) (hlo : 10181 ≤ n) (hhi : n ≤ 10200) (he : Even n) :
    ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ n = p + q := by
  interval_cases n
  · exact exists_10181 he
  · exact exists_10182 he
  · exact exists_10183 he
  · exact exists_10184 he
  · exact exists_10185 he
  · exact exists_10186 he
  · exact exists_10187 he
  · exact exists_10188 he
  · exact exists_10189 he
  · exact exists_10190 he
  · exact exists_10191 he
  · exact exists_10192 he
  · exact exists_10193 he
  · exact exists_10194 he
  · exact exists_10195 he
  · exact exists_10196 he
  · exact exists_10197 he
  · exact exists_10198 he
  · exact exists_10199 he
  · exact exists_10200 he
private theorem exists_block_10201_10220 (n : ℕ) (hlo : 10201 ≤ n) (hhi : n ≤ 10220) (he : Even n) :
    ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ n = p + q := by
  interval_cases n
  · exact exists_10201 he
  · exact exists_10202 he
  · exact exists_10203 he
  · exact exists_10204 he
  · exact exists_10205 he
  · exact exists_10206 he
  · exact exists_10207 he
  · exact exists_10208 he
  · exact exists_10209 he
  · exact exists_10210 he
  · exact exists_10211 he
  · exact exists_10212 he
  · exact exists_10213 he
  · exact exists_10214 he
  · exact exists_10215 he
  · exact exists_10216 he
  · exact exists_10217 he
  · exact exists_10218 he
  · exact exists_10219 he
  · exact exists_10220 he
private theorem exists_block_10221_10240 (n : ℕ) (hlo : 10221 ≤ n) (hhi : n ≤ 10240) (he : Even n) :
    ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ n = p + q := by
  interval_cases n
  · exact exists_10221 he
  · exact exists_10222 he
  · exact exists_10223 he
  · exact exists_10224 he
  · exact exists_10225 he
  · exact exists_10226 he
  · exact exists_10227 he
  · exact exists_10228 he
  · exact exists_10229 he
  · exact exists_10230 he
  · exact exists_10231 he
  · exact exists_10232 he
  · exact exists_10233 he
  · exact exists_10234 he
  · exact exists_10235 he
  · exact exists_10236 he
  · exact exists_10237 he
  · exact exists_10238 he
  · exact exists_10239 he
  · exact exists_10240 he
private theorem exists_block_10241_10260 (n : ℕ) (hlo : 10241 ≤ n) (hhi : n ≤ 10260) (he : Even n) :
    ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ n = p + q := by
  interval_cases n
  · exact exists_10241 he
  · exact exists_10242 he
  · exact exists_10243 he
  · exact exists_10244 he
  · exact exists_10245 he
  · exact exists_10246 he
  · exact exists_10247 he
  · exact exists_10248 he
  · exact exists_10249 he
  · exact exists_10250 he
  · exact exists_10251 he
  · exact exists_10252 he
  · exact exists_10253 he
  · exact exists_10254 he
  · exact exists_10255 he
  · exact exists_10256 he
  · exact exists_10257 he
  · exact exists_10258 he
  · exact exists_10259 he
  · exact exists_10260 he
private theorem exists_block_10261_10280 (n : ℕ) (hlo : 10261 ≤ n) (hhi : n ≤ 10280) (he : Even n) :
    ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ n = p + q := by
  interval_cases n
  · exact exists_10261 he
  · exact exists_10262 he
  · exact exists_10263 he
  · exact exists_10264 he
  · exact exists_10265 he
  · exact exists_10266 he
  · exact exists_10267 he
  · exact exists_10268 he
  · exact exists_10269 he
  · exact exists_10270 he
  · exact exists_10271 he
  · exact exists_10272 he
  · exact exists_10273 he
  · exact exists_10274 he
  · exact exists_10275 he
  · exact exists_10276 he
  · exact exists_10277 he
  · exact exists_10278 he
  · exact exists_10279 he
  · exact exists_10280 he
private theorem exists_block_10281_10300 (n : ℕ) (hlo : 10281 ≤ n) (hhi : n ≤ 10300) (he : Even n) :
    ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ n = p + q := by
  interval_cases n
  · exact exists_10281 he
  · exact exists_10282 he
  · exact exists_10283 he
  · exact exists_10284 he
  · exact exists_10285 he
  · exact exists_10286 he
  · exact exists_10287 he
  · exact exists_10288 he
  · exact exists_10289 he
  · exact exists_10290 he
  · exact exists_10291 he
  · exact exists_10292 he
  · exact exists_10293 he
  · exact exists_10294 he
  · exact exists_10295 he
  · exact exists_10296 he
  · exact exists_10297 he
  · exact exists_10298 he
  · exact exists_10299 he
  · exact exists_10300 he
private theorem exists_block_10301_10320 (n : ℕ) (hlo : 10301 ≤ n) (hhi : n ≤ 10320) (he : Even n) :
    ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ n = p + q := by
  interval_cases n
  · exact exists_10301 he
  · exact exists_10302 he
  · exact exists_10303 he
  · exact exists_10304 he
  · exact exists_10305 he
  · exact exists_10306 he
  · exact exists_10307 he
  · exact exists_10308 he
  · exact exists_10309 he
  · exact exists_10310 he
  · exact exists_10311 he
  · exact exists_10312 he
  · exact exists_10313 he
  · exact exists_10314 he
  · exact exists_10315 he
  · exact exists_10316 he
  · exact exists_10317 he
  · exact exists_10318 he
  · exact exists_10319 he
  · exact exists_10320 he
private theorem exists_block_10321_10340 (n : ℕ) (hlo : 10321 ≤ n) (hhi : n ≤ 10340) (he : Even n) :
    ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ n = p + q := by
  interval_cases n
  · exact exists_10321 he
  · exact exists_10322 he
  · exact exists_10323 he
  · exact exists_10324 he
  · exact exists_10325 he
  · exact exists_10326 he
  · exact exists_10327 he
  · exact exists_10328 he
  · exact exists_10329 he
  · exact exists_10330 he
  · exact exists_10331 he
  · exact exists_10332 he
  · exact exists_10333 he
  · exact exists_10334 he
  · exact exists_10335 he
  · exact exists_10336 he
  · exact exists_10337 he
  · exact exists_10338 he
  · exact exists_10339 he
  · exact exists_10340 he
private theorem exists_block_10341_10360 (n : ℕ) (hlo : 10341 ≤ n) (hhi : n ≤ 10360) (he : Even n) :
    ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ n = p + q := by
  interval_cases n
  · exact exists_10341 he
  · exact exists_10342 he
  · exact exists_10343 he
  · exact exists_10344 he
  · exact exists_10345 he
  · exact exists_10346 he
  · exact exists_10347 he
  · exact exists_10348 he
  · exact exists_10349 he
  · exact exists_10350 he
  · exact exists_10351 he
  · exact exists_10352 he
  · exact exists_10353 he
  · exact exists_10354 he
  · exact exists_10355 he
  · exact exists_10356 he
  · exact exists_10357 he
  · exact exists_10358 he
  · exact exists_10359 he
  · exact exists_10360 he
private theorem exists_block_10361_10380 (n : ℕ) (hlo : 10361 ≤ n) (hhi : n ≤ 10380) (he : Even n) :
    ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ n = p + q := by
  interval_cases n
  · exact exists_10361 he
  · exact exists_10362 he
  · exact exists_10363 he
  · exact exists_10364 he
  · exact exists_10365 he
  · exact exists_10366 he
  · exact exists_10367 he
  · exact exists_10368 he
  · exact exists_10369 he
  · exact exists_10370 he
  · exact exists_10371 he
  · exact exists_10372 he
  · exact exists_10373 he
  · exact exists_10374 he
  · exact exists_10375 he
  · exact exists_10376 he
  · exact exists_10377 he
  · exact exists_10378 he
  · exact exists_10379 he
  · exact exists_10380 he
private theorem exists_block_10381_10400 (n : ℕ) (hlo : 10381 ≤ n) (hhi : n ≤ 10400) (he : Even n) :
    ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ n = p + q := by
  interval_cases n
  · exact exists_10381 he
  · exact exists_10382 he
  · exact exists_10383 he
  · exact exists_10384 he
  · exact exists_10385 he
  · exact exists_10386 he
  · exact exists_10387 he
  · exact exists_10388 he
  · exact exists_10389 he
  · exact exists_10390 he
  · exact exists_10391 he
  · exact exists_10392 he
  · exact exists_10393 he
  · exact exists_10394 he
  · exact exists_10395 he
  · exact exists_10396 he
  · exact exists_10397 he
  · exact exists_10398 he
  · exact exists_10399 he
  · exact exists_10400 he

private theorem exists_of_range (n : ℕ) (hn : 10000 < n) (hN : n ≤ 10400) (he : Even n) :
    ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ n = p + q := by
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
  rcases Nat.lt_or_ge n 10161 with h10161 | h10161
  · exact exists_block_10141_10160 n h10141 (Nat.lt_succ_iff.mp h10161) he
  rcases Nat.lt_or_ge n 10181 with h10181 | h10181
  · exact exists_block_10161_10180 n h10161 (Nat.lt_succ_iff.mp h10181) he
  rcases Nat.lt_or_ge n 10201 with h10201 | h10201
  · exact exists_block_10181_10200 n h10181 (Nat.lt_succ_iff.mp h10201) he
  rcases Nat.lt_or_ge n 10221 with h10221 | h10221
  · exact exists_block_10201_10220 n h10201 (Nat.lt_succ_iff.mp h10221) he
  rcases Nat.lt_or_ge n 10241 with h10241 | h10241
  · exact exists_block_10221_10240 n h10221 (Nat.lt_succ_iff.mp h10241) he
  rcases Nat.lt_or_ge n 10261 with h10261 | h10261
  · exact exists_block_10241_10260 n h10241 (Nat.lt_succ_iff.mp h10261) he
  rcases Nat.lt_or_ge n 10281 with h10281 | h10281
  · exact exists_block_10261_10280 n h10261 (Nat.lt_succ_iff.mp h10281) he
  rcases Nat.lt_or_ge n 10301 with h10301 | h10301
  · exact exists_block_10281_10300 n h10281 (Nat.lt_succ_iff.mp h10301) he
  rcases Nat.lt_or_ge n 10321 with h10321 | h10321
  · exact exists_block_10301_10320 n h10301 (Nat.lt_succ_iff.mp h10321) he
  rcases Nat.lt_or_ge n 10341 with h10341 | h10341
  · exact exists_block_10321_10340 n h10321 (Nat.lt_succ_iff.mp h10341) he
  rcases Nat.lt_or_ge n 10361 with h10361 | h10361
  · exact exists_block_10341_10360 n h10341 (Nat.lt_succ_iff.mp h10361) he
  rcases Nat.lt_or_ge n 10381 with h10381 | h10381
  · exact exists_block_10361_10380 n h10361 (Nat.lt_succ_iff.mp h10381) he
  exact exists_block_10381_10400 n h10381 hN he

def H1 : Prop :=
  ∀ n : ℕ, 10000 < n → n ≤ 10400 → Even n → ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ n = p + q

def H2 : Prop :=
  ∀ n : ℕ, 10400 < n → Even n → ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ n = p + q

theorem H1_holds : H1 := by
  intro n hn hN he
  exact exists_of_range n hn hN he

theorem main : H1 → H2 → OMA.R_oeis_a133802_R1.H2 := by
  intro h1 h2 n hn he
  rcases Nat.lt_or_ge 10400 n with h | h
  · exact h2 n h he
  · exact h1 n hn h he

end OMA.R_oeis_a133802_R1_H2_R1
