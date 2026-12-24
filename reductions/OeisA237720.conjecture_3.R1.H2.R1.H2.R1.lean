import OMAReductions.R_OeisA237720_conjecture_3_R1_H2_R1
import Mathlib

/-
  Every n with 10002 < n ≤ 10152 has prime p < n with Nat.sqrt(n + p) prime.
  The leftover is every n > 10152.
-/

namespace OMA.R_OeisA237720_conjecture_3_R1_H2_R1_H2_R1

private theorem sqrt_eq (a s : ℕ) (h1 : s * s ≤ a) (h2 : a < (s + 1) ^ 2) : Nat.sqrt a = s := by
  have hge : s ≤ Nat.sqrt a := Nat.le_sqrt.mpr h1
  have hlt : Nat.sqrt a < s + 1 := Nat.sqrt_lt'.mpr h2
  omega

private theorem exists_10003 : ∃ p : ℕ, p.Prime ∧ p < 10003 ∧ (Nat.sqrt (10003 + p)).Prime :=
  ⟨199, by norm_num, by norm_num, by rw [sqrt_eq (10003 + 199) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10004 : ∃ p : ℕ, p.Prime ∧ p < 10004 ∧ (Nat.sqrt (10004 + p)).Prime :=
  ⟨197, by norm_num, by norm_num, by rw [sqrt_eq (10004 + 197) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10005 : ∃ p : ℕ, p.Prime ∧ p < 10005 ∧ (Nat.sqrt (10005 + p)).Prime :=
  ⟨197, by norm_num, by norm_num, by rw [sqrt_eq (10005 + 197) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10006 : ∃ p : ℕ, p.Prime ∧ p < 10006 ∧ (Nat.sqrt (10006 + p)).Prime :=
  ⟨197, by norm_num, by norm_num, by rw [sqrt_eq (10006 + 197) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10007 : ∃ p : ℕ, p.Prime ∧ p < 10007 ∧ (Nat.sqrt (10007 + p)).Prime :=
  ⟨197, by norm_num, by norm_num, by rw [sqrt_eq (10007 + 197) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10008 : ∃ p : ℕ, p.Prime ∧ p < 10008 ∧ (Nat.sqrt (10008 + p)).Prime :=
  ⟨193, by norm_num, by norm_num, by rw [sqrt_eq (10008 + 193) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10009 : ∃ p : ℕ, p.Prime ∧ p < 10009 ∧ (Nat.sqrt (10009 + p)).Prime :=
  ⟨193, by norm_num, by norm_num, by rw [sqrt_eq (10009 + 193) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10010 : ∃ p : ℕ, p.Prime ∧ p < 10010 ∧ (Nat.sqrt (10010 + p)).Prime :=
  ⟨191, by norm_num, by norm_num, by rw [sqrt_eq (10010 + 191) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10011 : ∃ p : ℕ, p.Prime ∧ p < 10011 ∧ (Nat.sqrt (10011 + p)).Prime :=
  ⟨191, by norm_num, by norm_num, by rw [sqrt_eq (10011 + 191) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10012 : ∃ p : ℕ, p.Prime ∧ p < 10012 ∧ (Nat.sqrt (10012 + p)).Prime :=
  ⟨191, by norm_num, by norm_num, by rw [sqrt_eq (10012 + 191) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10013 : ∃ p : ℕ, p.Prime ∧ p < 10013 ∧ (Nat.sqrt (10013 + p)).Prime :=
  ⟨191, by norm_num, by norm_num, by rw [sqrt_eq (10013 + 191) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10014 : ∃ p : ℕ, p.Prime ∧ p < 10014 ∧ (Nat.sqrt (10014 + p)).Prime :=
  ⟨191, by norm_num, by norm_num, by rw [sqrt_eq (10014 + 191) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10015 : ∃ p : ℕ, p.Prime ∧ p < 10015 ∧ (Nat.sqrt (10015 + p)).Prime :=
  ⟨191, by norm_num, by norm_num, by rw [sqrt_eq (10015 + 191) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10016 : ∃ p : ℕ, p.Prime ∧ p < 10016 ∧ (Nat.sqrt (10016 + p)).Prime :=
  ⟨191, by norm_num, by norm_num, by rw [sqrt_eq (10016 + 191) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10017 : ∃ p : ℕ, p.Prime ∧ p < 10017 ∧ (Nat.sqrt (10017 + p)).Prime :=
  ⟨191, by norm_num, by norm_num, by rw [sqrt_eq (10017 + 191) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10018 : ∃ p : ℕ, p.Prime ∧ p < 10018 ∧ (Nat.sqrt (10018 + p)).Prime :=
  ⟨191, by norm_num, by norm_num, by rw [sqrt_eq (10018 + 191) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10019 : ∃ p : ℕ, p.Prime ∧ p < 10019 ∧ (Nat.sqrt (10019 + p)).Prime :=
  ⟨191, by norm_num, by norm_num, by rw [sqrt_eq (10019 + 191) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10020 : ∃ p : ℕ, p.Prime ∧ p < 10020 ∧ (Nat.sqrt (10020 + p)).Prime :=
  ⟨181, by norm_num, by norm_num, by rw [sqrt_eq (10020 + 181) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10021 : ∃ p : ℕ, p.Prime ∧ p < 10021 ∧ (Nat.sqrt (10021 + p)).Prime :=
  ⟨181, by norm_num, by norm_num, by rw [sqrt_eq (10021 + 181) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10022 : ∃ p : ℕ, p.Prime ∧ p < 10022 ∧ (Nat.sqrt (10022 + p)).Prime :=
  ⟨179, by norm_num, by norm_num, by rw [sqrt_eq (10022 + 179) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10023 : ∃ p : ℕ, p.Prime ∧ p < 10023 ∧ (Nat.sqrt (10023 + p)).Prime :=
  ⟨179, by norm_num, by norm_num, by rw [sqrt_eq (10023 + 179) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10024 : ∃ p : ℕ, p.Prime ∧ p < 10024 ∧ (Nat.sqrt (10024 + p)).Prime :=
  ⟨179, by norm_num, by norm_num, by rw [sqrt_eq (10024 + 179) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10025 : ∃ p : ℕ, p.Prime ∧ p < 10025 ∧ (Nat.sqrt (10025 + p)).Prime :=
  ⟨179, by norm_num, by norm_num, by rw [sqrt_eq (10025 + 179) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10026 : ∃ p : ℕ, p.Prime ∧ p < 10026 ∧ (Nat.sqrt (10026 + p)).Prime :=
  ⟨179, by norm_num, by norm_num, by rw [sqrt_eq (10026 + 179) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10027 : ∃ p : ℕ, p.Prime ∧ p < 10027 ∧ (Nat.sqrt (10027 + p)).Prime :=
  ⟨179, by norm_num, by norm_num, by rw [sqrt_eq (10027 + 179) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10028 : ∃ p : ℕ, p.Prime ∧ p < 10028 ∧ (Nat.sqrt (10028 + p)).Prime :=
  ⟨173, by norm_num, by norm_num, by rw [sqrt_eq (10028 + 173) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10029 : ∃ p : ℕ, p.Prime ∧ p < 10029 ∧ (Nat.sqrt (10029 + p)).Prime :=
  ⟨173, by norm_num, by norm_num, by rw [sqrt_eq (10029 + 173) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10030 : ∃ p : ℕ, p.Prime ∧ p < 10030 ∧ (Nat.sqrt (10030 + p)).Prime :=
  ⟨173, by norm_num, by norm_num, by rw [sqrt_eq (10030 + 173) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10031 : ∃ p : ℕ, p.Prime ∧ p < 10031 ∧ (Nat.sqrt (10031 + p)).Prime :=
  ⟨173, by norm_num, by norm_num, by rw [sqrt_eq (10031 + 173) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10032 : ∃ p : ℕ, p.Prime ∧ p < 10032 ∧ (Nat.sqrt (10032 + p)).Prime :=
  ⟨173, by norm_num, by norm_num, by rw [sqrt_eq (10032 + 173) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10033 : ∃ p : ℕ, p.Prime ∧ p < 10033 ∧ (Nat.sqrt (10033 + p)).Prime :=
  ⟨173, by norm_num, by norm_num, by rw [sqrt_eq (10033 + 173) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10034 : ∃ p : ℕ, p.Prime ∧ p < 10034 ∧ (Nat.sqrt (10034 + p)).Prime :=
  ⟨167, by norm_num, by norm_num, by rw [sqrt_eq (10034 + 167) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10035 : ∃ p : ℕ, p.Prime ∧ p < 10035 ∧ (Nat.sqrt (10035 + p)).Prime :=
  ⟨167, by norm_num, by norm_num, by rw [sqrt_eq (10035 + 167) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10036 : ∃ p : ℕ, p.Prime ∧ p < 10036 ∧ (Nat.sqrt (10036 + p)).Prime :=
  ⟨167, by norm_num, by norm_num, by rw [sqrt_eq (10036 + 167) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10037 : ∃ p : ℕ, p.Prime ∧ p < 10037 ∧ (Nat.sqrt (10037 + p)).Prime :=
  ⟨167, by norm_num, by norm_num, by rw [sqrt_eq (10037 + 167) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10038 : ∃ p : ℕ, p.Prime ∧ p < 10038 ∧ (Nat.sqrt (10038 + p)).Prime :=
  ⟨163, by norm_num, by norm_num, by rw [sqrt_eq (10038 + 163) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10039 : ∃ p : ℕ, p.Prime ∧ p < 10039 ∧ (Nat.sqrt (10039 + p)).Prime :=
  ⟨163, by norm_num, by norm_num, by rw [sqrt_eq (10039 + 163) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10040 : ∃ p : ℕ, p.Prime ∧ p < 10040 ∧ (Nat.sqrt (10040 + p)).Prime :=
  ⟨163, by norm_num, by norm_num, by rw [sqrt_eq (10040 + 163) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10041 : ∃ p : ℕ, p.Prime ∧ p < 10041 ∧ (Nat.sqrt (10041 + p)).Prime :=
  ⟨163, by norm_num, by norm_num, by rw [sqrt_eq (10041 + 163) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10042 : ∃ p : ℕ, p.Prime ∧ p < 10042 ∧ (Nat.sqrt (10042 + p)).Prime :=
  ⟨163, by norm_num, by norm_num, by rw [sqrt_eq (10042 + 163) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10043 : ∃ p : ℕ, p.Prime ∧ p < 10043 ∧ (Nat.sqrt (10043 + p)).Prime :=
  ⟨163, by norm_num, by norm_num, by rw [sqrt_eq (10043 + 163) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10044 : ∃ p : ℕ, p.Prime ∧ p < 10044 ∧ (Nat.sqrt (10044 + p)).Prime :=
  ⟨157, by norm_num, by norm_num, by rw [sqrt_eq (10044 + 157) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10045 : ∃ p : ℕ, p.Prime ∧ p < 10045 ∧ (Nat.sqrt (10045 + p)).Prime :=
  ⟨157, by norm_num, by norm_num, by rw [sqrt_eq (10045 + 157) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10046 : ∃ p : ℕ, p.Prime ∧ p < 10046 ∧ (Nat.sqrt (10046 + p)).Prime :=
  ⟨157, by norm_num, by norm_num, by rw [sqrt_eq (10046 + 157) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10047 : ∃ p : ℕ, p.Prime ∧ p < 10047 ∧ (Nat.sqrt (10047 + p)).Prime :=
  ⟨157, by norm_num, by norm_num, by rw [sqrt_eq (10047 + 157) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10048 : ∃ p : ℕ, p.Prime ∧ p < 10048 ∧ (Nat.sqrt (10048 + p)).Prime :=
  ⟨157, by norm_num, by norm_num, by rw [sqrt_eq (10048 + 157) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10049 : ∃ p : ℕ, p.Prime ∧ p < 10049 ∧ (Nat.sqrt (10049 + p)).Prime :=
  ⟨157, by norm_num, by norm_num, by rw [sqrt_eq (10049 + 157) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10050 : ∃ p : ℕ, p.Prime ∧ p < 10050 ∧ (Nat.sqrt (10050 + p)).Prime :=
  ⟨151, by norm_num, by norm_num, by rw [sqrt_eq (10050 + 151) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10051 : ∃ p : ℕ, p.Prime ∧ p < 10051 ∧ (Nat.sqrt (10051 + p)).Prime :=
  ⟨151, by norm_num, by norm_num, by rw [sqrt_eq (10051 + 151) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10052 : ∃ p : ℕ, p.Prime ∧ p < 10052 ∧ (Nat.sqrt (10052 + p)).Prime :=
  ⟨149, by norm_num, by norm_num, by rw [sqrt_eq (10052 + 149) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10053 : ∃ p : ℕ, p.Prime ∧ p < 10053 ∧ (Nat.sqrt (10053 + p)).Prime :=
  ⟨149, by norm_num, by norm_num, by rw [sqrt_eq (10053 + 149) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10054 : ∃ p : ℕ, p.Prime ∧ p < 10054 ∧ (Nat.sqrt (10054 + p)).Prime :=
  ⟨149, by norm_num, by norm_num, by rw [sqrt_eq (10054 + 149) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10055 : ∃ p : ℕ, p.Prime ∧ p < 10055 ∧ (Nat.sqrt (10055 + p)).Prime :=
  ⟨149, by norm_num, by norm_num, by rw [sqrt_eq (10055 + 149) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10056 : ∃ p : ℕ, p.Prime ∧ p < 10056 ∧ (Nat.sqrt (10056 + p)).Prime :=
  ⟨149, by norm_num, by norm_num, by rw [sqrt_eq (10056 + 149) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10057 : ∃ p : ℕ, p.Prime ∧ p < 10057 ∧ (Nat.sqrt (10057 + p)).Prime :=
  ⟨149, by norm_num, by norm_num, by rw [sqrt_eq (10057 + 149) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10058 : ∃ p : ℕ, p.Prime ∧ p < 10058 ∧ (Nat.sqrt (10058 + p)).Prime :=
  ⟨149, by norm_num, by norm_num, by rw [sqrt_eq (10058 + 149) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10059 : ∃ p : ℕ, p.Prime ∧ p < 10059 ∧ (Nat.sqrt (10059 + p)).Prime :=
  ⟨149, by norm_num, by norm_num, by rw [sqrt_eq (10059 + 149) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10060 : ∃ p : ℕ, p.Prime ∧ p < 10060 ∧ (Nat.sqrt (10060 + p)).Prime :=
  ⟨149, by norm_num, by norm_num, by rw [sqrt_eq (10060 + 149) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10061 : ∃ p : ℕ, p.Prime ∧ p < 10061 ∧ (Nat.sqrt (10061 + p)).Prime :=
  ⟨149, by norm_num, by norm_num, by rw [sqrt_eq (10061 + 149) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10062 : ∃ p : ℕ, p.Prime ∧ p < 10062 ∧ (Nat.sqrt (10062 + p)).Prime :=
  ⟨139, by norm_num, by norm_num, by rw [sqrt_eq (10062 + 139) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10063 : ∃ p : ℕ, p.Prime ∧ p < 10063 ∧ (Nat.sqrt (10063 + p)).Prime :=
  ⟨139, by norm_num, by norm_num, by rw [sqrt_eq (10063 + 139) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10064 : ∃ p : ℕ, p.Prime ∧ p < 10064 ∧ (Nat.sqrt (10064 + p)).Prime :=
  ⟨137, by norm_num, by norm_num, by rw [sqrt_eq (10064 + 137) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10065 : ∃ p : ℕ, p.Prime ∧ p < 10065 ∧ (Nat.sqrt (10065 + p)).Prime :=
  ⟨137, by norm_num, by norm_num, by rw [sqrt_eq (10065 + 137) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10066 : ∃ p : ℕ, p.Prime ∧ p < 10066 ∧ (Nat.sqrt (10066 + p)).Prime :=
  ⟨137, by norm_num, by norm_num, by rw [sqrt_eq (10066 + 137) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10067 : ∃ p : ℕ, p.Prime ∧ p < 10067 ∧ (Nat.sqrt (10067 + p)).Prime :=
  ⟨137, by norm_num, by norm_num, by rw [sqrt_eq (10067 + 137) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10068 : ∃ p : ℕ, p.Prime ∧ p < 10068 ∧ (Nat.sqrt (10068 + p)).Prime :=
  ⟨137, by norm_num, by norm_num, by rw [sqrt_eq (10068 + 137) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10069 : ∃ p : ℕ, p.Prime ∧ p < 10069 ∧ (Nat.sqrt (10069 + p)).Prime :=
  ⟨137, by norm_num, by norm_num, by rw [sqrt_eq (10069 + 137) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10070 : ∃ p : ℕ, p.Prime ∧ p < 10070 ∧ (Nat.sqrt (10070 + p)).Prime :=
  ⟨131, by norm_num, by norm_num, by rw [sqrt_eq (10070 + 131) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10071 : ∃ p : ℕ, p.Prime ∧ p < 10071 ∧ (Nat.sqrt (10071 + p)).Prime :=
  ⟨131, by norm_num, by norm_num, by rw [sqrt_eq (10071 + 131) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10072 : ∃ p : ℕ, p.Prime ∧ p < 10072 ∧ (Nat.sqrt (10072 + p)).Prime :=
  ⟨131, by norm_num, by norm_num, by rw [sqrt_eq (10072 + 131) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10073 : ∃ p : ℕ, p.Prime ∧ p < 10073 ∧ (Nat.sqrt (10073 + p)).Prime :=
  ⟨131, by norm_num, by norm_num, by rw [sqrt_eq (10073 + 131) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10074 : ∃ p : ℕ, p.Prime ∧ p < 10074 ∧ (Nat.sqrt (10074 + p)).Prime :=
  ⟨127, by norm_num, by norm_num, by rw [sqrt_eq (10074 + 127) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10075 : ∃ p : ℕ, p.Prime ∧ p < 10075 ∧ (Nat.sqrt (10075 + p)).Prime :=
  ⟨127, by norm_num, by norm_num, by rw [sqrt_eq (10075 + 127) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10076 : ∃ p : ℕ, p.Prime ∧ p < 10076 ∧ (Nat.sqrt (10076 + p)).Prime :=
  ⟨127, by norm_num, by norm_num, by rw [sqrt_eq (10076 + 127) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10077 : ∃ p : ℕ, p.Prime ∧ p < 10077 ∧ (Nat.sqrt (10077 + p)).Prime :=
  ⟨127, by norm_num, by norm_num, by rw [sqrt_eq (10077 + 127) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10078 : ∃ p : ℕ, p.Prime ∧ p < 10078 ∧ (Nat.sqrt (10078 + p)).Prime :=
  ⟨127, by norm_num, by norm_num, by rw [sqrt_eq (10078 + 127) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10079 : ∃ p : ℕ, p.Prime ∧ p < 10079 ∧ (Nat.sqrt (10079 + p)).Prime :=
  ⟨127, by norm_num, by norm_num, by rw [sqrt_eq (10079 + 127) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10080 : ∃ p : ℕ, p.Prime ∧ p < 10080 ∧ (Nat.sqrt (10080 + p)).Prime :=
  ⟨127, by norm_num, by norm_num, by rw [sqrt_eq (10080 + 127) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10081 : ∃ p : ℕ, p.Prime ∧ p < 10081 ∧ (Nat.sqrt (10081 + p)).Prime :=
  ⟨127, by norm_num, by norm_num, by rw [sqrt_eq (10081 + 127) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10082 : ∃ p : ℕ, p.Prime ∧ p < 10082 ∧ (Nat.sqrt (10082 + p)).Prime :=
  ⟨127, by norm_num, by norm_num, by rw [sqrt_eq (10082 + 127) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10083 : ∃ p : ℕ, p.Prime ∧ p < 10083 ∧ (Nat.sqrt (10083 + p)).Prime :=
  ⟨127, by norm_num, by norm_num, by rw [sqrt_eq (10083 + 127) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10084 : ∃ p : ℕ, p.Prime ∧ p < 10084 ∧ (Nat.sqrt (10084 + p)).Prime :=
  ⟨127, by norm_num, by norm_num, by rw [sqrt_eq (10084 + 127) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10085 : ∃ p : ℕ, p.Prime ∧ p < 10085 ∧ (Nat.sqrt (10085 + p)).Prime :=
  ⟨127, by norm_num, by norm_num, by rw [sqrt_eq (10085 + 127) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10086 : ∃ p : ℕ, p.Prime ∧ p < 10086 ∧ (Nat.sqrt (10086 + p)).Prime :=
  ⟨127, by norm_num, by norm_num, by rw [sqrt_eq (10086 + 127) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10087 : ∃ p : ℕ, p.Prime ∧ p < 10087 ∧ (Nat.sqrt (10087 + p)).Prime :=
  ⟨127, by norm_num, by norm_num, by rw [sqrt_eq (10087 + 127) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10088 : ∃ p : ℕ, p.Prime ∧ p < 10088 ∧ (Nat.sqrt (10088 + p)).Prime :=
  ⟨113, by norm_num, by norm_num, by rw [sqrt_eq (10088 + 113) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10089 : ∃ p : ℕ, p.Prime ∧ p < 10089 ∧ (Nat.sqrt (10089 + p)).Prime :=
  ⟨113, by norm_num, by norm_num, by rw [sqrt_eq (10089 + 113) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10090 : ∃ p : ℕ, p.Prime ∧ p < 10090 ∧ (Nat.sqrt (10090 + p)).Prime :=
  ⟨113, by norm_num, by norm_num, by rw [sqrt_eq (10090 + 113) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10091 : ∃ p : ℕ, p.Prime ∧ p < 10091 ∧ (Nat.sqrt (10091 + p)).Prime :=
  ⟨113, by norm_num, by norm_num, by rw [sqrt_eq (10091 + 113) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10092 : ∃ p : ℕ, p.Prime ∧ p < 10092 ∧ (Nat.sqrt (10092 + p)).Prime :=
  ⟨109, by norm_num, by norm_num, by rw [sqrt_eq (10092 + 109) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10093 : ∃ p : ℕ, p.Prime ∧ p < 10093 ∧ (Nat.sqrt (10093 + p)).Prime :=
  ⟨109, by norm_num, by norm_num, by rw [sqrt_eq (10093 + 109) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10094 : ∃ p : ℕ, p.Prime ∧ p < 10094 ∧ (Nat.sqrt (10094 + p)).Prime :=
  ⟨107, by norm_num, by norm_num, by rw [sqrt_eq (10094 + 107) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10095 : ∃ p : ℕ, p.Prime ∧ p < 10095 ∧ (Nat.sqrt (10095 + p)).Prime :=
  ⟨107, by norm_num, by norm_num, by rw [sqrt_eq (10095 + 107) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10096 : ∃ p : ℕ, p.Prime ∧ p < 10096 ∧ (Nat.sqrt (10096 + p)).Prime :=
  ⟨107, by norm_num, by norm_num, by rw [sqrt_eq (10096 + 107) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10097 : ∃ p : ℕ, p.Prime ∧ p < 10097 ∧ (Nat.sqrt (10097 + p)).Prime :=
  ⟨107, by norm_num, by norm_num, by rw [sqrt_eq (10097 + 107) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10098 : ∃ p : ℕ, p.Prime ∧ p < 10098 ∧ (Nat.sqrt (10098 + p)).Prime :=
  ⟨103, by norm_num, by norm_num, by rw [sqrt_eq (10098 + 103) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10099 : ∃ p : ℕ, p.Prime ∧ p < 10099 ∧ (Nat.sqrt (10099 + p)).Prime :=
  ⟨103, by norm_num, by norm_num, by rw [sqrt_eq (10099 + 103) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10100 : ∃ p : ℕ, p.Prime ∧ p < 10100 ∧ (Nat.sqrt (10100 + p)).Prime :=
  ⟨101, by norm_num, by norm_num, by rw [sqrt_eq (10100 + 101) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10101 : ∃ p : ℕ, p.Prime ∧ p < 10101 ∧ (Nat.sqrt (10101 + p)).Prime :=
  ⟨101, by norm_num, by norm_num, by rw [sqrt_eq (10101 + 101) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10102 : ∃ p : ℕ, p.Prime ∧ p < 10102 ∧ (Nat.sqrt (10102 + p)).Prime :=
  ⟨101, by norm_num, by norm_num, by rw [sqrt_eq (10102 + 101) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10103 : ∃ p : ℕ, p.Prime ∧ p < 10103 ∧ (Nat.sqrt (10103 + p)).Prime :=
  ⟨101, by norm_num, by norm_num, by rw [sqrt_eq (10103 + 101) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10104 : ∃ p : ℕ, p.Prime ∧ p < 10104 ∧ (Nat.sqrt (10104 + p)).Prime :=
  ⟨97, by norm_num, by norm_num, by rw [sqrt_eq (10104 + 97) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10105 : ∃ p : ℕ, p.Prime ∧ p < 10105 ∧ (Nat.sqrt (10105 + p)).Prime :=
  ⟨97, by norm_num, by norm_num, by rw [sqrt_eq (10105 + 97) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10106 : ∃ p : ℕ, p.Prime ∧ p < 10106 ∧ (Nat.sqrt (10106 + p)).Prime :=
  ⟨97, by norm_num, by norm_num, by rw [sqrt_eq (10106 + 97) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10107 : ∃ p : ℕ, p.Prime ∧ p < 10107 ∧ (Nat.sqrt (10107 + p)).Prime :=
  ⟨97, by norm_num, by norm_num, by rw [sqrt_eq (10107 + 97) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10108 : ∃ p : ℕ, p.Prime ∧ p < 10108 ∧ (Nat.sqrt (10108 + p)).Prime :=
  ⟨97, by norm_num, by norm_num, by rw [sqrt_eq (10108 + 97) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10109 : ∃ p : ℕ, p.Prime ∧ p < 10109 ∧ (Nat.sqrt (10109 + p)).Prime :=
  ⟨97, by norm_num, by norm_num, by rw [sqrt_eq (10109 + 97) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10110 : ∃ p : ℕ, p.Prime ∧ p < 10110 ∧ (Nat.sqrt (10110 + p)).Prime :=
  ⟨97, by norm_num, by norm_num, by rw [sqrt_eq (10110 + 97) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10111 : ∃ p : ℕ, p.Prime ∧ p < 10111 ∧ (Nat.sqrt (10111 + p)).Prime :=
  ⟨97, by norm_num, by norm_num, by rw [sqrt_eq (10111 + 97) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10112 : ∃ p : ℕ, p.Prime ∧ p < 10112 ∧ (Nat.sqrt (10112 + p)).Prime :=
  ⟨89, by norm_num, by norm_num, by rw [sqrt_eq (10112 + 89) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10113 : ∃ p : ℕ, p.Prime ∧ p < 10113 ∧ (Nat.sqrt (10113 + p)).Prime :=
  ⟨89, by norm_num, by norm_num, by rw [sqrt_eq (10113 + 89) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10114 : ∃ p : ℕ, p.Prime ∧ p < 10114 ∧ (Nat.sqrt (10114 + p)).Prime :=
  ⟨89, by norm_num, by norm_num, by rw [sqrt_eq (10114 + 89) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10115 : ∃ p : ℕ, p.Prime ∧ p < 10115 ∧ (Nat.sqrt (10115 + p)).Prime :=
  ⟨89, by norm_num, by norm_num, by rw [sqrt_eq (10115 + 89) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10116 : ∃ p : ℕ, p.Prime ∧ p < 10116 ∧ (Nat.sqrt (10116 + p)).Prime :=
  ⟨89, by norm_num, by norm_num, by rw [sqrt_eq (10116 + 89) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10117 : ∃ p : ℕ, p.Prime ∧ p < 10117 ∧ (Nat.sqrt (10117 + p)).Prime :=
  ⟨89, by norm_num, by norm_num, by rw [sqrt_eq (10117 + 89) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10118 : ∃ p : ℕ, p.Prime ∧ p < 10118 ∧ (Nat.sqrt (10118 + p)).Prime :=
  ⟨83, by norm_num, by norm_num, by rw [sqrt_eq (10118 + 83) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10119 : ∃ p : ℕ, p.Prime ∧ p < 10119 ∧ (Nat.sqrt (10119 + p)).Prime :=
  ⟨83, by norm_num, by norm_num, by rw [sqrt_eq (10119 + 83) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10120 : ∃ p : ℕ, p.Prime ∧ p < 10120 ∧ (Nat.sqrt (10120 + p)).Prime :=
  ⟨83, by norm_num, by norm_num, by rw [sqrt_eq (10120 + 83) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10121 : ∃ p : ℕ, p.Prime ∧ p < 10121 ∧ (Nat.sqrt (10121 + p)).Prime :=
  ⟨83, by norm_num, by norm_num, by rw [sqrt_eq (10121 + 83) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10122 : ∃ p : ℕ, p.Prime ∧ p < 10122 ∧ (Nat.sqrt (10122 + p)).Prime :=
  ⟨79, by norm_num, by norm_num, by rw [sqrt_eq (10122 + 79) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10123 : ∃ p : ℕ, p.Prime ∧ p < 10123 ∧ (Nat.sqrt (10123 + p)).Prime :=
  ⟨79, by norm_num, by norm_num, by rw [sqrt_eq (10123 + 79) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10124 : ∃ p : ℕ, p.Prime ∧ p < 10124 ∧ (Nat.sqrt (10124 + p)).Prime :=
  ⟨79, by norm_num, by norm_num, by rw [sqrt_eq (10124 + 79) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10125 : ∃ p : ℕ, p.Prime ∧ p < 10125 ∧ (Nat.sqrt (10125 + p)).Prime :=
  ⟨79, by norm_num, by norm_num, by rw [sqrt_eq (10125 + 79) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10126 : ∃ p : ℕ, p.Prime ∧ p < 10126 ∧ (Nat.sqrt (10126 + p)).Prime :=
  ⟨79, by norm_num, by norm_num, by rw [sqrt_eq (10126 + 79) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10127 : ∃ p : ℕ, p.Prime ∧ p < 10127 ∧ (Nat.sqrt (10127 + p)).Prime :=
  ⟨79, by norm_num, by norm_num, by rw [sqrt_eq (10127 + 79) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10128 : ∃ p : ℕ, p.Prime ∧ p < 10128 ∧ (Nat.sqrt (10128 + p)).Prime :=
  ⟨73, by norm_num, by norm_num, by rw [sqrt_eq (10128 + 73) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10129 : ∃ p : ℕ, p.Prime ∧ p < 10129 ∧ (Nat.sqrt (10129 + p)).Prime :=
  ⟨73, by norm_num, by norm_num, by rw [sqrt_eq (10129 + 73) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10130 : ∃ p : ℕ, p.Prime ∧ p < 10130 ∧ (Nat.sqrt (10130 + p)).Prime :=
  ⟨71, by norm_num, by norm_num, by rw [sqrt_eq (10130 + 71) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10131 : ∃ p : ℕ, p.Prime ∧ p < 10131 ∧ (Nat.sqrt (10131 + p)).Prime :=
  ⟨71, by norm_num, by norm_num, by rw [sqrt_eq (10131 + 71) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10132 : ∃ p : ℕ, p.Prime ∧ p < 10132 ∧ (Nat.sqrt (10132 + p)).Prime :=
  ⟨71, by norm_num, by norm_num, by rw [sqrt_eq (10132 + 71) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10133 : ∃ p : ℕ, p.Prime ∧ p < 10133 ∧ (Nat.sqrt (10133 + p)).Prime :=
  ⟨71, by norm_num, by norm_num, by rw [sqrt_eq (10133 + 71) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10134 : ∃ p : ℕ, p.Prime ∧ p < 10134 ∧ (Nat.sqrt (10134 + p)).Prime :=
  ⟨67, by norm_num, by norm_num, by rw [sqrt_eq (10134 + 67) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10135 : ∃ p : ℕ, p.Prime ∧ p < 10135 ∧ (Nat.sqrt (10135 + p)).Prime :=
  ⟨67, by norm_num, by norm_num, by rw [sqrt_eq (10135 + 67) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10136 : ∃ p : ℕ, p.Prime ∧ p < 10136 ∧ (Nat.sqrt (10136 + p)).Prime :=
  ⟨67, by norm_num, by norm_num, by rw [sqrt_eq (10136 + 67) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10137 : ∃ p : ℕ, p.Prime ∧ p < 10137 ∧ (Nat.sqrt (10137 + p)).Prime :=
  ⟨67, by norm_num, by norm_num, by rw [sqrt_eq (10137 + 67) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10138 : ∃ p : ℕ, p.Prime ∧ p < 10138 ∧ (Nat.sqrt (10138 + p)).Prime :=
  ⟨67, by norm_num, by norm_num, by rw [sqrt_eq (10138 + 67) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10139 : ∃ p : ℕ, p.Prime ∧ p < 10139 ∧ (Nat.sqrt (10139 + p)).Prime :=
  ⟨67, by norm_num, by norm_num, by rw [sqrt_eq (10139 + 67) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10140 : ∃ p : ℕ, p.Prime ∧ p < 10140 ∧ (Nat.sqrt (10140 + p)).Prime :=
  ⟨61, by norm_num, by norm_num, by rw [sqrt_eq (10140 + 61) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10141 : ∃ p : ℕ, p.Prime ∧ p < 10141 ∧ (Nat.sqrt (10141 + p)).Prime :=
  ⟨61, by norm_num, by norm_num, by rw [sqrt_eq (10141 + 61) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10142 : ∃ p : ℕ, p.Prime ∧ p < 10142 ∧ (Nat.sqrt (10142 + p)).Prime :=
  ⟨59, by norm_num, by norm_num, by rw [sqrt_eq (10142 + 59) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10143 : ∃ p : ℕ, p.Prime ∧ p < 10143 ∧ (Nat.sqrt (10143 + p)).Prime :=
  ⟨59, by norm_num, by norm_num, by rw [sqrt_eq (10143 + 59) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10144 : ∃ p : ℕ, p.Prime ∧ p < 10144 ∧ (Nat.sqrt (10144 + p)).Prime :=
  ⟨59, by norm_num, by norm_num, by rw [sqrt_eq (10144 + 59) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10145 : ∃ p : ℕ, p.Prime ∧ p < 10145 ∧ (Nat.sqrt (10145 + p)).Prime :=
  ⟨59, by norm_num, by norm_num, by rw [sqrt_eq (10145 + 59) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10146 : ∃ p : ℕ, p.Prime ∧ p < 10146 ∧ (Nat.sqrt (10146 + p)).Prime :=
  ⟨59, by norm_num, by norm_num, by rw [sqrt_eq (10146 + 59) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10147 : ∃ p : ℕ, p.Prime ∧ p < 10147 ∧ (Nat.sqrt (10147 + p)).Prime :=
  ⟨59, by norm_num, by norm_num, by rw [sqrt_eq (10147 + 59) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10148 : ∃ p : ℕ, p.Prime ∧ p < 10148 ∧ (Nat.sqrt (10148 + p)).Prime :=
  ⟨53, by norm_num, by norm_num, by rw [sqrt_eq (10148 + 53) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10149 : ∃ p : ℕ, p.Prime ∧ p < 10149 ∧ (Nat.sqrt (10149 + p)).Prime :=
  ⟨53, by norm_num, by norm_num, by rw [sqrt_eq (10149 + 53) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10150 : ∃ p : ℕ, p.Prime ∧ p < 10150 ∧ (Nat.sqrt (10150 + p)).Prime :=
  ⟨53, by norm_num, by norm_num, by rw [sqrt_eq (10150 + 53) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10151 : ∃ p : ℕ, p.Prime ∧ p < 10151 ∧ (Nat.sqrt (10151 + p)).Prime :=
  ⟨53, by norm_num, by norm_num, by rw [sqrt_eq (10151 + 53) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_10152 : ∃ p : ℕ, p.Prime ∧ p < 10152 ∧ (Nat.sqrt (10152 + p)).Prime :=
  ⟨53, by norm_num, by norm_num, by rw [sqrt_eq (10152 + 53) 101 (by norm_num) (by norm_num)]; norm_num⟩
private theorem exists_block_10003_10022 (n : ℕ) (hlo : 10003 ≤ n) (hhi : n ≤ 10022) :
    ∃ p : ℕ, p.Prime ∧ p < n ∧ (Nat.sqrt (n + p)).Prime := by
  interval_cases n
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
  · exact exists_10022
private theorem exists_block_10023_10042 (n : ℕ) (hlo : 10023 ≤ n) (hhi : n ≤ 10042) :
    ∃ p : ℕ, p.Prime ∧ p < n ∧ (Nat.sqrt (n + p)).Prime := by
  interval_cases n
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
  · exact exists_10042
private theorem exists_block_10043_10062 (n : ℕ) (hlo : 10043 ≤ n) (hhi : n ≤ 10062) :
    ∃ p : ℕ, p.Prime ∧ p < n ∧ (Nat.sqrt (n + p)).Prime := by
  interval_cases n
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
  · exact exists_10062
private theorem exists_block_10063_10082 (n : ℕ) (hlo : 10063 ≤ n) (hhi : n ≤ 10082) :
    ∃ p : ℕ, p.Prime ∧ p < n ∧ (Nat.sqrt (n + p)).Prime := by
  interval_cases n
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
  · exact exists_10082
private theorem exists_block_10083_10102 (n : ℕ) (hlo : 10083 ≤ n) (hhi : n ≤ 10102) :
    ∃ p : ℕ, p.Prime ∧ p < n ∧ (Nat.sqrt (n + p)).Prime := by
  interval_cases n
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
  · exact exists_10102
private theorem exists_block_10103_10122 (n : ℕ) (hlo : 10103 ≤ n) (hhi : n ≤ 10122) :
    ∃ p : ℕ, p.Prime ∧ p < n ∧ (Nat.sqrt (n + p)).Prime := by
  interval_cases n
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
  · exact exists_10122
private theorem exists_block_10123_10142 (n : ℕ) (hlo : 10123 ≤ n) (hhi : n ≤ 10142) :
    ∃ p : ℕ, p.Prime ∧ p < n ∧ (Nat.sqrt (n + p)).Prime := by
  interval_cases n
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
  · exact exists_10142
private theorem exists_block_10143_10152 (n : ℕ) (hlo : 10143 ≤ n) (hhi : n ≤ 10152) :
    ∃ p : ℕ, p.Prime ∧ p < n ∧ (Nat.sqrt (n + p)).Prime := by
  interval_cases n
  · exact exists_10143
  · exact exists_10144
  · exact exists_10145
  · exact exists_10146
  · exact exists_10147
  · exact exists_10148
  · exact exists_10149
  · exact exists_10150
  · exact exists_10151
  · exact exists_10152

private theorem exists_of_range (n : ℕ) (hn : 10002 < n) (hN : n ≤ 10152) :
    ∃ p : ℕ, p.Prime ∧ p < n ∧ (Nat.sqrt (n + p)).Prime := by
  rcases Nat.lt_or_ge n 10023 with h10023 | h10023
  · exact exists_block_10003_10022 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h10023)
  rcases Nat.lt_or_ge n 10043 with h10043 | h10043
  · exact exists_block_10023_10042 n h10023 (Nat.lt_succ_iff.mp h10043)
  rcases Nat.lt_or_ge n 10063 with h10063 | h10063
  · exact exists_block_10043_10062 n h10043 (Nat.lt_succ_iff.mp h10063)
  rcases Nat.lt_or_ge n 10083 with h10083 | h10083
  · exact exists_block_10063_10082 n h10063 (Nat.lt_succ_iff.mp h10083)
  rcases Nat.lt_or_ge n 10103 with h10103 | h10103
  · exact exists_block_10083_10102 n h10083 (Nat.lt_succ_iff.mp h10103)
  rcases Nat.lt_or_ge n 10123 with h10123 | h10123
  · exact exists_block_10103_10122 n h10103 (Nat.lt_succ_iff.mp h10123)
  rcases Nat.lt_or_ge n 10143 with h10143 | h10143
  · exact exists_block_10123_10142 n h10123 (Nat.lt_succ_iff.mp h10143)
  exact exists_block_10143_10152 n h10143 hN

def H1 : Prop :=
  ∀ n : ℕ, 10002 < n → n ≤ 10152 → ∃ p : ℕ, p.Prime ∧ p < n ∧ (Nat.sqrt (n + p)).Prime

def H2 : Prop :=
  ∀ n : ℕ, 2 < n → 10152 < n → ∃ p : ℕ, p.Prime ∧ p < n ∧ (Nat.sqrt (n + p)).Prime

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_OeisA237720_conjecture_3_R1_H2_R1.H2 := by
  intro h1 h2 n c0 hn
  rcases Nat.lt_or_ge 10152 n with h | h
  · exact h2 n c0 h
  · exact h1 n hn h

end OMA.R_OeisA237720_conjecture_3_R1_H2_R1_H2_R1
