import OMAReductions.R_OeisA135508_conjecture_R2_H1_R2
import Mathlib

/-
  Every q with 1000001 ≤ q ≤ 1000150: if q is prime there is a prime r ≤ q^3 with q ∣ r + 2 and gcd(15, r - 2) > 1.
  The leftover is every q > 1000150.
-/

namespace OMA.R_OeisA135508_conjecture_R2_H1_R2_H2_R1

private theorem exists_1000001 (hp : Nat.Prime 1000001) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000001^3 ∧ 1000001 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000002 (hp : Nat.Prime 1000002) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000002^3 ∧ 1000002 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000003 (hp : Nat.Prime 1000003) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000003^3 ∧ 1000003 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  ⟨55000163, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000004 (hp : Nat.Prime 1000004) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000004^3 ∧ 1000004 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000005 (hp : Nat.Prime 1000005) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000005^3 ∧ 1000005 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000006 (hp : Nat.Prime 1000006) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000006^3 ∧ 1000006 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000007 (hp : Nat.Prime 1000007) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000007^3 ∧ 1000007 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000008 (hp : Nat.Prime 1000008) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000008^3 ∧ 1000008 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000009 (hp : Nat.Prime 1000009) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000009^3 ∧ 1000009 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000010 (hp : Nat.Prime 1000010) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000010^3 ∧ 1000010 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000011 (hp : Nat.Prime 1000011) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000011^3 ∧ 1000011 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000012 (hp : Nat.Prime 1000012) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000012^3 ∧ 1000012 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000013 (hp : Nat.Prime 1000013) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000013^3 ∧ 1000013 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000014 (hp : Nat.Prime 1000014) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000014^3 ∧ 1000014 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000015 (hp : Nat.Prime 1000015) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000015^3 ∧ 1000015 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000016 (hp : Nat.Prime 1000016) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000016^3 ∧ 1000016 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000017 (hp : Nat.Prime 1000017) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000017^3 ∧ 1000017 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000018 (hp : Nat.Prime 1000018) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000018^3 ∧ 1000018 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000019 (hp : Nat.Prime 1000019) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000019^3 ∧ 1000019 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000020 (hp : Nat.Prime 1000020) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000020^3 ∧ 1000020 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000021 (hp : Nat.Prime 1000021) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000021^3 ∧ 1000021 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000022 (hp : Nat.Prime 1000022) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000022^3 ∧ 1000022 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000023 (hp : Nat.Prime 1000023) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000023^3 ∧ 1000023 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000024 (hp : Nat.Prime 1000024) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000024^3 ∧ 1000024 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000025 (hp : Nat.Prime 1000025) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000025^3 ∧ 1000025 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000026 (hp : Nat.Prime 1000026) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000026^3 ∧ 1000026 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000027 (hp : Nat.Prime 1000027) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000027^3 ∧ 1000027 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000028 (hp : Nat.Prime 1000028) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000028^3 ∧ 1000028 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000029 (hp : Nat.Prime 1000029) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000029^3 ∧ 1000029 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000030 (hp : Nat.Prime 1000030) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000030^3 ∧ 1000030 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000031 (hp : Nat.Prime 1000031) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000031^3 ∧ 1000031 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000032 (hp : Nat.Prime 1000032) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000032^3 ∧ 1000032 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000033 (hp : Nat.Prime 1000033) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000033^3 ∧ 1000033 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  ⟨25000823, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000034 (hp : Nat.Prime 1000034) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000034^3 ∧ 1000034 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000035 (hp : Nat.Prime 1000035) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000035^3 ∧ 1000035 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000036 (hp : Nat.Prime 1000036) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000036^3 ∧ 1000036 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000037 (hp : Nat.Prime 1000037) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000037^3 ∧ 1000037 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  ⟨57002107, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000038 (hp : Nat.Prime 1000038) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000038^3 ∧ 1000038 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000039 (hp : Nat.Prime 1000039) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000039^3 ∧ 1000039 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  ⟨1000037, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000040 (hp : Nat.Prime 1000040) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000040^3 ∧ 1000040 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000041 (hp : Nat.Prime 1000041) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000041^3 ∧ 1000041 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000042 (hp : Nat.Prime 1000042) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000042^3 ∧ 1000042 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000043 (hp : Nat.Prime 1000043) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000043^3 ∧ 1000043 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000044 (hp : Nat.Prime 1000044) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000044^3 ∧ 1000044 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000045 (hp : Nat.Prime 1000045) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000045^3 ∧ 1000045 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000046 (hp : Nat.Prime 1000046) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000046^3 ∧ 1000046 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000047 (hp : Nat.Prime 1000047) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000047^3 ∧ 1000047 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000048 (hp : Nat.Prime 1000048) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000048^3 ∧ 1000048 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000049 (hp : Nat.Prime 1000049) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000049^3 ∧ 1000049 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000050 (hp : Nat.Prime 1000050) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000050^3 ∧ 1000050 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000051 (hp : Nat.Prime 1000051) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000051^3 ∧ 1000051 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000052 (hp : Nat.Prime 1000052) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000052^3 ∧ 1000052 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000053 (hp : Nat.Prime 1000053) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000053^3 ∧ 1000053 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000054 (hp : Nat.Prime 1000054) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000054^3 ∧ 1000054 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000055 (hp : Nat.Prime 1000055) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000055^3 ∧ 1000055 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000056 (hp : Nat.Prime 1000056) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000056^3 ∧ 1000056 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000057 (hp : Nat.Prime 1000057) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000057^3 ∧ 1000057 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000058 (hp : Nat.Prime 1000058) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000058^3 ∧ 1000058 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000059 (hp : Nat.Prime 1000059) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000059^3 ∧ 1000059 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000060 (hp : Nat.Prime 1000060) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000060^3 ∧ 1000060 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000061 (hp : Nat.Prime 1000061) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000061^3 ∧ 1000061 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000062 (hp : Nat.Prime 1000062) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000062^3 ∧ 1000062 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000063 (hp : Nat.Prime 1000063) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000063^3 ∧ 1000063 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000064 (hp : Nat.Prime 1000064) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000064^3 ∧ 1000064 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000065 (hp : Nat.Prime 1000065) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000065^3 ∧ 1000065 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000066 (hp : Nat.Prime 1000066) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000066^3 ∧ 1000066 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000067 (hp : Nat.Prime 1000067) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000067^3 ∧ 1000067 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000068 (hp : Nat.Prime 1000068) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000068^3 ∧ 1000068 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000069 (hp : Nat.Prime 1000069) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000069^3 ∧ 1000069 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000070 (hp : Nat.Prime 1000070) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000070^3 ∧ 1000070 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000071 (hp : Nat.Prime 1000071) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000071^3 ∧ 1000071 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000072 (hp : Nat.Prime 1000072) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000072^3 ∧ 1000072 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000073 (hp : Nat.Prime 1000073) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000073^3 ∧ 1000073 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000074 (hp : Nat.Prime 1000074) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000074^3 ∧ 1000074 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000075 (hp : Nat.Prime 1000075) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000075^3 ∧ 1000075 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000076 (hp : Nat.Prime 1000076) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000076^3 ∧ 1000076 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000077 (hp : Nat.Prime 1000077) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000077^3 ∧ 1000077 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000078 (hp : Nat.Prime 1000078) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000078^3 ∧ 1000078 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000079 (hp : Nat.Prime 1000079) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000079^3 ∧ 1000079 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000080 (hp : Nat.Prime 1000080) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000080^3 ∧ 1000080 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000081 (hp : Nat.Prime 1000081) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000081^3 ∧ 1000081 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  ⟨79006397, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000082 (hp : Nat.Prime 1000082) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000082^3 ∧ 1000082 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000083 (hp : Nat.Prime 1000083) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000083^3 ∧ 1000083 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000084 (hp : Nat.Prime 1000084) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000084^3 ∧ 1000084 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000085 (hp : Nat.Prime 1000085) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000085^3 ∧ 1000085 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000086 (hp : Nat.Prime 1000086) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000086^3 ∧ 1000086 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000087 (hp : Nat.Prime 1000087) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000087^3 ∧ 1000087 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000088 (hp : Nat.Prime 1000088) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000088^3 ∧ 1000088 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000089 (hp : Nat.Prime 1000089) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000089^3 ∧ 1000089 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000090 (hp : Nat.Prime 1000090) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000090^3 ∧ 1000090 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000091 (hp : Nat.Prime 1000091) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000091^3 ∧ 1000091 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000092 (hp : Nat.Prime 1000092) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000092^3 ∧ 1000092 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000093 (hp : Nat.Prime 1000093) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000093^3 ∧ 1000093 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000094 (hp : Nat.Prime 1000094) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000094^3 ∧ 1000094 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000095 (hp : Nat.Prime 1000095) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000095^3 ∧ 1000095 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000096 (hp : Nat.Prime 1000096) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000096^3 ∧ 1000096 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000097 (hp : Nat.Prime 1000097) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000097^3 ∧ 1000097 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000098 (hp : Nat.Prime 1000098) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000098^3 ∧ 1000098 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000099 (hp : Nat.Prime 1000099) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000099^3 ∧ 1000099 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  ⟨21002077, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000100 (hp : Nat.Prime 1000100) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000100^3 ∧ 1000100 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000101 (hp : Nat.Prime 1000101) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000101^3 ∧ 1000101 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000102 (hp : Nat.Prime 1000102) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000102^3 ∧ 1000102 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000103 (hp : Nat.Prime 1000103) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000103^3 ∧ 1000103 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000104 (hp : Nat.Prime 1000104) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000104^3 ∧ 1000104 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000105 (hp : Nat.Prime 1000105) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000105^3 ∧ 1000105 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000106 (hp : Nat.Prime 1000106) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000106^3 ∧ 1000106 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000107 (hp : Nat.Prime 1000107) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000107^3 ∧ 1000107 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000108 (hp : Nat.Prime 1000108) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000108^3 ∧ 1000108 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000109 (hp : Nat.Prime 1000109) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000109^3 ∧ 1000109 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000110 (hp : Nat.Prime 1000110) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000110^3 ∧ 1000110 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000111 (hp : Nat.Prime 1000111) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000111^3 ∧ 1000111 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000112 (hp : Nat.Prime 1000112) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000112^3 ∧ 1000112 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000113 (hp : Nat.Prime 1000113) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000113^3 ∧ 1000113 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000114 (hp : Nat.Prime 1000114) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000114^3 ∧ 1000114 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000115 (hp : Nat.Prime 1000115) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000115^3 ∧ 1000115 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000116 (hp : Nat.Prime 1000116) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000116^3 ∧ 1000116 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000117 (hp : Nat.Prime 1000117) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000117^3 ∧ 1000117 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  ⟨37004327, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000118 (hp : Nat.Prime 1000118) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000118^3 ∧ 1000118 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000119 (hp : Nat.Prime 1000119) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000119^3 ∧ 1000119 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000120 (hp : Nat.Prime 1000120) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000120^3 ∧ 1000120 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000121 (hp : Nat.Prime 1000121) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000121^3 ∧ 1000121 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  ⟨23002781, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000122 (hp : Nat.Prime 1000122) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000122^3 ∧ 1000122 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000123 (hp : Nat.Prime 1000123) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000123^3 ∧ 1000123 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000124 (hp : Nat.Prime 1000124) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000124^3 ∧ 1000124 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000125 (hp : Nat.Prime 1000125) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000125^3 ∧ 1000125 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000126 (hp : Nat.Prime 1000126) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000126^3 ∧ 1000126 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000127 (hp : Nat.Prime 1000127) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000127^3 ∧ 1000127 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000128 (hp : Nat.Prime 1000128) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000128^3 ∧ 1000128 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000129 (hp : Nat.Prime 1000129) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000129^3 ∧ 1000129 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000130 (hp : Nat.Prime 1000130) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000130^3 ∧ 1000130 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000131 (hp : Nat.Prime 1000131) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000131^3 ∧ 1000131 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000132 (hp : Nat.Prime 1000132) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000132^3 ∧ 1000132 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000133 (hp : Nat.Prime 1000133) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000133^3 ∧ 1000133 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  ⟨17002259, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000134 (hp : Nat.Prime 1000134) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000134^3 ∧ 1000134 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000135 (hp : Nat.Prime 1000135) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000135^3 ∧ 1000135 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000136 (hp : Nat.Prime 1000136) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000136^3 ∧ 1000136 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000137 (hp : Nat.Prime 1000137) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000137^3 ∧ 1000137 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000138 (hp : Nat.Prime 1000138) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000138^3 ∧ 1000138 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000139 (hp : Nat.Prime 1000139) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000139^3 ∧ 1000139 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000140 (hp : Nat.Prime 1000140) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000140^3 ∧ 1000140 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000141 (hp : Nat.Prime 1000141) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000141^3 ∧ 1000141 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000142 (hp : Nat.Prime 1000142) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000142^3 ∧ 1000142 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000143 (hp : Nat.Prime 1000143) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000143^3 ∧ 1000143 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000144 (hp : Nat.Prime 1000144) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000144^3 ∧ 1000144 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000145 (hp : Nat.Prime 1000145) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000145^3 ∧ 1000145 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000146 (hp : Nat.Prime 1000146) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000146^3 ∧ 1000146 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000147 (hp : Nat.Prime 1000147) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000147^3 ∧ 1000147 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000148 (hp : Nat.Prime 1000148) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000148^3 ∧ 1000148 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000149 (hp : Nat.Prime 1000149) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000149^3 ∧ 1000149 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_1000150 (hp : Nat.Prime 1000150) : ∃ r : ℕ, r.Prime ∧ r ≤ 1000150^3 ∧ 1000150 ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) :=
  absurd hp (by norm_num)
private theorem exists_block_1000001_1000020 (q : ℕ) (hlo : 1000001 ≤ q) (hhi : q ≤ 1000020) (hp : q.Prime) :
    ∃ r : ℕ, r.Prime ∧ r ≤ q^3 ∧ q ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) := by
  interval_cases q
  · exact exists_1000001 hp
  · exact exists_1000002 hp
  · exact exists_1000003 hp
  · exact exists_1000004 hp
  · exact exists_1000005 hp
  · exact exists_1000006 hp
  · exact exists_1000007 hp
  · exact exists_1000008 hp
  · exact exists_1000009 hp
  · exact exists_1000010 hp
  · exact exists_1000011 hp
  · exact exists_1000012 hp
  · exact exists_1000013 hp
  · exact exists_1000014 hp
  · exact exists_1000015 hp
  · exact exists_1000016 hp
  · exact exists_1000017 hp
  · exact exists_1000018 hp
  · exact exists_1000019 hp
  · exact exists_1000020 hp
private theorem exists_block_1000021_1000040 (q : ℕ) (hlo : 1000021 ≤ q) (hhi : q ≤ 1000040) (hp : q.Prime) :
    ∃ r : ℕ, r.Prime ∧ r ≤ q^3 ∧ q ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) := by
  interval_cases q
  · exact exists_1000021 hp
  · exact exists_1000022 hp
  · exact exists_1000023 hp
  · exact exists_1000024 hp
  · exact exists_1000025 hp
  · exact exists_1000026 hp
  · exact exists_1000027 hp
  · exact exists_1000028 hp
  · exact exists_1000029 hp
  · exact exists_1000030 hp
  · exact exists_1000031 hp
  · exact exists_1000032 hp
  · exact exists_1000033 hp
  · exact exists_1000034 hp
  · exact exists_1000035 hp
  · exact exists_1000036 hp
  · exact exists_1000037 hp
  · exact exists_1000038 hp
  · exact exists_1000039 hp
  · exact exists_1000040 hp
private theorem exists_block_1000041_1000060 (q : ℕ) (hlo : 1000041 ≤ q) (hhi : q ≤ 1000060) (hp : q.Prime) :
    ∃ r : ℕ, r.Prime ∧ r ≤ q^3 ∧ q ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) := by
  interval_cases q
  · exact exists_1000041 hp
  · exact exists_1000042 hp
  · exact exists_1000043 hp
  · exact exists_1000044 hp
  · exact exists_1000045 hp
  · exact exists_1000046 hp
  · exact exists_1000047 hp
  · exact exists_1000048 hp
  · exact exists_1000049 hp
  · exact exists_1000050 hp
  · exact exists_1000051 hp
  · exact exists_1000052 hp
  · exact exists_1000053 hp
  · exact exists_1000054 hp
  · exact exists_1000055 hp
  · exact exists_1000056 hp
  · exact exists_1000057 hp
  · exact exists_1000058 hp
  · exact exists_1000059 hp
  · exact exists_1000060 hp
private theorem exists_block_1000061_1000080 (q : ℕ) (hlo : 1000061 ≤ q) (hhi : q ≤ 1000080) (hp : q.Prime) :
    ∃ r : ℕ, r.Prime ∧ r ≤ q^3 ∧ q ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) := by
  interval_cases q
  · exact exists_1000061 hp
  · exact exists_1000062 hp
  · exact exists_1000063 hp
  · exact exists_1000064 hp
  · exact exists_1000065 hp
  · exact exists_1000066 hp
  · exact exists_1000067 hp
  · exact exists_1000068 hp
  · exact exists_1000069 hp
  · exact exists_1000070 hp
  · exact exists_1000071 hp
  · exact exists_1000072 hp
  · exact exists_1000073 hp
  · exact exists_1000074 hp
  · exact exists_1000075 hp
  · exact exists_1000076 hp
  · exact exists_1000077 hp
  · exact exists_1000078 hp
  · exact exists_1000079 hp
  · exact exists_1000080 hp
private theorem exists_block_1000081_1000100 (q : ℕ) (hlo : 1000081 ≤ q) (hhi : q ≤ 1000100) (hp : q.Prime) :
    ∃ r : ℕ, r.Prime ∧ r ≤ q^3 ∧ q ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) := by
  interval_cases q
  · exact exists_1000081 hp
  · exact exists_1000082 hp
  · exact exists_1000083 hp
  · exact exists_1000084 hp
  · exact exists_1000085 hp
  · exact exists_1000086 hp
  · exact exists_1000087 hp
  · exact exists_1000088 hp
  · exact exists_1000089 hp
  · exact exists_1000090 hp
  · exact exists_1000091 hp
  · exact exists_1000092 hp
  · exact exists_1000093 hp
  · exact exists_1000094 hp
  · exact exists_1000095 hp
  · exact exists_1000096 hp
  · exact exists_1000097 hp
  · exact exists_1000098 hp
  · exact exists_1000099 hp
  · exact exists_1000100 hp
private theorem exists_block_1000101_1000120 (q : ℕ) (hlo : 1000101 ≤ q) (hhi : q ≤ 1000120) (hp : q.Prime) :
    ∃ r : ℕ, r.Prime ∧ r ≤ q^3 ∧ q ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) := by
  interval_cases q
  · exact exists_1000101 hp
  · exact exists_1000102 hp
  · exact exists_1000103 hp
  · exact exists_1000104 hp
  · exact exists_1000105 hp
  · exact exists_1000106 hp
  · exact exists_1000107 hp
  · exact exists_1000108 hp
  · exact exists_1000109 hp
  · exact exists_1000110 hp
  · exact exists_1000111 hp
  · exact exists_1000112 hp
  · exact exists_1000113 hp
  · exact exists_1000114 hp
  · exact exists_1000115 hp
  · exact exists_1000116 hp
  · exact exists_1000117 hp
  · exact exists_1000118 hp
  · exact exists_1000119 hp
  · exact exists_1000120 hp
private theorem exists_block_1000121_1000140 (q : ℕ) (hlo : 1000121 ≤ q) (hhi : q ≤ 1000140) (hp : q.Prime) :
    ∃ r : ℕ, r.Prime ∧ r ≤ q^3 ∧ q ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) := by
  interval_cases q
  · exact exists_1000121 hp
  · exact exists_1000122 hp
  · exact exists_1000123 hp
  · exact exists_1000124 hp
  · exact exists_1000125 hp
  · exact exists_1000126 hp
  · exact exists_1000127 hp
  · exact exists_1000128 hp
  · exact exists_1000129 hp
  · exact exists_1000130 hp
  · exact exists_1000131 hp
  · exact exists_1000132 hp
  · exact exists_1000133 hp
  · exact exists_1000134 hp
  · exact exists_1000135 hp
  · exact exists_1000136 hp
  · exact exists_1000137 hp
  · exact exists_1000138 hp
  · exact exists_1000139 hp
  · exact exists_1000140 hp
private theorem exists_block_1000141_1000150 (q : ℕ) (hlo : 1000141 ≤ q) (hhi : q ≤ 1000150) (hp : q.Prime) :
    ∃ r : ℕ, r.Prime ∧ r ≤ q^3 ∧ q ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) := by
  interval_cases q
  · exact exists_1000141 hp
  · exact exists_1000142 hp
  · exact exists_1000143 hp
  · exact exists_1000144 hp
  · exact exists_1000145 hp
  · exact exists_1000146 hp
  · exact exists_1000147 hp
  · exact exists_1000148 hp
  · exact exists_1000149 hp
  · exact exists_1000150 hp

private theorem exists_of_range (q : ℕ) (hn : 1000000 < q) (hN : q ≤ 1000150) (hp : q.Prime) :
    ∃ r : ℕ, r.Prime ∧ r ≤ q^3 ∧ q ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2) := by
  rcases Nat.lt_or_ge q 1000021 with h1000021 | h1000021
  · exact exists_block_1000001_1000020 q (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h1000021) hp
  rcases Nat.lt_or_ge q 1000041 with h1000041 | h1000041
  · exact exists_block_1000021_1000040 q h1000021 (Nat.lt_succ_iff.mp h1000041) hp
  rcases Nat.lt_or_ge q 1000061 with h1000061 | h1000061
  · exact exists_block_1000041_1000060 q h1000041 (Nat.lt_succ_iff.mp h1000061) hp
  rcases Nat.lt_or_ge q 1000081 with h1000081 | h1000081
  · exact exists_block_1000061_1000080 q h1000061 (Nat.lt_succ_iff.mp h1000081) hp
  rcases Nat.lt_or_ge q 1000101 with h1000101 | h1000101
  · exact exists_block_1000081_1000100 q h1000081 (Nat.lt_succ_iff.mp h1000101) hp
  rcases Nat.lt_or_ge q 1000121 with h1000121 | h1000121
  · exact exists_block_1000101_1000120 q h1000101 (Nat.lt_succ_iff.mp h1000121) hp
  rcases Nat.lt_or_ge q 1000141 with h1000141 | h1000141
  · exact exists_block_1000121_1000140 q h1000121 (Nat.lt_succ_iff.mp h1000141) hp
  exact exists_block_1000141_1000150 q h1000141 hN hp

def H1 : Prop :=
  ∀ q : ℕ, 1000000 < q → q ≤ 1000150 → q.Prime → ∃ r : ℕ, r.Prime ∧ r ≤ q^3 ∧ q ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2)

def H2 : Prop :=
  ∀ q : ℕ, 1000150 < q → q.Prime → ∃ r : ℕ, r.Prime ∧ r ≤ q^3 ∧ q ∣ r + 2 ∧ ¬ Nat.Coprime 15 (r - 2)

theorem H1_holds : H1 := by
  intro q hn hN hp
  exact exists_of_range q hn hN hp

theorem main : H1 → H2 → OMA.R_OeisA135508_conjecture_R2_H1_R2.H2 := by
  intro h1 h2 q hp hl
  rcases Nat.lt_or_ge 1000150 q with h | h
  · exact h2 q h hp
  · exact h1 q hl h hp

end OMA.R_OeisA135508_conjecture_R2_H1_R2_H2_R1
