import OMAReductions.R_oeis_a185091_R2_H1_R1
import Mathlib

/-
  Every N with 40001 ≤ N ≤ 40150: if N is odd and 3 ∤ N, N = p + 2q with p, q prime.
  The leftover is every N > 40150.
-/

namespace OMA.R_oeis_a185091_R2_H1_R1_H4_R1

private theorem exists_40001 (ho : Odd 40001) (h3 : ¬ 3 ∣ 40001) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40001 = p + 2 * q :=
  ⟨39979, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40002 (ho : Odd 40002) (h3 : ¬ 3 ∣ 40002) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40002 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_40003 (ho : Odd 40003) (h3 : ¬ 3 ∣ 40003) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40003 = p + 2 * q :=
  ⟨39989, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40004 (ho : Odd 40004) (h3 : ¬ 3 ∣ 40004) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40004 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_40005 (ho : Odd 40005) (h3 : ¬ 3 ∣ 40005) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40005 = p + 2 * q :=
  absurd h3 (by decide)
private theorem exists_40006 (ho : Odd 40006) (h3 : ¬ 3 ∣ 40006) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40006 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_40007 (ho : Odd 40007) (h3 : ¬ 3 ∣ 40007) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40007 = p + 2 * q :=
  ⟨39901, 53, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40008 (ho : Odd 40008) (h3 : ¬ 3 ∣ 40008) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40008 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_40009 (ho : Odd 40009) (h3 : ¬ 3 ∣ 40009) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40009 = p + 2 * q :=
  ⟨39983, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40010 (ho : Odd 40010) (h3 : ¬ 3 ∣ 40010) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40010 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_40011 (ho : Odd 40011) (h3 : ¬ 3 ∣ 40011) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40011 = p + 2 * q :=
  absurd h3 (by decide)
private theorem exists_40012 (ho : Odd 40012) (h3 : ¬ 3 ∣ 40012) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40012 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_40013 (ho : Odd 40013) (h3 : ¬ 3 ∣ 40013) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40013 = p + 2 * q :=
  ⟨40009, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40014 (ho : Odd 40014) (h3 : ¬ 3 ∣ 40014) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40014 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_40015 (ho : Odd 40015) (h3 : ¬ 3 ∣ 40015) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40015 = p + 2 * q :=
  ⟨40009, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40016 (ho : Odd 40016) (h3 : ¬ 3 ∣ 40016) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40016 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_40017 (ho : Odd 40017) (h3 : ¬ 3 ∣ 40017) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40017 = p + 2 * q :=
  absurd h3 (by decide)
private theorem exists_40018 (ho : Odd 40018) (h3 : ¬ 3 ∣ 40018) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40018 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_40019 (ho : Odd 40019) (h3 : ¬ 3 ∣ 40019) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40019 = p + 2 * q :=
  ⟨40013, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40020 (ho : Odd 40020) (h3 : ¬ 3 ∣ 40020) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40020 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_40021 (ho : Odd 40021) (h3 : ¬ 3 ∣ 40021) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40021 = p + 2 * q :=
  ⟨39983, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40022 (ho : Odd 40022) (h3 : ¬ 3 ∣ 40022) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40022 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_40023 (ho : Odd 40023) (h3 : ¬ 3 ∣ 40023) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40023 = p + 2 * q :=
  absurd h3 (by decide)
private theorem exists_40024 (ho : Odd 40024) (h3 : ¬ 3 ∣ 40024) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40024 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_40025 (ho : Odd 40025) (h3 : ¬ 3 ∣ 40025) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40025 = p + 2 * q :=
  ⟨39979, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40026 (ho : Odd 40026) (h3 : ¬ 3 ∣ 40026) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40026 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_40027 (ho : Odd 40027) (h3 : ¬ 3 ∣ 40027) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40027 = p + 2 * q :=
  ⟨40013, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40028 (ho : Odd 40028) (h3 : ¬ 3 ∣ 40028) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40028 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_40029 (ho : Odd 40029) (h3 : ¬ 3 ∣ 40029) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40029 = p + 2 * q :=
  absurd h3 (by decide)
private theorem exists_40030 (ho : Odd 40030) (h3 : ¬ 3 ∣ 40030) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40030 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_40031 (ho : Odd 40031) (h3 : ¬ 3 ∣ 40031) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40031 = p + 2 * q :=
  ⟨40009, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40032 (ho : Odd 40032) (h3 : ¬ 3 ∣ 40032) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40032 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_40033 (ho : Odd 40033) (h3 : ¬ 3 ∣ 40033) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40033 = p + 2 * q :=
  ⟨39971, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40034 (ho : Odd 40034) (h3 : ¬ 3 ∣ 40034) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40034 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_40035 (ho : Odd 40035) (h3 : ¬ 3 ∣ 40035) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40035 = p + 2 * q :=
  absurd h3 (by decide)
private theorem exists_40036 (ho : Odd 40036) (h3 : ¬ 3 ∣ 40036) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40036 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_40037 (ho : Odd 40037) (h3 : ¬ 3 ∣ 40037) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40037 = p + 2 * q :=
  ⟨40031, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40038 (ho : Odd 40038) (h3 : ¬ 3 ∣ 40038) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40038 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_40039 (ho : Odd 40039) (h3 : ¬ 3 ∣ 40039) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40039 = p + 2 * q :=
  ⟨40013, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40040 (ho : Odd 40040) (h3 : ¬ 3 ∣ 40040) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40040 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_40041 (ho : Odd 40041) (h3 : ¬ 3 ∣ 40041) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40041 = p + 2 * q :=
  absurd h3 (by decide)
private theorem exists_40042 (ho : Odd 40042) (h3 : ¬ 3 ∣ 40042) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40042 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_40043 (ho : Odd 40043) (h3 : ¬ 3 ∣ 40043) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40043 = p + 2 * q :=
  ⟨40039, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40044 (ho : Odd 40044) (h3 : ¬ 3 ∣ 40044) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40044 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_40045 (ho : Odd 40045) (h3 : ¬ 3 ∣ 40045) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40045 = p + 2 * q :=
  ⟨40039, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40046 (ho : Odd 40046) (h3 : ¬ 3 ∣ 40046) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40046 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_40047 (ho : Odd 40047) (h3 : ¬ 3 ∣ 40047) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40047 = p + 2 * q :=
  absurd h3 (by decide)
private theorem exists_40048 (ho : Odd 40048) (h3 : ¬ 3 ∣ 40048) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40048 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_40049 (ho : Odd 40049) (h3 : ¬ 3 ∣ 40049) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40049 = p + 2 * q :=
  ⟨40039, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40050 (ho : Odd 40050) (h3 : ¬ 3 ∣ 40050) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40050 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_40051 (ho : Odd 40051) (h3 : ¬ 3 ∣ 40051) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40051 = p + 2 * q :=
  ⟨40037, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40052 (ho : Odd 40052) (h3 : ¬ 3 ∣ 40052) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40052 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_40053 (ho : Odd 40053) (h3 : ¬ 3 ∣ 40053) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40053 = p + 2 * q :=
  absurd h3 (by decide)
private theorem exists_40054 (ho : Odd 40054) (h3 : ¬ 3 ∣ 40054) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40054 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_40055 (ho : Odd 40055) (h3 : ¬ 3 ∣ 40055) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40055 = p + 2 * q :=
  ⟨40009, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40056 (ho : Odd 40056) (h3 : ¬ 3 ∣ 40056) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40056 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_40057 (ho : Odd 40057) (h3 : ¬ 3 ∣ 40057) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40057 = p + 2 * q :=
  ⟨40031, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40058 (ho : Odd 40058) (h3 : ¬ 3 ∣ 40058) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40058 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_40059 (ho : Odd 40059) (h3 : ¬ 3 ∣ 40059) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40059 = p + 2 * q :=
  absurd h3 (by decide)
private theorem exists_40060 (ho : Odd 40060) (h3 : ¬ 3 ∣ 40060) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40060 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_40061 (ho : Odd 40061) (h3 : ¬ 3 ∣ 40061) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40061 = p + 2 * q :=
  ⟨40039, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40062 (ho : Odd 40062) (h3 : ¬ 3 ∣ 40062) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40062 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_40063 (ho : Odd 40063) (h3 : ¬ 3 ∣ 40063) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40063 = p + 2 * q :=
  ⟨40037, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40064 (ho : Odd 40064) (h3 : ¬ 3 ∣ 40064) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40064 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_40065 (ho : Odd 40065) (h3 : ¬ 3 ∣ 40065) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40065 = p + 2 * q :=
  absurd h3 (by decide)
private theorem exists_40066 (ho : Odd 40066) (h3 : ¬ 3 ∣ 40066) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40066 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_40067 (ho : Odd 40067) (h3 : ¬ 3 ∣ 40067) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40067 = p + 2 * q :=
  ⟨40063, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40068 (ho : Odd 40068) (h3 : ¬ 3 ∣ 40068) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40068 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_40069 (ho : Odd 40069) (h3 : ¬ 3 ∣ 40069) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40069 = p + 2 * q :=
  ⟨40063, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40070 (ho : Odd 40070) (h3 : ¬ 3 ∣ 40070) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40070 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_40071 (ho : Odd 40071) (h3 : ¬ 3 ∣ 40071) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40071 = p + 2 * q :=
  absurd h3 (by decide)
private theorem exists_40072 (ho : Odd 40072) (h3 : ¬ 3 ∣ 40072) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40072 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_40073 (ho : Odd 40073) (h3 : ¬ 3 ∣ 40073) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40073 = p + 2 * q :=
  ⟨40063, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40074 (ho : Odd 40074) (h3 : ¬ 3 ∣ 40074) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40074 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_40075 (ho : Odd 40075) (h3 : ¬ 3 ∣ 40075) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40075 = p + 2 * q :=
  ⟨40037, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40076 (ho : Odd 40076) (h3 : ¬ 3 ∣ 40076) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40076 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_40077 (ho : Odd 40077) (h3 : ¬ 3 ∣ 40077) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40077 = p + 2 * q :=
  absurd h3 (by decide)
private theorem exists_40078 (ho : Odd 40078) (h3 : ¬ 3 ∣ 40078) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40078 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_40079 (ho : Odd 40079) (h3 : ¬ 3 ∣ 40079) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40079 = p + 2 * q :=
  ⟨39937, 71, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40080 (ho : Odd 40080) (h3 : ¬ 3 ∣ 40080) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40080 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_40081 (ho : Odd 40081) (h3 : ¬ 3 ∣ 40081) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40081 = p + 2 * q :=
  ⟨39887, 97, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40082 (ho : Odd 40082) (h3 : ¬ 3 ∣ 40082) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40082 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_40083 (ho : Odd 40083) (h3 : ¬ 3 ∣ 40083) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40083 = p + 2 * q :=
  absurd h3 (by decide)
private theorem exists_40084 (ho : Odd 40084) (h3 : ¬ 3 ∣ 40084) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40084 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_40085 (ho : Odd 40085) (h3 : ¬ 3 ∣ 40085) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40085 = p + 2 * q :=
  ⟨40063, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40086 (ho : Odd 40086) (h3 : ¬ 3 ∣ 40086) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40086 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_40087 (ho : Odd 40087) (h3 : ¬ 3 ∣ 40087) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40087 = p + 2 * q :=
  ⟨40013, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40088 (ho : Odd 40088) (h3 : ¬ 3 ∣ 40088) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40088 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_40089 (ho : Odd 40089) (h3 : ¬ 3 ∣ 40089) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40089 = p + 2 * q :=
  absurd h3 (by decide)
private theorem exists_40090 (ho : Odd 40090) (h3 : ¬ 3 ∣ 40090) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40090 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_40091 (ho : Odd 40091) (h3 : ¬ 3 ∣ 40091) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40091 = p + 2 * q :=
  ⟨40087, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40092 (ho : Odd 40092) (h3 : ¬ 3 ∣ 40092) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40092 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_40093 (ho : Odd 40093) (h3 : ¬ 3 ∣ 40093) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40093 = p + 2 * q :=
  ⟨40087, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40094 (ho : Odd 40094) (h3 : ¬ 3 ∣ 40094) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40094 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_40095 (ho : Odd 40095) (h3 : ¬ 3 ∣ 40095) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40095 = p + 2 * q :=
  absurd h3 (by decide)
private theorem exists_40096 (ho : Odd 40096) (h3 : ¬ 3 ∣ 40096) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40096 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_40097 (ho : Odd 40097) (h3 : ¬ 3 ∣ 40097) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40097 = p + 2 * q :=
  ⟨40093, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40098 (ho : Odd 40098) (h3 : ¬ 3 ∣ 40098) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40098 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_40099 (ho : Odd 40099) (h3 : ¬ 3 ∣ 40099) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40099 = p + 2 * q :=
  ⟨40093, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40100 (ho : Odd 40100) (h3 : ¬ 3 ∣ 40100) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40100 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_40101 (ho : Odd 40101) (h3 : ¬ 3 ∣ 40101) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40101 = p + 2 * q :=
  absurd h3 (by decide)
private theorem exists_40102 (ho : Odd 40102) (h3 : ¬ 3 ∣ 40102) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40102 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_40103 (ho : Odd 40103) (h3 : ¬ 3 ∣ 40103) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40103 = p + 2 * q :=
  ⟨40099, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40104 (ho : Odd 40104) (h3 : ¬ 3 ∣ 40104) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40104 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_40105 (ho : Odd 40105) (h3 : ¬ 3 ∣ 40105) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40105 = p + 2 * q :=
  ⟨40099, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40106 (ho : Odd 40106) (h3 : ¬ 3 ∣ 40106) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40106 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_40107 (ho : Odd 40107) (h3 : ¬ 3 ∣ 40107) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40107 = p + 2 * q :=
  absurd h3 (by decide)
private theorem exists_40108 (ho : Odd 40108) (h3 : ¬ 3 ∣ 40108) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40108 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_40109 (ho : Odd 40109) (h3 : ¬ 3 ∣ 40109) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40109 = p + 2 * q :=
  ⟨40099, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40110 (ho : Odd 40110) (h3 : ¬ 3 ∣ 40110) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40110 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_40111 (ho : Odd 40111) (h3 : ¬ 3 ∣ 40111) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40111 = p + 2 * q :=
  ⟨40037, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40112 (ho : Odd 40112) (h3 : ¬ 3 ∣ 40112) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40112 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_40113 (ho : Odd 40113) (h3 : ¬ 3 ∣ 40113) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40113 = p + 2 * q :=
  absurd h3 (by decide)
private theorem exists_40114 (ho : Odd 40114) (h3 : ¬ 3 ∣ 40114) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40114 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_40115 (ho : Odd 40115) (h3 : ¬ 3 ∣ 40115) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40115 = p + 2 * q :=
  ⟨40111, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40116 (ho : Odd 40116) (h3 : ¬ 3 ∣ 40116) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40116 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_40117 (ho : Odd 40117) (h3 : ¬ 3 ∣ 40117) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40117 = p + 2 * q :=
  ⟨40111, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40118 (ho : Odd 40118) (h3 : ¬ 3 ∣ 40118) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40118 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_40119 (ho : Odd 40119) (h3 : ¬ 3 ∣ 40119) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40119 = p + 2 * q :=
  absurd h3 (by decide)
private theorem exists_40120 (ho : Odd 40120) (h3 : ¬ 3 ∣ 40120) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40120 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_40121 (ho : Odd 40121) (h3 : ¬ 3 ∣ 40121) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40121 = p + 2 * q :=
  ⟨40111, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40122 (ho : Odd 40122) (h3 : ¬ 3 ∣ 40122) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40122 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_40123 (ho : Odd 40123) (h3 : ¬ 3 ∣ 40123) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40123 = p + 2 * q :=
  ⟨40037, 43, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40124 (ho : Odd 40124) (h3 : ¬ 3 ∣ 40124) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40124 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_40125 (ho : Odd 40125) (h3 : ¬ 3 ∣ 40125) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40125 = p + 2 * q :=
  absurd h3 (by decide)
private theorem exists_40126 (ho : Odd 40126) (h3 : ¬ 3 ∣ 40126) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40126 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_40127 (ho : Odd 40127) (h3 : ¬ 3 ∣ 40127) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40127 = p + 2 * q :=
  ⟨40123, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40128 (ho : Odd 40128) (h3 : ¬ 3 ∣ 40128) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40128 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_40129 (ho : Odd 40129) (h3 : ¬ 3 ∣ 40129) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40129 = p + 2 * q :=
  ⟨40123, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40130 (ho : Odd 40130) (h3 : ¬ 3 ∣ 40130) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40130 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_40131 (ho : Odd 40131) (h3 : ¬ 3 ∣ 40131) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40131 = p + 2 * q :=
  absurd h3 (by decide)
private theorem exists_40132 (ho : Odd 40132) (h3 : ¬ 3 ∣ 40132) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40132 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_40133 (ho : Odd 40133) (h3 : ¬ 3 ∣ 40133) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40133 = p + 2 * q :=
  ⟨40129, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40134 (ho : Odd 40134) (h3 : ¬ 3 ∣ 40134) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40134 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_40135 (ho : Odd 40135) (h3 : ¬ 3 ∣ 40135) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40135 = p + 2 * q :=
  ⟨40129, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40136 (ho : Odd 40136) (h3 : ¬ 3 ∣ 40136) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40136 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_40137 (ho : Odd 40137) (h3 : ¬ 3 ∣ 40137) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40137 = p + 2 * q :=
  absurd h3 (by decide)
private theorem exists_40138 (ho : Odd 40138) (h3 : ¬ 3 ∣ 40138) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40138 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_40139 (ho : Odd 40139) (h3 : ¬ 3 ∣ 40139) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40139 = p + 2 * q :=
  ⟨40129, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40140 (ho : Odd 40140) (h3 : ¬ 3 ∣ 40140) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40140 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_40141 (ho : Odd 40141) (h3 : ¬ 3 ∣ 40141) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40141 = p + 2 * q :=
  ⟨40127, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40142 (ho : Odd 40142) (h3 : ¬ 3 ∣ 40142) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40142 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_40143 (ho : Odd 40143) (h3 : ¬ 3 ∣ 40143) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40143 = p + 2 * q :=
  absurd h3 (by decide)
private theorem exists_40144 (ho : Odd 40144) (h3 : ¬ 3 ∣ 40144) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40144 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_40145 (ho : Odd 40145) (h3 : ¬ 3 ∣ 40145) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40145 = p + 2 * q :=
  ⟨40123, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40146 (ho : Odd 40146) (h3 : ¬ 3 ∣ 40146) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40146 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_40147 (ho : Odd 40147) (h3 : ¬ 3 ∣ 40147) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40147 = p + 2 * q :=
  ⟨40013, 67, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40148 (ho : Odd 40148) (h3 : ¬ 3 ∣ 40148) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40148 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_40149 (ho : Odd 40149) (h3 : ¬ 3 ∣ 40149) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40149 = p + 2 * q :=
  absurd h3 (by decide)
private theorem exists_40150 (ho : Odd 40150) (h3 : ¬ 3 ∣ 40150) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 40150 = p + 2 * q :=
  absurd ho (by decide)
private theorem exists_block_40001_40020 (N : ℕ) (hlo : 40001 ≤ N) (hhi : N ≤ 40020) (ho : Odd N) (h3 : ¬ 3 ∣ N) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  interval_cases N
  · exact exists_40001 ho h3
  · exact exists_40002 ho h3
  · exact exists_40003 ho h3
  · exact exists_40004 ho h3
  · exact exists_40005 ho h3
  · exact exists_40006 ho h3
  · exact exists_40007 ho h3
  · exact exists_40008 ho h3
  · exact exists_40009 ho h3
  · exact exists_40010 ho h3
  · exact exists_40011 ho h3
  · exact exists_40012 ho h3
  · exact exists_40013 ho h3
  · exact exists_40014 ho h3
  · exact exists_40015 ho h3
  · exact exists_40016 ho h3
  · exact exists_40017 ho h3
  · exact exists_40018 ho h3
  · exact exists_40019 ho h3
  · exact exists_40020 ho h3
private theorem exists_block_40021_40040 (N : ℕ) (hlo : 40021 ≤ N) (hhi : N ≤ 40040) (ho : Odd N) (h3 : ¬ 3 ∣ N) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  interval_cases N
  · exact exists_40021 ho h3
  · exact exists_40022 ho h3
  · exact exists_40023 ho h3
  · exact exists_40024 ho h3
  · exact exists_40025 ho h3
  · exact exists_40026 ho h3
  · exact exists_40027 ho h3
  · exact exists_40028 ho h3
  · exact exists_40029 ho h3
  · exact exists_40030 ho h3
  · exact exists_40031 ho h3
  · exact exists_40032 ho h3
  · exact exists_40033 ho h3
  · exact exists_40034 ho h3
  · exact exists_40035 ho h3
  · exact exists_40036 ho h3
  · exact exists_40037 ho h3
  · exact exists_40038 ho h3
  · exact exists_40039 ho h3
  · exact exists_40040 ho h3
private theorem exists_block_40041_40060 (N : ℕ) (hlo : 40041 ≤ N) (hhi : N ≤ 40060) (ho : Odd N) (h3 : ¬ 3 ∣ N) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  interval_cases N
  · exact exists_40041 ho h3
  · exact exists_40042 ho h3
  · exact exists_40043 ho h3
  · exact exists_40044 ho h3
  · exact exists_40045 ho h3
  · exact exists_40046 ho h3
  · exact exists_40047 ho h3
  · exact exists_40048 ho h3
  · exact exists_40049 ho h3
  · exact exists_40050 ho h3
  · exact exists_40051 ho h3
  · exact exists_40052 ho h3
  · exact exists_40053 ho h3
  · exact exists_40054 ho h3
  · exact exists_40055 ho h3
  · exact exists_40056 ho h3
  · exact exists_40057 ho h3
  · exact exists_40058 ho h3
  · exact exists_40059 ho h3
  · exact exists_40060 ho h3
private theorem exists_block_40061_40080 (N : ℕ) (hlo : 40061 ≤ N) (hhi : N ≤ 40080) (ho : Odd N) (h3 : ¬ 3 ∣ N) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  interval_cases N
  · exact exists_40061 ho h3
  · exact exists_40062 ho h3
  · exact exists_40063 ho h3
  · exact exists_40064 ho h3
  · exact exists_40065 ho h3
  · exact exists_40066 ho h3
  · exact exists_40067 ho h3
  · exact exists_40068 ho h3
  · exact exists_40069 ho h3
  · exact exists_40070 ho h3
  · exact exists_40071 ho h3
  · exact exists_40072 ho h3
  · exact exists_40073 ho h3
  · exact exists_40074 ho h3
  · exact exists_40075 ho h3
  · exact exists_40076 ho h3
  · exact exists_40077 ho h3
  · exact exists_40078 ho h3
  · exact exists_40079 ho h3
  · exact exists_40080 ho h3
private theorem exists_block_40081_40100 (N : ℕ) (hlo : 40081 ≤ N) (hhi : N ≤ 40100) (ho : Odd N) (h3 : ¬ 3 ∣ N) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  interval_cases N
  · exact exists_40081 ho h3
  · exact exists_40082 ho h3
  · exact exists_40083 ho h3
  · exact exists_40084 ho h3
  · exact exists_40085 ho h3
  · exact exists_40086 ho h3
  · exact exists_40087 ho h3
  · exact exists_40088 ho h3
  · exact exists_40089 ho h3
  · exact exists_40090 ho h3
  · exact exists_40091 ho h3
  · exact exists_40092 ho h3
  · exact exists_40093 ho h3
  · exact exists_40094 ho h3
  · exact exists_40095 ho h3
  · exact exists_40096 ho h3
  · exact exists_40097 ho h3
  · exact exists_40098 ho h3
  · exact exists_40099 ho h3
  · exact exists_40100 ho h3
private theorem exists_block_40101_40120 (N : ℕ) (hlo : 40101 ≤ N) (hhi : N ≤ 40120) (ho : Odd N) (h3 : ¬ 3 ∣ N) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  interval_cases N
  · exact exists_40101 ho h3
  · exact exists_40102 ho h3
  · exact exists_40103 ho h3
  · exact exists_40104 ho h3
  · exact exists_40105 ho h3
  · exact exists_40106 ho h3
  · exact exists_40107 ho h3
  · exact exists_40108 ho h3
  · exact exists_40109 ho h3
  · exact exists_40110 ho h3
  · exact exists_40111 ho h3
  · exact exists_40112 ho h3
  · exact exists_40113 ho h3
  · exact exists_40114 ho h3
  · exact exists_40115 ho h3
  · exact exists_40116 ho h3
  · exact exists_40117 ho h3
  · exact exists_40118 ho h3
  · exact exists_40119 ho h3
  · exact exists_40120 ho h3
private theorem exists_block_40121_40140 (N : ℕ) (hlo : 40121 ≤ N) (hhi : N ≤ 40140) (ho : Odd N) (h3 : ¬ 3 ∣ N) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  interval_cases N
  · exact exists_40121 ho h3
  · exact exists_40122 ho h3
  · exact exists_40123 ho h3
  · exact exists_40124 ho h3
  · exact exists_40125 ho h3
  · exact exists_40126 ho h3
  · exact exists_40127 ho h3
  · exact exists_40128 ho h3
  · exact exists_40129 ho h3
  · exact exists_40130 ho h3
  · exact exists_40131 ho h3
  · exact exists_40132 ho h3
  · exact exists_40133 ho h3
  · exact exists_40134 ho h3
  · exact exists_40135 ho h3
  · exact exists_40136 ho h3
  · exact exists_40137 ho h3
  · exact exists_40138 ho h3
  · exact exists_40139 ho h3
  · exact exists_40140 ho h3
private theorem exists_block_40141_40150 (N : ℕ) (hlo : 40141 ≤ N) (hhi : N ≤ 40150) (ho : Odd N) (h3 : ¬ 3 ∣ N) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  interval_cases N
  · exact exists_40141 ho h3
  · exact exists_40142 ho h3
  · exact exists_40143 ho h3
  · exact exists_40144 ho h3
  · exact exists_40145 ho h3
  · exact exists_40146 ho h3
  · exact exists_40147 ho h3
  · exact exists_40148 ho h3
  · exact exists_40149 ho h3
  · exact exists_40150 ho h3

private theorem exists_of_range (N : ℕ) (hn : 40000 < N) (hN : N ≤ 40150) (ho : Odd N) (h3 : ¬ 3 ∣ N) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  rcases Nat.lt_or_ge N 40021 with h40021 | h40021
  · exact exists_block_40001_40020 N (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h40021) ho h3
  rcases Nat.lt_or_ge N 40041 with h40041 | h40041
  · exact exists_block_40021_40040 N h40021 (Nat.lt_succ_iff.mp h40041) ho h3
  rcases Nat.lt_or_ge N 40061 with h40061 | h40061
  · exact exists_block_40041_40060 N h40041 (Nat.lt_succ_iff.mp h40061) ho h3
  rcases Nat.lt_or_ge N 40081 with h40081 | h40081
  · exact exists_block_40061_40080 N h40061 (Nat.lt_succ_iff.mp h40081) ho h3
  rcases Nat.lt_or_ge N 40101 with h40101 | h40101
  · exact exists_block_40081_40100 N h40081 (Nat.lt_succ_iff.mp h40101) ho h3
  rcases Nat.lt_or_ge N 40121 with h40121 | h40121
  · exact exists_block_40101_40120 N h40101 (Nat.lt_succ_iff.mp h40121) ho h3
  rcases Nat.lt_or_ge N 40141 with h40141 | h40141
  · exact exists_block_40121_40140 N h40121 (Nat.lt_succ_iff.mp h40141) ho h3
  exact exists_block_40141_40150 N h40141 hN ho h3

def H1 : Prop :=
  ∀ N : ℕ, 40000 < N → N ≤ 40150 → Odd N → ¬ 3 ∣ N → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q

def H2 : Prop :=
  ∀ N : ℕ, 40150 < N → Odd N → ¬ 3 ∣ N → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q

theorem H1_holds : H1 := by
  intro N hn hN ho h3
  exact exists_of_range N hn hN ho h3

theorem main : H1 → H2 → OMA.R_oeis_a185091_R2_H1_R1.H4 := by
  intro h1 h2 N hl ho h3
  rcases Nat.lt_or_ge 40150 N with h | h
  · exact h2 N h ho h3
  · exact h1 N hl h ho h3

end OMA.R_oeis_a185091_R2_H1_R1_H4_R1
