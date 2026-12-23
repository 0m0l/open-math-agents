import OMAReductions.R_oeis_a215642_R1
import Mathlib

/-
  Every p with 56001 ≤ p ≤ 56150: if p is prime some 0 < D with 2D < p has p ± D and p ± 2D all prime.
  The leftover is every p > 56150.
-/

namespace OMA.R_oeis_a215642_R1_H2_R1

private theorem exists_56001 (hp : Nat.Prime 56001) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56001 ∧ (56001 + D).Prime ∧ (56001 - D).Prime ∧ (56001 + 2 * D).Prime ∧ (56001 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56002 (hp : Nat.Prime 56002) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56002 ∧ (56002 + D).Prime ∧ (56002 - D).Prime ∧ (56002 + 2 * D).Prime ∧ (56002 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56003 (hp : Nat.Prime 56003) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56003 ∧ (56003 + D).Prime ∧ (56003 - D).Prime ∧ (56003 + 2 * D).Prime ∧ (56003 - 2 * D).Prime :=
  ⟨330, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_56004 (hp : Nat.Prime 56004) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56004 ∧ (56004 + D).Prime ∧ (56004 - D).Prime ∧ (56004 + 2 * D).Prime ∧ (56004 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56005 (hp : Nat.Prime 56005) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56005 ∧ (56005 + D).Prime ∧ (56005 - D).Prime ∧ (56005 + 2 * D).Prime ∧ (56005 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56006 (hp : Nat.Prime 56006) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56006 ∧ (56006 + D).Prime ∧ (56006 - D).Prime ∧ (56006 + 2 * D).Prime ∧ (56006 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56007 (hp : Nat.Prime 56007) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56007 ∧ (56007 + D).Prime ∧ (56007 - D).Prime ∧ (56007 + 2 * D).Prime ∧ (56007 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56008 (hp : Nat.Prime 56008) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56008 ∧ (56008 + D).Prime ∧ (56008 - D).Prime ∧ (56008 + 2 * D).Prime ∧ (56008 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56009 (hp : Nat.Prime 56009) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56009 ∧ (56009 + D).Prime ∧ (56009 - D).Prime ∧ (56009 + 2 * D).Prime ∧ (56009 - 2 * D).Prime :=
  ⟨7140, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_56010 (hp : Nat.Prime 56010) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56010 ∧ (56010 + D).Prime ∧ (56010 - D).Prime ∧ (56010 + 2 * D).Prime ∧ (56010 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56011 (hp : Nat.Prime 56011) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56011 ∧ (56011 + D).Prime ∧ (56011 - D).Prime ∧ (56011 + 2 * D).Prime ∧ (56011 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56012 (hp : Nat.Prime 56012) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56012 ∧ (56012 + D).Prime ∧ (56012 - D).Prime ∧ (56012 + 2 * D).Prime ∧ (56012 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56013 (hp : Nat.Prime 56013) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56013 ∧ (56013 + D).Prime ∧ (56013 - D).Prime ∧ (56013 + 2 * D).Prime ∧ (56013 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56014 (hp : Nat.Prime 56014) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56014 ∧ (56014 + D).Prime ∧ (56014 - D).Prime ∧ (56014 + 2 * D).Prime ∧ (56014 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56015 (hp : Nat.Prime 56015) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56015 ∧ (56015 + D).Prime ∧ (56015 - D).Prime ∧ (56015 + 2 * D).Prime ∧ (56015 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56016 (hp : Nat.Prime 56016) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56016 ∧ (56016 + D).Prime ∧ (56016 - D).Prime ∧ (56016 + 2 * D).Prime ∧ (56016 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56017 (hp : Nat.Prime 56017) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56017 ∧ (56017 + D).Prime ∧ (56017 - D).Prime ∧ (56017 + 2 * D).Prime ∧ (56017 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56018 (hp : Nat.Prime 56018) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56018 ∧ (56018 + D).Prime ∧ (56018 - D).Prime ∧ (56018 + 2 * D).Prime ∧ (56018 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56019 (hp : Nat.Prime 56019) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56019 ∧ (56019 + D).Prime ∧ (56019 - D).Prime ∧ (56019 + 2 * D).Prime ∧ (56019 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56020 (hp : Nat.Prime 56020) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56020 ∧ (56020 + D).Prime ∧ (56020 - D).Prime ∧ (56020 + 2 * D).Prime ∧ (56020 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56021 (hp : Nat.Prime 56021) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56021 ∧ (56021 + D).Prime ∧ (56021 - D).Prime ∧ (56021 + 2 * D).Prime ∧ (56021 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56022 (hp : Nat.Prime 56022) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56022 ∧ (56022 + D).Prime ∧ (56022 - D).Prime ∧ (56022 + 2 * D).Prime ∧ (56022 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56023 (hp : Nat.Prime 56023) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56023 ∧ (56023 + D).Prime ∧ (56023 - D).Prime ∧ (56023 + 2 * D).Prime ∧ (56023 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56024 (hp : Nat.Prime 56024) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56024 ∧ (56024 + D).Prime ∧ (56024 - D).Prime ∧ (56024 + 2 * D).Prime ∧ (56024 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56025 (hp : Nat.Prime 56025) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56025 ∧ (56025 + D).Prime ∧ (56025 - D).Prime ∧ (56025 + 2 * D).Prime ∧ (56025 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56026 (hp : Nat.Prime 56026) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56026 ∧ (56026 + D).Prime ∧ (56026 - D).Prime ∧ (56026 + 2 * D).Prime ∧ (56026 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56027 (hp : Nat.Prime 56027) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56027 ∧ (56027 + D).Prime ∧ (56027 - D).Prime ∧ (56027 + 2 * D).Prime ∧ (56027 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56028 (hp : Nat.Prime 56028) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56028 ∧ (56028 + D).Prime ∧ (56028 - D).Prime ∧ (56028 + 2 * D).Prime ∧ (56028 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56029 (hp : Nat.Prime 56029) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56029 ∧ (56029 + D).Prime ∧ (56029 - D).Prime ∧ (56029 + 2 * D).Prime ∧ (56029 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56030 (hp : Nat.Prime 56030) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56030 ∧ (56030 + D).Prime ∧ (56030 - D).Prime ∧ (56030 + 2 * D).Prime ∧ (56030 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56031 (hp : Nat.Prime 56031) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56031 ∧ (56031 + D).Prime ∧ (56031 - D).Prime ∧ (56031 + 2 * D).Prime ∧ (56031 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56032 (hp : Nat.Prime 56032) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56032 ∧ (56032 + D).Prime ∧ (56032 - D).Prime ∧ (56032 + 2 * D).Prime ∧ (56032 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56033 (hp : Nat.Prime 56033) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56033 ∧ (56033 + D).Prime ∧ (56033 - D).Prime ∧ (56033 + 2 * D).Prime ∧ (56033 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56034 (hp : Nat.Prime 56034) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56034 ∧ (56034 + D).Prime ∧ (56034 - D).Prime ∧ (56034 + 2 * D).Prime ∧ (56034 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56035 (hp : Nat.Prime 56035) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56035 ∧ (56035 + D).Prime ∧ (56035 - D).Prime ∧ (56035 + 2 * D).Prime ∧ (56035 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56036 (hp : Nat.Prime 56036) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56036 ∧ (56036 + D).Prime ∧ (56036 - D).Prime ∧ (56036 + 2 * D).Prime ∧ (56036 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56037 (hp : Nat.Prime 56037) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56037 ∧ (56037 + D).Prime ∧ (56037 - D).Prime ∧ (56037 + 2 * D).Prime ∧ (56037 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56038 (hp : Nat.Prime 56038) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56038 ∧ (56038 + D).Prime ∧ (56038 - D).Prime ∧ (56038 + 2 * D).Prime ∧ (56038 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56039 (hp : Nat.Prime 56039) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56039 ∧ (56039 + D).Prime ∧ (56039 - D).Prime ∧ (56039 + 2 * D).Prime ∧ (56039 - 2 * D).Prime :=
  ⟨6930, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_56040 (hp : Nat.Prime 56040) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56040 ∧ (56040 + D).Prime ∧ (56040 - D).Prime ∧ (56040 + 2 * D).Prime ∧ (56040 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56041 (hp : Nat.Prime 56041) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56041 ∧ (56041 + D).Prime ∧ (56041 - D).Prime ∧ (56041 + 2 * D).Prime ∧ (56041 - 2 * D).Prime :=
  ⟨3180, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_56042 (hp : Nat.Prime 56042) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56042 ∧ (56042 + D).Prime ∧ (56042 - D).Prime ∧ (56042 + 2 * D).Prime ∧ (56042 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56043 (hp : Nat.Prime 56043) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56043 ∧ (56043 + D).Prime ∧ (56043 - D).Prime ∧ (56043 + 2 * D).Prime ∧ (56043 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56044 (hp : Nat.Prime 56044) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56044 ∧ (56044 + D).Prime ∧ (56044 - D).Prime ∧ (56044 + 2 * D).Prime ∧ (56044 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56045 (hp : Nat.Prime 56045) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56045 ∧ (56045 + D).Prime ∧ (56045 - D).Prime ∧ (56045 + 2 * D).Prime ∧ (56045 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56046 (hp : Nat.Prime 56046) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56046 ∧ (56046 + D).Prime ∧ (56046 - D).Prime ∧ (56046 + 2 * D).Prime ∧ (56046 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56047 (hp : Nat.Prime 56047) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56047 ∧ (56047 + D).Prime ∧ (56047 - D).Prime ∧ (56047 + 2 * D).Prime ∧ (56047 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56048 (hp : Nat.Prime 56048) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56048 ∧ (56048 + D).Prime ∧ (56048 - D).Prime ∧ (56048 + 2 * D).Prime ∧ (56048 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56049 (hp : Nat.Prime 56049) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56049 ∧ (56049 + D).Prime ∧ (56049 - D).Prime ∧ (56049 + 2 * D).Prime ∧ (56049 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56050 (hp : Nat.Prime 56050) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56050 ∧ (56050 + D).Prime ∧ (56050 - D).Prime ∧ (56050 + 2 * D).Prime ∧ (56050 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56051 (hp : Nat.Prime 56051) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56051 ∧ (56051 + D).Prime ∧ (56051 - D).Prime ∧ (56051 + 2 * D).Prime ∧ (56051 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56052 (hp : Nat.Prime 56052) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56052 ∧ (56052 + D).Prime ∧ (56052 - D).Prime ∧ (56052 + 2 * D).Prime ∧ (56052 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56053 (hp : Nat.Prime 56053) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56053 ∧ (56053 + D).Prime ∧ (56053 - D).Prime ∧ (56053 + 2 * D).Prime ∧ (56053 - 2 * D).Prime :=
  ⟨210, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_56054 (hp : Nat.Prime 56054) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56054 ∧ (56054 + D).Prime ∧ (56054 - D).Prime ∧ (56054 + 2 * D).Prime ∧ (56054 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56055 (hp : Nat.Prime 56055) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56055 ∧ (56055 + D).Prime ∧ (56055 - D).Prime ∧ (56055 + 2 * D).Prime ∧ (56055 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56056 (hp : Nat.Prime 56056) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56056 ∧ (56056 + D).Prime ∧ (56056 - D).Prime ∧ (56056 + 2 * D).Prime ∧ (56056 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56057 (hp : Nat.Prime 56057) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56057 ∧ (56057 + D).Prime ∧ (56057 - D).Prime ∧ (56057 + 2 * D).Prime ∧ (56057 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56058 (hp : Nat.Prime 56058) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56058 ∧ (56058 + D).Prime ∧ (56058 - D).Prime ∧ (56058 + 2 * D).Prime ∧ (56058 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56059 (hp : Nat.Prime 56059) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56059 ∧ (56059 + D).Prime ∧ (56059 - D).Prime ∧ (56059 + 2 * D).Prime ∧ (56059 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56060 (hp : Nat.Prime 56060) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56060 ∧ (56060 + D).Prime ∧ (56060 - D).Prime ∧ (56060 + 2 * D).Prime ∧ (56060 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56061 (hp : Nat.Prime 56061) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56061 ∧ (56061 + D).Prime ∧ (56061 - D).Prime ∧ (56061 + 2 * D).Prime ∧ (56061 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56062 (hp : Nat.Prime 56062) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56062 ∧ (56062 + D).Prime ∧ (56062 - D).Prime ∧ (56062 + 2 * D).Prime ∧ (56062 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56063 (hp : Nat.Prime 56063) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56063 ∧ (56063 + D).Prime ∧ (56063 - D).Prime ∧ (56063 + 2 * D).Prime ∧ (56063 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56064 (hp : Nat.Prime 56064) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56064 ∧ (56064 + D).Prime ∧ (56064 - D).Prime ∧ (56064 + 2 * D).Prime ∧ (56064 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56065 (hp : Nat.Prime 56065) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56065 ∧ (56065 + D).Prime ∧ (56065 - D).Prime ∧ (56065 + 2 * D).Prime ∧ (56065 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56066 (hp : Nat.Prime 56066) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56066 ∧ (56066 + D).Prime ∧ (56066 - D).Prime ∧ (56066 + 2 * D).Prime ∧ (56066 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56067 (hp : Nat.Prime 56067) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56067 ∧ (56067 + D).Prime ∧ (56067 - D).Prime ∧ (56067 + 2 * D).Prime ∧ (56067 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56068 (hp : Nat.Prime 56068) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56068 ∧ (56068 + D).Prime ∧ (56068 - D).Prime ∧ (56068 + 2 * D).Prime ∧ (56068 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56069 (hp : Nat.Prime 56069) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56069 ∧ (56069 + D).Prime ∧ (56069 - D).Prime ∧ (56069 + 2 * D).Prime ∧ (56069 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56070 (hp : Nat.Prime 56070) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56070 ∧ (56070 + D).Prime ∧ (56070 - D).Prime ∧ (56070 + 2 * D).Prime ∧ (56070 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56071 (hp : Nat.Prime 56071) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56071 ∧ (56071 + D).Prime ∧ (56071 - D).Prime ∧ (56071 + 2 * D).Prime ∧ (56071 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56072 (hp : Nat.Prime 56072) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56072 ∧ (56072 + D).Prime ∧ (56072 - D).Prime ∧ (56072 + 2 * D).Prime ∧ (56072 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56073 (hp : Nat.Prime 56073) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56073 ∧ (56073 + D).Prime ∧ (56073 - D).Prime ∧ (56073 + 2 * D).Prime ∧ (56073 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56074 (hp : Nat.Prime 56074) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56074 ∧ (56074 + D).Prime ∧ (56074 - D).Prime ∧ (56074 + 2 * D).Prime ∧ (56074 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56075 (hp : Nat.Prime 56075) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56075 ∧ (56075 + D).Prime ∧ (56075 - D).Prime ∧ (56075 + 2 * D).Prime ∧ (56075 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56076 (hp : Nat.Prime 56076) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56076 ∧ (56076 + D).Prime ∧ (56076 - D).Prime ∧ (56076 + 2 * D).Prime ∧ (56076 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56077 (hp : Nat.Prime 56077) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56077 ∧ (56077 + D).Prime ∧ (56077 - D).Prime ∧ (56077 + 2 * D).Prime ∧ (56077 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56078 (hp : Nat.Prime 56078) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56078 ∧ (56078 + D).Prime ∧ (56078 - D).Prime ∧ (56078 + 2 * D).Prime ∧ (56078 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56079 (hp : Nat.Prime 56079) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56079 ∧ (56079 + D).Prime ∧ (56079 - D).Prime ∧ (56079 + 2 * D).Prime ∧ (56079 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56080 (hp : Nat.Prime 56080) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56080 ∧ (56080 + D).Prime ∧ (56080 - D).Prime ∧ (56080 + 2 * D).Prime ∧ (56080 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56081 (hp : Nat.Prime 56081) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56081 ∧ (56081 + D).Prime ∧ (56081 - D).Prime ∧ (56081 + 2 * D).Prime ∧ (56081 - 2 * D).Prime :=
  ⟨1980, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_56082 (hp : Nat.Prime 56082) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56082 ∧ (56082 + D).Prime ∧ (56082 - D).Prime ∧ (56082 + 2 * D).Prime ∧ (56082 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56083 (hp : Nat.Prime 56083) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56083 ∧ (56083 + D).Prime ∧ (56083 - D).Prime ∧ (56083 + 2 * D).Prime ∧ (56083 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56084 (hp : Nat.Prime 56084) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56084 ∧ (56084 + D).Prime ∧ (56084 - D).Prime ∧ (56084 + 2 * D).Prime ∧ (56084 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56085 (hp : Nat.Prime 56085) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56085 ∧ (56085 + D).Prime ∧ (56085 - D).Prime ∧ (56085 + 2 * D).Prime ∧ (56085 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56086 (hp : Nat.Prime 56086) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56086 ∧ (56086 + D).Prime ∧ (56086 - D).Prime ∧ (56086 + 2 * D).Prime ∧ (56086 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56087 (hp : Nat.Prime 56087) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56087 ∧ (56087 + D).Prime ∧ (56087 - D).Prime ∧ (56087 + 2 * D).Prime ∧ (56087 - 2 * D).Prime :=
  ⟨3270, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_56088 (hp : Nat.Prime 56088) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56088 ∧ (56088 + D).Prime ∧ (56088 - D).Prime ∧ (56088 + 2 * D).Prime ∧ (56088 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56089 (hp : Nat.Prime 56089) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56089 ∧ (56089 + D).Prime ∧ (56089 - D).Prime ∧ (56089 + 2 * D).Prime ∧ (56089 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56090 (hp : Nat.Prime 56090) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56090 ∧ (56090 + D).Prime ∧ (56090 - D).Prime ∧ (56090 + 2 * D).Prime ∧ (56090 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56091 (hp : Nat.Prime 56091) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56091 ∧ (56091 + D).Prime ∧ (56091 - D).Prime ∧ (56091 + 2 * D).Prime ∧ (56091 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56092 (hp : Nat.Prime 56092) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56092 ∧ (56092 + D).Prime ∧ (56092 - D).Prime ∧ (56092 + 2 * D).Prime ∧ (56092 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56093 (hp : Nat.Prime 56093) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56093 ∧ (56093 + D).Prime ∧ (56093 - D).Prime ∧ (56093 + 2 * D).Prime ∧ (56093 - 2 * D).Prime :=
  ⟨360, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_56094 (hp : Nat.Prime 56094) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56094 ∧ (56094 + D).Prime ∧ (56094 - D).Prime ∧ (56094 + 2 * D).Prime ∧ (56094 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56095 (hp : Nat.Prime 56095) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56095 ∧ (56095 + D).Prime ∧ (56095 - D).Prime ∧ (56095 + 2 * D).Prime ∧ (56095 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56096 (hp : Nat.Prime 56096) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56096 ∧ (56096 + D).Prime ∧ (56096 - D).Prime ∧ (56096 + 2 * D).Prime ∧ (56096 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56097 (hp : Nat.Prime 56097) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56097 ∧ (56097 + D).Prime ∧ (56097 - D).Prime ∧ (56097 + 2 * D).Prime ∧ (56097 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56098 (hp : Nat.Prime 56098) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56098 ∧ (56098 + D).Prime ∧ (56098 - D).Prime ∧ (56098 + 2 * D).Prime ∧ (56098 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56099 (hp : Nat.Prime 56099) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56099 ∧ (56099 + D).Prime ∧ (56099 - D).Prime ∧ (56099 + 2 * D).Prime ∧ (56099 - 2 * D).Prime :=
  ⟨2280, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_56100 (hp : Nat.Prime 56100) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56100 ∧ (56100 + D).Prime ∧ (56100 - D).Prime ∧ (56100 + 2 * D).Prime ∧ (56100 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56101 (hp : Nat.Prime 56101) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56101 ∧ (56101 + D).Prime ∧ (56101 - D).Prime ∧ (56101 + 2 * D).Prime ∧ (56101 - 2 * D).Prime :=
  ⟨5130, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_56102 (hp : Nat.Prime 56102) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56102 ∧ (56102 + D).Prime ∧ (56102 - D).Prime ∧ (56102 + 2 * D).Prime ∧ (56102 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56103 (hp : Nat.Prime 56103) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56103 ∧ (56103 + D).Prime ∧ (56103 - D).Prime ∧ (56103 + 2 * D).Prime ∧ (56103 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56104 (hp : Nat.Prime 56104) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56104 ∧ (56104 + D).Prime ∧ (56104 - D).Prime ∧ (56104 + 2 * D).Prime ∧ (56104 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56105 (hp : Nat.Prime 56105) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56105 ∧ (56105 + D).Prime ∧ (56105 - D).Prime ∧ (56105 + 2 * D).Prime ∧ (56105 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56106 (hp : Nat.Prime 56106) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56106 ∧ (56106 + D).Prime ∧ (56106 - D).Prime ∧ (56106 + 2 * D).Prime ∧ (56106 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56107 (hp : Nat.Prime 56107) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56107 ∧ (56107 + D).Prime ∧ (56107 - D).Prime ∧ (56107 + 2 * D).Prime ∧ (56107 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56108 (hp : Nat.Prime 56108) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56108 ∧ (56108 + D).Prime ∧ (56108 - D).Prime ∧ (56108 + 2 * D).Prime ∧ (56108 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56109 (hp : Nat.Prime 56109) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56109 ∧ (56109 + D).Prime ∧ (56109 - D).Prime ∧ (56109 + 2 * D).Prime ∧ (56109 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56110 (hp : Nat.Prime 56110) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56110 ∧ (56110 + D).Prime ∧ (56110 - D).Prime ∧ (56110 + 2 * D).Prime ∧ (56110 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56111 (hp : Nat.Prime 56111) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56111 ∧ (56111 + D).Prime ∧ (56111 - D).Prime ∧ (56111 + 2 * D).Prime ∧ (56111 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56112 (hp : Nat.Prime 56112) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56112 ∧ (56112 + D).Prime ∧ (56112 - D).Prime ∧ (56112 + 2 * D).Prime ∧ (56112 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56113 (hp : Nat.Prime 56113) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56113 ∧ (56113 + D).Prime ∧ (56113 - D).Prime ∧ (56113 + 2 * D).Prime ∧ (56113 - 2 * D).Prime :=
  ⟨5220, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_56114 (hp : Nat.Prime 56114) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56114 ∧ (56114 + D).Prime ∧ (56114 - D).Prime ∧ (56114 + 2 * D).Prime ∧ (56114 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56115 (hp : Nat.Prime 56115) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56115 ∧ (56115 + D).Prime ∧ (56115 - D).Prime ∧ (56115 + 2 * D).Prime ∧ (56115 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56116 (hp : Nat.Prime 56116) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56116 ∧ (56116 + D).Prime ∧ (56116 - D).Prime ∧ (56116 + 2 * D).Prime ∧ (56116 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56117 (hp : Nat.Prime 56117) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56117 ∧ (56117 + D).Prime ∧ (56117 - D).Prime ∧ (56117 + 2 * D).Prime ∧ (56117 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56118 (hp : Nat.Prime 56118) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56118 ∧ (56118 + D).Prime ∧ (56118 - D).Prime ∧ (56118 + 2 * D).Prime ∧ (56118 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56119 (hp : Nat.Prime 56119) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56119 ∧ (56119 + D).Prime ∧ (56119 - D).Prime ∧ (56119 + 2 * D).Prime ∧ (56119 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56120 (hp : Nat.Prime 56120) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56120 ∧ (56120 + D).Prime ∧ (56120 - D).Prime ∧ (56120 + 2 * D).Prime ∧ (56120 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56121 (hp : Nat.Prime 56121) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56121 ∧ (56121 + D).Prime ∧ (56121 - D).Prime ∧ (56121 + 2 * D).Prime ∧ (56121 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56122 (hp : Nat.Prime 56122) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56122 ∧ (56122 + D).Prime ∧ (56122 - D).Prime ∧ (56122 + 2 * D).Prime ∧ (56122 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56123 (hp : Nat.Prime 56123) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56123 ∧ (56123 + D).Prime ∧ (56123 - D).Prime ∧ (56123 + 2 * D).Prime ∧ (56123 - 2 * D).Prime :=
  ⟨3150, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_56124 (hp : Nat.Prime 56124) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56124 ∧ (56124 + D).Prime ∧ (56124 - D).Prime ∧ (56124 + 2 * D).Prime ∧ (56124 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56125 (hp : Nat.Prime 56125) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56125 ∧ (56125 + D).Prime ∧ (56125 - D).Prime ∧ (56125 + 2 * D).Prime ∧ (56125 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56126 (hp : Nat.Prime 56126) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56126 ∧ (56126 + D).Prime ∧ (56126 - D).Prime ∧ (56126 + 2 * D).Prime ∧ (56126 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56127 (hp : Nat.Prime 56127) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56127 ∧ (56127 + D).Prime ∧ (56127 - D).Prime ∧ (56127 + 2 * D).Prime ∧ (56127 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56128 (hp : Nat.Prime 56128) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56128 ∧ (56128 + D).Prime ∧ (56128 - D).Prime ∧ (56128 + 2 * D).Prime ∧ (56128 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56129 (hp : Nat.Prime 56129) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56129 ∧ (56129 + D).Prime ∧ (56129 - D).Prime ∧ (56129 + 2 * D).Prime ∧ (56129 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56130 (hp : Nat.Prime 56130) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56130 ∧ (56130 + D).Prime ∧ (56130 - D).Prime ∧ (56130 + 2 * D).Prime ∧ (56130 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56131 (hp : Nat.Prime 56131) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56131 ∧ (56131 + D).Prime ∧ (56131 - D).Prime ∧ (56131 + 2 * D).Prime ∧ (56131 - 2 * D).Prime :=
  ⟨2580, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_56132 (hp : Nat.Prime 56132) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56132 ∧ (56132 + D).Prime ∧ (56132 - D).Prime ∧ (56132 + 2 * D).Prime ∧ (56132 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56133 (hp : Nat.Prime 56133) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56133 ∧ (56133 + D).Prime ∧ (56133 - D).Prime ∧ (56133 + 2 * D).Prime ∧ (56133 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56134 (hp : Nat.Prime 56134) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56134 ∧ (56134 + D).Prime ∧ (56134 - D).Prime ∧ (56134 + 2 * D).Prime ∧ (56134 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56135 (hp : Nat.Prime 56135) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56135 ∧ (56135 + D).Prime ∧ (56135 - D).Prime ∧ (56135 + 2 * D).Prime ∧ (56135 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56136 (hp : Nat.Prime 56136) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56136 ∧ (56136 + D).Prime ∧ (56136 - D).Prime ∧ (56136 + 2 * D).Prime ∧ (56136 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56137 (hp : Nat.Prime 56137) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56137 ∧ (56137 + D).Prime ∧ (56137 - D).Prime ∧ (56137 + 2 * D).Prime ∧ (56137 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56138 (hp : Nat.Prime 56138) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56138 ∧ (56138 + D).Prime ∧ (56138 - D).Prime ∧ (56138 + 2 * D).Prime ∧ (56138 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56139 (hp : Nat.Prime 56139) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56139 ∧ (56139 + D).Prime ∧ (56139 - D).Prime ∧ (56139 + 2 * D).Prime ∧ (56139 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56140 (hp : Nat.Prime 56140) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56140 ∧ (56140 + D).Prime ∧ (56140 - D).Prime ∧ (56140 + 2 * D).Prime ∧ (56140 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56141 (hp : Nat.Prime 56141) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56141 ∧ (56141 + D).Prime ∧ (56141 - D).Prime ∧ (56141 + 2 * D).Prime ∧ (56141 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56142 (hp : Nat.Prime 56142) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56142 ∧ (56142 + D).Prime ∧ (56142 - D).Prime ∧ (56142 + 2 * D).Prime ∧ (56142 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56143 (hp : Nat.Prime 56143) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56143 ∧ (56143 + D).Prime ∧ (56143 - D).Prime ∧ (56143 + 2 * D).Prime ∧ (56143 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56144 (hp : Nat.Prime 56144) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56144 ∧ (56144 + D).Prime ∧ (56144 - D).Prime ∧ (56144 + 2 * D).Prime ∧ (56144 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56145 (hp : Nat.Prime 56145) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56145 ∧ (56145 + D).Prime ∧ (56145 - D).Prime ∧ (56145 + 2 * D).Prime ∧ (56145 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56146 (hp : Nat.Prime 56146) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56146 ∧ (56146 + D).Prime ∧ (56146 - D).Prime ∧ (56146 + 2 * D).Prime ∧ (56146 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56147 (hp : Nat.Prime 56147) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56147 ∧ (56147 + D).Prime ∧ (56147 - D).Prime ∧ (56147 + 2 * D).Prime ∧ (56147 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56148 (hp : Nat.Prime 56148) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56148 ∧ (56148 + D).Prime ∧ (56148 - D).Prime ∧ (56148 + 2 * D).Prime ∧ (56148 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_56149 (hp : Nat.Prime 56149) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56149 ∧ (56149 + D).Prime ∧ (56149 - D).Prime ∧ (56149 + 2 * D).Prime ∧ (56149 - 2 * D).Prime :=
  ⟨3780, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_56150 (hp : Nat.Prime 56150) : ∃ D : ℕ, 0 < D ∧ 2 * D < 56150 ∧ (56150 + D).Prime ∧ (56150 - D).Prime ∧ (56150 + 2 * D).Prime ∧ (56150 - 2 * D).Prime :=
  absurd hp (by norm_num)
private theorem exists_block_56001_56020 (p : ℕ) (hlo : 56001 ≤ p) (hhi : p ≤ 56020) (hp : p.Prime) :
    ∃ D : ℕ, 0 < D ∧ 2 * D < p ∧ (p + D).Prime ∧ (p - D).Prime ∧ (p + 2 * D).Prime ∧ (p - 2 * D).Prime := by
  interval_cases p
  · exact exists_56001 hp
  · exact exists_56002 hp
  · exact exists_56003 hp
  · exact exists_56004 hp
  · exact exists_56005 hp
  · exact exists_56006 hp
  · exact exists_56007 hp
  · exact exists_56008 hp
  · exact exists_56009 hp
  · exact exists_56010 hp
  · exact exists_56011 hp
  · exact exists_56012 hp
  · exact exists_56013 hp
  · exact exists_56014 hp
  · exact exists_56015 hp
  · exact exists_56016 hp
  · exact exists_56017 hp
  · exact exists_56018 hp
  · exact exists_56019 hp
  · exact exists_56020 hp
private theorem exists_block_56021_56040 (p : ℕ) (hlo : 56021 ≤ p) (hhi : p ≤ 56040) (hp : p.Prime) :
    ∃ D : ℕ, 0 < D ∧ 2 * D < p ∧ (p + D).Prime ∧ (p - D).Prime ∧ (p + 2 * D).Prime ∧ (p - 2 * D).Prime := by
  interval_cases p
  · exact exists_56021 hp
  · exact exists_56022 hp
  · exact exists_56023 hp
  · exact exists_56024 hp
  · exact exists_56025 hp
  · exact exists_56026 hp
  · exact exists_56027 hp
  · exact exists_56028 hp
  · exact exists_56029 hp
  · exact exists_56030 hp
  · exact exists_56031 hp
  · exact exists_56032 hp
  · exact exists_56033 hp
  · exact exists_56034 hp
  · exact exists_56035 hp
  · exact exists_56036 hp
  · exact exists_56037 hp
  · exact exists_56038 hp
  · exact exists_56039 hp
  · exact exists_56040 hp
private theorem exists_block_56041_56060 (p : ℕ) (hlo : 56041 ≤ p) (hhi : p ≤ 56060) (hp : p.Prime) :
    ∃ D : ℕ, 0 < D ∧ 2 * D < p ∧ (p + D).Prime ∧ (p - D).Prime ∧ (p + 2 * D).Prime ∧ (p - 2 * D).Prime := by
  interval_cases p
  · exact exists_56041 hp
  · exact exists_56042 hp
  · exact exists_56043 hp
  · exact exists_56044 hp
  · exact exists_56045 hp
  · exact exists_56046 hp
  · exact exists_56047 hp
  · exact exists_56048 hp
  · exact exists_56049 hp
  · exact exists_56050 hp
  · exact exists_56051 hp
  · exact exists_56052 hp
  · exact exists_56053 hp
  · exact exists_56054 hp
  · exact exists_56055 hp
  · exact exists_56056 hp
  · exact exists_56057 hp
  · exact exists_56058 hp
  · exact exists_56059 hp
  · exact exists_56060 hp
private theorem exists_block_56061_56080 (p : ℕ) (hlo : 56061 ≤ p) (hhi : p ≤ 56080) (hp : p.Prime) :
    ∃ D : ℕ, 0 < D ∧ 2 * D < p ∧ (p + D).Prime ∧ (p - D).Prime ∧ (p + 2 * D).Prime ∧ (p - 2 * D).Prime := by
  interval_cases p
  · exact exists_56061 hp
  · exact exists_56062 hp
  · exact exists_56063 hp
  · exact exists_56064 hp
  · exact exists_56065 hp
  · exact exists_56066 hp
  · exact exists_56067 hp
  · exact exists_56068 hp
  · exact exists_56069 hp
  · exact exists_56070 hp
  · exact exists_56071 hp
  · exact exists_56072 hp
  · exact exists_56073 hp
  · exact exists_56074 hp
  · exact exists_56075 hp
  · exact exists_56076 hp
  · exact exists_56077 hp
  · exact exists_56078 hp
  · exact exists_56079 hp
  · exact exists_56080 hp
private theorem exists_block_56081_56100 (p : ℕ) (hlo : 56081 ≤ p) (hhi : p ≤ 56100) (hp : p.Prime) :
    ∃ D : ℕ, 0 < D ∧ 2 * D < p ∧ (p + D).Prime ∧ (p - D).Prime ∧ (p + 2 * D).Prime ∧ (p - 2 * D).Prime := by
  interval_cases p
  · exact exists_56081 hp
  · exact exists_56082 hp
  · exact exists_56083 hp
  · exact exists_56084 hp
  · exact exists_56085 hp
  · exact exists_56086 hp
  · exact exists_56087 hp
  · exact exists_56088 hp
  · exact exists_56089 hp
  · exact exists_56090 hp
  · exact exists_56091 hp
  · exact exists_56092 hp
  · exact exists_56093 hp
  · exact exists_56094 hp
  · exact exists_56095 hp
  · exact exists_56096 hp
  · exact exists_56097 hp
  · exact exists_56098 hp
  · exact exists_56099 hp
  · exact exists_56100 hp
private theorem exists_block_56101_56120 (p : ℕ) (hlo : 56101 ≤ p) (hhi : p ≤ 56120) (hp : p.Prime) :
    ∃ D : ℕ, 0 < D ∧ 2 * D < p ∧ (p + D).Prime ∧ (p - D).Prime ∧ (p + 2 * D).Prime ∧ (p - 2 * D).Prime := by
  interval_cases p
  · exact exists_56101 hp
  · exact exists_56102 hp
  · exact exists_56103 hp
  · exact exists_56104 hp
  · exact exists_56105 hp
  · exact exists_56106 hp
  · exact exists_56107 hp
  · exact exists_56108 hp
  · exact exists_56109 hp
  · exact exists_56110 hp
  · exact exists_56111 hp
  · exact exists_56112 hp
  · exact exists_56113 hp
  · exact exists_56114 hp
  · exact exists_56115 hp
  · exact exists_56116 hp
  · exact exists_56117 hp
  · exact exists_56118 hp
  · exact exists_56119 hp
  · exact exists_56120 hp
private theorem exists_block_56121_56140 (p : ℕ) (hlo : 56121 ≤ p) (hhi : p ≤ 56140) (hp : p.Prime) :
    ∃ D : ℕ, 0 < D ∧ 2 * D < p ∧ (p + D).Prime ∧ (p - D).Prime ∧ (p + 2 * D).Prime ∧ (p - 2 * D).Prime := by
  interval_cases p
  · exact exists_56121 hp
  · exact exists_56122 hp
  · exact exists_56123 hp
  · exact exists_56124 hp
  · exact exists_56125 hp
  · exact exists_56126 hp
  · exact exists_56127 hp
  · exact exists_56128 hp
  · exact exists_56129 hp
  · exact exists_56130 hp
  · exact exists_56131 hp
  · exact exists_56132 hp
  · exact exists_56133 hp
  · exact exists_56134 hp
  · exact exists_56135 hp
  · exact exists_56136 hp
  · exact exists_56137 hp
  · exact exists_56138 hp
  · exact exists_56139 hp
  · exact exists_56140 hp
private theorem exists_block_56141_56150 (p : ℕ) (hlo : 56141 ≤ p) (hhi : p ≤ 56150) (hp : p.Prime) :
    ∃ D : ℕ, 0 < D ∧ 2 * D < p ∧ (p + D).Prime ∧ (p - D).Prime ∧ (p + 2 * D).Prime ∧ (p - 2 * D).Prime := by
  interval_cases p
  · exact exists_56141 hp
  · exact exists_56142 hp
  · exact exists_56143 hp
  · exact exists_56144 hp
  · exact exists_56145 hp
  · exact exists_56146 hp
  · exact exists_56147 hp
  · exact exists_56148 hp
  · exact exists_56149 hp
  · exact exists_56150 hp

private theorem exists_of_range (p : ℕ) (hn : 56000 < p) (hN : p ≤ 56150) (hp : p.Prime) :
    ∃ D : ℕ, 0 < D ∧ 2 * D < p ∧ (p + D).Prime ∧ (p - D).Prime ∧ (p + 2 * D).Prime ∧ (p - 2 * D).Prime := by
  rcases Nat.lt_or_ge p 56021 with h56021 | h56021
  · exact exists_block_56001_56020 p (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h56021) hp
  rcases Nat.lt_or_ge p 56041 with h56041 | h56041
  · exact exists_block_56021_56040 p h56021 (Nat.lt_succ_iff.mp h56041) hp
  rcases Nat.lt_or_ge p 56061 with h56061 | h56061
  · exact exists_block_56041_56060 p h56041 (Nat.lt_succ_iff.mp h56061) hp
  rcases Nat.lt_or_ge p 56081 with h56081 | h56081
  · exact exists_block_56061_56080 p h56061 (Nat.lt_succ_iff.mp h56081) hp
  rcases Nat.lt_or_ge p 56101 with h56101 | h56101
  · exact exists_block_56081_56100 p h56081 (Nat.lt_succ_iff.mp h56101) hp
  rcases Nat.lt_or_ge p 56121 with h56121 | h56121
  · exact exists_block_56101_56120 p h56101 (Nat.lt_succ_iff.mp h56121) hp
  rcases Nat.lt_or_ge p 56141 with h56141 | h56141
  · exact exists_block_56121_56140 p h56121 (Nat.lt_succ_iff.mp h56141) hp
  exact exists_block_56141_56150 p h56141 hN hp

def H1 : Prop :=
  ∀ p : ℕ, 56000 < p → p ≤ 56150 → p.Prime → ∃ D : ℕ, 0 < D ∧ 2 * D < p ∧ (p + D).Prime ∧ (p - D).Prime ∧ (p + 2 * D).Prime ∧ (p - 2 * D).Prime

def H2 : Prop :=
  ∀ p : ℕ, 56150 < p → p.Prime → ∃ D : ℕ, 0 < D ∧ 2 * D < p ∧ (p + D).Prime ∧ (p - D).Prime ∧ (p + 2 * D).Prime ∧ (p - 2 * D).Prime

theorem H1_holds : H1 := by
  intro p hn hN hp
  exact exists_of_range p hn hN hp

theorem main : H1 → H2 → OMA.R_oeis_a215642_R1.H2 := by
  intro h1 h2 p hp hl
  rcases Nat.lt_or_ge 56150 p with h | h
  · exact h2 p h hp
  · exact h1 p hl h hp

end OMA.R_oeis_a215642_R1_H2_R1
