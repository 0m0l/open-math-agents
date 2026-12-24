import OMAReductions.R_oeis_a399669_R2_H1_R1
import Mathlib

/-
  Every n with 15001 ≤ n ≤ 15150: if 3 ∤ n and 2n - 1 is composite, 2n + 2 = p + q with primes p, q > 5.
  The leftover is every n > 15150.
-/

namespace OMA.R_oeis_a399669_R2_H1_R1_H4_R1

private theorem exists_15001 (h3 : ¬ 3 ∣ 15001) (hq : ¬ (2 * 15001 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15001 + 2 :=
  ⟨83, 29921, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15002 (h3 : ¬ 3 ∣ 15002) (hq : ¬ (2 * 15002 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15002 + 2 :=
  ⟨17, 29989, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15003 (h3 : ¬ 3 ∣ 15003) (hq : ¬ (2 * 15003 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15003 + 2 :=
  absurd h3 (by decide)
private theorem exists_15004 (h3 : ¬ 3 ∣ 15004) (hq : ¬ (2 * 15004 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15004 + 2 :=
  ⟨83, 29927, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15005 (h3 : ¬ 3 ∣ 15005) (hq : ¬ (2 * 15005 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15005 + 2 :=
  ⟨23, 29989, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15006 (h3 : ¬ 3 ∣ 15006) (hq : ¬ (2 * 15006 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15006 + 2 :=
  absurd h3 (by decide)
private theorem exists_15007 (h3 : ¬ 3 ∣ 15007) (hq : ¬ (2 * 15007 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15007 + 2 :=
  absurd hq (by norm_num)
private theorem exists_15008 (h3 : ¬ 3 ∣ 15008) (hq : ¬ (2 * 15008 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15008 + 2 :=
  ⟨7, 30011, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15009 (h3 : ¬ 3 ∣ 15009) (hq : ¬ (2 * 15009 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15009 + 2 :=
  absurd h3 (by decide)
private theorem exists_15010 (h3 : ¬ 3 ∣ 15010) (hq : ¬ (2 * 15010 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15010 + 2 :=
  ⟨11, 30011, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15011 (h3 : ¬ 3 ∣ 15011) (hq : ¬ (2 * 15011 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15011 + 2 :=
  ⟨11, 30013, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15012 (h3 : ¬ 3 ∣ 15012) (hq : ¬ (2 * 15012 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15012 + 2 :=
  absurd h3 (by decide)
private theorem exists_15013 (h3 : ¬ 3 ∣ 15013) (hq : ¬ (2 * 15013 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15013 + 2 :=
  ⟨17, 30011, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15014 (h3 : ¬ 3 ∣ 15014) (hq : ¬ (2 * 15014 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15014 + 2 :=
  ⟨17, 30013, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15015 (h3 : ¬ 3 ∣ 15015) (hq : ¬ (2 * 15015 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15015 + 2 :=
  absurd h3 (by decide)
private theorem exists_15016 (h3 : ¬ 3 ∣ 15016) (hq : ¬ (2 * 15016 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15016 + 2 :=
  ⟨23, 30011, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15017 (h3 : ¬ 3 ∣ 15017) (hq : ¬ (2 * 15017 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15017 + 2 :=
  ⟨7, 30029, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15018 (h3 : ¬ 3 ∣ 15018) (hq : ¬ (2 * 15018 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15018 + 2 :=
  absurd h3 (by decide)
private theorem exists_15019 (h3 : ¬ 3 ∣ 15019) (hq : ¬ (2 * 15019 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15019 + 2 :=
  ⟨11, 30029, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15020 (h3 : ¬ 3 ∣ 15020) (hq : ¬ (2 * 15020 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15020 + 2 :=
  ⟨13, 30029, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15021 (h3 : ¬ 3 ∣ 15021) (hq : ¬ (2 * 15021 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15021 + 2 :=
  absurd h3 (by decide)
private theorem exists_15022 (h3 : ¬ 3 ∣ 15022) (hq : ¬ (2 * 15022 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15022 + 2 :=
  ⟨17, 30029, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15023 (h3 : ¬ 3 ∣ 15023) (hq : ¬ (2 * 15023 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15023 + 2 :=
  ⟨19, 30029, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15024 (h3 : ¬ 3 ∣ 15024) (hq : ¬ (2 * 15024 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15024 + 2 :=
  absurd h3 (by decide)
private theorem exists_15025 (h3 : ¬ 3 ∣ 15025) (hq : ¬ (2 * 15025 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15025 + 2 :=
  ⟨23, 30029, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15026 (h3 : ¬ 3 ∣ 15026) (hq : ¬ (2 * 15026 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15026 + 2 :=
  ⟨7, 30047, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15027 (h3 : ¬ 3 ∣ 15027) (hq : ¬ (2 * 15027 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15027 + 2 :=
  absurd h3 (by decide)
private theorem exists_15028 (h3 : ¬ 3 ∣ 15028) (hq : ¬ (2 * 15028 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15028 + 2 :=
  ⟨11, 30047, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15029 (h3 : ¬ 3 ∣ 15029) (hq : ¬ (2 * 15029 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15029 + 2 :=
  ⟨13, 30047, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15030 (h3 : ¬ 3 ∣ 15030) (hq : ¬ (2 * 15030 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15030 + 2 :=
  absurd h3 (by decide)
private theorem exists_15031 (h3 : ¬ 3 ∣ 15031) (hq : ¬ (2 * 15031 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15031 + 2 :=
  ⟨17, 30047, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15032 (h3 : ¬ 3 ∣ 15032) (hq : ¬ (2 * 15032 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15032 + 2 :=
  ⟨7, 30059, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15033 (h3 : ¬ 3 ∣ 15033) (hq : ¬ (2 * 15033 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15033 + 2 :=
  absurd h3 (by decide)
private theorem exists_15034 (h3 : ¬ 3 ∣ 15034) (hq : ¬ (2 * 15034 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15034 + 2 :=
  ⟨11, 30059, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15035 (h3 : ¬ 3 ∣ 15035) (hq : ¬ (2 * 15035 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15035 + 2 :=
  ⟨13, 30059, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15036 (h3 : ¬ 3 ∣ 15036) (hq : ¬ (2 * 15036 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15036 + 2 :=
  absurd h3 (by decide)
private theorem exists_15037 (h3 : ¬ 3 ∣ 15037) (hq : ¬ (2 * 15037 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15037 + 2 :=
  ⟨17, 30059, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15038 (h3 : ¬ 3 ∣ 15038) (hq : ¬ (2 * 15038 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15038 + 2 :=
  ⟨7, 30071, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15039 (h3 : ¬ 3 ∣ 15039) (hq : ¬ (2 * 15039 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15039 + 2 :=
  absurd h3 (by decide)
private theorem exists_15040 (h3 : ¬ 3 ∣ 15040) (hq : ¬ (2 * 15040 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15040 + 2 :=
  ⟨11, 30071, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15041 (h3 : ¬ 3 ∣ 15041) (hq : ¬ (2 * 15041 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15041 + 2 :=
  ⟨13, 30071, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15042 (h3 : ¬ 3 ∣ 15042) (hq : ¬ (2 * 15042 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15042 + 2 :=
  absurd h3 (by decide)
private theorem exists_15043 (h3 : ¬ 3 ∣ 15043) (hq : ¬ (2 * 15043 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15043 + 2 :=
  ⟨17, 30071, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15044 (h3 : ¬ 3 ∣ 15044) (hq : ¬ (2 * 15044 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15044 + 2 :=
  ⟨19, 30071, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15045 (h3 : ¬ 3 ∣ 15045) (hq : ¬ (2 * 15045 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15045 + 2 :=
  absurd h3 (by decide)
private theorem exists_15046 (h3 : ¬ 3 ∣ 15046) (hq : ¬ (2 * 15046 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15046 + 2 :=
  absurd hq (by norm_num)
private theorem exists_15047 (h3 : ¬ 3 ∣ 15047) (hq : ¬ (2 * 15047 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15047 + 2 :=
  ⟨7, 30089, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15048 (h3 : ¬ 3 ∣ 15048) (hq : ¬ (2 * 15048 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15048 + 2 :=
  absurd h3 (by decide)
private theorem exists_15049 (h3 : ¬ 3 ∣ 15049) (hq : ¬ (2 * 15049 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15049 + 2 :=
  absurd hq (by norm_num)
private theorem exists_15050 (h3 : ¬ 3 ∣ 15050) (hq : ¬ (2 * 15050 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15050 + 2 :=
  ⟨11, 30091, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15051 (h3 : ¬ 3 ∣ 15051) (hq : ¬ (2 * 15051 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15051 + 2 :=
  absurd h3 (by decide)
private theorem exists_15052 (h3 : ¬ 3 ∣ 15052) (hq : ¬ (2 * 15052 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15052 + 2 :=
  absurd hq (by norm_num)
private theorem exists_15053 (h3 : ¬ 3 ∣ 15053) (hq : ¬ (2 * 15053 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15053 + 2 :=
  ⟨11, 30097, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15054 (h3 : ¬ 3 ∣ 15054) (hq : ¬ (2 * 15054 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15054 + 2 :=
  absurd h3 (by decide)
private theorem exists_15055 (h3 : ¬ 3 ∣ 15055) (hq : ¬ (2 * 15055 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15055 + 2 :=
  absurd hq (by norm_num)
private theorem exists_15056 (h3 : ¬ 3 ∣ 15056) (hq : ¬ (2 * 15056 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15056 + 2 :=
  ⟨11, 30103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15057 (h3 : ¬ 3 ∣ 15057) (hq : ¬ (2 * 15057 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15057 + 2 :=
  absurd h3 (by decide)
private theorem exists_15058 (h3 : ¬ 3 ∣ 15058) (hq : ¬ (2 * 15058 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15058 + 2 :=
  ⟨29, 30089, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15059 (h3 : ¬ 3 ∣ 15059) (hq : ¬ (2 * 15059 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15059 + 2 :=
  ⟨7, 30113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15060 (h3 : ¬ 3 ∣ 15060) (hq : ¬ (2 * 15060 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15060 + 2 :=
  absurd h3 (by decide)
private theorem exists_15061 (h3 : ¬ 3 ∣ 15061) (hq : ¬ (2 * 15061 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15061 + 2 :=
  ⟨11, 30113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15062 (h3 : ¬ 3 ∣ 15062) (hq : ¬ (2 * 15062 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15062 + 2 :=
  ⟨7, 30119, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15063 (h3 : ¬ 3 ∣ 15063) (hq : ¬ (2 * 15063 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15063 + 2 :=
  absurd h3 (by decide)
private theorem exists_15064 (h3 : ¬ 3 ∣ 15064) (hq : ¬ (2 * 15064 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15064 + 2 :=
  ⟨11, 30119, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15065 (h3 : ¬ 3 ∣ 15065) (hq : ¬ (2 * 15065 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15065 + 2 :=
  ⟨13, 30119, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15066 (h3 : ¬ 3 ∣ 15066) (hq : ¬ (2 * 15066 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15066 + 2 :=
  absurd h3 (by decide)
private theorem exists_15067 (h3 : ¬ 3 ∣ 15067) (hq : ¬ (2 * 15067 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15067 + 2 :=
  absurd hq (by norm_num)
private theorem exists_15068 (h3 : ¬ 3 ∣ 15068) (hq : ¬ (2 * 15068 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15068 + 2 :=
  ⟨19, 30119, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15069 (h3 : ¬ 3 ∣ 15069) (hq : ¬ (2 * 15069 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15069 + 2 :=
  absurd h3 (by decide)
private theorem exists_15070 (h3 : ¬ 3 ∣ 15070) (hq : ¬ (2 * 15070 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15070 + 2 :=
  absurd hq (by norm_num)
private theorem exists_15071 (h3 : ¬ 3 ∣ 15071) (hq : ¬ (2 * 15071 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15071 + 2 :=
  ⟨7, 30137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15072 (h3 : ¬ 3 ∣ 15072) (hq : ¬ (2 * 15072 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15072 + 2 :=
  absurd h3 (by decide)
private theorem exists_15073 (h3 : ¬ 3 ∣ 15073) (hq : ¬ (2 * 15073 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15073 + 2 :=
  ⟨11, 30137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15074 (h3 : ¬ 3 ∣ 15074) (hq : ¬ (2 * 15074 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15074 + 2 :=
  ⟨11, 30139, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15075 (h3 : ¬ 3 ∣ 15075) (hq : ¬ (2 * 15075 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15075 + 2 :=
  absurd h3 (by decide)
private theorem exists_15076 (h3 : ¬ 3 ∣ 15076) (hq : ¬ (2 * 15076 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15076 + 2 :=
  ⟨17, 30137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15077 (h3 : ¬ 3 ∣ 15077) (hq : ¬ (2 * 15077 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15077 + 2 :=
  ⟨17, 30139, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15078 (h3 : ¬ 3 ∣ 15078) (hq : ¬ (2 * 15078 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15078 + 2 :=
  absurd h3 (by decide)
private theorem exists_15079 (h3 : ¬ 3 ∣ 15079) (hq : ¬ (2 * 15079 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15079 + 2 :=
  ⟨23, 30137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15080 (h3 : ¬ 3 ∣ 15080) (hq : ¬ (2 * 15080 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15080 + 2 :=
  ⟨23, 30139, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15081 (h3 : ¬ 3 ∣ 15081) (hq : ¬ (2 * 15081 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15081 + 2 :=
  absurd h3 (by decide)
private theorem exists_15082 (h3 : ¬ 3 ∣ 15082) (hq : ¬ (2 * 15082 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15082 + 2 :=
  ⟨29, 30137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15083 (h3 : ¬ 3 ∣ 15083) (hq : ¬ (2 * 15083 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15083 + 2 :=
  ⟨7, 30161, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15084 (h3 : ¬ 3 ∣ 15084) (hq : ¬ (2 * 15084 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15084 + 2 :=
  absurd h3 (by decide)
private theorem exists_15085 (h3 : ¬ 3 ∣ 15085) (hq : ¬ (2 * 15085 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15085 + 2 :=
  absurd hq (by norm_num)
private theorem exists_15086 (h3 : ¬ 3 ∣ 15086) (hq : ¬ (2 * 15086 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15086 + 2 :=
  ⟨13, 30161, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15087 (h3 : ¬ 3 ∣ 15087) (hq : ¬ (2 * 15087 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15087 + 2 :=
  absurd h3 (by decide)
private theorem exists_15088 (h3 : ¬ 3 ∣ 15088) (hq : ¬ (2 * 15088 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15088 + 2 :=
  ⟨17, 30161, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15089 (h3 : ¬ 3 ∣ 15089) (hq : ¬ (2 * 15089 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15089 + 2 :=
  ⟨11, 30169, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15090 (h3 : ¬ 3 ∣ 15090) (hq : ¬ (2 * 15090 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15090 + 2 :=
  absurd h3 (by decide)
private theorem exists_15091 (h3 : ¬ 3 ∣ 15091) (hq : ¬ (2 * 15091 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15091 + 2 :=
  absurd hq (by norm_num)
private theorem exists_15092 (h3 : ¬ 3 ∣ 15092) (hq : ¬ (2 * 15092 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15092 + 2 :=
  ⟨17, 30169, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15093 (h3 : ¬ 3 ∣ 15093) (hq : ¬ (2 * 15093 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15093 + 2 :=
  absurd h3 (by decide)
private theorem exists_15094 (h3 : ¬ 3 ∣ 15094) (hq : ¬ (2 * 15094 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15094 + 2 :=
  absurd hq (by norm_num)
private theorem exists_15095 (h3 : ¬ 3 ∣ 15095) (hq : ¬ (2 * 15095 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15095 + 2 :=
  ⟨11, 30181, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15096 (h3 : ¬ 3 ∣ 15096) (hq : ¬ (2 * 15096 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15096 + 2 :=
  absurd h3 (by decide)
private theorem exists_15097 (h3 : ¬ 3 ∣ 15097) (hq : ¬ (2 * 15097 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15097 + 2 :=
  ⟨59, 30137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15098 (h3 : ¬ 3 ∣ 15098) (hq : ¬ (2 * 15098 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15098 + 2 :=
  ⟨11, 30187, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15099 (h3 : ¬ 3 ∣ 15099) (hq : ¬ (2 * 15099 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15099 + 2 :=
  absurd h3 (by decide)
private theorem exists_15100 (h3 : ¬ 3 ∣ 15100) (hq : ¬ (2 * 15100 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15100 + 2 :=
  ⟨41, 30161, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15101 (h3 : ¬ 3 ∣ 15101) (hq : ¬ (2 * 15101 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15101 + 2 :=
  ⟨7, 30197, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15102 (h3 : ¬ 3 ∣ 15102) (hq : ¬ (2 * 15102 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15102 + 2 :=
  absurd h3 (by decide)
private theorem exists_15103 (h3 : ¬ 3 ∣ 15103) (hq : ¬ (2 * 15103 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15103 + 2 :=
  ⟨11, 30197, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15104 (h3 : ¬ 3 ∣ 15104) (hq : ¬ (2 * 15104 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15104 + 2 :=
  ⟨7, 30203, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15105 (h3 : ¬ 3 ∣ 15105) (hq : ¬ (2 * 15105 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15105 + 2 :=
  absurd h3 (by decide)
private theorem exists_15106 (h3 : ¬ 3 ∣ 15106) (hq : ¬ (2 * 15106 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15106 + 2 :=
  absurd hq (by norm_num)
private theorem exists_15107 (h3 : ¬ 3 ∣ 15107) (hq : ¬ (2 * 15107 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15107 + 2 :=
  ⟨13, 30203, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15108 (h3 : ¬ 3 ∣ 15108) (hq : ¬ (2 * 15108 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15108 + 2 :=
  absurd h3 (by decide)
private theorem exists_15109 (h3 : ¬ 3 ∣ 15109) (hq : ¬ (2 * 15109 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15109 + 2 :=
  ⟨17, 30203, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15110 (h3 : ¬ 3 ∣ 15110) (hq : ¬ (2 * 15110 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15110 + 2 :=
  ⟨11, 30211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15111 (h3 : ¬ 3 ∣ 15111) (hq : ¬ (2 * 15111 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15111 + 2 :=
  absurd h3 (by decide)
private theorem exists_15112 (h3 : ¬ 3 ∣ 15112) (hq : ¬ (2 * 15112 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15112 + 2 :=
  absurd hq (by norm_num)
private theorem exists_15113 (h3 : ¬ 3 ∣ 15113) (hq : ¬ (2 * 15113 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15113 + 2 :=
  ⟨17, 30211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15114 (h3 : ¬ 3 ∣ 15114) (hq : ¬ (2 * 15114 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15114 + 2 :=
  absurd h3 (by decide)
private theorem exists_15115 (h3 : ¬ 3 ∣ 15115) (hq : ¬ (2 * 15115 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15115 + 2 :=
  ⟨29, 30203, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15116 (h3 : ¬ 3 ∣ 15116) (hq : ¬ (2 * 15116 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15116 + 2 :=
  ⟨11, 30223, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15117 (h3 : ¬ 3 ∣ 15117) (hq : ¬ (2 * 15117 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15117 + 2 :=
  absurd h3 (by decide)
private theorem exists_15118 (h3 : ¬ 3 ∣ 15118) (hq : ¬ (2 * 15118 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15118 + 2 :=
  ⟨41, 30197, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15119 (h3 : ¬ 3 ∣ 15119) (hq : ¬ (2 * 15119 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15119 + 2 :=
  ⟨17, 30223, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15120 (h3 : ¬ 3 ∣ 15120) (hq : ¬ (2 * 15120 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15120 + 2 :=
  absurd h3 (by decide)
private theorem exists_15121 (h3 : ¬ 3 ∣ 15121) (hq : ¬ (2 * 15121 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15121 + 2 :=
  absurd hq (by norm_num)
private theorem exists_15122 (h3 : ¬ 3 ∣ 15122) (hq : ¬ (2 * 15122 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15122 + 2 :=
  ⟨23, 30223, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15123 (h3 : ¬ 3 ∣ 15123) (hq : ¬ (2 * 15123 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15123 + 2 :=
  absurd h3 (by decide)
private theorem exists_15124 (h3 : ¬ 3 ∣ 15124) (hq : ¬ (2 * 15124 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15124 + 2 :=
  ⟨47, 30203, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15125 (h3 : ¬ 3 ∣ 15125) (hq : ¬ (2 * 15125 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15125 + 2 :=
  ⟨11, 30241, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15126 (h3 : ¬ 3 ∣ 15126) (hq : ¬ (2 * 15126 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15126 + 2 :=
  absurd h3 (by decide)
private theorem exists_15127 (h3 : ¬ 3 ∣ 15127) (hq : ¬ (2 * 15127 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15127 + 2 :=
  absurd hq (by norm_num)
private theorem exists_15128 (h3 : ¬ 3 ∣ 15128) (hq : ¬ (2 * 15128 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15128 + 2 :=
  ⟨17, 30241, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15129 (h3 : ¬ 3 ∣ 15129) (hq : ¬ (2 * 15129 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15129 + 2 :=
  absurd h3 (by decide)
private theorem exists_15130 (h3 : ¬ 3 ∣ 15130) (hq : ¬ (2 * 15130 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15130 + 2 :=
  absurd hq (by norm_num)
private theorem exists_15131 (h3 : ¬ 3 ∣ 15131) (hq : ¬ (2 * 15131 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15131 + 2 :=
  ⟨11, 30253, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15132 (h3 : ¬ 3 ∣ 15132) (hq : ¬ (2 * 15132 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15132 + 2 :=
  absurd h3 (by decide)
private theorem exists_15133 (h3 : ¬ 3 ∣ 15133) (hq : ¬ (2 * 15133 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15133 + 2 :=
  ⟨71, 30197, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15134 (h3 : ¬ 3 ∣ 15134) (hq : ¬ (2 * 15134 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15134 + 2 :=
  ⟨11, 30259, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15135 (h3 : ¬ 3 ∣ 15135) (hq : ¬ (2 * 15135 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15135 + 2 :=
  absurd h3 (by decide)
private theorem exists_15136 (h3 : ¬ 3 ∣ 15136) (hq : ¬ (2 * 15136 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15136 + 2 :=
  absurd hq (by norm_num)
private theorem exists_15137 (h3 : ¬ 3 ∣ 15137) (hq : ¬ (2 * 15137 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15137 + 2 :=
  ⟨7, 30269, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15138 (h3 : ¬ 3 ∣ 15138) (hq : ¬ (2 * 15138 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15138 + 2 :=
  absurd h3 (by decide)
private theorem exists_15139 (h3 : ¬ 3 ∣ 15139) (hq : ¬ (2 * 15139 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15139 + 2 :=
  ⟨11, 30269, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15140 (h3 : ¬ 3 ∣ 15140) (hq : ¬ (2 * 15140 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15140 + 2 :=
  ⟨11, 30271, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15141 (h3 : ¬ 3 ∣ 15141) (hq : ¬ (2 * 15141 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15141 + 2 :=
  absurd h3 (by decide)
private theorem exists_15142 (h3 : ¬ 3 ∣ 15142) (hq : ¬ (2 * 15142 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15142 + 2 :=
  ⟨17, 30269, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15143 (h3 : ¬ 3 ∣ 15143) (hq : ¬ (2 * 15143 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15143 + 2 :=
  ⟨17, 30271, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15144 (h3 : ¬ 3 ∣ 15144) (hq : ¬ (2 * 15144 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15144 + 2 :=
  absurd h3 (by decide)
private theorem exists_15145 (h3 : ¬ 3 ∣ 15145) (hq : ¬ (2 * 15145 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15145 + 2 :=
  ⟨23, 30269, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15146 (h3 : ¬ 3 ∣ 15146) (hq : ¬ (2 * 15146 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15146 + 2 :=
  ⟨23, 30271, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15147 (h3 : ¬ 3 ∣ 15147) (hq : ¬ (2 * 15147 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15147 + 2 :=
  absurd h3 (by decide)
private theorem exists_15148 (h3 : ¬ 3 ∣ 15148) (hq : ¬ (2 * 15148 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15148 + 2 :=
  ⟨29, 30269, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15149 (h3 : ¬ 3 ∣ 15149) (hq : ¬ (2 * 15149 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15149 + 2 :=
  ⟨7, 30293, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15150 (h3 : ¬ 3 ∣ 15150) (hq : ¬ (2 * 15150 - 1).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * 15150 + 2 :=
  absurd h3 (by decide)
private theorem exists_block_15001_15020 (n : ℕ) (hlo : 15001 ≤ n) (hhi : n ≤ 15020) (h3 : ¬ 3 ∣ n) (hq : ¬ (2 * n - 1).Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * n + 2 := by
  interval_cases n
  · exact exists_15001 h3 hq
  · exact exists_15002 h3 hq
  · exact exists_15003 h3 hq
  · exact exists_15004 h3 hq
  · exact exists_15005 h3 hq
  · exact exists_15006 h3 hq
  · exact exists_15007 h3 hq
  · exact exists_15008 h3 hq
  · exact exists_15009 h3 hq
  · exact exists_15010 h3 hq
  · exact exists_15011 h3 hq
  · exact exists_15012 h3 hq
  · exact exists_15013 h3 hq
  · exact exists_15014 h3 hq
  · exact exists_15015 h3 hq
  · exact exists_15016 h3 hq
  · exact exists_15017 h3 hq
  · exact exists_15018 h3 hq
  · exact exists_15019 h3 hq
  · exact exists_15020 h3 hq
private theorem exists_block_15021_15040 (n : ℕ) (hlo : 15021 ≤ n) (hhi : n ≤ 15040) (h3 : ¬ 3 ∣ n) (hq : ¬ (2 * n - 1).Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * n + 2 := by
  interval_cases n
  · exact exists_15021 h3 hq
  · exact exists_15022 h3 hq
  · exact exists_15023 h3 hq
  · exact exists_15024 h3 hq
  · exact exists_15025 h3 hq
  · exact exists_15026 h3 hq
  · exact exists_15027 h3 hq
  · exact exists_15028 h3 hq
  · exact exists_15029 h3 hq
  · exact exists_15030 h3 hq
  · exact exists_15031 h3 hq
  · exact exists_15032 h3 hq
  · exact exists_15033 h3 hq
  · exact exists_15034 h3 hq
  · exact exists_15035 h3 hq
  · exact exists_15036 h3 hq
  · exact exists_15037 h3 hq
  · exact exists_15038 h3 hq
  · exact exists_15039 h3 hq
  · exact exists_15040 h3 hq
private theorem exists_block_15041_15060 (n : ℕ) (hlo : 15041 ≤ n) (hhi : n ≤ 15060) (h3 : ¬ 3 ∣ n) (hq : ¬ (2 * n - 1).Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * n + 2 := by
  interval_cases n
  · exact exists_15041 h3 hq
  · exact exists_15042 h3 hq
  · exact exists_15043 h3 hq
  · exact exists_15044 h3 hq
  · exact exists_15045 h3 hq
  · exact exists_15046 h3 hq
  · exact exists_15047 h3 hq
  · exact exists_15048 h3 hq
  · exact exists_15049 h3 hq
  · exact exists_15050 h3 hq
  · exact exists_15051 h3 hq
  · exact exists_15052 h3 hq
  · exact exists_15053 h3 hq
  · exact exists_15054 h3 hq
  · exact exists_15055 h3 hq
  · exact exists_15056 h3 hq
  · exact exists_15057 h3 hq
  · exact exists_15058 h3 hq
  · exact exists_15059 h3 hq
  · exact exists_15060 h3 hq
private theorem exists_block_15061_15080 (n : ℕ) (hlo : 15061 ≤ n) (hhi : n ≤ 15080) (h3 : ¬ 3 ∣ n) (hq : ¬ (2 * n - 1).Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * n + 2 := by
  interval_cases n
  · exact exists_15061 h3 hq
  · exact exists_15062 h3 hq
  · exact exists_15063 h3 hq
  · exact exists_15064 h3 hq
  · exact exists_15065 h3 hq
  · exact exists_15066 h3 hq
  · exact exists_15067 h3 hq
  · exact exists_15068 h3 hq
  · exact exists_15069 h3 hq
  · exact exists_15070 h3 hq
  · exact exists_15071 h3 hq
  · exact exists_15072 h3 hq
  · exact exists_15073 h3 hq
  · exact exists_15074 h3 hq
  · exact exists_15075 h3 hq
  · exact exists_15076 h3 hq
  · exact exists_15077 h3 hq
  · exact exists_15078 h3 hq
  · exact exists_15079 h3 hq
  · exact exists_15080 h3 hq
private theorem exists_block_15081_15100 (n : ℕ) (hlo : 15081 ≤ n) (hhi : n ≤ 15100) (h3 : ¬ 3 ∣ n) (hq : ¬ (2 * n - 1).Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * n + 2 := by
  interval_cases n
  · exact exists_15081 h3 hq
  · exact exists_15082 h3 hq
  · exact exists_15083 h3 hq
  · exact exists_15084 h3 hq
  · exact exists_15085 h3 hq
  · exact exists_15086 h3 hq
  · exact exists_15087 h3 hq
  · exact exists_15088 h3 hq
  · exact exists_15089 h3 hq
  · exact exists_15090 h3 hq
  · exact exists_15091 h3 hq
  · exact exists_15092 h3 hq
  · exact exists_15093 h3 hq
  · exact exists_15094 h3 hq
  · exact exists_15095 h3 hq
  · exact exists_15096 h3 hq
  · exact exists_15097 h3 hq
  · exact exists_15098 h3 hq
  · exact exists_15099 h3 hq
  · exact exists_15100 h3 hq
private theorem exists_block_15101_15120 (n : ℕ) (hlo : 15101 ≤ n) (hhi : n ≤ 15120) (h3 : ¬ 3 ∣ n) (hq : ¬ (2 * n - 1).Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * n + 2 := by
  interval_cases n
  · exact exists_15101 h3 hq
  · exact exists_15102 h3 hq
  · exact exists_15103 h3 hq
  · exact exists_15104 h3 hq
  · exact exists_15105 h3 hq
  · exact exists_15106 h3 hq
  · exact exists_15107 h3 hq
  · exact exists_15108 h3 hq
  · exact exists_15109 h3 hq
  · exact exists_15110 h3 hq
  · exact exists_15111 h3 hq
  · exact exists_15112 h3 hq
  · exact exists_15113 h3 hq
  · exact exists_15114 h3 hq
  · exact exists_15115 h3 hq
  · exact exists_15116 h3 hq
  · exact exists_15117 h3 hq
  · exact exists_15118 h3 hq
  · exact exists_15119 h3 hq
  · exact exists_15120 h3 hq
private theorem exists_block_15121_15140 (n : ℕ) (hlo : 15121 ≤ n) (hhi : n ≤ 15140) (h3 : ¬ 3 ∣ n) (hq : ¬ (2 * n - 1).Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * n + 2 := by
  interval_cases n
  · exact exists_15121 h3 hq
  · exact exists_15122 h3 hq
  · exact exists_15123 h3 hq
  · exact exists_15124 h3 hq
  · exact exists_15125 h3 hq
  · exact exists_15126 h3 hq
  · exact exists_15127 h3 hq
  · exact exists_15128 h3 hq
  · exact exists_15129 h3 hq
  · exact exists_15130 h3 hq
  · exact exists_15131 h3 hq
  · exact exists_15132 h3 hq
  · exact exists_15133 h3 hq
  · exact exists_15134 h3 hq
  · exact exists_15135 h3 hq
  · exact exists_15136 h3 hq
  · exact exists_15137 h3 hq
  · exact exists_15138 h3 hq
  · exact exists_15139 h3 hq
  · exact exists_15140 h3 hq
private theorem exists_block_15141_15150 (n : ℕ) (hlo : 15141 ≤ n) (hhi : n ≤ 15150) (h3 : ¬ 3 ∣ n) (hq : ¬ (2 * n - 1).Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * n + 2 := by
  interval_cases n
  · exact exists_15141 h3 hq
  · exact exists_15142 h3 hq
  · exact exists_15143 h3 hq
  · exact exists_15144 h3 hq
  · exact exists_15145 h3 hq
  · exact exists_15146 h3 hq
  · exact exists_15147 h3 hq
  · exact exists_15148 h3 hq
  · exact exists_15149 h3 hq
  · exact exists_15150 h3 hq

private theorem exists_of_range (n : ℕ) (hn : 15000 < n) (hN : n ≤ 15150) (h3 : ¬ 3 ∣ n) (hq : ¬ (2 * n - 1).Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * n + 2 := by
  rcases Nat.lt_or_ge n 15021 with h15021 | h15021
  · exact exists_block_15001_15020 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h15021) h3 hq
  rcases Nat.lt_or_ge n 15041 with h15041 | h15041
  · exact exists_block_15021_15040 n h15021 (Nat.lt_succ_iff.mp h15041) h3 hq
  rcases Nat.lt_or_ge n 15061 with h15061 | h15061
  · exact exists_block_15041_15060 n h15041 (Nat.lt_succ_iff.mp h15061) h3 hq
  rcases Nat.lt_or_ge n 15081 with h15081 | h15081
  · exact exists_block_15061_15080 n h15061 (Nat.lt_succ_iff.mp h15081) h3 hq
  rcases Nat.lt_or_ge n 15101 with h15101 | h15101
  · exact exists_block_15081_15100 n h15081 (Nat.lt_succ_iff.mp h15101) h3 hq
  rcases Nat.lt_or_ge n 15121 with h15121 | h15121
  · exact exists_block_15101_15120 n h15101 (Nat.lt_succ_iff.mp h15121) h3 hq
  rcases Nat.lt_or_ge n 15141 with h15141 | h15141
  · exact exists_block_15121_15140 n h15121 (Nat.lt_succ_iff.mp h15141) h3 hq
  exact exists_block_15141_15150 n h15141 hN h3 hq

def H1 : Prop :=
  ∀ n : ℕ, 15000 < n → n ≤ 15150 → ¬ 3 ∣ n → ¬ (2 * n - 1).Prime → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * n + 2

def H2 : Prop :=
  ∀ n : ℕ, 15150 < n → ¬ 3 ∣ n → ¬ (2 * n - 1).Prime → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * n + 2

theorem H1_holds : H1 := by
  intro n hn hN h3 hq
  exact exists_of_range n hn hN h3 hq

theorem main : H1 → H2 → OMA.R_oeis_a399669_R2_H1_R1.H4 := by
  intro h1 h2 n hl h3 hq
  rcases Nat.lt_or_ge 15150 n with h | h
  · exact h2 n h h3 hq
  · exact h1 n hl h h3 hq

end OMA.R_oeis_a399669_R2_H1_R1_H4_R1
