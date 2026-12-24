import OMAReductions.R_mse_4571438_R1
import Mathlib

/-
  Every q with 30001 ≤ q ≤ 30150: if q is prime, q = 3(p₁ - 1) + p₂ with odd primes p₁, p₂.
  The leftover is every q > 30150.
-/

namespace OMA.R_mse_4571438_R1_H2_R1

private theorem exists_30001 (hp : Nat.Prime 30001) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30001 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30002 (hp : Nat.Prime 30002) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30002 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30003 (hp : Nat.Prime 30003) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30003 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30004 (hp : Nat.Prime 30004) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30004 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30005 (hp : Nat.Prime 30005) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30005 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30006 (hp : Nat.Prime 30006) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30006 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30007 (hp : Nat.Prime 30007) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30007 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30008 (hp : Nat.Prime 30008) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30008 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30009 (hp : Nat.Prime 30009) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30009 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30010 (hp : Nat.Prime 30010) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30010 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30011 (hp : Nat.Prime 30011) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30011 = 3 * (p₁ - 1) + p₂ :=
  ⟨29, 29927, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_30012 (hp : Nat.Prime 30012) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30012 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30013 (hp : Nat.Prime 30013) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30013 = 3 * (p₁ - 1) + p₂ :=
  ⟨11, 29983, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_30014 (hp : Nat.Prime 30014) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30014 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30015 (hp : Nat.Prime 30015) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30015 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30016 (hp : Nat.Prime 30016) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30016 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30017 (hp : Nat.Prime 30017) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30017 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30018 (hp : Nat.Prime 30018) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30018 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30019 (hp : Nat.Prime 30019) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30019 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30020 (hp : Nat.Prime 30020) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30020 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30021 (hp : Nat.Prime 30021) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30021 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30022 (hp : Nat.Prime 30022) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30022 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30023 (hp : Nat.Prime 30023) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30023 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30024 (hp : Nat.Prime 30024) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30024 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30025 (hp : Nat.Prime 30025) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30025 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30026 (hp : Nat.Prime 30026) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30026 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30027 (hp : Nat.Prime 30027) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30027 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30028 (hp : Nat.Prime 30028) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30028 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30029 (hp : Nat.Prime 30029) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30029 = 3 * (p₁ - 1) + p₂ :=
  ⟨7, 30011, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_30030 (hp : Nat.Prime 30030) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30030 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30031 (hp : Nat.Prime 30031) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30031 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30032 (hp : Nat.Prime 30032) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30032 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30033 (hp : Nat.Prime 30033) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30033 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30034 (hp : Nat.Prime 30034) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30034 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30035 (hp : Nat.Prime 30035) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30035 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30036 (hp : Nat.Prime 30036) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30036 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30037 (hp : Nat.Prime 30037) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30037 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30038 (hp : Nat.Prime 30038) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30038 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30039 (hp : Nat.Prime 30039) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30039 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30040 (hp : Nat.Prime 30040) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30040 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30041 (hp : Nat.Prime 30041) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30041 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30042 (hp : Nat.Prime 30042) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30042 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30043 (hp : Nat.Prime 30043) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30043 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30044 (hp : Nat.Prime 30044) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30044 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30045 (hp : Nat.Prime 30045) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30045 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30046 (hp : Nat.Prime 30046) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30046 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30047 (hp : Nat.Prime 30047) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30047 = 3 * (p₁ - 1) + p₂ :=
  ⟨7, 30029, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_30048 (hp : Nat.Prime 30048) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30048 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30049 (hp : Nat.Prime 30049) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30049 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30050 (hp : Nat.Prime 30050) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30050 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30051 (hp : Nat.Prime 30051) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30051 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30052 (hp : Nat.Prime 30052) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30052 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30053 (hp : Nat.Prime 30053) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30053 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30054 (hp : Nat.Prime 30054) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30054 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30055 (hp : Nat.Prime 30055) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30055 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30056 (hp : Nat.Prime 30056) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30056 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30057 (hp : Nat.Prime 30057) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30057 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30058 (hp : Nat.Prime 30058) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30058 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30059 (hp : Nat.Prime 30059) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30059 = 3 * (p₁ - 1) + p₂ :=
  ⟨5, 30047, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_30060 (hp : Nat.Prime 30060) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30060 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30061 (hp : Nat.Prime 30061) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30061 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30062 (hp : Nat.Prime 30062) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30062 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30063 (hp : Nat.Prime 30063) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30063 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30064 (hp : Nat.Prime 30064) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30064 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30065 (hp : Nat.Prime 30065) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30065 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30066 (hp : Nat.Prime 30066) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30066 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30067 (hp : Nat.Prime 30067) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30067 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30068 (hp : Nat.Prime 30068) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30068 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30069 (hp : Nat.Prime 30069) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30069 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30070 (hp : Nat.Prime 30070) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30070 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30071 (hp : Nat.Prime 30071) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30071 = 3 * (p₁ - 1) + p₂ :=
  ⟨5, 30059, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_30072 (hp : Nat.Prime 30072) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30072 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30073 (hp : Nat.Prime 30073) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30073 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30074 (hp : Nat.Prime 30074) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30074 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30075 (hp : Nat.Prime 30075) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30075 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30076 (hp : Nat.Prime 30076) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30076 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30077 (hp : Nat.Prime 30077) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30077 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30078 (hp : Nat.Prime 30078) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30078 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30079 (hp : Nat.Prime 30079) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30079 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30080 (hp : Nat.Prime 30080) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30080 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30081 (hp : Nat.Prime 30081) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30081 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30082 (hp : Nat.Prime 30082) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30082 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30083 (hp : Nat.Prime 30083) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30083 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30084 (hp : Nat.Prime 30084) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30084 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30085 (hp : Nat.Prime 30085) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30085 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30086 (hp : Nat.Prime 30086) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30086 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30087 (hp : Nat.Prime 30087) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30087 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30088 (hp : Nat.Prime 30088) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30088 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30089 (hp : Nat.Prime 30089) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30089 = 3 * (p₁ - 1) + p₂ :=
  ⟨7, 30071, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_30090 (hp : Nat.Prime 30090) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30090 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30091 (hp : Nat.Prime 30091) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30091 = 3 * (p₁ - 1) + p₂ :=
  ⟨37, 29983, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_30092 (hp : Nat.Prime 30092) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30092 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30093 (hp : Nat.Prime 30093) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30093 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30094 (hp : Nat.Prime 30094) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30094 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30095 (hp : Nat.Prime 30095) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30095 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30096 (hp : Nat.Prime 30096) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30096 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30097 (hp : Nat.Prime 30097) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30097 = 3 * (p₁ - 1) + p₂ :=
  ⟨3, 30091, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_30098 (hp : Nat.Prime 30098) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30098 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30099 (hp : Nat.Prime 30099) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30099 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30100 (hp : Nat.Prime 30100) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30100 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30101 (hp : Nat.Prime 30101) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30101 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30102 (hp : Nat.Prime 30102) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30102 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30103 (hp : Nat.Prime 30103) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30103 = 3 * (p₁ - 1) + p₂ :=
  ⟨3, 30097, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_30104 (hp : Nat.Prime 30104) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30104 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30105 (hp : Nat.Prime 30105) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30105 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30106 (hp : Nat.Prime 30106) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30106 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30107 (hp : Nat.Prime 30107) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30107 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30108 (hp : Nat.Prime 30108) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30108 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30109 (hp : Nat.Prime 30109) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30109 = 3 * (p₁ - 1) + p₂ :=
  ⟨3, 30103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_30110 (hp : Nat.Prime 30110) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30110 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30111 (hp : Nat.Prime 30111) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30111 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30112 (hp : Nat.Prime 30112) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30112 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30113 (hp : Nat.Prime 30113) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30113 = 3 * (p₁ - 1) + p₂ :=
  ⟨19, 30059, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_30114 (hp : Nat.Prime 30114) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30114 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30115 (hp : Nat.Prime 30115) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30115 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30116 (hp : Nat.Prime 30116) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30116 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30117 (hp : Nat.Prime 30117) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30117 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30118 (hp : Nat.Prime 30118) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30118 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30119 (hp : Nat.Prime 30119) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30119 = 3 * (p₁ - 1) + p₂ :=
  ⟨3, 30113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_30120 (hp : Nat.Prime 30120) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30120 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30121 (hp : Nat.Prime 30121) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30121 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30122 (hp : Nat.Prime 30122) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30122 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30123 (hp : Nat.Prime 30123) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30123 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30124 (hp : Nat.Prime 30124) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30124 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30125 (hp : Nat.Prime 30125) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30125 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30126 (hp : Nat.Prime 30126) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30126 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30127 (hp : Nat.Prime 30127) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30127 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30128 (hp : Nat.Prime 30128) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30128 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30129 (hp : Nat.Prime 30129) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30129 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30130 (hp : Nat.Prime 30130) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30130 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30131 (hp : Nat.Prime 30131) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30131 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30132 (hp : Nat.Prime 30132) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30132 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30133 (hp : Nat.Prime 30133) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30133 = 3 * (p₁ - 1) + p₂ :=
  ⟨11, 30103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_30134 (hp : Nat.Prime 30134) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30134 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30135 (hp : Nat.Prime 30135) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30135 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30136 (hp : Nat.Prime 30136) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30136 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30137 (hp : Nat.Prime 30137) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30137 = 3 * (p₁ - 1) + p₂ :=
  ⟨7, 30119, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_30138 (hp : Nat.Prime 30138) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30138 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30139 (hp : Nat.Prime 30139) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30139 = 3 * (p₁ - 1) + p₂ :=
  ⟨3, 30133, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_30140 (hp : Nat.Prime 30140) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30140 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30141 (hp : Nat.Prime 30141) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30141 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30142 (hp : Nat.Prime 30142) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30142 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30143 (hp : Nat.Prime 30143) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30143 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30144 (hp : Nat.Prime 30144) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30144 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30145 (hp : Nat.Prime 30145) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30145 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30146 (hp : Nat.Prime 30146) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30146 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30147 (hp : Nat.Prime 30147) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30147 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30148 (hp : Nat.Prime 30148) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30148 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30149 (hp : Nat.Prime 30149) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30149 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_30150 (hp : Nat.Prime 30150) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ 30150 = 3 * (p₁ - 1) + p₂ :=
  absurd hp (by norm_num)
private theorem exists_block_30001_30020 (q : ℕ) (hlo : 30001 ≤ q) (hhi : q ≤ 30020) (hp : q.Prime) :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ q = 3 * (p₁ - 1) + p₂ := by
  interval_cases q
  · exact exists_30001 hp
  · exact exists_30002 hp
  · exact exists_30003 hp
  · exact exists_30004 hp
  · exact exists_30005 hp
  · exact exists_30006 hp
  · exact exists_30007 hp
  · exact exists_30008 hp
  · exact exists_30009 hp
  · exact exists_30010 hp
  · exact exists_30011 hp
  · exact exists_30012 hp
  · exact exists_30013 hp
  · exact exists_30014 hp
  · exact exists_30015 hp
  · exact exists_30016 hp
  · exact exists_30017 hp
  · exact exists_30018 hp
  · exact exists_30019 hp
  · exact exists_30020 hp
private theorem exists_block_30021_30040 (q : ℕ) (hlo : 30021 ≤ q) (hhi : q ≤ 30040) (hp : q.Prime) :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ q = 3 * (p₁ - 1) + p₂ := by
  interval_cases q
  · exact exists_30021 hp
  · exact exists_30022 hp
  · exact exists_30023 hp
  · exact exists_30024 hp
  · exact exists_30025 hp
  · exact exists_30026 hp
  · exact exists_30027 hp
  · exact exists_30028 hp
  · exact exists_30029 hp
  · exact exists_30030 hp
  · exact exists_30031 hp
  · exact exists_30032 hp
  · exact exists_30033 hp
  · exact exists_30034 hp
  · exact exists_30035 hp
  · exact exists_30036 hp
  · exact exists_30037 hp
  · exact exists_30038 hp
  · exact exists_30039 hp
  · exact exists_30040 hp
private theorem exists_block_30041_30060 (q : ℕ) (hlo : 30041 ≤ q) (hhi : q ≤ 30060) (hp : q.Prime) :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ q = 3 * (p₁ - 1) + p₂ := by
  interval_cases q
  · exact exists_30041 hp
  · exact exists_30042 hp
  · exact exists_30043 hp
  · exact exists_30044 hp
  · exact exists_30045 hp
  · exact exists_30046 hp
  · exact exists_30047 hp
  · exact exists_30048 hp
  · exact exists_30049 hp
  · exact exists_30050 hp
  · exact exists_30051 hp
  · exact exists_30052 hp
  · exact exists_30053 hp
  · exact exists_30054 hp
  · exact exists_30055 hp
  · exact exists_30056 hp
  · exact exists_30057 hp
  · exact exists_30058 hp
  · exact exists_30059 hp
  · exact exists_30060 hp
private theorem exists_block_30061_30080 (q : ℕ) (hlo : 30061 ≤ q) (hhi : q ≤ 30080) (hp : q.Prime) :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ q = 3 * (p₁ - 1) + p₂ := by
  interval_cases q
  · exact exists_30061 hp
  · exact exists_30062 hp
  · exact exists_30063 hp
  · exact exists_30064 hp
  · exact exists_30065 hp
  · exact exists_30066 hp
  · exact exists_30067 hp
  · exact exists_30068 hp
  · exact exists_30069 hp
  · exact exists_30070 hp
  · exact exists_30071 hp
  · exact exists_30072 hp
  · exact exists_30073 hp
  · exact exists_30074 hp
  · exact exists_30075 hp
  · exact exists_30076 hp
  · exact exists_30077 hp
  · exact exists_30078 hp
  · exact exists_30079 hp
  · exact exists_30080 hp
private theorem exists_block_30081_30100 (q : ℕ) (hlo : 30081 ≤ q) (hhi : q ≤ 30100) (hp : q.Prime) :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ q = 3 * (p₁ - 1) + p₂ := by
  interval_cases q
  · exact exists_30081 hp
  · exact exists_30082 hp
  · exact exists_30083 hp
  · exact exists_30084 hp
  · exact exists_30085 hp
  · exact exists_30086 hp
  · exact exists_30087 hp
  · exact exists_30088 hp
  · exact exists_30089 hp
  · exact exists_30090 hp
  · exact exists_30091 hp
  · exact exists_30092 hp
  · exact exists_30093 hp
  · exact exists_30094 hp
  · exact exists_30095 hp
  · exact exists_30096 hp
  · exact exists_30097 hp
  · exact exists_30098 hp
  · exact exists_30099 hp
  · exact exists_30100 hp
private theorem exists_block_30101_30120 (q : ℕ) (hlo : 30101 ≤ q) (hhi : q ≤ 30120) (hp : q.Prime) :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ q = 3 * (p₁ - 1) + p₂ := by
  interval_cases q
  · exact exists_30101 hp
  · exact exists_30102 hp
  · exact exists_30103 hp
  · exact exists_30104 hp
  · exact exists_30105 hp
  · exact exists_30106 hp
  · exact exists_30107 hp
  · exact exists_30108 hp
  · exact exists_30109 hp
  · exact exists_30110 hp
  · exact exists_30111 hp
  · exact exists_30112 hp
  · exact exists_30113 hp
  · exact exists_30114 hp
  · exact exists_30115 hp
  · exact exists_30116 hp
  · exact exists_30117 hp
  · exact exists_30118 hp
  · exact exists_30119 hp
  · exact exists_30120 hp
private theorem exists_block_30121_30140 (q : ℕ) (hlo : 30121 ≤ q) (hhi : q ≤ 30140) (hp : q.Prime) :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ q = 3 * (p₁ - 1) + p₂ := by
  interval_cases q
  · exact exists_30121 hp
  · exact exists_30122 hp
  · exact exists_30123 hp
  · exact exists_30124 hp
  · exact exists_30125 hp
  · exact exists_30126 hp
  · exact exists_30127 hp
  · exact exists_30128 hp
  · exact exists_30129 hp
  · exact exists_30130 hp
  · exact exists_30131 hp
  · exact exists_30132 hp
  · exact exists_30133 hp
  · exact exists_30134 hp
  · exact exists_30135 hp
  · exact exists_30136 hp
  · exact exists_30137 hp
  · exact exists_30138 hp
  · exact exists_30139 hp
  · exact exists_30140 hp
private theorem exists_block_30141_30150 (q : ℕ) (hlo : 30141 ≤ q) (hhi : q ≤ 30150) (hp : q.Prime) :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ q = 3 * (p₁ - 1) + p₂ := by
  interval_cases q
  · exact exists_30141 hp
  · exact exists_30142 hp
  · exact exists_30143 hp
  · exact exists_30144 hp
  · exact exists_30145 hp
  · exact exists_30146 hp
  · exact exists_30147 hp
  · exact exists_30148 hp
  · exact exists_30149 hp
  · exact exists_30150 hp

private theorem exists_of_range (q : ℕ) (hn : 30000 < q) (hN : q ≤ 30150) (hp : q.Prime) :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ q = 3 * (p₁ - 1) + p₂ := by
  rcases Nat.lt_or_ge q 30021 with h30021 | h30021
  · exact exists_block_30001_30020 q (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h30021) hp
  rcases Nat.lt_or_ge q 30041 with h30041 | h30041
  · exact exists_block_30021_30040 q h30021 (Nat.lt_succ_iff.mp h30041) hp
  rcases Nat.lt_or_ge q 30061 with h30061 | h30061
  · exact exists_block_30041_30060 q h30041 (Nat.lt_succ_iff.mp h30061) hp
  rcases Nat.lt_or_ge q 30081 with h30081 | h30081
  · exact exists_block_30061_30080 q h30061 (Nat.lt_succ_iff.mp h30081) hp
  rcases Nat.lt_or_ge q 30101 with h30101 | h30101
  · exact exists_block_30081_30100 q h30081 (Nat.lt_succ_iff.mp h30101) hp
  rcases Nat.lt_or_ge q 30121 with h30121 | h30121
  · exact exists_block_30101_30120 q h30101 (Nat.lt_succ_iff.mp h30121) hp
  rcases Nat.lt_or_ge q 30141 with h30141 | h30141
  · exact exists_block_30121_30140 q h30121 (Nat.lt_succ_iff.mp h30141) hp
  exact exists_block_30141_30150 q h30141 hN hp

def H1 : Prop :=
  ∀ q : ℕ, 30000 < q → q ≤ 30150 → q.Prime → ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ q = 3 * (p₁ - 1) + p₂

def H2 : Prop :=
  ∀ q : ℕ, 30150 < q → q.Prime → ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ q = 3 * (p₁ - 1) + p₂

theorem H1_holds : H1 := by
  intro q hn hN hp
  exact exists_of_range q hn hN hp

theorem main : H1 → H2 → OMA.R_mse_4571438_R1.H2 := by
  intro h1 h2 q hp hl
  rcases Nat.lt_or_ge 30150 q with h | h
  · exact h2 q h hp
  · exact h1 q hl h hp

end OMA.R_mse_4571438_R1_H2_R1
