import OMAReductions.R_mo_515744_R1
import Mathlib

/-
  Every p with 30001 ≤ p ≤ 30150: if p is prime, p + p₂ = 2p₁ with distinct primes p₁, p₂.
  The leftover is every p > 30150.
-/

namespace OMA.R_mo_515744_R1_H2_R1

private theorem exists_30001 (hp : Nat.Prime 30001) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30001 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30002 (hp : Nat.Prime 30002) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30002 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30003 (hp : Nat.Prime 30003) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30003 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30004 (hp : Nat.Prime 30004) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30004 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30005 (hp : Nat.Prime 30005) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30005 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30006 (hp : Nat.Prime 30006) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30006 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30007 (hp : Nat.Prime 30007) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30007 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30008 (hp : Nat.Prime 30008) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30008 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30009 (hp : Nat.Prime 30009) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30009 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30010 (hp : Nat.Prime 30010) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30010 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30011 (hp : Nat.Prime 30011) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30011 + p₂ = 2 * p₁ :=
  ⟨15017, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_30012 (hp : Nat.Prime 30012) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30012 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30013 (hp : Nat.Prime 30013) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30013 + p₂ = 2 * p₁ :=
  ⟨15013, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_30014 (hp : Nat.Prime 30014) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30014 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30015 (hp : Nat.Prime 30015) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30015 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30016 (hp : Nat.Prime 30016) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30016 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30017 (hp : Nat.Prime 30017) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30017 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30018 (hp : Nat.Prime 30018) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30018 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30019 (hp : Nat.Prime 30019) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30019 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30020 (hp : Nat.Prime 30020) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30020 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30021 (hp : Nat.Prime 30021) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30021 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30022 (hp : Nat.Prime 30022) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30022 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30023 (hp : Nat.Prime 30023) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30023 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30024 (hp : Nat.Prime 30024) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30024 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30025 (hp : Nat.Prime 30025) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30025 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30026 (hp : Nat.Prime 30026) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30026 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30027 (hp : Nat.Prime 30027) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30027 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30028 (hp : Nat.Prime 30028) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30028 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30029 (hp : Nat.Prime 30029) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30029 + p₂ = 2 * p₁ :=
  ⟨15017, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_30030 (hp : Nat.Prime 30030) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30030 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30031 (hp : Nat.Prime 30031) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30031 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30032 (hp : Nat.Prime 30032) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30032 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30033 (hp : Nat.Prime 30033) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30033 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30034 (hp : Nat.Prime 30034) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30034 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30035 (hp : Nat.Prime 30035) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30035 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30036 (hp : Nat.Prime 30036) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30036 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30037 (hp : Nat.Prime 30037) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30037 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30038 (hp : Nat.Prime 30038) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30038 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30039 (hp : Nat.Prime 30039) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30039 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30040 (hp : Nat.Prime 30040) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30040 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30041 (hp : Nat.Prime 30041) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30041 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30042 (hp : Nat.Prime 30042) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30042 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30043 (hp : Nat.Prime 30043) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30043 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30044 (hp : Nat.Prime 30044) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30044 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30045 (hp : Nat.Prime 30045) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30045 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30046 (hp : Nat.Prime 30046) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30046 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30047 (hp : Nat.Prime 30047) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30047 + p₂ = 2 * p₁ :=
  ⟨15053, 59, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_30048 (hp : Nat.Prime 30048) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30048 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30049 (hp : Nat.Prime 30049) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30049 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30050 (hp : Nat.Prime 30050) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30050 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30051 (hp : Nat.Prime 30051) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30051 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30052 (hp : Nat.Prime 30052) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30052 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30053 (hp : Nat.Prime 30053) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30053 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30054 (hp : Nat.Prime 30054) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30054 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30055 (hp : Nat.Prime 30055) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30055 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30056 (hp : Nat.Prime 30056) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30056 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30057 (hp : Nat.Prime 30057) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30057 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30058 (hp : Nat.Prime 30058) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30058 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30059 (hp : Nat.Prime 30059) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30059 + p₂ = 2 * p₁ :=
  ⟨15031, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_30060 (hp : Nat.Prime 30060) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30060 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30061 (hp : Nat.Prime 30061) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30061 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30062 (hp : Nat.Prime 30062) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30062 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30063 (hp : Nat.Prime 30063) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30063 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30064 (hp : Nat.Prime 30064) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30064 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30065 (hp : Nat.Prime 30065) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30065 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30066 (hp : Nat.Prime 30066) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30066 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30067 (hp : Nat.Prime 30067) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30067 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30068 (hp : Nat.Prime 30068) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30068 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30069 (hp : Nat.Prime 30069) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30069 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30070 (hp : Nat.Prime 30070) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30070 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30071 (hp : Nat.Prime 30071) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30071 + p₂ = 2 * p₁ :=
  ⟨15077, 83, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_30072 (hp : Nat.Prime 30072) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30072 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30073 (hp : Nat.Prime 30073) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30073 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30074 (hp : Nat.Prime 30074) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30074 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30075 (hp : Nat.Prime 30075) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30075 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30076 (hp : Nat.Prime 30076) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30076 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30077 (hp : Nat.Prime 30077) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30077 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30078 (hp : Nat.Prime 30078) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30078 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30079 (hp : Nat.Prime 30079) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30079 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30080 (hp : Nat.Prime 30080) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30080 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30081 (hp : Nat.Prime 30081) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30081 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30082 (hp : Nat.Prime 30082) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30082 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30083 (hp : Nat.Prime 30083) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30083 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30084 (hp : Nat.Prime 30084) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30084 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30085 (hp : Nat.Prime 30085) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30085 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30086 (hp : Nat.Prime 30086) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30086 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30087 (hp : Nat.Prime 30087) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30087 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30088 (hp : Nat.Prime 30088) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30088 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30089 (hp : Nat.Prime 30089) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30089 + p₂ = 2 * p₁ :=
  ⟨15053, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_30090 (hp : Nat.Prime 30090) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30090 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30091 (hp : Nat.Prime 30091) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30091 + p₂ = 2 * p₁ :=
  ⟨15061, 31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_30092 (hp : Nat.Prime 30092) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30092 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30093 (hp : Nat.Prime 30093) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30093 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30094 (hp : Nat.Prime 30094) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30094 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30095 (hp : Nat.Prime 30095) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30095 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30096 (hp : Nat.Prime 30096) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30096 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30097 (hp : Nat.Prime 30097) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30097 + p₂ = 2 * p₁ :=
  ⟨15139, 181, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_30098 (hp : Nat.Prime 30098) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30098 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30099 (hp : Nat.Prime 30099) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30099 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30100 (hp : Nat.Prime 30100) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30100 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30101 (hp : Nat.Prime 30101) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30101 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30102 (hp : Nat.Prime 30102) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30102 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30103 (hp : Nat.Prime 30103) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30103 + p₂ = 2 * p₁ :=
  ⟨15053, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_30104 (hp : Nat.Prime 30104) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30104 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30105 (hp : Nat.Prime 30105) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30105 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30106 (hp : Nat.Prime 30106) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30106 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30107 (hp : Nat.Prime 30107) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30107 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30108 (hp : Nat.Prime 30108) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30108 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30109 (hp : Nat.Prime 30109) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30109 + p₂ = 2 * p₁ :=
  ⟨15061, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_30110 (hp : Nat.Prime 30110) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30110 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30111 (hp : Nat.Prime 30111) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30111 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30112 (hp : Nat.Prime 30112) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30112 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30113 (hp : Nat.Prime 30113) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30113 + p₂ = 2 * p₁ :=
  ⟨15077, 41, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_30114 (hp : Nat.Prime 30114) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30114 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30115 (hp : Nat.Prime 30115) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30115 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30116 (hp : Nat.Prime 30116) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30116 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30117 (hp : Nat.Prime 30117) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30117 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30118 (hp : Nat.Prime 30118) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30118 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30119 (hp : Nat.Prime 30119) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30119 + p₂ = 2 * p₁ :=
  ⟨15061, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_30120 (hp : Nat.Prime 30120) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30120 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30121 (hp : Nat.Prime 30121) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30121 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30122 (hp : Nat.Prime 30122) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30122 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30123 (hp : Nat.Prime 30123) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30123 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30124 (hp : Nat.Prime 30124) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30124 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30125 (hp : Nat.Prime 30125) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30125 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30126 (hp : Nat.Prime 30126) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30126 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30127 (hp : Nat.Prime 30127) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30127 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30128 (hp : Nat.Prime 30128) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30128 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30129 (hp : Nat.Prime 30129) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30129 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30130 (hp : Nat.Prime 30130) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30130 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30131 (hp : Nat.Prime 30131) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30131 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30132 (hp : Nat.Prime 30132) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30132 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30133 (hp : Nat.Prime 30133) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30133 + p₂ = 2 * p₁ :=
  ⟨15073, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_30134 (hp : Nat.Prime 30134) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30134 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30135 (hp : Nat.Prime 30135) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30135 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30136 (hp : Nat.Prime 30136) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30136 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30137 (hp : Nat.Prime 30137) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30137 + p₂ = 2 * p₁ :=
  ⟨15077, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_30138 (hp : Nat.Prime 30138) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30138 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30139 (hp : Nat.Prime 30139) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30139 + p₂ = 2 * p₁ :=
  ⟨15073, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_30140 (hp : Nat.Prime 30140) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30140 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30141 (hp : Nat.Prime 30141) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30141 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30142 (hp : Nat.Prime 30142) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30142 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30143 (hp : Nat.Prime 30143) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30143 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30144 (hp : Nat.Prime 30144) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30144 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30145 (hp : Nat.Prime 30145) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30145 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30146 (hp : Nat.Prime 30146) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30146 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30147 (hp : Nat.Prime 30147) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30147 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30148 (hp : Nat.Prime 30148) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30148 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30149 (hp : Nat.Prime 30149) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30149 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_30150 (hp : Nat.Prime 30150) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ 30150 + p₂ = 2 * p₁ :=
  absurd hp (by norm_num)
private theorem exists_block_30001_30020 (p : ℕ) (hlo : 30001 ≤ p) (hhi : p ≤ 30020) (hp : p.Prime) :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ p + p₂ = 2 * p₁ := by
  interval_cases p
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
private theorem exists_block_30021_30040 (p : ℕ) (hlo : 30021 ≤ p) (hhi : p ≤ 30040) (hp : p.Prime) :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ p + p₂ = 2 * p₁ := by
  interval_cases p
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
private theorem exists_block_30041_30060 (p : ℕ) (hlo : 30041 ≤ p) (hhi : p ≤ 30060) (hp : p.Prime) :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ p + p₂ = 2 * p₁ := by
  interval_cases p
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
private theorem exists_block_30061_30080 (p : ℕ) (hlo : 30061 ≤ p) (hhi : p ≤ 30080) (hp : p.Prime) :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ p + p₂ = 2 * p₁ := by
  interval_cases p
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
private theorem exists_block_30081_30100 (p : ℕ) (hlo : 30081 ≤ p) (hhi : p ≤ 30100) (hp : p.Prime) :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ p + p₂ = 2 * p₁ := by
  interval_cases p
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
private theorem exists_block_30101_30120 (p : ℕ) (hlo : 30101 ≤ p) (hhi : p ≤ 30120) (hp : p.Prime) :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ p + p₂ = 2 * p₁ := by
  interval_cases p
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
private theorem exists_block_30121_30140 (p : ℕ) (hlo : 30121 ≤ p) (hhi : p ≤ 30140) (hp : p.Prime) :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ p + p₂ = 2 * p₁ := by
  interval_cases p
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
private theorem exists_block_30141_30150 (p : ℕ) (hlo : 30141 ≤ p) (hhi : p ≤ 30150) (hp : p.Prime) :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ p + p₂ = 2 * p₁ := by
  interval_cases p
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

private theorem exists_of_range (p : ℕ) (hn : 30000 < p) (hN : p ≤ 30150) (hp : p.Prime) :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ p + p₂ = 2 * p₁ := by
  rcases Nat.lt_or_ge p 30021 with h30021 | h30021
  · exact exists_block_30001_30020 p (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h30021) hp
  rcases Nat.lt_or_ge p 30041 with h30041 | h30041
  · exact exists_block_30021_30040 p h30021 (Nat.lt_succ_iff.mp h30041) hp
  rcases Nat.lt_or_ge p 30061 with h30061 | h30061
  · exact exists_block_30041_30060 p h30041 (Nat.lt_succ_iff.mp h30061) hp
  rcases Nat.lt_or_ge p 30081 with h30081 | h30081
  · exact exists_block_30061_30080 p h30061 (Nat.lt_succ_iff.mp h30081) hp
  rcases Nat.lt_or_ge p 30101 with h30101 | h30101
  · exact exists_block_30081_30100 p h30081 (Nat.lt_succ_iff.mp h30101) hp
  rcases Nat.lt_or_ge p 30121 with h30121 | h30121
  · exact exists_block_30101_30120 p h30101 (Nat.lt_succ_iff.mp h30121) hp
  rcases Nat.lt_or_ge p 30141 with h30141 | h30141
  · exact exists_block_30121_30140 p h30121 (Nat.lt_succ_iff.mp h30141) hp
  exact exists_block_30141_30150 p h30141 hN hp

def H1 : Prop :=
  ∀ p : ℕ, 30000 < p → p ≤ 30150 → p.Prime → ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ p + p₂ = 2 * p₁

def H2 : Prop :=
  ∀ p : ℕ, 30150 < p → p.Prime → ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ p + p₂ = 2 * p₁

theorem H1_holds : H1 := by
  intro p hn hN hp
  exact exists_of_range p hn hN hp

theorem main : H1 → H2 → OMA.R_mo_515744_R1.H2 := by
  intro h1 h2 p hp hl
  rcases Nat.lt_or_ge 30150 p with h | h
  · exact h2 p h hp
  · exact h1 p hl h hp

end OMA.R_mo_515744_R1_H2_R1
