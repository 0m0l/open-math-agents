import OMAReductions.R_mo_315679_R1_H1_R1_H1_R1
import Mathlib

/-
  Every p with 16001 ≤ p ≤ 16150: if p is a prime ≡ 1 mod 3, some prime 7 < q ≤ p with q ≡ 1 mod 3 has pq - 2 prime.
  The leftover is every p > 16150.
-/

namespace OMA.R_mo_315679_R1_H1_R1_H1_R1_H4_R1

private theorem exists_16001 (hp : Nat.Prime 16001) (hm : 16001 % 3 = 1) : ∃ q : ℕ, q ≤ 16001 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16001 * q - 2).Prime :=
  absurd hm (by decide)
private theorem exists_16002 (hp : Nat.Prime 16002) (hm : 16002 % 3 = 1) : ∃ q : ℕ, q ≤ 16002 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16002 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16003 (hp : Nat.Prime 16003) (hm : 16003 % 3 = 1) : ∃ q : ℕ, q ≤ 16003 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16003 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16004 (hp : Nat.Prime 16004) (hm : 16004 % 3 = 1) : ∃ q : ℕ, q ≤ 16004 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16004 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16005 (hp : Nat.Prime 16005) (hm : 16005 % 3 = 1) : ∃ q : ℕ, q ≤ 16005 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16005 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16006 (hp : Nat.Prime 16006) (hm : 16006 % 3 = 1) : ∃ q : ℕ, q ≤ 16006 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16006 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16007 (hp : Nat.Prime 16007) (hm : 16007 % 3 = 1) : ∃ q : ℕ, q ≤ 16007 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16007 * q - 2).Prime :=
  absurd hm (by decide)
private theorem exists_16008 (hp : Nat.Prime 16008) (hm : 16008 % 3 = 1) : ∃ q : ℕ, q ≤ 16008 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16008 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16009 (hp : Nat.Prime 16009) (hm : 16009 % 3 = 1) : ∃ q : ℕ, q ≤ 16009 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16009 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16010 (hp : Nat.Prime 16010) (hm : 16010 % 3 = 1) : ∃ q : ℕ, q ≤ 16010 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16010 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16011 (hp : Nat.Prime 16011) (hm : 16011 % 3 = 1) : ∃ q : ℕ, q ≤ 16011 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16011 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16012 (hp : Nat.Prime 16012) (hm : 16012 % 3 = 1) : ∃ q : ℕ, q ≤ 16012 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16012 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16013 (hp : Nat.Prime 16013) (hm : 16013 % 3 = 1) : ∃ q : ℕ, q ≤ 16013 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16013 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16014 (hp : Nat.Prime 16014) (hm : 16014 % 3 = 1) : ∃ q : ℕ, q ≤ 16014 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16014 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16015 (hp : Nat.Prime 16015) (hm : 16015 % 3 = 1) : ∃ q : ℕ, q ≤ 16015 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16015 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16016 (hp : Nat.Prime 16016) (hm : 16016 % 3 = 1) : ∃ q : ℕ, q ≤ 16016 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16016 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16017 (hp : Nat.Prime 16017) (hm : 16017 % 3 = 1) : ∃ q : ℕ, q ≤ 16017 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16017 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16018 (hp : Nat.Prime 16018) (hm : 16018 % 3 = 1) : ∃ q : ℕ, q ≤ 16018 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16018 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16019 (hp : Nat.Prime 16019) (hm : 16019 % 3 = 1) : ∃ q : ℕ, q ≤ 16019 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16019 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16020 (hp : Nat.Prime 16020) (hm : 16020 % 3 = 1) : ∃ q : ℕ, q ≤ 16020 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16020 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16021 (hp : Nat.Prime 16021) (hm : 16021 % 3 = 1) : ∃ q : ℕ, q ≤ 16021 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16021 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16022 (hp : Nat.Prime 16022) (hm : 16022 % 3 = 1) : ∃ q : ℕ, q ≤ 16022 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16022 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16023 (hp : Nat.Prime 16023) (hm : 16023 % 3 = 1) : ∃ q : ℕ, q ≤ 16023 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16023 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16024 (hp : Nat.Prime 16024) (hm : 16024 % 3 = 1) : ∃ q : ℕ, q ≤ 16024 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16024 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16025 (hp : Nat.Prime 16025) (hm : 16025 % 3 = 1) : ∃ q : ℕ, q ≤ 16025 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16025 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16026 (hp : Nat.Prime 16026) (hm : 16026 % 3 = 1) : ∃ q : ℕ, q ≤ 16026 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16026 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16027 (hp : Nat.Prime 16027) (hm : 16027 % 3 = 1) : ∃ q : ℕ, q ≤ 16027 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16027 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16028 (hp : Nat.Prime 16028) (hm : 16028 % 3 = 1) : ∃ q : ℕ, q ≤ 16028 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16028 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16029 (hp : Nat.Prime 16029) (hm : 16029 % 3 = 1) : ∃ q : ℕ, q ≤ 16029 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16029 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16030 (hp : Nat.Prime 16030) (hm : 16030 % 3 = 1) : ∃ q : ℕ, q ≤ 16030 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16030 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16031 (hp : Nat.Prime 16031) (hm : 16031 % 3 = 1) : ∃ q : ℕ, q ≤ 16031 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16031 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16032 (hp : Nat.Prime 16032) (hm : 16032 % 3 = 1) : ∃ q : ℕ, q ≤ 16032 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16032 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16033 (hp : Nat.Prime 16033) (hm : 16033 % 3 = 1) : ∃ q : ℕ, q ≤ 16033 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16033 * q - 2).Prime :=
  ⟨61, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16034 (hp : Nat.Prime 16034) (hm : 16034 % 3 = 1) : ∃ q : ℕ, q ≤ 16034 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16034 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16035 (hp : Nat.Prime 16035) (hm : 16035 % 3 = 1) : ∃ q : ℕ, q ≤ 16035 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16035 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16036 (hp : Nat.Prime 16036) (hm : 16036 % 3 = 1) : ∃ q : ℕ, q ≤ 16036 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16036 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16037 (hp : Nat.Prime 16037) (hm : 16037 % 3 = 1) : ∃ q : ℕ, q ≤ 16037 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16037 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16038 (hp : Nat.Prime 16038) (hm : 16038 % 3 = 1) : ∃ q : ℕ, q ≤ 16038 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16038 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16039 (hp : Nat.Prime 16039) (hm : 16039 % 3 = 1) : ∃ q : ℕ, q ≤ 16039 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16039 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16040 (hp : Nat.Prime 16040) (hm : 16040 % 3 = 1) : ∃ q : ℕ, q ≤ 16040 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16040 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16041 (hp : Nat.Prime 16041) (hm : 16041 % 3 = 1) : ∃ q : ℕ, q ≤ 16041 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16041 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16042 (hp : Nat.Prime 16042) (hm : 16042 % 3 = 1) : ∃ q : ℕ, q ≤ 16042 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16042 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16043 (hp : Nat.Prime 16043) (hm : 16043 % 3 = 1) : ∃ q : ℕ, q ≤ 16043 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16043 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16044 (hp : Nat.Prime 16044) (hm : 16044 % 3 = 1) : ∃ q : ℕ, q ≤ 16044 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16044 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16045 (hp : Nat.Prime 16045) (hm : 16045 % 3 = 1) : ∃ q : ℕ, q ≤ 16045 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16045 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16046 (hp : Nat.Prime 16046) (hm : 16046 % 3 = 1) : ∃ q : ℕ, q ≤ 16046 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16046 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16047 (hp : Nat.Prime 16047) (hm : 16047 % 3 = 1) : ∃ q : ℕ, q ≤ 16047 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16047 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16048 (hp : Nat.Prime 16048) (hm : 16048 % 3 = 1) : ∃ q : ℕ, q ≤ 16048 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16048 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16049 (hp : Nat.Prime 16049) (hm : 16049 % 3 = 1) : ∃ q : ℕ, q ≤ 16049 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16049 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16050 (hp : Nat.Prime 16050) (hm : 16050 % 3 = 1) : ∃ q : ℕ, q ≤ 16050 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16050 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16051 (hp : Nat.Prime 16051) (hm : 16051 % 3 = 1) : ∃ q : ℕ, q ≤ 16051 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16051 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16052 (hp : Nat.Prime 16052) (hm : 16052 % 3 = 1) : ∃ q : ℕ, q ≤ 16052 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16052 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16053 (hp : Nat.Prime 16053) (hm : 16053 % 3 = 1) : ∃ q : ℕ, q ≤ 16053 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16053 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16054 (hp : Nat.Prime 16054) (hm : 16054 % 3 = 1) : ∃ q : ℕ, q ≤ 16054 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16054 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16055 (hp : Nat.Prime 16055) (hm : 16055 % 3 = 1) : ∃ q : ℕ, q ≤ 16055 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16055 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16056 (hp : Nat.Prime 16056) (hm : 16056 % 3 = 1) : ∃ q : ℕ, q ≤ 16056 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16056 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16057 (hp : Nat.Prime 16057) (hm : 16057 % 3 = 1) : ∃ q : ℕ, q ≤ 16057 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16057 * q - 2).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16058 (hp : Nat.Prime 16058) (hm : 16058 % 3 = 1) : ∃ q : ℕ, q ≤ 16058 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16058 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16059 (hp : Nat.Prime 16059) (hm : 16059 % 3 = 1) : ∃ q : ℕ, q ≤ 16059 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16059 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16060 (hp : Nat.Prime 16060) (hm : 16060 % 3 = 1) : ∃ q : ℕ, q ≤ 16060 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16060 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16061 (hp : Nat.Prime 16061) (hm : 16061 % 3 = 1) : ∃ q : ℕ, q ≤ 16061 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16061 * q - 2).Prime :=
  absurd hm (by decide)
private theorem exists_16062 (hp : Nat.Prime 16062) (hm : 16062 % 3 = 1) : ∃ q : ℕ, q ≤ 16062 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16062 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16063 (hp : Nat.Prime 16063) (hm : 16063 % 3 = 1) : ∃ q : ℕ, q ≤ 16063 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16063 * q - 2).Prime :=
  ⟨37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16064 (hp : Nat.Prime 16064) (hm : 16064 % 3 = 1) : ∃ q : ℕ, q ≤ 16064 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16064 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16065 (hp : Nat.Prime 16065) (hm : 16065 % 3 = 1) : ∃ q : ℕ, q ≤ 16065 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16065 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16066 (hp : Nat.Prime 16066) (hm : 16066 % 3 = 1) : ∃ q : ℕ, q ≤ 16066 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16066 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16067 (hp : Nat.Prime 16067) (hm : 16067 % 3 = 1) : ∃ q : ℕ, q ≤ 16067 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16067 * q - 2).Prime :=
  absurd hm (by decide)
private theorem exists_16068 (hp : Nat.Prime 16068) (hm : 16068 % 3 = 1) : ∃ q : ℕ, q ≤ 16068 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16068 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16069 (hp : Nat.Prime 16069) (hm : 16069 % 3 = 1) : ∃ q : ℕ, q ≤ 16069 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16069 * q - 2).Prime :=
  ⟨37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16070 (hp : Nat.Prime 16070) (hm : 16070 % 3 = 1) : ∃ q : ℕ, q ≤ 16070 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16070 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16071 (hp : Nat.Prime 16071) (hm : 16071 % 3 = 1) : ∃ q : ℕ, q ≤ 16071 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16071 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16072 (hp : Nat.Prime 16072) (hm : 16072 % 3 = 1) : ∃ q : ℕ, q ≤ 16072 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16072 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16073 (hp : Nat.Prime 16073) (hm : 16073 % 3 = 1) : ∃ q : ℕ, q ≤ 16073 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16073 * q - 2).Prime :=
  absurd hm (by decide)
private theorem exists_16074 (hp : Nat.Prime 16074) (hm : 16074 % 3 = 1) : ∃ q : ℕ, q ≤ 16074 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16074 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16075 (hp : Nat.Prime 16075) (hm : 16075 % 3 = 1) : ∃ q : ℕ, q ≤ 16075 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16075 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16076 (hp : Nat.Prime 16076) (hm : 16076 % 3 = 1) : ∃ q : ℕ, q ≤ 16076 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16076 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16077 (hp : Nat.Prime 16077) (hm : 16077 % 3 = 1) : ∃ q : ℕ, q ≤ 16077 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16077 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16078 (hp : Nat.Prime 16078) (hm : 16078 % 3 = 1) : ∃ q : ℕ, q ≤ 16078 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16078 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16079 (hp : Nat.Prime 16079) (hm : 16079 % 3 = 1) : ∃ q : ℕ, q ≤ 16079 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16079 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16080 (hp : Nat.Prime 16080) (hm : 16080 % 3 = 1) : ∃ q : ℕ, q ≤ 16080 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16080 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16081 (hp : Nat.Prime 16081) (hm : 16081 % 3 = 1) : ∃ q : ℕ, q ≤ 16081 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16081 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16082 (hp : Nat.Prime 16082) (hm : 16082 % 3 = 1) : ∃ q : ℕ, q ≤ 16082 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16082 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16083 (hp : Nat.Prime 16083) (hm : 16083 % 3 = 1) : ∃ q : ℕ, q ≤ 16083 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16083 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16084 (hp : Nat.Prime 16084) (hm : 16084 % 3 = 1) : ∃ q : ℕ, q ≤ 16084 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16084 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16085 (hp : Nat.Prime 16085) (hm : 16085 % 3 = 1) : ∃ q : ℕ, q ≤ 16085 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16085 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16086 (hp : Nat.Prime 16086) (hm : 16086 % 3 = 1) : ∃ q : ℕ, q ≤ 16086 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16086 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16087 (hp : Nat.Prime 16087) (hm : 16087 % 3 = 1) : ∃ q : ℕ, q ≤ 16087 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16087 * q - 2).Prime :=
  ⟨43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16088 (hp : Nat.Prime 16088) (hm : 16088 % 3 = 1) : ∃ q : ℕ, q ≤ 16088 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16088 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16089 (hp : Nat.Prime 16089) (hm : 16089 % 3 = 1) : ∃ q : ℕ, q ≤ 16089 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16089 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16090 (hp : Nat.Prime 16090) (hm : 16090 % 3 = 1) : ∃ q : ℕ, q ≤ 16090 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16090 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16091 (hp : Nat.Prime 16091) (hm : 16091 % 3 = 1) : ∃ q : ℕ, q ≤ 16091 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16091 * q - 2).Prime :=
  absurd hm (by decide)
private theorem exists_16092 (hp : Nat.Prime 16092) (hm : 16092 % 3 = 1) : ∃ q : ℕ, q ≤ 16092 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16092 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16093 (hp : Nat.Prime 16093) (hm : 16093 % 3 = 1) : ∃ q : ℕ, q ≤ 16093 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16093 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16094 (hp : Nat.Prime 16094) (hm : 16094 % 3 = 1) : ∃ q : ℕ, q ≤ 16094 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16094 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16095 (hp : Nat.Prime 16095) (hm : 16095 % 3 = 1) : ∃ q : ℕ, q ≤ 16095 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16095 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16096 (hp : Nat.Prime 16096) (hm : 16096 % 3 = 1) : ∃ q : ℕ, q ≤ 16096 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16096 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16097 (hp : Nat.Prime 16097) (hm : 16097 % 3 = 1) : ∃ q : ℕ, q ≤ 16097 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16097 * q - 2).Prime :=
  absurd hm (by decide)
private theorem exists_16098 (hp : Nat.Prime 16098) (hm : 16098 % 3 = 1) : ∃ q : ℕ, q ≤ 16098 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16098 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16099 (hp : Nat.Prime 16099) (hm : 16099 % 3 = 1) : ∃ q : ℕ, q ≤ 16099 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16099 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16100 (hp : Nat.Prime 16100) (hm : 16100 % 3 = 1) : ∃ q : ℕ, q ≤ 16100 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16100 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16101 (hp : Nat.Prime 16101) (hm : 16101 % 3 = 1) : ∃ q : ℕ, q ≤ 16101 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16101 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16102 (hp : Nat.Prime 16102) (hm : 16102 % 3 = 1) : ∃ q : ℕ, q ≤ 16102 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16102 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16103 (hp : Nat.Prime 16103) (hm : 16103 % 3 = 1) : ∃ q : ℕ, q ≤ 16103 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16103 * q - 2).Prime :=
  absurd hm (by decide)
private theorem exists_16104 (hp : Nat.Prime 16104) (hm : 16104 % 3 = 1) : ∃ q : ℕ, q ≤ 16104 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16104 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16105 (hp : Nat.Prime 16105) (hm : 16105 % 3 = 1) : ∃ q : ℕ, q ≤ 16105 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16105 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16106 (hp : Nat.Prime 16106) (hm : 16106 % 3 = 1) : ∃ q : ℕ, q ≤ 16106 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16106 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16107 (hp : Nat.Prime 16107) (hm : 16107 % 3 = 1) : ∃ q : ℕ, q ≤ 16107 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16107 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16108 (hp : Nat.Prime 16108) (hm : 16108 % 3 = 1) : ∃ q : ℕ, q ≤ 16108 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16108 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16109 (hp : Nat.Prime 16109) (hm : 16109 % 3 = 1) : ∃ q : ℕ, q ≤ 16109 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16109 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16110 (hp : Nat.Prime 16110) (hm : 16110 % 3 = 1) : ∃ q : ℕ, q ≤ 16110 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16110 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16111 (hp : Nat.Prime 16111) (hm : 16111 % 3 = 1) : ∃ q : ℕ, q ≤ 16111 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16111 * q - 2).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16112 (hp : Nat.Prime 16112) (hm : 16112 % 3 = 1) : ∃ q : ℕ, q ≤ 16112 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16112 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16113 (hp : Nat.Prime 16113) (hm : 16113 % 3 = 1) : ∃ q : ℕ, q ≤ 16113 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16113 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16114 (hp : Nat.Prime 16114) (hm : 16114 % 3 = 1) : ∃ q : ℕ, q ≤ 16114 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16114 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16115 (hp : Nat.Prime 16115) (hm : 16115 % 3 = 1) : ∃ q : ℕ, q ≤ 16115 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16115 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16116 (hp : Nat.Prime 16116) (hm : 16116 % 3 = 1) : ∃ q : ℕ, q ≤ 16116 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16116 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16117 (hp : Nat.Prime 16117) (hm : 16117 % 3 = 1) : ∃ q : ℕ, q ≤ 16117 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16117 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16118 (hp : Nat.Prime 16118) (hm : 16118 % 3 = 1) : ∃ q : ℕ, q ≤ 16118 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16118 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16119 (hp : Nat.Prime 16119) (hm : 16119 % 3 = 1) : ∃ q : ℕ, q ≤ 16119 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16119 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16120 (hp : Nat.Prime 16120) (hm : 16120 % 3 = 1) : ∃ q : ℕ, q ≤ 16120 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16120 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16121 (hp : Nat.Prime 16121) (hm : 16121 % 3 = 1) : ∃ q : ℕ, q ≤ 16121 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16121 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16122 (hp : Nat.Prime 16122) (hm : 16122 % 3 = 1) : ∃ q : ℕ, q ≤ 16122 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16122 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16123 (hp : Nat.Prime 16123) (hm : 16123 % 3 = 1) : ∃ q : ℕ, q ≤ 16123 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16123 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16124 (hp : Nat.Prime 16124) (hm : 16124 % 3 = 1) : ∃ q : ℕ, q ≤ 16124 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16124 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16125 (hp : Nat.Prime 16125) (hm : 16125 % 3 = 1) : ∃ q : ℕ, q ≤ 16125 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16125 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16126 (hp : Nat.Prime 16126) (hm : 16126 % 3 = 1) : ∃ q : ℕ, q ≤ 16126 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16126 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16127 (hp : Nat.Prime 16127) (hm : 16127 % 3 = 1) : ∃ q : ℕ, q ≤ 16127 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16127 * q - 2).Prime :=
  absurd hm (by decide)
private theorem exists_16128 (hp : Nat.Prime 16128) (hm : 16128 % 3 = 1) : ∃ q : ℕ, q ≤ 16128 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16128 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16129 (hp : Nat.Prime 16129) (hm : 16129 % 3 = 1) : ∃ q : ℕ, q ≤ 16129 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16129 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16130 (hp : Nat.Prime 16130) (hm : 16130 % 3 = 1) : ∃ q : ℕ, q ≤ 16130 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16130 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16131 (hp : Nat.Prime 16131) (hm : 16131 % 3 = 1) : ∃ q : ℕ, q ≤ 16131 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16131 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16132 (hp : Nat.Prime 16132) (hm : 16132 % 3 = 1) : ∃ q : ℕ, q ≤ 16132 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16132 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16133 (hp : Nat.Prime 16133) (hm : 16133 % 3 = 1) : ∃ q : ℕ, q ≤ 16133 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16133 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16134 (hp : Nat.Prime 16134) (hm : 16134 % 3 = 1) : ∃ q : ℕ, q ≤ 16134 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16134 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16135 (hp : Nat.Prime 16135) (hm : 16135 % 3 = 1) : ∃ q : ℕ, q ≤ 16135 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16135 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16136 (hp : Nat.Prime 16136) (hm : 16136 % 3 = 1) : ∃ q : ℕ, q ≤ 16136 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16136 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16137 (hp : Nat.Prime 16137) (hm : 16137 % 3 = 1) : ∃ q : ℕ, q ≤ 16137 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16137 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16138 (hp : Nat.Prime 16138) (hm : 16138 % 3 = 1) : ∃ q : ℕ, q ≤ 16138 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16138 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16139 (hp : Nat.Prime 16139) (hm : 16139 % 3 = 1) : ∃ q : ℕ, q ≤ 16139 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16139 * q - 2).Prime :=
  absurd hm (by decide)
private theorem exists_16140 (hp : Nat.Prime 16140) (hm : 16140 % 3 = 1) : ∃ q : ℕ, q ≤ 16140 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16140 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16141 (hp : Nat.Prime 16141) (hm : 16141 % 3 = 1) : ∃ q : ℕ, q ≤ 16141 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16141 * q - 2).Prime :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16142 (hp : Nat.Prime 16142) (hm : 16142 % 3 = 1) : ∃ q : ℕ, q ≤ 16142 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16142 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16143 (hp : Nat.Prime 16143) (hm : 16143 % 3 = 1) : ∃ q : ℕ, q ≤ 16143 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16143 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16144 (hp : Nat.Prime 16144) (hm : 16144 % 3 = 1) : ∃ q : ℕ, q ≤ 16144 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16144 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16145 (hp : Nat.Prime 16145) (hm : 16145 % 3 = 1) : ∃ q : ℕ, q ≤ 16145 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16145 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16146 (hp : Nat.Prime 16146) (hm : 16146 % 3 = 1) : ∃ q : ℕ, q ≤ 16146 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16146 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16147 (hp : Nat.Prime 16147) (hm : 16147 % 3 = 1) : ∃ q : ℕ, q ≤ 16147 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16147 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16148 (hp : Nat.Prime 16148) (hm : 16148 % 3 = 1) : ∃ q : ℕ, q ≤ 16148 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16148 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16149 (hp : Nat.Prime 16149) (hm : 16149 % 3 = 1) : ∃ q : ℕ, q ≤ 16149 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16149 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_16150 (hp : Nat.Prime 16150) (hm : 16150 % 3 = 1) : ∃ q : ℕ, q ≤ 16150 ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (16150 * q - 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_block_16001_16020 (p : ℕ) (hlo : 16001 ≤ p) (hhi : p ≤ 16020) (hp : p.Prime) (hm : p % 3 = 1) :
    ∃ q : ℕ, q ≤ p ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (p * q - 2).Prime := by
  interval_cases p
  · exact exists_16001 hp hm
  · exact exists_16002 hp hm
  · exact exists_16003 hp hm
  · exact exists_16004 hp hm
  · exact exists_16005 hp hm
  · exact exists_16006 hp hm
  · exact exists_16007 hp hm
  · exact exists_16008 hp hm
  · exact exists_16009 hp hm
  · exact exists_16010 hp hm
  · exact exists_16011 hp hm
  · exact exists_16012 hp hm
  · exact exists_16013 hp hm
  · exact exists_16014 hp hm
  · exact exists_16015 hp hm
  · exact exists_16016 hp hm
  · exact exists_16017 hp hm
  · exact exists_16018 hp hm
  · exact exists_16019 hp hm
  · exact exists_16020 hp hm
private theorem exists_block_16021_16040 (p : ℕ) (hlo : 16021 ≤ p) (hhi : p ≤ 16040) (hp : p.Prime) (hm : p % 3 = 1) :
    ∃ q : ℕ, q ≤ p ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (p * q - 2).Prime := by
  interval_cases p
  · exact exists_16021 hp hm
  · exact exists_16022 hp hm
  · exact exists_16023 hp hm
  · exact exists_16024 hp hm
  · exact exists_16025 hp hm
  · exact exists_16026 hp hm
  · exact exists_16027 hp hm
  · exact exists_16028 hp hm
  · exact exists_16029 hp hm
  · exact exists_16030 hp hm
  · exact exists_16031 hp hm
  · exact exists_16032 hp hm
  · exact exists_16033 hp hm
  · exact exists_16034 hp hm
  · exact exists_16035 hp hm
  · exact exists_16036 hp hm
  · exact exists_16037 hp hm
  · exact exists_16038 hp hm
  · exact exists_16039 hp hm
  · exact exists_16040 hp hm
private theorem exists_block_16041_16060 (p : ℕ) (hlo : 16041 ≤ p) (hhi : p ≤ 16060) (hp : p.Prime) (hm : p % 3 = 1) :
    ∃ q : ℕ, q ≤ p ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (p * q - 2).Prime := by
  interval_cases p
  · exact exists_16041 hp hm
  · exact exists_16042 hp hm
  · exact exists_16043 hp hm
  · exact exists_16044 hp hm
  · exact exists_16045 hp hm
  · exact exists_16046 hp hm
  · exact exists_16047 hp hm
  · exact exists_16048 hp hm
  · exact exists_16049 hp hm
  · exact exists_16050 hp hm
  · exact exists_16051 hp hm
  · exact exists_16052 hp hm
  · exact exists_16053 hp hm
  · exact exists_16054 hp hm
  · exact exists_16055 hp hm
  · exact exists_16056 hp hm
  · exact exists_16057 hp hm
  · exact exists_16058 hp hm
  · exact exists_16059 hp hm
  · exact exists_16060 hp hm
private theorem exists_block_16061_16080 (p : ℕ) (hlo : 16061 ≤ p) (hhi : p ≤ 16080) (hp : p.Prime) (hm : p % 3 = 1) :
    ∃ q : ℕ, q ≤ p ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (p * q - 2).Prime := by
  interval_cases p
  · exact exists_16061 hp hm
  · exact exists_16062 hp hm
  · exact exists_16063 hp hm
  · exact exists_16064 hp hm
  · exact exists_16065 hp hm
  · exact exists_16066 hp hm
  · exact exists_16067 hp hm
  · exact exists_16068 hp hm
  · exact exists_16069 hp hm
  · exact exists_16070 hp hm
  · exact exists_16071 hp hm
  · exact exists_16072 hp hm
  · exact exists_16073 hp hm
  · exact exists_16074 hp hm
  · exact exists_16075 hp hm
  · exact exists_16076 hp hm
  · exact exists_16077 hp hm
  · exact exists_16078 hp hm
  · exact exists_16079 hp hm
  · exact exists_16080 hp hm
private theorem exists_block_16081_16100 (p : ℕ) (hlo : 16081 ≤ p) (hhi : p ≤ 16100) (hp : p.Prime) (hm : p % 3 = 1) :
    ∃ q : ℕ, q ≤ p ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (p * q - 2).Prime := by
  interval_cases p
  · exact exists_16081 hp hm
  · exact exists_16082 hp hm
  · exact exists_16083 hp hm
  · exact exists_16084 hp hm
  · exact exists_16085 hp hm
  · exact exists_16086 hp hm
  · exact exists_16087 hp hm
  · exact exists_16088 hp hm
  · exact exists_16089 hp hm
  · exact exists_16090 hp hm
  · exact exists_16091 hp hm
  · exact exists_16092 hp hm
  · exact exists_16093 hp hm
  · exact exists_16094 hp hm
  · exact exists_16095 hp hm
  · exact exists_16096 hp hm
  · exact exists_16097 hp hm
  · exact exists_16098 hp hm
  · exact exists_16099 hp hm
  · exact exists_16100 hp hm
private theorem exists_block_16101_16120 (p : ℕ) (hlo : 16101 ≤ p) (hhi : p ≤ 16120) (hp : p.Prime) (hm : p % 3 = 1) :
    ∃ q : ℕ, q ≤ p ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (p * q - 2).Prime := by
  interval_cases p
  · exact exists_16101 hp hm
  · exact exists_16102 hp hm
  · exact exists_16103 hp hm
  · exact exists_16104 hp hm
  · exact exists_16105 hp hm
  · exact exists_16106 hp hm
  · exact exists_16107 hp hm
  · exact exists_16108 hp hm
  · exact exists_16109 hp hm
  · exact exists_16110 hp hm
  · exact exists_16111 hp hm
  · exact exists_16112 hp hm
  · exact exists_16113 hp hm
  · exact exists_16114 hp hm
  · exact exists_16115 hp hm
  · exact exists_16116 hp hm
  · exact exists_16117 hp hm
  · exact exists_16118 hp hm
  · exact exists_16119 hp hm
  · exact exists_16120 hp hm
private theorem exists_block_16121_16140 (p : ℕ) (hlo : 16121 ≤ p) (hhi : p ≤ 16140) (hp : p.Prime) (hm : p % 3 = 1) :
    ∃ q : ℕ, q ≤ p ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (p * q - 2).Prime := by
  interval_cases p
  · exact exists_16121 hp hm
  · exact exists_16122 hp hm
  · exact exists_16123 hp hm
  · exact exists_16124 hp hm
  · exact exists_16125 hp hm
  · exact exists_16126 hp hm
  · exact exists_16127 hp hm
  · exact exists_16128 hp hm
  · exact exists_16129 hp hm
  · exact exists_16130 hp hm
  · exact exists_16131 hp hm
  · exact exists_16132 hp hm
  · exact exists_16133 hp hm
  · exact exists_16134 hp hm
  · exact exists_16135 hp hm
  · exact exists_16136 hp hm
  · exact exists_16137 hp hm
  · exact exists_16138 hp hm
  · exact exists_16139 hp hm
  · exact exists_16140 hp hm
private theorem exists_block_16141_16150 (p : ℕ) (hlo : 16141 ≤ p) (hhi : p ≤ 16150) (hp : p.Prime) (hm : p % 3 = 1) :
    ∃ q : ℕ, q ≤ p ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (p * q - 2).Prime := by
  interval_cases p
  · exact exists_16141 hp hm
  · exact exists_16142 hp hm
  · exact exists_16143 hp hm
  · exact exists_16144 hp hm
  · exact exists_16145 hp hm
  · exact exists_16146 hp hm
  · exact exists_16147 hp hm
  · exact exists_16148 hp hm
  · exact exists_16149 hp hm
  · exact exists_16150 hp hm

private theorem exists_of_range (p : ℕ) (hn : 16000 < p) (hN : p ≤ 16150) (hp : p.Prime) (hm : p % 3 = 1) :
    ∃ q : ℕ, q ≤ p ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (p * q - 2).Prime := by
  rcases Nat.lt_or_ge p 16021 with h16021 | h16021
  · exact exists_block_16001_16020 p (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h16021) hp hm
  rcases Nat.lt_or_ge p 16041 with h16041 | h16041
  · exact exists_block_16021_16040 p h16021 (Nat.lt_succ_iff.mp h16041) hp hm
  rcases Nat.lt_or_ge p 16061 with h16061 | h16061
  · exact exists_block_16041_16060 p h16041 (Nat.lt_succ_iff.mp h16061) hp hm
  rcases Nat.lt_or_ge p 16081 with h16081 | h16081
  · exact exists_block_16061_16080 p h16061 (Nat.lt_succ_iff.mp h16081) hp hm
  rcases Nat.lt_or_ge p 16101 with h16101 | h16101
  · exact exists_block_16081_16100 p h16081 (Nat.lt_succ_iff.mp h16101) hp hm
  rcases Nat.lt_or_ge p 16121 with h16121 | h16121
  · exact exists_block_16101_16120 p h16101 (Nat.lt_succ_iff.mp h16121) hp hm
  rcases Nat.lt_or_ge p 16141 with h16141 | h16141
  · exact exists_block_16121_16140 p h16121 (Nat.lt_succ_iff.mp h16141) hp hm
  exact exists_block_16141_16150 p h16141 hN hp hm

def H1 : Prop :=
  ∀ p : ℕ, 16000 < p → p ≤ 16150 → p.Prime → p % 3 = 1 → ∃ q : ℕ, q ≤ p ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (p * q - 2).Prime

def H2 : Prop :=
  ∀ p : ℕ, 16150 < p → p.Prime → p % 3 = 1 → ∃ q : ℕ, q ≤ p ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (p * q - 2).Prime

theorem H1_holds : H1 := by
  intro p hn hN hp hm
  exact exists_of_range p hn hN hp hm

theorem main : H1 → H2 → OMA.R_mo_315679_R1_H1_R1_H1_R1.H4 := by
  intro h1 h2 p hl hp hm
  rcases Nat.lt_or_ge 16150 p with h | h
  · exact h2 p h hp hm
  · exact h1 p hl h hp hm

end OMA.R_mo_315679_R1_H1_R1_H1_R1_H4_R1
