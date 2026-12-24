import OMAReductions.R_oeis_a061357_R2
import Mathlib

/-
  Every n with 16001 ≤ n ≤ 16150: some 0 < k < n has n - k and n + k prime.
  The leftover is every n > 16150.
-/

namespace OMA.R_oeis_a061357_R2_H2_R1

private theorem exists_16001 : ∃ k : ℕ, 0 < k ∧ k < 16001 ∧ (16001 - k).Prime ∧ (16001 + k).Prime :=
  ⟨192, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16002 : ∃ k : ℕ, 0 < k ∧ k < 16002 ∧ (16002 - k).Prime ∧ (16002 + k).Prime :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16003 : ∃ k : ℕ, 0 < k ∧ k < 16003 ∧ (16003 - k).Prime ∧ (16003 + k).Prime :=
  ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16004 : ∃ k : ℕ, 0 < k ∧ k < 16004 ∧ (16004 - k).Prime ∧ (16004 + k).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16005 : ∃ k : ℕ, 0 < k ∧ k < 16005 ∧ (16005 - k).Prime ∧ (16005 + k).Prime :=
  ⟨68, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16006 : ∃ k : ℕ, 0 < k ∧ k < 16006 ∧ (16006 - k).Prime ∧ (16006 + k).Prime :=
  ⟨105, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16007 : ∃ k : ℕ, 0 < k ∧ k < 16007 ∧ (16007 - k).Prime ∧ (16007 + k).Prime :=
  ⟨84, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16008 : ∃ k : ℕ, 0 < k ∧ k < 16008 ∧ (16008 - k).Prime ∧ (16008 + k).Prime :=
  ⟨49, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16009 : ∃ k : ℕ, 0 < k ∧ k < 16009 ∧ (16009 - k).Prime ∧ (16009 + k).Prime :=
  ⟨102, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16010 : ∃ k : ℕ, 0 < k ∧ k < 16010 ∧ (16010 - k).Prime ∧ (16010 + k).Prime :=
  ⟨51, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16011 : ∃ k : ℕ, 0 < k ∧ k < 16011 ∧ (16011 - k).Prime ∧ (16011 + k).Prime :=
  ⟨52, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16012 : ∃ k : ℕ, 0 < k ∧ k < 16012 ∧ (16012 - k).Prime ∧ (16012 + k).Prime :=
  ⟨21, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16013 : ∃ k : ℕ, 0 < k ∧ k < 16013 ∧ (16013 - k).Prime ∧ (16013 + k).Prime :=
  ⟨54, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16014 : ∃ k : ℕ, 0 < k ∧ k < 16014 ∧ (16014 - k).Prime ∧ (16014 + k).Prime :=
  ⟨43, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16015 : ∃ k : ℕ, 0 < k ∧ k < 16015 ∧ (16015 - k).Prime ∧ (16015 + k).Prime :=
  ⟨42, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16016 : ∃ k : ℕ, 0 < k ∧ k < 16016 ∧ (16016 - k).Prime ∧ (16016 + k).Prime :=
  ⟨45, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16017 : ∃ k : ℕ, 0 < k ∧ k < 16017 ∧ (16017 - k).Prime ∧ (16017 + k).Prime :=
  ⟨16, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16018 : ∃ k : ℕ, 0 < k ∧ k < 16018 ∧ (16018 - k).Prime ∧ (16018 + k).Prime :=
  ⟨45, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16019 : ∃ k : ℕ, 0 < k ∧ k < 16019 ∧ (16019 - k).Prime ∧ (16019 + k).Prime :=
  ⟨48, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16020 : ∃ k : ℕ, 0 < k ∧ k < 16020 ∧ (16020 - k).Prime ∧ (16020 + k).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16021 : ∃ k : ℕ, 0 < k ∧ k < 16021 ∧ (16021 - k).Prime ∧ (16021 + k).Prime :=
  ⟨48, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16022 : ∃ k : ℕ, 0 < k ∧ k < 16022 ∧ (16022 - k).Prime ∧ (16022 + k).Prime :=
  ⟨51, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16023 : ∃ k : ℕ, 0 < k ∧ k < 16023 ∧ (16023 - k).Prime ∧ (16023 + k).Prime :=
  ⟨50, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16024 : ∃ k : ℕ, 0 < k ∧ k < 16024 ∧ (16024 - k).Prime ∧ (16024 + k).Prime :=
  ⟨33, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16025 : ∃ k : ℕ, 0 < k ∧ k < 16025 ∧ (16025 - k).Prime ∧ (16025 + k).Prime :=
  ⟨66, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16026 : ∃ k : ℕ, 0 < k ∧ k < 16026 ∧ (16026 - k).Prime ∧ (16026 + k).Prime :=
  ⟨35, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16027 : ∃ k : ℕ, 0 < k ∧ k < 16027 ∧ (16027 - k).Prime ∧ (16027 + k).Prime :=
  ⟨36, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16028 : ∃ k : ℕ, 0 < k ∧ k < 16028 ∧ (16028 - k).Prime ∧ (16028 + k).Prime :=
  ⟨69, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16029 : ∃ k : ℕ, 0 < k ∧ k < 16029 ∧ (16029 - k).Prime ∧ (16029 + k).Prime :=
  ⟨28, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16030 : ∃ k : ℕ, 0 < k ∧ k < 16030 ∧ (16030 - k).Prime ∧ (16030 + k).Prime :=
  ⟨39, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16031 : ∃ k : ℕ, 0 < k ∧ k < 16031 ∧ (16031 - k).Prime ∧ (16031 + k).Prime :=
  ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16032 : ∃ k : ℕ, 0 < k ∧ k < 16032 ∧ (16032 - k).Prime ∧ (16032 + k).Prime :=
  ⟨25, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16033 : ∃ k : ℕ, 0 < k ∧ k < 16033 ∧ (16033 - k).Prime ∧ (16033 + k).Prime :=
  ⟨156, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16034 : ∃ k : ℕ, 0 < k ∧ k < 16034 ∧ (16034 - k).Prime ∧ (16034 + k).Prime :=
  ⟨27, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16035 : ∃ k : ℕ, 0 < k ∧ k < 16035 ∧ (16035 - k).Prime ∧ (16035 + k).Prime :=
  ⟨28, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16036 : ∃ k : ℕ, 0 < k ∧ k < 16036 ∧ (16036 - k).Prime ∧ (16036 + k).Prime :=
  ⟨147, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16037 : ∃ k : ℕ, 0 < k ∧ k < 16037 ∧ (16037 - k).Prime ∧ (16037 + k).Prime :=
  ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16038 : ∃ k : ℕ, 0 < k ∧ k < 16038 ∧ (16038 - k).Prime ∧ (16038 + k).Prime :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16039 : ∃ k : ℕ, 0 < k ∧ k < 16039 ∧ (16039 - k).Prime ∧ (16039 + k).Prime :=
  ⟨48, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16040 : ∃ k : ℕ, 0 < k ∧ k < 16040 ∧ (16040 - k).Prime ∧ (16040 + k).Prime :=
  ⟨33, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16041 : ∃ k : ℕ, 0 < k ∧ k < 16041 ∧ (16041 - k).Prime ∧ (16041 + k).Prime :=
  ⟨50, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16042 : ∃ k : ℕ, 0 < k ∧ k < 16042 ∧ (16042 - k).Prime ∧ (16042 + k).Prime :=
  ⟨69, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16043 : ∃ k : ℕ, 0 < k ∧ k < 16043 ∧ (16043 - k).Prime ∧ (16043 + k).Prime :=
  ⟨84, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16044 : ∃ k : ℕ, 0 < k ∧ k < 16044 ∧ (16044 - k).Prime ∧ (16044 + k).Prime :=
  ⟨43, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16045 : ∃ k : ℕ, 0 < k ∧ k < 16045 ∧ (16045 - k).Prime ∧ (16045 + k).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16046 : ∃ k : ℕ, 0 < k ∧ k < 16046 ∧ (16046 - k).Prime ∧ (16046 + k).Prime :=
  ⟨45, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16047 : ∃ k : ℕ, 0 < k ∧ k < 16047 ∧ (16047 - k).Prime ∧ (16047 + k).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16048 : ∃ k : ℕ, 0 < k ∧ k < 16048 ∧ (16048 - k).Prime ∧ (16048 + k).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16049 : ∃ k : ℕ, 0 < k ∧ k < 16049 ∧ (16049 - k).Prime ∧ (16049 + k).Prime :=
  ⟨42, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16050 : ∃ k : ℕ, 0 < k ∧ k < 16050 ∧ (16050 - k).Prime ∧ (16050 + k).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16051 : ∃ k : ℕ, 0 < k ∧ k < 16051 ∧ (16051 - k).Prime ∧ (16051 + k).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16052 : ∃ k : ℕ, 0 < k ∧ k < 16052 ∧ (16052 - k).Prime ∧ (16052 + k).Prime :=
  ⟨45, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16053 : ∃ k : ℕ, 0 < k ∧ k < 16053 ∧ (16053 - k).Prime ∧ (16053 + k).Prime :=
  ⟨20, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16054 : ∃ k : ℕ, 0 < k ∧ k < 16054 ∧ (16054 - k).Prime ∧ (16054 + k).Prime :=
  ⟨135, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16055 : ∃ k : ℕ, 0 < k ∧ k < 16055 ∧ (16055 - k).Prime ∧ (16055 + k).Prime :=
  ⟨48, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16056 : ∃ k : ℕ, 0 < k ∧ k < 16056 ∧ (16056 - k).Prime ∧ (16056 + k).Prime :=
  ⟨55, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16057 : ∃ k : ℕ, 0 < k ∧ k < 16057 ∧ (16057 - k).Prime ∧ (16057 + k).Prime :=
  ⟨84, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16058 : ∃ k : ℕ, 0 < k ∧ k < 16058 ∧ (16058 - k).Prime ∧ (16058 + k).Prime :=
  ⟨135, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16059 : ∃ k : ℕ, 0 < k ∧ k < 16059 ∧ (16059 - k).Prime ∧ (16059 + k).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16060 : ∃ k : ℕ, 0 < k ∧ k < 16060 ∧ (16060 - k).Prime ∧ (16060 + k).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16061 : ∃ k : ℕ, 0 < k ∧ k < 16061 ∧ (16061 - k).Prime ∧ (16061 + k).Prime :=
  ⟨258, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16062 : ∃ k : ℕ, 0 < k ∧ k < 16062 ∧ (16062 - k).Prime ∧ (16062 + k).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16063 : ∃ k : ℕ, 0 < k ∧ k < 16063 ∧ (16063 - k).Prime ∧ (16063 + k).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16064 : ∃ k : ℕ, 0 < k ∧ k < 16064 ∧ (16064 - k).Prime ∧ (16064 + k).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16065 : ∃ k : ℕ, 0 < k ∧ k < 16065 ∧ (16065 - k).Prime ∧ (16065 + k).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16066 : ∃ k : ℕ, 0 < k ∧ k < 16066 ∧ (16066 - k).Prime ∧ (16066 + k).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16067 : ∃ k : ℕ, 0 < k ∧ k < 16067 ∧ (16067 - k).Prime ∧ (16067 + k).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16068 : ∃ k : ℕ, 0 < k ∧ k < 16068 ∧ (16068 - k).Prime ∧ (16068 + k).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16069 : ∃ k : ℕ, 0 < k ∧ k < 16069 ∧ (16069 - k).Prime ∧ (16069 + k).Prime :=
  ⟨162, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16070 : ∃ k : ℕ, 0 < k ∧ k < 16070 ∧ (16070 - k).Prime ∧ (16070 + k).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16071 : ∃ k : ℕ, 0 < k ∧ k < 16071 ∧ (16071 - k).Prime ∧ (16071 + k).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16072 : ∃ k : ℕ, 0 < k ∧ k < 16072 ∧ (16072 - k).Prime ∧ (16072 + k).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16073 : ∃ k : ℕ, 0 < k ∧ k < 16073 ∧ (16073 - k).Prime ∧ (16073 + k).Prime :=
  ⟨66, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16074 : ∃ k : ℕ, 0 < k ∧ k < 16074 ∧ (16074 - k).Prime ∧ (16074 + k).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16075 : ∃ k : ℕ, 0 < k ∧ k < 16075 ∧ (16075 - k).Prime ∧ (16075 + k).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16076 : ∃ k : ℕ, 0 < k ∧ k < 16076 ∧ (16076 - k).Prime ∧ (16076 + k).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16077 : ∃ k : ℕ, 0 < k ∧ k < 16077 ∧ (16077 - k).Prime ∧ (16077 + k).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16078 : ∃ k : ℕ, 0 < k ∧ k < 16078 ∧ (16078 - k).Prime ∧ (16078 + k).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16079 : ∃ k : ℕ, 0 < k ∧ k < 16079 ∧ (16079 - k).Prime ∧ (16079 + k).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16080 : ∃ k : ℕ, 0 < k ∧ k < 16080 ∧ (16080 - k).Prime ∧ (16080 + k).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16081 : ∃ k : ℕ, 0 < k ∧ k < 16081 ∧ (16081 - k).Prime ∧ (16081 + k).Prime :=
  ⟨108, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16082 : ∃ k : ℕ, 0 < k ∧ k < 16082 ∧ (16082 - k).Prime ∧ (16082 + k).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16083 : ∃ k : ℕ, 0 < k ∧ k < 16083 ∧ (16083 - k).Prime ∧ (16083 + k).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16084 : ∃ k : ℕ, 0 < k ∧ k < 16084 ∧ (16084 - k).Prime ∧ (16084 + k).Prime :=
  ⟨27, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16085 : ∃ k : ℕ, 0 < k ∧ k < 16085 ∧ (16085 - k).Prime ∧ (16085 + k).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16086 : ∃ k : ℕ, 0 < k ∧ k < 16086 ∧ (16086 - k).Prime ∧ (16086 + k).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16087 : ∃ k : ℕ, 0 < k ∧ k < 16087 ∧ (16087 - k).Prime ∧ (16087 + k).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16088 : ∃ k : ℕ, 0 < k ∧ k < 16088 ∧ (16088 - k).Prime ∧ (16088 + k).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16089 : ∃ k : ℕ, 0 < k ∧ k < 16089 ∧ (16089 - k).Prime ∧ (16089 + k).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16090 : ∃ k : ℕ, 0 < k ∧ k < 16090 ∧ (16090 - k).Prime ∧ (16090 + k).Prime :=
  ⟨21, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16091 : ∃ k : ℕ, 0 < k ∧ k < 16091 ∧ (16091 - k).Prime ∧ (16091 + k).Prime :=
  ⟨132, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16092 : ∃ k : ℕ, 0 < k ∧ k < 16092 ∧ (16092 - k).Prime ∧ (16092 + k).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16093 : ∃ k : ℕ, 0 < k ∧ k < 16093 ∧ (16093 - k).Prime ∧ (16093 + k).Prime :=
  ⟨156, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16094 : ∃ k : ℕ, 0 < k ∧ k < 16094 ∧ (16094 - k).Prime ∧ (16094 + k).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16095 : ∃ k : ℕ, 0 < k ∧ k < 16095 ∧ (16095 - k).Prime ∧ (16095 + k).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16096 : ∃ k : ℕ, 0 < k ∧ k < 16096 ∧ (16096 - k).Prime ∧ (16096 + k).Prime :=
  ⟨177, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16097 : ∃ k : ℕ, 0 < k ∧ k < 16097 ∧ (16097 - k).Prime ∧ (16097 + k).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16098 : ∃ k : ℕ, 0 < k ∧ k < 16098 ∧ (16098 - k).Prime ∧ (16098 + k).Prime :=
  ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16099 : ∃ k : ℕ, 0 < k ∧ k < 16099 ∧ (16099 - k).Prime ∧ (16099 + k).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16100 : ∃ k : ℕ, 0 < k ∧ k < 16100 ∧ (16100 - k).Prime ∧ (16100 + k).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16101 : ∃ k : ℕ, 0 < k ∧ k < 16101 ∧ (16101 - k).Prime ∧ (16101 + k).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16102 : ∃ k : ℕ, 0 < k ∧ k < 16102 ∧ (16102 - k).Prime ∧ (16102 + k).Prime :=
  ⟨39, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16103 : ∃ k : ℕ, 0 < k ∧ k < 16103 ∧ (16103 - k).Prime ∧ (16103 + k).Prime :=
  ⟨36, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16104 : ∃ k : ℕ, 0 < k ∧ k < 16104 ∧ (16104 - k).Prime ∧ (16104 + k).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16105 : ∃ k : ℕ, 0 < k ∧ k < 16105 ∧ (16105 - k).Prime ∧ (16105 + k).Prime :=
  ⟨36, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16106 : ∃ k : ℕ, 0 < k ∧ k < 16106 ∧ (16106 - k).Prime ∧ (16106 + k).Prime :=
  ⟨33, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16107 : ∃ k : ℕ, 0 < k ∧ k < 16107 ∧ (16107 - k).Prime ∧ (16107 + k).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16108 : ∃ k : ℕ, 0 < k ∧ k < 16108 ∧ (16108 - k).Prime ∧ (16108 + k).Prime :=
  ⟨75, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16109 : ∃ k : ℕ, 0 < k ∧ k < 16109 ∧ (16109 - k).Prime ∧ (16109 + k).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16110 : ∃ k : ℕ, 0 < k ∧ k < 16110 ∧ (16110 - k).Prime ∧ (16110 + k).Prime :=
  ⟨77, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16111 : ∃ k : ℕ, 0 < k ∧ k < 16111 ∧ (16111 - k).Prime ∧ (16111 + k).Prime :=
  ⟨78, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16112 : ∃ k : ℕ, 0 < k ∧ k < 16112 ∧ (16112 - k).Prime ∧ (16112 + k).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16113 : ∃ k : ℕ, 0 < k ∧ k < 16113 ∧ (16113 - k).Prime ∧ (16113 + k).Prime :=
  ⟨26, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16114 : ∃ k : ℕ, 0 < k ∧ k < 16114 ∧ (16114 - k).Prime ∧ (16114 + k).Prime :=
  ⟨27, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16115 : ∃ k : ℕ, 0 < k ∧ k < 16115 ∧ (16115 - k).Prime ∧ (16115 + k).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16116 : ∃ k : ℕ, 0 < k ∧ k < 16116 ∧ (16116 - k).Prime ∧ (16116 + k).Prime :=
  ⟨25, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16117 : ∃ k : ℕ, 0 < k ∧ k < 16117 ∧ (16117 - k).Prime ∧ (16117 + k).Prime :=
  ⟨216, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16118 : ∃ k : ℕ, 0 < k ∧ k < 16118 ∧ (16118 - k).Prime ∧ (16118 + k).Prime :=
  ⟨21, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16119 : ∃ k : ℕ, 0 < k ∧ k < 16119 ∧ (16119 - k).Prime ∧ (16119 + k).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16120 : ∃ k : ℕ, 0 < k ∧ k < 16120 ∧ (16120 - k).Prime ∧ (16120 + k).Prime :=
  ⟨63, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16121 : ∃ k : ℕ, 0 < k ∧ k < 16121 ∧ (16121 - k).Prime ∧ (16121 + k).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16122 : ∃ k : ℕ, 0 < k ∧ k < 16122 ∧ (16122 - k).Prime ∧ (16122 + k).Prime :=
  ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16123 : ∃ k : ℕ, 0 < k ∧ k < 16123 ∧ (16123 - k).Prime ∧ (16123 + k).Prime :=
  ⟨60, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16124 : ∃ k : ℕ, 0 < k ∧ k < 16124 ∧ (16124 - k).Prime ∧ (16124 + k).Prime :=
  ⟨63, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16125 : ∃ k : ℕ, 0 < k ∧ k < 16125 ∧ (16125 - k).Prime ∧ (16125 + k).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16126 : ∃ k : ℕ, 0 < k ∧ k < 16126 ∧ (16126 - k).Prime ∧ (16126 + k).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16127 : ∃ k : ℕ, 0 < k ∧ k < 16127 ∧ (16127 - k).Prime ∧ (16127 + k).Prime :=
  ⟨60, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16128 : ∃ k : ℕ, 0 < k ∧ k < 16128 ∧ (16128 - k).Prime ∧ (16128 + k).Prime :=
  ⟨55, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16129 : ∃ k : ℕ, 0 < k ∧ k < 16129 ∧ (16129 - k).Prime ∧ (16129 + k).Prime :=
  ⟨60, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16130 : ∃ k : ℕ, 0 < k ∧ k < 16130 ∧ (16130 - k).Prime ∧ (16130 + k).Prime :=
  ⟨57, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16131 : ∃ k : ℕ, 0 < k ∧ k < 16131 ∧ (16131 - k).Prime ∧ (16131 + k).Prime :=
  ⟨58, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16132 : ∃ k : ℕ, 0 < k ∧ k < 16132 ∧ (16132 - k).Prime ∧ (16132 + k).Prime :=
  ⟨99, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16133 : ∃ k : ℕ, 0 < k ∧ k < 16133 ∧ (16133 - k).Prime ∧ (16133 + k).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16134 : ∃ k : ℕ, 0 < k ∧ k < 16134 ∧ (16134 - k).Prime ∧ (16134 + k).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16135 : ∃ k : ℕ, 0 < k ∧ k < 16135 ∧ (16135 - k).Prime ∧ (16135 + k).Prime :=
  ⟨48, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16136 : ∃ k : ℕ, 0 < k ∧ k < 16136 ∧ (16136 - k).Prime ∧ (16136 + k).Prime :=
  ⟨165, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16137 : ∃ k : ℕ, 0 < k ∧ k < 16137 ∧ (16137 - k).Prime ∧ (16137 + k).Prime :=
  ⟨46, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16138 : ∃ k : ℕ, 0 < k ∧ k < 16138 ∧ (16138 - k).Prime ∧ (16138 + k).Prime :=
  ⟨51, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16139 : ∃ k : ℕ, 0 < k ∧ k < 16139 ∧ (16139 - k).Prime ∧ (16139 + k).Prime :=
  ⟨48, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16140 : ∃ k : ℕ, 0 < k ∧ k < 16140 ∧ (16140 - k).Prime ∧ (16140 + k).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16141 : ∃ k : ℕ, 0 < k ∧ k < 16141 ∧ (16141 - k).Prime ∧ (16141 + k).Prime :=
  ⟨108, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16142 : ∃ k : ℕ, 0 < k ∧ k < 16142 ∧ (16142 - k).Prime ∧ (16142 + k).Prime :=
  ⟨45, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16143 : ∃ k : ℕ, 0 < k ∧ k < 16143 ∧ (16143 - k).Prime ∧ (16143 + k).Prime :=
  ⟨40, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16144 : ∃ k : ℕ, 0 < k ∧ k < 16144 ∧ (16144 - k).Prime ∧ (16144 + k).Prime :=
  ⟨87, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16145 : ∃ k : ℕ, 0 < k ∧ k < 16145 ∧ (16145 - k).Prime ∧ (16145 + k).Prime :=
  ⟨42, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16146 : ∃ k : ℕ, 0 < k ∧ k < 16146 ∧ (16146 - k).Prime ∧ (16146 + k).Prime :=
  ⟨43, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16147 : ∃ k : ℕ, 0 < k ∧ k < 16147 ∧ (16147 - k).Prime ∧ (16147 + k).Prime :=
  ⟨36, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16148 : ∃ k : ℕ, 0 < k ∧ k < 16148 ∧ (16148 - k).Prime ∧ (16148 + k).Prime :=
  ⟨45, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16149 : ∃ k : ℕ, 0 < k ∧ k < 16149 ∧ (16149 - k).Prime ∧ (16149 + k).Prime :=
  ⟨38, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16150 : ∃ k : ℕ, 0 < k ∧ k < 16150 ∧ (16150 - k).Prime ∧ (16150 + k).Prime :=
  ⟨39, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_16001_16020 (n : ℕ) (hlo : 16001 ≤ n) (hhi : n ≤ 16020) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ (n - k).Prime ∧ (n + k).Prime := by
  interval_cases n
  · exact exists_16001
  · exact exists_16002
  · exact exists_16003
  · exact exists_16004
  · exact exists_16005
  · exact exists_16006
  · exact exists_16007
  · exact exists_16008
  · exact exists_16009
  · exact exists_16010
  · exact exists_16011
  · exact exists_16012
  · exact exists_16013
  · exact exists_16014
  · exact exists_16015
  · exact exists_16016
  · exact exists_16017
  · exact exists_16018
  · exact exists_16019
  · exact exists_16020
private theorem exists_block_16021_16040 (n : ℕ) (hlo : 16021 ≤ n) (hhi : n ≤ 16040) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ (n - k).Prime ∧ (n + k).Prime := by
  interval_cases n
  · exact exists_16021
  · exact exists_16022
  · exact exists_16023
  · exact exists_16024
  · exact exists_16025
  · exact exists_16026
  · exact exists_16027
  · exact exists_16028
  · exact exists_16029
  · exact exists_16030
  · exact exists_16031
  · exact exists_16032
  · exact exists_16033
  · exact exists_16034
  · exact exists_16035
  · exact exists_16036
  · exact exists_16037
  · exact exists_16038
  · exact exists_16039
  · exact exists_16040
private theorem exists_block_16041_16060 (n : ℕ) (hlo : 16041 ≤ n) (hhi : n ≤ 16060) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ (n - k).Prime ∧ (n + k).Prime := by
  interval_cases n
  · exact exists_16041
  · exact exists_16042
  · exact exists_16043
  · exact exists_16044
  · exact exists_16045
  · exact exists_16046
  · exact exists_16047
  · exact exists_16048
  · exact exists_16049
  · exact exists_16050
  · exact exists_16051
  · exact exists_16052
  · exact exists_16053
  · exact exists_16054
  · exact exists_16055
  · exact exists_16056
  · exact exists_16057
  · exact exists_16058
  · exact exists_16059
  · exact exists_16060
private theorem exists_block_16061_16080 (n : ℕ) (hlo : 16061 ≤ n) (hhi : n ≤ 16080) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ (n - k).Prime ∧ (n + k).Prime := by
  interval_cases n
  · exact exists_16061
  · exact exists_16062
  · exact exists_16063
  · exact exists_16064
  · exact exists_16065
  · exact exists_16066
  · exact exists_16067
  · exact exists_16068
  · exact exists_16069
  · exact exists_16070
  · exact exists_16071
  · exact exists_16072
  · exact exists_16073
  · exact exists_16074
  · exact exists_16075
  · exact exists_16076
  · exact exists_16077
  · exact exists_16078
  · exact exists_16079
  · exact exists_16080
private theorem exists_block_16081_16100 (n : ℕ) (hlo : 16081 ≤ n) (hhi : n ≤ 16100) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ (n - k).Prime ∧ (n + k).Prime := by
  interval_cases n
  · exact exists_16081
  · exact exists_16082
  · exact exists_16083
  · exact exists_16084
  · exact exists_16085
  · exact exists_16086
  · exact exists_16087
  · exact exists_16088
  · exact exists_16089
  · exact exists_16090
  · exact exists_16091
  · exact exists_16092
  · exact exists_16093
  · exact exists_16094
  · exact exists_16095
  · exact exists_16096
  · exact exists_16097
  · exact exists_16098
  · exact exists_16099
  · exact exists_16100
private theorem exists_block_16101_16120 (n : ℕ) (hlo : 16101 ≤ n) (hhi : n ≤ 16120) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ (n - k).Prime ∧ (n + k).Prime := by
  interval_cases n
  · exact exists_16101
  · exact exists_16102
  · exact exists_16103
  · exact exists_16104
  · exact exists_16105
  · exact exists_16106
  · exact exists_16107
  · exact exists_16108
  · exact exists_16109
  · exact exists_16110
  · exact exists_16111
  · exact exists_16112
  · exact exists_16113
  · exact exists_16114
  · exact exists_16115
  · exact exists_16116
  · exact exists_16117
  · exact exists_16118
  · exact exists_16119
  · exact exists_16120
private theorem exists_block_16121_16140 (n : ℕ) (hlo : 16121 ≤ n) (hhi : n ≤ 16140) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ (n - k).Prime ∧ (n + k).Prime := by
  interval_cases n
  · exact exists_16121
  · exact exists_16122
  · exact exists_16123
  · exact exists_16124
  · exact exists_16125
  · exact exists_16126
  · exact exists_16127
  · exact exists_16128
  · exact exists_16129
  · exact exists_16130
  · exact exists_16131
  · exact exists_16132
  · exact exists_16133
  · exact exists_16134
  · exact exists_16135
  · exact exists_16136
  · exact exists_16137
  · exact exists_16138
  · exact exists_16139
  · exact exists_16140
private theorem exists_block_16141_16150 (n : ℕ) (hlo : 16141 ≤ n) (hhi : n ≤ 16150) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ (n - k).Prime ∧ (n + k).Prime := by
  interval_cases n
  · exact exists_16141
  · exact exists_16142
  · exact exists_16143
  · exact exists_16144
  · exact exists_16145
  · exact exists_16146
  · exact exists_16147
  · exact exists_16148
  · exact exists_16149
  · exact exists_16150

private theorem exists_of_range (n : ℕ) (hn : 16000 < n) (hN : n ≤ 16150) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ (n - k).Prime ∧ (n + k).Prime := by
  rcases Nat.lt_or_ge n 16021 with h16021 | h16021
  · exact exists_block_16001_16020 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h16021)
  rcases Nat.lt_or_ge n 16041 with h16041 | h16041
  · exact exists_block_16021_16040 n h16021 (Nat.lt_succ_iff.mp h16041)
  rcases Nat.lt_or_ge n 16061 with h16061 | h16061
  · exact exists_block_16041_16060 n h16041 (Nat.lt_succ_iff.mp h16061)
  rcases Nat.lt_or_ge n 16081 with h16081 | h16081
  · exact exists_block_16061_16080 n h16061 (Nat.lt_succ_iff.mp h16081)
  rcases Nat.lt_or_ge n 16101 with h16101 | h16101
  · exact exists_block_16081_16100 n h16081 (Nat.lt_succ_iff.mp h16101)
  rcases Nat.lt_or_ge n 16121 with h16121 | h16121
  · exact exists_block_16101_16120 n h16101 (Nat.lt_succ_iff.mp h16121)
  rcases Nat.lt_or_ge n 16141 with h16141 | h16141
  · exact exists_block_16121_16140 n h16121 (Nat.lt_succ_iff.mp h16141)
  exact exists_block_16141_16150 n h16141 hN

def H1 : Prop :=
  ∀ n : ℕ, 16000 < n → n ≤ 16150 → ∃ k : ℕ, 0 < k ∧ k < n ∧ (n - k).Prime ∧ (n + k).Prime

def H2 : Prop :=
  ∀ n : ℕ, 16150 < n → 4 ≤ n → ∃ k : ℕ, 0 < k ∧ k < n ∧ (n - k).Prime ∧ (n + k).Prime

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a061357_R2.H2 := by
  intro h1 h2 n h4 hl
  rcases Nat.lt_or_ge 16150 n with h | h
  · exact h2 n h h4
  · exact h1 n hl h

end OMA.R_oeis_a061357_R2_H2_R1
