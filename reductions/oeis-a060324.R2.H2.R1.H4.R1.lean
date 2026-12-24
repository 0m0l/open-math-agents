import OMAReductions.R_oeis_a060324_R2_H2_R1
import Mathlib

/-
  Every odd n with 11001 ≤ n ≤ 11300 satisfies oeis-a060324.
  The leftover is every odd n > 11300.
-/

namespace OMA.R_oeis_a060324_R2_H2_R1_H4_R1

private theorem exists_11001 (_ : Odd 11001) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11001 q :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_11002 (hodd : Odd 11002) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11002 q :=
  absurd hodd (by decide)
private theorem exists_11003 (_ : Odd 11003) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11003 q :=
  ⟨23, by norm_num, by norm_num⟩
private theorem exists_11004 (hodd : Odd 11004) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11004 q :=
  absurd hodd (by decide)
private theorem exists_11005 (_ : Odd 11005) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11005 q :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_11006 (hodd : Odd 11006) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11006 q :=
  absurd hodd (by decide)
private theorem exists_11007 (_ : Odd 11007) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11007 q :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_11008 (hodd : Odd 11008) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11008 q :=
  absurd hodd (by decide)
private theorem exists_11009 (_ : Odd 11009) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11009 q :=
  ⟨41, by norm_num, by norm_num⟩
private theorem exists_11010 (hodd : Odd 11010) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11010 q :=
  absurd hodd (by decide)
private theorem exists_11011 (_ : Odd 11011) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11011 q :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_11012 (hodd : Odd 11012) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11012 q :=
  absurd hodd (by decide)
private theorem exists_11013 (_ : Odd 11013) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11013 q :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_11014 (hodd : Odd 11014) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11014 q :=
  absurd hodd (by decide)
private theorem exists_11015 (_ : Odd 11015) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11015 q :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_11016 (hodd : Odd 11016) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11016 q :=
  absurd hodd (by decide)
private theorem exists_11017 (_ : Odd 11017) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11017 q :=
  ⟨29, by norm_num, by norm_num⟩
private theorem exists_11018 (hodd : Odd 11018) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11018 q :=
  absurd hodd (by decide)
private theorem exists_11019 (_ : Odd 11019) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11019 q :=
  ⟨29, by norm_num, by norm_num⟩
private theorem exists_11020 (hodd : Odd 11020) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11020 q :=
  absurd hodd (by decide)
private theorem exists_11021 (_ : Odd 11021) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11021 q :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_11022 (hodd : Odd 11022) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11022 q :=
  absurd hodd (by decide)
private theorem exists_11023 (_ : Odd 11023) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11023 q :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_11024 (hodd : Odd 11024) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11024 q :=
  absurd hodd (by decide)
private theorem exists_11025 (_ : Odd 11025) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11025 q :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_11026 (hodd : Odd 11026) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11026 q :=
  absurd hodd (by decide)
private theorem exists_11027 (_ : Odd 11027) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11027 q :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_11028 (hodd : Odd 11028) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11028 q :=
  absurd hodd (by decide)
private theorem exists_11029 (_ : Odd 11029) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11029 q :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_11030 (hodd : Odd 11030) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11030 q :=
  absurd hodd (by decide)
private theorem exists_11031 (_ : Odd 11031) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11031 q :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_11032 (hodd : Odd 11032) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11032 q :=
  absurd hodd (by decide)
private theorem exists_11033 (_ : Odd 11033) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11033 q :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_11034 (hodd : Odd 11034) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11034 q :=
  absurd hodd (by decide)
private theorem exists_11035 (_ : Odd 11035) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11035 q :=
  ⟨19, by norm_num, by norm_num⟩
private theorem exists_11036 (hodd : Odd 11036) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11036 q :=
  absurd hodd (by decide)
private theorem exists_11037 (_ : Odd 11037) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11037 q :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_11038 (hodd : Odd 11038) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11038 q :=
  absurd hodd (by decide)
private theorem exists_11039 (_ : Odd 11039) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11039 q :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_11040 (hodd : Odd 11040) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11040 q :=
  absurd hodd (by decide)
private theorem exists_11041 (_ : Odd 11041) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11041 q :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_11042 (hodd : Odd 11042) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11042 q :=
  absurd hodd (by decide)
private theorem exists_11043 (_ : Odd 11043) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11043 q :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_11044 (hodd : Odd 11044) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11044 q :=
  absurd hodd (by decide)
private theorem exists_11045 (_ : Odd 11045) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11045 q :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_11046 (hodd : Odd 11046) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11046 q :=
  absurd hodd (by decide)
private theorem exists_11047 (_ : Odd 11047) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11047 q :=
  ⟨19, by norm_num, by norm_num⟩
private theorem exists_11048 (hodd : Odd 11048) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11048 q :=
  absurd hodd (by decide)
private theorem exists_11049 (_ : Odd 11049) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11049 q :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_11050 (hodd : Odd 11050) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11050 q :=
  absurd hodd (by decide)
private theorem exists_11051 (_ : Odd 11051) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11051 q :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_11052 (hodd : Odd 11052) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11052 q :=
  absurd hodd (by decide)
private theorem exists_11053 (_ : Odd 11053) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11053 q :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_11054 (hodd : Odd 11054) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11054 q :=
  absurd hodd (by decide)
private theorem exists_11055 (_ : Odd 11055) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11055 q :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_11056 (hodd : Odd 11056) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11056 q :=
  absurd hodd (by decide)
private theorem exists_11057 (_ : Odd 11057) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11057 q :=
  ⟨83, by norm_num, by norm_num⟩
private theorem exists_11058 (hodd : Odd 11058) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11058 q :=
  absurd hodd (by decide)
private theorem exists_11059 (_ : Odd 11059) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11059 q :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_11060 (hodd : Odd 11060) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11060 q :=
  absurd hodd (by decide)
private theorem exists_11061 (_ : Odd 11061) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11061 q :=
  ⟨19, by norm_num, by norm_num⟩
private theorem exists_11062 (hodd : Odd 11062) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11062 q :=
  absurd hodd (by decide)
private theorem exists_11063 (_ : Odd 11063) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11063 q :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_11064 (hodd : Odd 11064) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11064 q :=
  absurd hodd (by decide)
private theorem exists_11065 (_ : Odd 11065) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11065 q :=
  ⟨61, by norm_num, by norm_num⟩
private theorem exists_11066 (hodd : Odd 11066) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11066 q :=
  absurd hodd (by decide)
private theorem exists_11067 (_ : Odd 11067) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11067 q :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_11068 (hodd : Odd 11068) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11068 q :=
  absurd hodd (by decide)
private theorem exists_11069 (_ : Odd 11069) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11069 q :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_11070 (hodd : Odd 11070) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11070 q :=
  absurd hodd (by decide)
private theorem exists_11071 (_ : Odd 11071) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11071 q :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_11072 (hodd : Odd 11072) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11072 q :=
  absurd hodd (by decide)
private theorem exists_11073 (_ : Odd 11073) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11073 q :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_11074 (hodd : Odd 11074) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11074 q :=
  absurd hodd (by decide)
private theorem exists_11075 (_ : Odd 11075) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11075 q :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_11076 (hodd : Odd 11076) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11076 q :=
  absurd hodd (by decide)
private theorem exists_11077 (_ : Odd 11077) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11077 q :=
  ⟨19, by norm_num, by norm_num⟩
private theorem exists_11078 (hodd : Odd 11078) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11078 q :=
  absurd hodd (by decide)
private theorem exists_11079 (_ : Odd 11079) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11079 q :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_11080 (hodd : Odd 11080) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11080 q :=
  absurd hodd (by decide)
private theorem exists_11081 (_ : Odd 11081) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11081 q :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_11082 (hodd : Odd 11082) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11082 q :=
  absurd hodd (by decide)
private theorem exists_11083 (_ : Odd 11083) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11083 q :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_11084 (hodd : Odd 11084) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11084 q :=
  absurd hodd (by decide)
private theorem exists_11085 (_ : Odd 11085) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11085 q :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_11086 (hodd : Odd 11086) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11086 q :=
  absurd hodd (by decide)
private theorem exists_11087 (_ : Odd 11087) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11087 q :=
  ⟨71, by norm_num, by norm_num⟩
private theorem exists_11088 (hodd : Odd 11088) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11088 q :=
  absurd hodd (by decide)
private theorem exists_11089 (_ : Odd 11089) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11089 q :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_11090 (hodd : Odd 11090) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11090 q :=
  absurd hodd (by decide)
private theorem exists_11091 (_ : Odd 11091) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11091 q :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_11092 (hodd : Odd 11092) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11092 q :=
  absurd hodd (by decide)
private theorem exists_11093 (_ : Odd 11093) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11093 q :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_11094 (hodd : Odd 11094) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11094 q :=
  absurd hodd (by decide)
private theorem exists_11095 (_ : Odd 11095) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11095 q :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_11096 (hodd : Odd 11096) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11096 q :=
  absurd hodd (by decide)
private theorem exists_11097 (_ : Odd 11097) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11097 q :=
  ⟨41, by norm_num, by norm_num⟩
private theorem exists_11098 (hodd : Odd 11098) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11098 q :=
  absurd hodd (by decide)
private theorem exists_11099 (_ : Odd 11099) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11099 q :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_11100 (hodd : Odd 11100) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11100 q :=
  absurd hodd (by decide)
private theorem exists_11101 (_ : Odd 11101) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11101 q :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_11102 (hodd : Odd 11102) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11102 q :=
  absurd hodd (by decide)
private theorem exists_11103 (_ : Odd 11103) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11103 q :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_11104 (hodd : Odd 11104) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11104 q :=
  absurd hodd (by decide)
private theorem exists_11105 (_ : Odd 11105) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11105 q :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_11106 (hodd : Odd 11106) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11106 q :=
  absurd hodd (by decide)
private theorem exists_11107 (_ : Odd 11107) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11107 q :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_11108 (hodd : Odd 11108) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11108 q :=
  absurd hodd (by decide)
private theorem exists_11109 (_ : Odd 11109) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11109 q :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_11110 (hodd : Odd 11110) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11110 q :=
  absurd hodd (by decide)
private theorem exists_11111 (_ : Odd 11111) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11111 q :=
  ⟨23, by norm_num, by norm_num⟩
private theorem exists_11112 (hodd : Odd 11112) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11112 q :=
  absurd hodd (by decide)
private theorem exists_11113 (_ : Odd 11113) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11113 q :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_11114 (hodd : Odd 11114) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11114 q :=
  absurd hodd (by decide)
private theorem exists_11115 (_ : Odd 11115) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11115 q :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_11116 (hodd : Odd 11116) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11116 q :=
  absurd hodd (by decide)
private theorem exists_11117 (_ : Odd 11117) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11117 q :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_11118 (hodd : Odd 11118) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11118 q :=
  absurd hodd (by decide)
private theorem exists_11119 (_ : Odd 11119) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11119 q :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_11120 (hodd : Odd 11120) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11120 q :=
  absurd hodd (by decide)
private theorem exists_11121 (_ : Odd 11121) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11121 q :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_11122 (hodd : Odd 11122) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11122 q :=
  absurd hodd (by decide)
private theorem exists_11123 (_ : Odd 11123) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11123 q :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_11124 (hodd : Odd 11124) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11124 q :=
  absurd hodd (by decide)
private theorem exists_11125 (_ : Odd 11125) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11125 q :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_11126 (hodd : Odd 11126) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11126 q :=
  absurd hodd (by decide)
private theorem exists_11127 (_ : Odd 11127) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11127 q :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_11128 (hodd : Odd 11128) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11128 q :=
  absurd hodd (by decide)
private theorem exists_11129 (_ : Odd 11129) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11129 q :=
  ⟨41, by norm_num, by norm_num⟩
private theorem exists_11130 (hodd : Odd 11130) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11130 q :=
  absurd hodd (by decide)
private theorem exists_11131 (_ : Odd 11131) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11131 q :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_11132 (hodd : Odd 11132) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11132 q :=
  absurd hodd (by decide)
private theorem exists_11133 (_ : Odd 11133) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11133 q :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_11134 (hodd : Odd 11134) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11134 q :=
  absurd hodd (by decide)
private theorem exists_11135 (_ : Odd 11135) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11135 q :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_11136 (hodd : Odd 11136) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11136 q :=
  absurd hodd (by decide)
private theorem exists_11137 (_ : Odd 11137) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11137 q :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_11138 (hodd : Odd 11138) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11138 q :=
  absurd hodd (by decide)
private theorem exists_11139 (_ : Odd 11139) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11139 q :=
  ⟨19, by norm_num, by norm_num⟩
private theorem exists_11140 (hodd : Odd 11140) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11140 q :=
  absurd hodd (by decide)
private theorem exists_11141 (_ : Odd 11141) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11141 q :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_11142 (hodd : Odd 11142) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11142 q :=
  absurd hodd (by decide)
private theorem exists_11143 (_ : Odd 11143) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11143 q :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_11144 (hodd : Odd 11144) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11144 q :=
  absurd hodd (by decide)
private theorem exists_11145 (_ : Odd 11145) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11145 q :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_11146 (hodd : Odd 11146) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11146 q :=
  absurd hodd (by decide)
private theorem exists_11147 (_ : Odd 11147) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11147 q :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_11148 (hodd : Odd 11148) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11148 q :=
  absurd hodd (by decide)
private theorem exists_11149 (_ : Odd 11149) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11149 q :=
  ⟨19, by norm_num, by norm_num⟩
private theorem exists_11150 (hodd : Odd 11150) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11150 q :=
  absurd hodd (by decide)
private theorem exists_11151 (_ : Odd 11151) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11151 q :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_11152 (hodd : Odd 11152) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11152 q :=
  absurd hodd (by decide)
private theorem exists_11153 (_ : Odd 11153) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11153 q :=
  ⟨23, by norm_num, by norm_num⟩
private theorem exists_11154 (hodd : Odd 11154) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11154 q :=
  absurd hodd (by decide)
private theorem exists_11155 (_ : Odd 11155) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11155 q :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_11156 (hodd : Odd 11156) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11156 q :=
  absurd hodd (by decide)
private theorem exists_11157 (_ : Odd 11157) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11157 q :=
  ⟨41, by norm_num, by norm_num⟩
private theorem exists_11158 (hodd : Odd 11158) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11158 q :=
  absurd hodd (by decide)
private theorem exists_11159 (_ : Odd 11159) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11159 q :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_11160 (hodd : Odd 11160) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11160 q :=
  absurd hodd (by decide)
private theorem exists_11161 (_ : Odd 11161) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11161 q :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_11162 (hodd : Odd 11162) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11162 q :=
  absurd hodd (by decide)
private theorem exists_11163 (_ : Odd 11163) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11163 q :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_11164 (hodd : Odd 11164) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11164 q :=
  absurd hodd (by decide)
private theorem exists_11165 (_ : Odd 11165) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11165 q :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_11166 (hodd : Odd 11166) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11166 q :=
  absurd hodd (by decide)
private theorem exists_11167 (_ : Odd 11167) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11167 q :=
  ⟨19, by norm_num, by norm_num⟩
private theorem exists_11168 (hodd : Odd 11168) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11168 q :=
  absurd hodd (by decide)
private theorem exists_11169 (_ : Odd 11169) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11169 q :=
  ⟨47, by norm_num, by norm_num⟩
private theorem exists_11170 (hodd : Odd 11170) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11170 q :=
  absurd hodd (by decide)
private theorem exists_11171 (_ : Odd 11171) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11171 q :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_11172 (hodd : Odd 11172) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11172 q :=
  absurd hodd (by decide)
private theorem exists_11173 (_ : Odd 11173) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11173 q :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_11174 (hodd : Odd 11174) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11174 q :=
  absurd hodd (by decide)
private theorem exists_11175 (_ : Odd 11175) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11175 q :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_11176 (hodd : Odd 11176) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11176 q :=
  absurd hodd (by decide)
private theorem exists_11177 (_ : Odd 11177) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11177 q :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_11178 (hodd : Odd 11178) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11178 q :=
  absurd hodd (by decide)
private theorem exists_11179 (_ : Odd 11179) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11179 q :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_11180 (hodd : Odd 11180) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11180 q :=
  absurd hodd (by decide)
private theorem exists_11181 (_ : Odd 11181) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11181 q :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_11182 (hodd : Odd 11182) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11182 q :=
  absurd hodd (by decide)
private theorem exists_11183 (_ : Odd 11183) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11183 q :=
  ⟨53, by norm_num, by norm_num⟩
private theorem exists_11184 (hodd : Odd 11184) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11184 q :=
  absurd hodd (by decide)
private theorem exists_11185 (_ : Odd 11185) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11185 q :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_11186 (hodd : Odd 11186) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11186 q :=
  absurd hodd (by decide)
private theorem exists_11187 (_ : Odd 11187) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11187 q :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_11188 (hodd : Odd 11188) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11188 q :=
  absurd hodd (by decide)
private theorem exists_11189 (_ : Odd 11189) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11189 q :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_11190 (hodd : Odd 11190) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11190 q :=
  absurd hodd (by decide)
private theorem exists_11191 (_ : Odd 11191) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11191 q :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_11192 (hodd : Odd 11192) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11192 q :=
  absurd hodd (by decide)
private theorem exists_11193 (_ : Odd 11193) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11193 q :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_11194 (hodd : Odd 11194) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11194 q :=
  absurd hodd (by decide)
private theorem exists_11195 (_ : Odd 11195) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11195 q :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_11196 (hodd : Odd 11196) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11196 q :=
  absurd hodd (by decide)
private theorem exists_11197 (_ : Odd 11197) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11197 q :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_11198 (hodd : Odd 11198) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11198 q :=
  absurd hodd (by decide)
private theorem exists_11199 (_ : Odd 11199) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11199 q :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_11200 (hodd : Odd 11200) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11200 q :=
  absurd hodd (by decide)
private theorem exists_11201 (_ : Odd 11201) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11201 q :=
  ⟨23, by norm_num, by norm_num⟩
private theorem exists_11202 (hodd : Odd 11202) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11202 q :=
  absurd hodd (by decide)
private theorem exists_11203 (_ : Odd 11203) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11203 q :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_11204 (hodd : Odd 11204) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11204 q :=
  absurd hodd (by decide)
private theorem exists_11205 (_ : Odd 11205) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11205 q :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_11206 (hodd : Odd 11206) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11206 q :=
  absurd hodd (by decide)
private theorem exists_11207 (_ : Odd 11207) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11207 q :=
  ⟨53, by norm_num, by norm_num⟩
private theorem exists_11208 (hodd : Odd 11208) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11208 q :=
  absurd hodd (by decide)
private theorem exists_11209 (_ : Odd 11209) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11209 q :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_11210 (hodd : Odd 11210) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11210 q :=
  absurd hodd (by decide)
private theorem exists_11211 (_ : Odd 11211) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11211 q :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_11212 (hodd : Odd 11212) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11212 q :=
  absurd hodd (by decide)
private theorem exists_11213 (_ : Odd 11213) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11213 q :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_11214 (hodd : Odd 11214) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11214 q :=
  absurd hodd (by decide)
private theorem exists_11215 (_ : Odd 11215) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11215 q :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_11216 (hodd : Odd 11216) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11216 q :=
  absurd hodd (by decide)
private theorem exists_11217 (_ : Odd 11217) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11217 q :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_11218 (hodd : Odd 11218) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11218 q :=
  absurd hodd (by decide)
private theorem exists_11219 (_ : Odd 11219) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11219 q :=
  ⟨47, by norm_num, by norm_num⟩
private theorem exists_11220 (hodd : Odd 11220) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11220 q :=
  absurd hodd (by decide)
private theorem exists_11221 (_ : Odd 11221) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11221 q :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_11222 (hodd : Odd 11222) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11222 q :=
  absurd hodd (by decide)
private theorem exists_11223 (_ : Odd 11223) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11223 q :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_11224 (hodd : Odd 11224) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11224 q :=
  absurd hodd (by decide)
private theorem exists_11225 (_ : Odd 11225) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11225 q :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_11226 (hodd : Odd 11226) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11226 q :=
  absurd hodd (by decide)
private theorem exists_11227 (_ : Odd 11227) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11227 q :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_11228 (hodd : Odd 11228) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11228 q :=
  absurd hodd (by decide)
private theorem exists_11229 (_ : Odd 11229) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11229 q :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_11230 (hodd : Odd 11230) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11230 q :=
  absurd hodd (by decide)
private theorem exists_11231 (_ : Odd 11231) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11231 q :=
  ⟨23, by norm_num, by norm_num⟩
private theorem exists_11232 (hodd : Odd 11232) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11232 q :=
  absurd hodd (by decide)
private theorem exists_11233 (_ : Odd 11233) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11233 q :=
  ⟨29, by norm_num, by norm_num⟩
private theorem exists_11234 (hodd : Odd 11234) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11234 q :=
  absurd hodd (by decide)
private theorem exists_11235 (_ : Odd 11235) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11235 q :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_11236 (hodd : Odd 11236) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11236 q :=
  absurd hodd (by decide)
private theorem exists_11237 (_ : Odd 11237) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11237 q :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_11238 (hodd : Odd 11238) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11238 q :=
  absurd hodd (by decide)
private theorem exists_11239 (_ : Odd 11239) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11239 q :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_11240 (hodd : Odd 11240) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11240 q :=
  absurd hodd (by decide)
private theorem exists_11241 (_ : Odd 11241) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11241 q :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_11242 (hodd : Odd 11242) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11242 q :=
  absurd hodd (by decide)
private theorem exists_11243 (_ : Odd 11243) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11243 q :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_11244 (hodd : Odd 11244) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11244 q :=
  absurd hodd (by decide)
private theorem exists_11245 (_ : Odd 11245) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11245 q :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_11246 (hodd : Odd 11246) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11246 q :=
  absurd hodd (by decide)
private theorem exists_11247 (_ : Odd 11247) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11247 q :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_11248 (hodd : Odd 11248) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11248 q :=
  absurd hodd (by decide)
private theorem exists_11249 (_ : Odd 11249) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11249 q :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_11250 (hodd : Odd 11250) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11250 q :=
  absurd hodd (by decide)
private theorem exists_11251 (_ : Odd 11251) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11251 q :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_11252 (hodd : Odd 11252) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11252 q :=
  absurd hodd (by decide)
private theorem exists_11253 (_ : Odd 11253) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11253 q :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_11254 (hodd : Odd 11254) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11254 q :=
  absurd hodd (by decide)
private theorem exists_11255 (_ : Odd 11255) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11255 q :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_11256 (hodd : Odd 11256) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11256 q :=
  absurd hodd (by decide)
private theorem exists_11257 (_ : Odd 11257) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11257 q :=
  ⟨23, by norm_num, by norm_num⟩
private theorem exists_11258 (hodd : Odd 11258) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11258 q :=
  absurd hodd (by decide)
private theorem exists_11259 (_ : Odd 11259) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11259 q :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_11260 (hodd : Odd 11260) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11260 q :=
  absurd hodd (by decide)
private theorem exists_11261 (_ : Odd 11261) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11261 q :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_11262 (hodd : Odd 11262) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11262 q :=
  absurd hodd (by decide)
private theorem exists_11263 (_ : Odd 11263) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11263 q :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_11264 (hodd : Odd 11264) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11264 q :=
  absurd hodd (by decide)
private theorem exists_11265 (_ : Odd 11265) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11265 q :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_11266 (hodd : Odd 11266) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11266 q :=
  absurd hodd (by decide)
private theorem exists_11267 (_ : Odd 11267) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11267 q :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_11268 (hodd : Odd 11268) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11268 q :=
  absurd hodd (by decide)
private theorem exists_11269 (_ : Odd 11269) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11269 q :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_11270 (hodd : Odd 11270) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11270 q :=
  absurd hodd (by decide)
private theorem exists_11271 (_ : Odd 11271) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11271 q :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_11272 (hodd : Odd 11272) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11272 q :=
  absurd hodd (by decide)
private theorem exists_11273 (_ : Odd 11273) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11273 q :=
  ⟨23, by norm_num, by norm_num⟩
private theorem exists_11274 (hodd : Odd 11274) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11274 q :=
  absurd hodd (by decide)
private theorem exists_11275 (_ : Odd 11275) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11275 q :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_11276 (hodd : Odd 11276) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11276 q :=
  absurd hodd (by decide)
private theorem exists_11277 (_ : Odd 11277) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11277 q :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_11278 (hodd : Odd 11278) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11278 q :=
  absurd hodd (by decide)
private theorem exists_11279 (_ : Odd 11279) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11279 q :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_11280 (hodd : Odd 11280) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11280 q :=
  absurd hodd (by decide)
private theorem exists_11281 (_ : Odd 11281) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11281 q :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_11282 (hodd : Odd 11282) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11282 q :=
  absurd hodd (by decide)
private theorem exists_11283 (_ : Odd 11283) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11283 q :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_11284 (hodd : Odd 11284) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11284 q :=
  absurd hodd (by decide)
private theorem exists_11285 (_ : Odd 11285) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11285 q :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_11286 (hodd : Odd 11286) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11286 q :=
  absurd hodd (by decide)
private theorem exists_11287 (_ : Odd 11287) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11287 q :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_11288 (hodd : Odd 11288) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11288 q :=
  absurd hodd (by decide)
private theorem exists_11289 (_ : Odd 11289) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11289 q :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_11290 (hodd : Odd 11290) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11290 q :=
  absurd hodd (by decide)
private theorem exists_11291 (_ : Odd 11291) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11291 q :=
  ⟨47, by norm_num, by norm_num⟩
private theorem exists_11292 (hodd : Odd 11292) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11292 q :=
  absurd hodd (by decide)
private theorem exists_11293 (_ : Odd 11293) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11293 q :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_11294 (hodd : Odd 11294) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11294 q :=
  absurd hodd (by decide)
private theorem exists_11295 (_ : Odd 11295) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11295 q :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_11296 (hodd : Odd 11296) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11296 q :=
  absurd hodd (by decide)
private theorem exists_11297 (_ : Odd 11297) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11297 q :=
  ⟨23, by norm_num, by norm_num⟩
private theorem exists_11298 (hodd : Odd 11298) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11298 q :=
  absurd hodd (by decide)
private theorem exists_11299 (_ : Odd 11299) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11299 q :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_11300 (hodd : Odd 11300) : ∃ q : ℕ, OMA.S_oeis_a060324.Good 11300 q :=
  absurd hodd (by decide)
private theorem exists_block_11001_11020 (n : ℕ) (hlo : 11001 ≤ n) (hhi : n ≤ 11020) (hodd : Odd n) :
    ∃ q : ℕ, OMA.S_oeis_a060324.Good n q := by
  interval_cases n
  · exact exists_11001 hodd
  · exact exists_11002 hodd
  · exact exists_11003 hodd
  · exact exists_11004 hodd
  · exact exists_11005 hodd
  · exact exists_11006 hodd
  · exact exists_11007 hodd
  · exact exists_11008 hodd
  · exact exists_11009 hodd
  · exact exists_11010 hodd
  · exact exists_11011 hodd
  · exact exists_11012 hodd
  · exact exists_11013 hodd
  · exact exists_11014 hodd
  · exact exists_11015 hodd
  · exact exists_11016 hodd
  · exact exists_11017 hodd
  · exact exists_11018 hodd
  · exact exists_11019 hodd
  · exact exists_11020 hodd
private theorem exists_block_11021_11040 (n : ℕ) (hlo : 11021 ≤ n) (hhi : n ≤ 11040) (hodd : Odd n) :
    ∃ q : ℕ, OMA.S_oeis_a060324.Good n q := by
  interval_cases n
  · exact exists_11021 hodd
  · exact exists_11022 hodd
  · exact exists_11023 hodd
  · exact exists_11024 hodd
  · exact exists_11025 hodd
  · exact exists_11026 hodd
  · exact exists_11027 hodd
  · exact exists_11028 hodd
  · exact exists_11029 hodd
  · exact exists_11030 hodd
  · exact exists_11031 hodd
  · exact exists_11032 hodd
  · exact exists_11033 hodd
  · exact exists_11034 hodd
  · exact exists_11035 hodd
  · exact exists_11036 hodd
  · exact exists_11037 hodd
  · exact exists_11038 hodd
  · exact exists_11039 hodd
  · exact exists_11040 hodd
private theorem exists_block_11041_11060 (n : ℕ) (hlo : 11041 ≤ n) (hhi : n ≤ 11060) (hodd : Odd n) :
    ∃ q : ℕ, OMA.S_oeis_a060324.Good n q := by
  interval_cases n
  · exact exists_11041 hodd
  · exact exists_11042 hodd
  · exact exists_11043 hodd
  · exact exists_11044 hodd
  · exact exists_11045 hodd
  · exact exists_11046 hodd
  · exact exists_11047 hodd
  · exact exists_11048 hodd
  · exact exists_11049 hodd
  · exact exists_11050 hodd
  · exact exists_11051 hodd
  · exact exists_11052 hodd
  · exact exists_11053 hodd
  · exact exists_11054 hodd
  · exact exists_11055 hodd
  · exact exists_11056 hodd
  · exact exists_11057 hodd
  · exact exists_11058 hodd
  · exact exists_11059 hodd
  · exact exists_11060 hodd
private theorem exists_block_11061_11080 (n : ℕ) (hlo : 11061 ≤ n) (hhi : n ≤ 11080) (hodd : Odd n) :
    ∃ q : ℕ, OMA.S_oeis_a060324.Good n q := by
  interval_cases n
  · exact exists_11061 hodd
  · exact exists_11062 hodd
  · exact exists_11063 hodd
  · exact exists_11064 hodd
  · exact exists_11065 hodd
  · exact exists_11066 hodd
  · exact exists_11067 hodd
  · exact exists_11068 hodd
  · exact exists_11069 hodd
  · exact exists_11070 hodd
  · exact exists_11071 hodd
  · exact exists_11072 hodd
  · exact exists_11073 hodd
  · exact exists_11074 hodd
  · exact exists_11075 hodd
  · exact exists_11076 hodd
  · exact exists_11077 hodd
  · exact exists_11078 hodd
  · exact exists_11079 hodd
  · exact exists_11080 hodd
private theorem exists_block_11081_11100 (n : ℕ) (hlo : 11081 ≤ n) (hhi : n ≤ 11100) (hodd : Odd n) :
    ∃ q : ℕ, OMA.S_oeis_a060324.Good n q := by
  interval_cases n
  · exact exists_11081 hodd
  · exact exists_11082 hodd
  · exact exists_11083 hodd
  · exact exists_11084 hodd
  · exact exists_11085 hodd
  · exact exists_11086 hodd
  · exact exists_11087 hodd
  · exact exists_11088 hodd
  · exact exists_11089 hodd
  · exact exists_11090 hodd
  · exact exists_11091 hodd
  · exact exists_11092 hodd
  · exact exists_11093 hodd
  · exact exists_11094 hodd
  · exact exists_11095 hodd
  · exact exists_11096 hodd
  · exact exists_11097 hodd
  · exact exists_11098 hodd
  · exact exists_11099 hodd
  · exact exists_11100 hodd
private theorem exists_block_11101_11120 (n : ℕ) (hlo : 11101 ≤ n) (hhi : n ≤ 11120) (hodd : Odd n) :
    ∃ q : ℕ, OMA.S_oeis_a060324.Good n q := by
  interval_cases n
  · exact exists_11101 hodd
  · exact exists_11102 hodd
  · exact exists_11103 hodd
  · exact exists_11104 hodd
  · exact exists_11105 hodd
  · exact exists_11106 hodd
  · exact exists_11107 hodd
  · exact exists_11108 hodd
  · exact exists_11109 hodd
  · exact exists_11110 hodd
  · exact exists_11111 hodd
  · exact exists_11112 hodd
  · exact exists_11113 hodd
  · exact exists_11114 hodd
  · exact exists_11115 hodd
  · exact exists_11116 hodd
  · exact exists_11117 hodd
  · exact exists_11118 hodd
  · exact exists_11119 hodd
  · exact exists_11120 hodd
private theorem exists_block_11121_11140 (n : ℕ) (hlo : 11121 ≤ n) (hhi : n ≤ 11140) (hodd : Odd n) :
    ∃ q : ℕ, OMA.S_oeis_a060324.Good n q := by
  interval_cases n
  · exact exists_11121 hodd
  · exact exists_11122 hodd
  · exact exists_11123 hodd
  · exact exists_11124 hodd
  · exact exists_11125 hodd
  · exact exists_11126 hodd
  · exact exists_11127 hodd
  · exact exists_11128 hodd
  · exact exists_11129 hodd
  · exact exists_11130 hodd
  · exact exists_11131 hodd
  · exact exists_11132 hodd
  · exact exists_11133 hodd
  · exact exists_11134 hodd
  · exact exists_11135 hodd
  · exact exists_11136 hodd
  · exact exists_11137 hodd
  · exact exists_11138 hodd
  · exact exists_11139 hodd
  · exact exists_11140 hodd
private theorem exists_block_11141_11160 (n : ℕ) (hlo : 11141 ≤ n) (hhi : n ≤ 11160) (hodd : Odd n) :
    ∃ q : ℕ, OMA.S_oeis_a060324.Good n q := by
  interval_cases n
  · exact exists_11141 hodd
  · exact exists_11142 hodd
  · exact exists_11143 hodd
  · exact exists_11144 hodd
  · exact exists_11145 hodd
  · exact exists_11146 hodd
  · exact exists_11147 hodd
  · exact exists_11148 hodd
  · exact exists_11149 hodd
  · exact exists_11150 hodd
  · exact exists_11151 hodd
  · exact exists_11152 hodd
  · exact exists_11153 hodd
  · exact exists_11154 hodd
  · exact exists_11155 hodd
  · exact exists_11156 hodd
  · exact exists_11157 hodd
  · exact exists_11158 hodd
  · exact exists_11159 hodd
  · exact exists_11160 hodd
private theorem exists_block_11161_11180 (n : ℕ) (hlo : 11161 ≤ n) (hhi : n ≤ 11180) (hodd : Odd n) :
    ∃ q : ℕ, OMA.S_oeis_a060324.Good n q := by
  interval_cases n
  · exact exists_11161 hodd
  · exact exists_11162 hodd
  · exact exists_11163 hodd
  · exact exists_11164 hodd
  · exact exists_11165 hodd
  · exact exists_11166 hodd
  · exact exists_11167 hodd
  · exact exists_11168 hodd
  · exact exists_11169 hodd
  · exact exists_11170 hodd
  · exact exists_11171 hodd
  · exact exists_11172 hodd
  · exact exists_11173 hodd
  · exact exists_11174 hodd
  · exact exists_11175 hodd
  · exact exists_11176 hodd
  · exact exists_11177 hodd
  · exact exists_11178 hodd
  · exact exists_11179 hodd
  · exact exists_11180 hodd
private theorem exists_block_11181_11200 (n : ℕ) (hlo : 11181 ≤ n) (hhi : n ≤ 11200) (hodd : Odd n) :
    ∃ q : ℕ, OMA.S_oeis_a060324.Good n q := by
  interval_cases n
  · exact exists_11181 hodd
  · exact exists_11182 hodd
  · exact exists_11183 hodd
  · exact exists_11184 hodd
  · exact exists_11185 hodd
  · exact exists_11186 hodd
  · exact exists_11187 hodd
  · exact exists_11188 hodd
  · exact exists_11189 hodd
  · exact exists_11190 hodd
  · exact exists_11191 hodd
  · exact exists_11192 hodd
  · exact exists_11193 hodd
  · exact exists_11194 hodd
  · exact exists_11195 hodd
  · exact exists_11196 hodd
  · exact exists_11197 hodd
  · exact exists_11198 hodd
  · exact exists_11199 hodd
  · exact exists_11200 hodd
private theorem exists_block_11201_11220 (n : ℕ) (hlo : 11201 ≤ n) (hhi : n ≤ 11220) (hodd : Odd n) :
    ∃ q : ℕ, OMA.S_oeis_a060324.Good n q := by
  interval_cases n
  · exact exists_11201 hodd
  · exact exists_11202 hodd
  · exact exists_11203 hodd
  · exact exists_11204 hodd
  · exact exists_11205 hodd
  · exact exists_11206 hodd
  · exact exists_11207 hodd
  · exact exists_11208 hodd
  · exact exists_11209 hodd
  · exact exists_11210 hodd
  · exact exists_11211 hodd
  · exact exists_11212 hodd
  · exact exists_11213 hodd
  · exact exists_11214 hodd
  · exact exists_11215 hodd
  · exact exists_11216 hodd
  · exact exists_11217 hodd
  · exact exists_11218 hodd
  · exact exists_11219 hodd
  · exact exists_11220 hodd
private theorem exists_block_11221_11240 (n : ℕ) (hlo : 11221 ≤ n) (hhi : n ≤ 11240) (hodd : Odd n) :
    ∃ q : ℕ, OMA.S_oeis_a060324.Good n q := by
  interval_cases n
  · exact exists_11221 hodd
  · exact exists_11222 hodd
  · exact exists_11223 hodd
  · exact exists_11224 hodd
  · exact exists_11225 hodd
  · exact exists_11226 hodd
  · exact exists_11227 hodd
  · exact exists_11228 hodd
  · exact exists_11229 hodd
  · exact exists_11230 hodd
  · exact exists_11231 hodd
  · exact exists_11232 hodd
  · exact exists_11233 hodd
  · exact exists_11234 hodd
  · exact exists_11235 hodd
  · exact exists_11236 hodd
  · exact exists_11237 hodd
  · exact exists_11238 hodd
  · exact exists_11239 hodd
  · exact exists_11240 hodd
private theorem exists_block_11241_11260 (n : ℕ) (hlo : 11241 ≤ n) (hhi : n ≤ 11260) (hodd : Odd n) :
    ∃ q : ℕ, OMA.S_oeis_a060324.Good n q := by
  interval_cases n
  · exact exists_11241 hodd
  · exact exists_11242 hodd
  · exact exists_11243 hodd
  · exact exists_11244 hodd
  · exact exists_11245 hodd
  · exact exists_11246 hodd
  · exact exists_11247 hodd
  · exact exists_11248 hodd
  · exact exists_11249 hodd
  · exact exists_11250 hodd
  · exact exists_11251 hodd
  · exact exists_11252 hodd
  · exact exists_11253 hodd
  · exact exists_11254 hodd
  · exact exists_11255 hodd
  · exact exists_11256 hodd
  · exact exists_11257 hodd
  · exact exists_11258 hodd
  · exact exists_11259 hodd
  · exact exists_11260 hodd
private theorem exists_block_11261_11280 (n : ℕ) (hlo : 11261 ≤ n) (hhi : n ≤ 11280) (hodd : Odd n) :
    ∃ q : ℕ, OMA.S_oeis_a060324.Good n q := by
  interval_cases n
  · exact exists_11261 hodd
  · exact exists_11262 hodd
  · exact exists_11263 hodd
  · exact exists_11264 hodd
  · exact exists_11265 hodd
  · exact exists_11266 hodd
  · exact exists_11267 hodd
  · exact exists_11268 hodd
  · exact exists_11269 hodd
  · exact exists_11270 hodd
  · exact exists_11271 hodd
  · exact exists_11272 hodd
  · exact exists_11273 hodd
  · exact exists_11274 hodd
  · exact exists_11275 hodd
  · exact exists_11276 hodd
  · exact exists_11277 hodd
  · exact exists_11278 hodd
  · exact exists_11279 hodd
  · exact exists_11280 hodd
private theorem exists_block_11281_11300 (n : ℕ) (hlo : 11281 ≤ n) (hhi : n ≤ 11300) (hodd : Odd n) :
    ∃ q : ℕ, OMA.S_oeis_a060324.Good n q := by
  interval_cases n
  · exact exists_11281 hodd
  · exact exists_11282 hodd
  · exact exists_11283 hodd
  · exact exists_11284 hodd
  · exact exists_11285 hodd
  · exact exists_11286 hodd
  · exact exists_11287 hodd
  · exact exists_11288 hodd
  · exact exists_11289 hodd
  · exact exists_11290 hodd
  · exact exists_11291 hodd
  · exact exists_11292 hodd
  · exact exists_11293 hodd
  · exact exists_11294 hodd
  · exact exists_11295 hodd
  · exact exists_11296 hodd
  · exact exists_11297 hodd
  · exact exists_11298 hodd
  · exact exists_11299 hodd
  · exact exists_11300 hodd

private theorem exists_of_range (n : ℕ) (hn : 11000 < n) (hN : n ≤ 11300) (hodd : Odd n) :
    ∃ q : ℕ, OMA.S_oeis_a060324.Good n q := by
  rcases Nat.lt_or_ge n 11021 with h11021 | h11021
  · exact exists_block_11001_11020 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h11021) hodd
  rcases Nat.lt_or_ge n 11041 with h11041 | h11041
  · exact exists_block_11021_11040 n h11021 (Nat.lt_succ_iff.mp h11041) hodd
  rcases Nat.lt_or_ge n 11061 with h11061 | h11061
  · exact exists_block_11041_11060 n h11041 (Nat.lt_succ_iff.mp h11061) hodd
  rcases Nat.lt_or_ge n 11081 with h11081 | h11081
  · exact exists_block_11061_11080 n h11061 (Nat.lt_succ_iff.mp h11081) hodd
  rcases Nat.lt_or_ge n 11101 with h11101 | h11101
  · exact exists_block_11081_11100 n h11081 (Nat.lt_succ_iff.mp h11101) hodd
  rcases Nat.lt_or_ge n 11121 with h11121 | h11121
  · exact exists_block_11101_11120 n h11101 (Nat.lt_succ_iff.mp h11121) hodd
  rcases Nat.lt_or_ge n 11141 with h11141 | h11141
  · exact exists_block_11121_11140 n h11121 (Nat.lt_succ_iff.mp h11141) hodd
  rcases Nat.lt_or_ge n 11161 with h11161 | h11161
  · exact exists_block_11141_11160 n h11141 (Nat.lt_succ_iff.mp h11161) hodd
  rcases Nat.lt_or_ge n 11181 with h11181 | h11181
  · exact exists_block_11161_11180 n h11161 (Nat.lt_succ_iff.mp h11181) hodd
  rcases Nat.lt_or_ge n 11201 with h11201 | h11201
  · exact exists_block_11181_11200 n h11181 (Nat.lt_succ_iff.mp h11201) hodd
  rcases Nat.lt_or_ge n 11221 with h11221 | h11221
  · exact exists_block_11201_11220 n h11201 (Nat.lt_succ_iff.mp h11221) hodd
  rcases Nat.lt_or_ge n 11241 with h11241 | h11241
  · exact exists_block_11221_11240 n h11221 (Nat.lt_succ_iff.mp h11241) hodd
  rcases Nat.lt_or_ge n 11261 with h11261 | h11261
  · exact exists_block_11241_11260 n h11241 (Nat.lt_succ_iff.mp h11261) hodd
  rcases Nat.lt_or_ge n 11281 with h11281 | h11281
  · exact exists_block_11261_11280 n h11261 (Nat.lt_succ_iff.mp h11281) hodd
  exact exists_block_11281_11300 n h11281 hN hodd

def H1 : Prop :=
  ∀ n : ℕ, 11000 < n → n ≤ 11300 → Odd n → ∃ q : ℕ, OMA.S_oeis_a060324.Good n q

def H2 : Prop :=
  ∀ n : ℕ, 11300 < n → Odd n → ∃ q : ℕ, OMA.S_oeis_a060324.Good n q

theorem H1_holds : H1 := by
  intro n hn hN hodd
  exact exists_of_range n hn hN hodd

theorem main : H1 → H2 → OMA.R_oeis_a060324_R2_H2_R1.H4 := by
  intro h1 h2 n hn hodd
  rcases Nat.lt_or_ge 11300 n with h | h
  · exact h2 n h hodd
  · exact h1 n hn h hodd

end OMA.R_oeis_a060324_R2_H2_R1_H4_R1
