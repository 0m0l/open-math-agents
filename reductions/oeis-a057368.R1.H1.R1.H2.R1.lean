import OMAReductions.R_oeis_a057368_R1_H1_R1
import Mathlib

/-
  Every n with 3001 ≤ n ≤ 3150: if n is even some 1 ≤ b ≤ n has n^2 + b^2 prime.
  The leftover is every n > 3150.
-/

namespace OMA.R_oeis_a057368_R1_H1_R1_H2_R1

private theorem exists_3001 (he : Even 3001) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3001 ∧ (3001 ^ 2 + b ^ 2).Prime :=
  absurd he (by decide)
private theorem exists_3002 (he : Even 3002) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3002 ∧ (3002 ^ 2 + b ^ 2).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3003 (he : Even 3003) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3003 ∧ (3003 ^ 2 + b ^ 2).Prime :=
  absurd he (by decide)
private theorem exists_3004 (he : Even 3004) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3004 ∧ (3004 ^ 2 + b ^ 2).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3005 (he : Even 3005) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3005 ∧ (3005 ^ 2 + b ^ 2).Prime :=
  absurd he (by decide)
private theorem exists_3006 (he : Even 3006) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3006 ∧ (3006 ^ 2 + b ^ 2).Prime :=
  ⟨31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3007 (he : Even 3007) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3007 ∧ (3007 ^ 2 + b ^ 2).Prime :=
  absurd he (by decide)
private theorem exists_3008 (he : Even 3008) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3008 ∧ (3008 ^ 2 + b ^ 2).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3009 (he : Even 3009) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3009 ∧ (3009 ^ 2 + b ^ 2).Prime :=
  absurd he (by decide)
private theorem exists_3010 (he : Even 3010) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3010 ∧ (3010 ^ 2 + b ^ 2).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3011 (he : Even 3011) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3011 ∧ (3011 ^ 2 + b ^ 2).Prime :=
  absurd he (by decide)
private theorem exists_3012 (he : Even 3012) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3012 ∧ (3012 ^ 2 + b ^ 2).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3013 (he : Even 3013) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3013 ∧ (3013 ^ 2 + b ^ 2).Prime :=
  absurd he (by decide)
private theorem exists_3014 (he : Even 3014) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3014 ∧ (3014 ^ 2 + b ^ 2).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3015 (he : Even 3015) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3015 ∧ (3015 ^ 2 + b ^ 2).Prime :=
  absurd he (by decide)
private theorem exists_3016 (he : Even 3016) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3016 ∧ (3016 ^ 2 + b ^ 2).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3017 (he : Even 3017) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3017 ∧ (3017 ^ 2 + b ^ 2).Prime :=
  absurd he (by decide)
private theorem exists_3018 (he : Even 3018) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3018 ∧ (3018 ^ 2 + b ^ 2).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3019 (he : Even 3019) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3019 ∧ (3019 ^ 2 + b ^ 2).Prime :=
  absurd he (by decide)
private theorem exists_3020 (he : Even 3020) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3020 ∧ (3020 ^ 2 + b ^ 2).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3021 (he : Even 3021) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3021 ∧ (3021 ^ 2 + b ^ 2).Prime :=
  absurd he (by decide)
private theorem exists_3022 (he : Even 3022) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3022 ∧ (3022 ^ 2 + b ^ 2).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3023 (he : Even 3023) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3023 ∧ (3023 ^ 2 + b ^ 2).Prime :=
  absurd he (by decide)
private theorem exists_3024 (he : Even 3024) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3024 ∧ (3024 ^ 2 + b ^ 2).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3025 (he : Even 3025) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3025 ∧ (3025 ^ 2 + b ^ 2).Prime :=
  absurd he (by decide)
private theorem exists_3026 (he : Even 3026) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3026 ∧ (3026 ^ 2 + b ^ 2).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3027 (he : Even 3027) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3027 ∧ (3027 ^ 2 + b ^ 2).Prime :=
  absurd he (by decide)
private theorem exists_3028 (he : Even 3028) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3028 ∧ (3028 ^ 2 + b ^ 2).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3029 (he : Even 3029) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3029 ∧ (3029 ^ 2 + b ^ 2).Prime :=
  absurd he (by decide)
private theorem exists_3030 (he : Even 3030) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3030 ∧ (3030 ^ 2 + b ^ 2).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3031 (he : Even 3031) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3031 ∧ (3031 ^ 2 + b ^ 2).Prime :=
  absurd he (by decide)
private theorem exists_3032 (he : Even 3032) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3032 ∧ (3032 ^ 2 + b ^ 2).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3033 (he : Even 3033) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3033 ∧ (3033 ^ 2 + b ^ 2).Prime :=
  absurd he (by decide)
private theorem exists_3034 (he : Even 3034) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3034 ∧ (3034 ^ 2 + b ^ 2).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3035 (he : Even 3035) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3035 ∧ (3035 ^ 2 + b ^ 2).Prime :=
  absurd he (by decide)
private theorem exists_3036 (he : Even 3036) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3036 ∧ (3036 ^ 2 + b ^ 2).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3037 (he : Even 3037) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3037 ∧ (3037 ^ 2 + b ^ 2).Prime :=
  absurd he (by decide)
private theorem exists_3038 (he : Even 3038) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3038 ∧ (3038 ^ 2 + b ^ 2).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3039 (he : Even 3039) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3039 ∧ (3039 ^ 2 + b ^ 2).Prime :=
  absurd he (by decide)
private theorem exists_3040 (he : Even 3040) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3040 ∧ (3040 ^ 2 + b ^ 2).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3041 (he : Even 3041) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3041 ∧ (3041 ^ 2 + b ^ 2).Prime :=
  absurd he (by decide)
private theorem exists_3042 (he : Even 3042) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3042 ∧ (3042 ^ 2 + b ^ 2).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3043 (he : Even 3043) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3043 ∧ (3043 ^ 2 + b ^ 2).Prime :=
  absurd he (by decide)
private theorem exists_3044 (he : Even 3044) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3044 ∧ (3044 ^ 2 + b ^ 2).Prime :=
  ⟨31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3045 (he : Even 3045) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3045 ∧ (3045 ^ 2 + b ^ 2).Prime :=
  absurd he (by decide)
private theorem exists_3046 (he : Even 3046) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3046 ∧ (3046 ^ 2 + b ^ 2).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3047 (he : Even 3047) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3047 ∧ (3047 ^ 2 + b ^ 2).Prime :=
  absurd he (by decide)
private theorem exists_3048 (he : Even 3048) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3048 ∧ (3048 ^ 2 + b ^ 2).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3049 (he : Even 3049) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3049 ∧ (3049 ^ 2 + b ^ 2).Prime :=
  absurd he (by decide)
private theorem exists_3050 (he : Even 3050) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3050 ∧ (3050 ^ 2 + b ^ 2).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3051 (he : Even 3051) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3051 ∧ (3051 ^ 2 + b ^ 2).Prime :=
  absurd he (by decide)
private theorem exists_3052 (he : Even 3052) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3052 ∧ (3052 ^ 2 + b ^ 2).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3053 (he : Even 3053) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3053 ∧ (3053 ^ 2 + b ^ 2).Prime :=
  absurd he (by decide)
private theorem exists_3054 (he : Even 3054) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3054 ∧ (3054 ^ 2 + b ^ 2).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3055 (he : Even 3055) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3055 ∧ (3055 ^ 2 + b ^ 2).Prime :=
  absurd he (by decide)
private theorem exists_3056 (he : Even 3056) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3056 ∧ (3056 ^ 2 + b ^ 2).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3057 (he : Even 3057) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3057 ∧ (3057 ^ 2 + b ^ 2).Prime :=
  absurd he (by decide)
private theorem exists_3058 (he : Even 3058) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3058 ∧ (3058 ^ 2 + b ^ 2).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3059 (he : Even 3059) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3059 ∧ (3059 ^ 2 + b ^ 2).Prime :=
  absurd he (by decide)
private theorem exists_3060 (he : Even 3060) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3060 ∧ (3060 ^ 2 + b ^ 2).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3061 (he : Even 3061) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3061 ∧ (3061 ^ 2 + b ^ 2).Prime :=
  absurd he (by decide)
private theorem exists_3062 (he : Even 3062) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3062 ∧ (3062 ^ 2 + b ^ 2).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3063 (he : Even 3063) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3063 ∧ (3063 ^ 2 + b ^ 2).Prime :=
  absurd he (by decide)
private theorem exists_3064 (he : Even 3064) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3064 ∧ (3064 ^ 2 + b ^ 2).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3065 (he : Even 3065) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3065 ∧ (3065 ^ 2 + b ^ 2).Prime :=
  absurd he (by decide)
private theorem exists_3066 (he : Even 3066) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3066 ∧ (3066 ^ 2 + b ^ 2).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3067 (he : Even 3067) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3067 ∧ (3067 ^ 2 + b ^ 2).Prime :=
  absurd he (by decide)
private theorem exists_3068 (he : Even 3068) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3068 ∧ (3068 ^ 2 + b ^ 2).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3069 (he : Even 3069) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3069 ∧ (3069 ^ 2 + b ^ 2).Prime :=
  absurd he (by decide)
private theorem exists_3070 (he : Even 3070) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3070 ∧ (3070 ^ 2 + b ^ 2).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3071 (he : Even 3071) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3071 ∧ (3071 ^ 2 + b ^ 2).Prime :=
  absurd he (by decide)
private theorem exists_3072 (he : Even 3072) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3072 ∧ (3072 ^ 2 + b ^ 2).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3073 (he : Even 3073) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3073 ∧ (3073 ^ 2 + b ^ 2).Prime :=
  absurd he (by decide)
private theorem exists_3074 (he : Even 3074) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3074 ∧ (3074 ^ 2 + b ^ 2).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3075 (he : Even 3075) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3075 ∧ (3075 ^ 2 + b ^ 2).Prime :=
  absurd he (by decide)
private theorem exists_3076 (he : Even 3076) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3076 ∧ (3076 ^ 2 + b ^ 2).Prime :=
  ⟨31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3077 (he : Even 3077) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3077 ∧ (3077 ^ 2 + b ^ 2).Prime :=
  absurd he (by decide)
private theorem exists_3078 (he : Even 3078) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3078 ∧ (3078 ^ 2 + b ^ 2).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3079 (he : Even 3079) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3079 ∧ (3079 ^ 2 + b ^ 2).Prime :=
  absurd he (by decide)
private theorem exists_3080 (he : Even 3080) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3080 ∧ (3080 ^ 2 + b ^ 2).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3081 (he : Even 3081) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3081 ∧ (3081 ^ 2 + b ^ 2).Prime :=
  absurd he (by decide)
private theorem exists_3082 (he : Even 3082) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3082 ∧ (3082 ^ 2 + b ^ 2).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3083 (he : Even 3083) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3083 ∧ (3083 ^ 2 + b ^ 2).Prime :=
  absurd he (by decide)
private theorem exists_3084 (he : Even 3084) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3084 ∧ (3084 ^ 2 + b ^ 2).Prime :=
  ⟨19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3085 (he : Even 3085) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3085 ∧ (3085 ^ 2 + b ^ 2).Prime :=
  absurd he (by decide)
private theorem exists_3086 (he : Even 3086) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3086 ∧ (3086 ^ 2 + b ^ 2).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3087 (he : Even 3087) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3087 ∧ (3087 ^ 2 + b ^ 2).Prime :=
  absurd he (by decide)
private theorem exists_3088 (he : Even 3088) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3088 ∧ (3088 ^ 2 + b ^ 2).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3089 (he : Even 3089) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3089 ∧ (3089 ^ 2 + b ^ 2).Prime :=
  absurd he (by decide)
private theorem exists_3090 (he : Even 3090) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3090 ∧ (3090 ^ 2 + b ^ 2).Prime :=
  ⟨37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3091 (he : Even 3091) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3091 ∧ (3091 ^ 2 + b ^ 2).Prime :=
  absurd he (by decide)
private theorem exists_3092 (he : Even 3092) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3092 ∧ (3092 ^ 2 + b ^ 2).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3093 (he : Even 3093) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3093 ∧ (3093 ^ 2 + b ^ 2).Prime :=
  absurd he (by decide)
private theorem exists_3094 (he : Even 3094) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3094 ∧ (3094 ^ 2 + b ^ 2).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3095 (he : Even 3095) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3095 ∧ (3095 ^ 2 + b ^ 2).Prime :=
  absurd he (by decide)
private theorem exists_3096 (he : Even 3096) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3096 ∧ (3096 ^ 2 + b ^ 2).Prime :=
  ⟨19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3097 (he : Even 3097) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3097 ∧ (3097 ^ 2 + b ^ 2).Prime :=
  absurd he (by decide)
private theorem exists_3098 (he : Even 3098) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3098 ∧ (3098 ^ 2 + b ^ 2).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3099 (he : Even 3099) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3099 ∧ (3099 ^ 2 + b ^ 2).Prime :=
  absurd he (by decide)
private theorem exists_3100 (he : Even 3100) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3100 ∧ (3100 ^ 2 + b ^ 2).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3101 (he : Even 3101) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3101 ∧ (3101 ^ 2 + b ^ 2).Prime :=
  absurd he (by decide)
private theorem exists_3102 (he : Even 3102) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3102 ∧ (3102 ^ 2 + b ^ 2).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3103 (he : Even 3103) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3103 ∧ (3103 ^ 2 + b ^ 2).Prime :=
  absurd he (by decide)
private theorem exists_3104 (he : Even 3104) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3104 ∧ (3104 ^ 2 + b ^ 2).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3105 (he : Even 3105) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3105 ∧ (3105 ^ 2 + b ^ 2).Prime :=
  absurd he (by decide)
private theorem exists_3106 (he : Even 3106) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3106 ∧ (3106 ^ 2 + b ^ 2).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3107 (he : Even 3107) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3107 ∧ (3107 ^ 2 + b ^ 2).Prime :=
  absurd he (by decide)
private theorem exists_3108 (he : Even 3108) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3108 ∧ (3108 ^ 2 + b ^ 2).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3109 (he : Even 3109) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3109 ∧ (3109 ^ 2 + b ^ 2).Prime :=
  absurd he (by decide)
private theorem exists_3110 (he : Even 3110) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3110 ∧ (3110 ^ 2 + b ^ 2).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3111 (he : Even 3111) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3111 ∧ (3111 ^ 2 + b ^ 2).Prime :=
  absurd he (by decide)
private theorem exists_3112 (he : Even 3112) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3112 ∧ (3112 ^ 2 + b ^ 2).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3113 (he : Even 3113) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3113 ∧ (3113 ^ 2 + b ^ 2).Prime :=
  absurd he (by decide)
private theorem exists_3114 (he : Even 3114) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3114 ∧ (3114 ^ 2 + b ^ 2).Prime :=
  ⟨31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3115 (he : Even 3115) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3115 ∧ (3115 ^ 2 + b ^ 2).Prime :=
  absurd he (by decide)
private theorem exists_3116 (he : Even 3116) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3116 ∧ (3116 ^ 2 + b ^ 2).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3117 (he : Even 3117) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3117 ∧ (3117 ^ 2 + b ^ 2).Prime :=
  absurd he (by decide)
private theorem exists_3118 (he : Even 3118) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3118 ∧ (3118 ^ 2 + b ^ 2).Prime :=
  ⟨25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3119 (he : Even 3119) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3119 ∧ (3119 ^ 2 + b ^ 2).Prime :=
  absurd he (by decide)
private theorem exists_3120 (he : Even 3120) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3120 ∧ (3120 ^ 2 + b ^ 2).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3121 (he : Even 3121) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3121 ∧ (3121 ^ 2 + b ^ 2).Prime :=
  absurd he (by decide)
private theorem exists_3122 (he : Even 3122) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3122 ∧ (3122 ^ 2 + b ^ 2).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3123 (he : Even 3123) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3123 ∧ (3123 ^ 2 + b ^ 2).Prime :=
  absurd he (by decide)
private theorem exists_3124 (he : Even 3124) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3124 ∧ (3124 ^ 2 + b ^ 2).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3125 (he : Even 3125) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3125 ∧ (3125 ^ 2 + b ^ 2).Prime :=
  absurd he (by decide)
private theorem exists_3126 (he : Even 3126) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3126 ∧ (3126 ^ 2 + b ^ 2).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3127 (he : Even 3127) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3127 ∧ (3127 ^ 2 + b ^ 2).Prime :=
  absurd he (by decide)
private theorem exists_3128 (he : Even 3128) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3128 ∧ (3128 ^ 2 + b ^ 2).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3129 (he : Even 3129) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3129 ∧ (3129 ^ 2 + b ^ 2).Prime :=
  absurd he (by decide)
private theorem exists_3130 (he : Even 3130) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3130 ∧ (3130 ^ 2 + b ^ 2).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3131 (he : Even 3131) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3131 ∧ (3131 ^ 2 + b ^ 2).Prime :=
  absurd he (by decide)
private theorem exists_3132 (he : Even 3132) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3132 ∧ (3132 ^ 2 + b ^ 2).Prime :=
  ⟨25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3133 (he : Even 3133) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3133 ∧ (3133 ^ 2 + b ^ 2).Prime :=
  absurd he (by decide)
private theorem exists_3134 (he : Even 3134) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3134 ∧ (3134 ^ 2 + b ^ 2).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3135 (he : Even 3135) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3135 ∧ (3135 ^ 2 + b ^ 2).Prime :=
  absurd he (by decide)
private theorem exists_3136 (he : Even 3136) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3136 ∧ (3136 ^ 2 + b ^ 2).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3137 (he : Even 3137) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3137 ∧ (3137 ^ 2 + b ^ 2).Prime :=
  absurd he (by decide)
private theorem exists_3138 (he : Even 3138) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3138 ∧ (3138 ^ 2 + b ^ 2).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3139 (he : Even 3139) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3139 ∧ (3139 ^ 2 + b ^ 2).Prime :=
  absurd he (by decide)
private theorem exists_3140 (he : Even 3140) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3140 ∧ (3140 ^ 2 + b ^ 2).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3141 (he : Even 3141) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3141 ∧ (3141 ^ 2 + b ^ 2).Prime :=
  absurd he (by decide)
private theorem exists_3142 (he : Even 3142) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3142 ∧ (3142 ^ 2 + b ^ 2).Prime :=
  ⟨23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3143 (he : Even 3143) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3143 ∧ (3143 ^ 2 + b ^ 2).Prime :=
  absurd he (by decide)
private theorem exists_3144 (he : Even 3144) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3144 ∧ (3144 ^ 2 + b ^ 2).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3145 (he : Even 3145) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3145 ∧ (3145 ^ 2 + b ^ 2).Prime :=
  absurd he (by decide)
private theorem exists_3146 (he : Even 3146) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3146 ∧ (3146 ^ 2 + b ^ 2).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3147 (he : Even 3147) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3147 ∧ (3147 ^ 2 + b ^ 2).Prime :=
  absurd he (by decide)
private theorem exists_3148 (he : Even 3148) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3148 ∧ (3148 ^ 2 + b ^ 2).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3149 (he : Even 3149) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3149 ∧ (3149 ^ 2 + b ^ 2).Prime :=
  absurd he (by decide)
private theorem exists_3150 (he : Even 3150) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3150 ∧ (3150 ^ 2 + b ^ 2).Prime :=
  ⟨23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_3001_3020 (n : ℕ) (hlo : 3001 ≤ n) (hhi : n ≤ 3020) (he : Even n) :
    ∃ b : ℕ, 1 ≤ b ∧ b ≤ n ∧ (n ^ 2 + b ^ 2).Prime := by
  interval_cases n
  · exact exists_3001 he
  · exact exists_3002 he
  · exact exists_3003 he
  · exact exists_3004 he
  · exact exists_3005 he
  · exact exists_3006 he
  · exact exists_3007 he
  · exact exists_3008 he
  · exact exists_3009 he
  · exact exists_3010 he
  · exact exists_3011 he
  · exact exists_3012 he
  · exact exists_3013 he
  · exact exists_3014 he
  · exact exists_3015 he
  · exact exists_3016 he
  · exact exists_3017 he
  · exact exists_3018 he
  · exact exists_3019 he
  · exact exists_3020 he
private theorem exists_block_3021_3040 (n : ℕ) (hlo : 3021 ≤ n) (hhi : n ≤ 3040) (he : Even n) :
    ∃ b : ℕ, 1 ≤ b ∧ b ≤ n ∧ (n ^ 2 + b ^ 2).Prime := by
  interval_cases n
  · exact exists_3021 he
  · exact exists_3022 he
  · exact exists_3023 he
  · exact exists_3024 he
  · exact exists_3025 he
  · exact exists_3026 he
  · exact exists_3027 he
  · exact exists_3028 he
  · exact exists_3029 he
  · exact exists_3030 he
  · exact exists_3031 he
  · exact exists_3032 he
  · exact exists_3033 he
  · exact exists_3034 he
  · exact exists_3035 he
  · exact exists_3036 he
  · exact exists_3037 he
  · exact exists_3038 he
  · exact exists_3039 he
  · exact exists_3040 he
private theorem exists_block_3041_3060 (n : ℕ) (hlo : 3041 ≤ n) (hhi : n ≤ 3060) (he : Even n) :
    ∃ b : ℕ, 1 ≤ b ∧ b ≤ n ∧ (n ^ 2 + b ^ 2).Prime := by
  interval_cases n
  · exact exists_3041 he
  · exact exists_3042 he
  · exact exists_3043 he
  · exact exists_3044 he
  · exact exists_3045 he
  · exact exists_3046 he
  · exact exists_3047 he
  · exact exists_3048 he
  · exact exists_3049 he
  · exact exists_3050 he
  · exact exists_3051 he
  · exact exists_3052 he
  · exact exists_3053 he
  · exact exists_3054 he
  · exact exists_3055 he
  · exact exists_3056 he
  · exact exists_3057 he
  · exact exists_3058 he
  · exact exists_3059 he
  · exact exists_3060 he
private theorem exists_block_3061_3080 (n : ℕ) (hlo : 3061 ≤ n) (hhi : n ≤ 3080) (he : Even n) :
    ∃ b : ℕ, 1 ≤ b ∧ b ≤ n ∧ (n ^ 2 + b ^ 2).Prime := by
  interval_cases n
  · exact exists_3061 he
  · exact exists_3062 he
  · exact exists_3063 he
  · exact exists_3064 he
  · exact exists_3065 he
  · exact exists_3066 he
  · exact exists_3067 he
  · exact exists_3068 he
  · exact exists_3069 he
  · exact exists_3070 he
  · exact exists_3071 he
  · exact exists_3072 he
  · exact exists_3073 he
  · exact exists_3074 he
  · exact exists_3075 he
  · exact exists_3076 he
  · exact exists_3077 he
  · exact exists_3078 he
  · exact exists_3079 he
  · exact exists_3080 he
private theorem exists_block_3081_3100 (n : ℕ) (hlo : 3081 ≤ n) (hhi : n ≤ 3100) (he : Even n) :
    ∃ b : ℕ, 1 ≤ b ∧ b ≤ n ∧ (n ^ 2 + b ^ 2).Prime := by
  interval_cases n
  · exact exists_3081 he
  · exact exists_3082 he
  · exact exists_3083 he
  · exact exists_3084 he
  · exact exists_3085 he
  · exact exists_3086 he
  · exact exists_3087 he
  · exact exists_3088 he
  · exact exists_3089 he
  · exact exists_3090 he
  · exact exists_3091 he
  · exact exists_3092 he
  · exact exists_3093 he
  · exact exists_3094 he
  · exact exists_3095 he
  · exact exists_3096 he
  · exact exists_3097 he
  · exact exists_3098 he
  · exact exists_3099 he
  · exact exists_3100 he
private theorem exists_block_3101_3120 (n : ℕ) (hlo : 3101 ≤ n) (hhi : n ≤ 3120) (he : Even n) :
    ∃ b : ℕ, 1 ≤ b ∧ b ≤ n ∧ (n ^ 2 + b ^ 2).Prime := by
  interval_cases n
  · exact exists_3101 he
  · exact exists_3102 he
  · exact exists_3103 he
  · exact exists_3104 he
  · exact exists_3105 he
  · exact exists_3106 he
  · exact exists_3107 he
  · exact exists_3108 he
  · exact exists_3109 he
  · exact exists_3110 he
  · exact exists_3111 he
  · exact exists_3112 he
  · exact exists_3113 he
  · exact exists_3114 he
  · exact exists_3115 he
  · exact exists_3116 he
  · exact exists_3117 he
  · exact exists_3118 he
  · exact exists_3119 he
  · exact exists_3120 he
private theorem exists_block_3121_3140 (n : ℕ) (hlo : 3121 ≤ n) (hhi : n ≤ 3140) (he : Even n) :
    ∃ b : ℕ, 1 ≤ b ∧ b ≤ n ∧ (n ^ 2 + b ^ 2).Prime := by
  interval_cases n
  · exact exists_3121 he
  · exact exists_3122 he
  · exact exists_3123 he
  · exact exists_3124 he
  · exact exists_3125 he
  · exact exists_3126 he
  · exact exists_3127 he
  · exact exists_3128 he
  · exact exists_3129 he
  · exact exists_3130 he
  · exact exists_3131 he
  · exact exists_3132 he
  · exact exists_3133 he
  · exact exists_3134 he
  · exact exists_3135 he
  · exact exists_3136 he
  · exact exists_3137 he
  · exact exists_3138 he
  · exact exists_3139 he
  · exact exists_3140 he
private theorem exists_block_3141_3150 (n : ℕ) (hlo : 3141 ≤ n) (hhi : n ≤ 3150) (he : Even n) :
    ∃ b : ℕ, 1 ≤ b ∧ b ≤ n ∧ (n ^ 2 + b ^ 2).Prime := by
  interval_cases n
  · exact exists_3141 he
  · exact exists_3142 he
  · exact exists_3143 he
  · exact exists_3144 he
  · exact exists_3145 he
  · exact exists_3146 he
  · exact exists_3147 he
  · exact exists_3148 he
  · exact exists_3149 he
  · exact exists_3150 he

private theorem exists_of_range (n : ℕ) (hn : 3000 < n) (hN : n ≤ 3150) (he : Even n) :
    ∃ b : ℕ, 1 ≤ b ∧ b ≤ n ∧ (n ^ 2 + b ^ 2).Prime := by
  rcases Nat.lt_or_ge n 3021 with h3021 | h3021
  · exact exists_block_3001_3020 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h3021) he
  rcases Nat.lt_or_ge n 3041 with h3041 | h3041
  · exact exists_block_3021_3040 n h3021 (Nat.lt_succ_iff.mp h3041) he
  rcases Nat.lt_or_ge n 3061 with h3061 | h3061
  · exact exists_block_3041_3060 n h3041 (Nat.lt_succ_iff.mp h3061) he
  rcases Nat.lt_or_ge n 3081 with h3081 | h3081
  · exact exists_block_3061_3080 n h3061 (Nat.lt_succ_iff.mp h3081) he
  rcases Nat.lt_or_ge n 3101 with h3101 | h3101
  · exact exists_block_3081_3100 n h3081 (Nat.lt_succ_iff.mp h3101) he
  rcases Nat.lt_or_ge n 3121 with h3121 | h3121
  · exact exists_block_3101_3120 n h3101 (Nat.lt_succ_iff.mp h3121) he
  rcases Nat.lt_or_ge n 3141 with h3141 | h3141
  · exact exists_block_3121_3140 n h3121 (Nat.lt_succ_iff.mp h3141) he
  exact exists_block_3141_3150 n h3141 hN he

def H1 : Prop :=
  ∀ n : ℕ, 3000 < n → n ≤ 3150 → Even n → ∃ b : ℕ, 1 ≤ b ∧ b ≤ n ∧ (n ^ 2 + b ^ 2).Prime

def H2 : Prop :=
  ∀ n : ℕ, 3150 < n → Even n → 0 < n → ∃ b : ℕ, 1 ≤ b ∧ b ≤ n ∧ (n ^ 2 + b ^ 2).Prime

theorem H1_holds : H1 := by
  intro n hn hN he
  exact exists_of_range n hn hN he

theorem main : H1 → H2 → OMA.R_oeis_a057368_R1_H1_R1.H2 := by
  intro h1 h2 n he h0 hl
  rcases Nat.lt_or_ge 3150 n with h | h
  · exact h2 n h he h0
  · exact h1 n hl h he

end OMA.R_oeis_a057368_R1_H1_R1_H2_R1
