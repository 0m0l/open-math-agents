import OMAReductions.R_oeis_a089348_R1
import Mathlib

/-
  Every n with 3000 < n ≤ 3150 has a prime 10kn + 1 with 0 < k < n, so a n < 10n^2 + 1.
  The leftover is every n > 3150.
-/

namespace OMA.R_oeis_a089348_R1_H2_R1

theorem a_lt_of {n k : ℕ} (hk : 0 < k) (hp : Nat.Prime (10 * k * n + 1)) (hlt : 10 * k * n + 1 < 10 * n ^ 2 + 1) :
    OMA.S_oeis_a089348.a n < 10 * n ^ 2 + 1 :=
  lt_of_le_of_lt (Nat.sInf_le ⟨hp, k, hk, rfl⟩) hlt

private theorem exists_3001 : OMA.S_oeis_a089348.a 3001 < 10 * 3001 ^ 2 + 1 :=
  a_lt_of (k := 1) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3002 : OMA.S_oeis_a089348.a 3002 < 10 * 3002 ^ 2 + 1 :=
  a_lt_of (k := 2) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3003 : OMA.S_oeis_a089348.a 3003 < 10 * 3003 ^ 2 + 1 :=
  a_lt_of (k := 4) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3004 : OMA.S_oeis_a089348.a 3004 < 10 * 3004 ^ 2 + 1 :=
  a_lt_of (k := 3) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3005 : OMA.S_oeis_a089348.a 3005 < 10 * 3005 ^ 2 + 1 :=
  a_lt_of (k := 2) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3006 : OMA.S_oeis_a089348.a 3006 < 10 * 3006 ^ 2 + 1 :=
  a_lt_of (k := 5) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3007 : OMA.S_oeis_a089348.a 3007 < 10 * 3007 ^ 2 + 1 :=
  a_lt_of (k := 1) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3008 : OMA.S_oeis_a089348.a 3008 < 10 * 3008 ^ 2 + 1 :=
  a_lt_of (k := 2) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3009 : OMA.S_oeis_a089348.a 3009 < 10 * 3009 ^ 2 + 1 :=
  a_lt_of (k := 1) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3010 : OMA.S_oeis_a089348.a 3010 < 10 * 3010 ^ 2 + 1 :=
  a_lt_of (k := 4) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3011 : OMA.S_oeis_a089348.a 3011 < 10 * 3011 ^ 2 + 1 :=
  a_lt_of (k := 5) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3012 : OMA.S_oeis_a089348.a 3012 < 10 * 3012 ^ 2 + 1 :=
  a_lt_of (k := 12) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3013 : OMA.S_oeis_a089348.a 3013 < 10 * 3013 ^ 2 + 1 :=
  a_lt_of (k := 7) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3014 : OMA.S_oeis_a089348.a 3014 < 10 * 3014 ^ 2 + 1 :=
  a_lt_of (k := 9) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3015 : OMA.S_oeis_a089348.a 3015 < 10 * 3015 ^ 2 + 1 :=
  a_lt_of (k := 7) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3016 : OMA.S_oeis_a089348.a 3016 < 10 * 3016 ^ 2 + 1 :=
  a_lt_of (k := 1) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3017 : OMA.S_oeis_a089348.a 3017 < 10 * 3017 ^ 2 + 1 :=
  a_lt_of (k := 3) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3018 : OMA.S_oeis_a089348.a 3018 < 10 * 3018 ^ 2 + 1 :=
  a_lt_of (k := 1) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3019 : OMA.S_oeis_a089348.a 3019 < 10 * 3019 ^ 2 + 1 :=
  a_lt_of (k := 6) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3020 : OMA.S_oeis_a089348.a 3020 < 10 * 3020 ^ 2 + 1 :=
  a_lt_of (k := 6) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3021 : OMA.S_oeis_a089348.a 3021 < 10 * 3021 ^ 2 + 1 :=
  a_lt_of (k := 1) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3022 : OMA.S_oeis_a089348.a 3022 < 10 * 3022 ^ 2 + 1 :=
  a_lt_of (k := 9) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3023 : OMA.S_oeis_a089348.a 3023 < 10 * 3023 ^ 2 + 1 :=
  a_lt_of (k := 14) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3024 : OMA.S_oeis_a089348.a 3024 < 10 * 3024 ^ 2 + 1 :=
  a_lt_of (k := 1) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3025 : OMA.S_oeis_a089348.a 3025 < 10 * 3025 ^ 2 + 1 :=
  a_lt_of (k := 4) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3026 : OMA.S_oeis_a089348.a 3026 < 10 * 3026 ^ 2 + 1 :=
  a_lt_of (k := 2) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3027 : OMA.S_oeis_a089348.a 3027 < 10 * 3027 ^ 2 + 1 :=
  a_lt_of (k := 1) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3028 : OMA.S_oeis_a089348.a 3028 < 10 * 3028 ^ 2 + 1 :=
  a_lt_of (k := 3) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3029 : OMA.S_oeis_a089348.a 3029 < 10 * 3029 ^ 2 + 1 :=
  a_lt_of (k := 5) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3030 : OMA.S_oeis_a089348.a 3030 < 10 * 3030 ^ 2 + 1 :=
  a_lt_of (k := 2) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3031 : OMA.S_oeis_a089348.a 3031 < 10 * 3031 ^ 2 + 1 :=
  a_lt_of (k := 3) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3032 : OMA.S_oeis_a089348.a 3032 < 10 * 3032 ^ 2 + 1 :=
  a_lt_of (k := 12) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3033 : OMA.S_oeis_a089348.a 3033 < 10 * 3033 ^ 2 + 1 :=
  a_lt_of (k := 2) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3034 : OMA.S_oeis_a089348.a 3034 < 10 * 3034 ^ 2 + 1 :=
  a_lt_of (k := 1) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3035 : OMA.S_oeis_a089348.a 3035 < 10 * 3035 ^ 2 + 1 :=
  a_lt_of (k := 6) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3036 : OMA.S_oeis_a089348.a 3036 < 10 * 3036 ^ 2 + 1 :=
  a_lt_of (k := 3) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3037 : OMA.S_oeis_a089348.a 3037 < 10 * 3037 ^ 2 + 1 :=
  a_lt_of (k := 13) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3038 : OMA.S_oeis_a089348.a 3038 < 10 * 3038 ^ 2 + 1 :=
  a_lt_of (k := 2) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3039 : OMA.S_oeis_a089348.a 3039 < 10 * 3039 ^ 2 + 1 :=
  a_lt_of (k := 1) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3040 : OMA.S_oeis_a089348.a 3040 < 10 * 3040 ^ 2 + 1 :=
  a_lt_of (k := 7) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3041 : OMA.S_oeis_a089348.a 3041 < 10 * 3041 ^ 2 + 1 :=
  a_lt_of (k := 2) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3042 : OMA.S_oeis_a089348.a 3042 < 10 * 3042 ^ 2 + 1 :=
  a_lt_of (k := 16) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3043 : OMA.S_oeis_a089348.a 3043 < 10 * 3043 ^ 2 + 1 :=
  a_lt_of (k := 1) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3044 : OMA.S_oeis_a089348.a 3044 < 10 * 3044 ^ 2 + 1 :=
  a_lt_of (k := 6) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3045 : OMA.S_oeis_a089348.a 3045 < 10 * 3045 ^ 2 + 1 :=
  a_lt_of (k := 2) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3046 : OMA.S_oeis_a089348.a 3046 < 10 * 3046 ^ 2 + 1 :=
  a_lt_of (k := 3) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3047 : OMA.S_oeis_a089348.a 3047 < 10 * 3047 ^ 2 + 1 :=
  a_lt_of (k := 3) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3048 : OMA.S_oeis_a089348.a 3048 < 10 * 3048 ^ 2 + 1 :=
  a_lt_of (k := 2) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3049 : OMA.S_oeis_a089348.a 3049 < 10 * 3049 ^ 2 + 1 :=
  a_lt_of (k := 1) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3050 : OMA.S_oeis_a089348.a 3050 < 10 * 3050 ^ 2 + 1 :=
  a_lt_of (k := 2) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3051 : OMA.S_oeis_a089348.a 3051 < 10 * 3051 ^ 2 + 1 :=
  a_lt_of (k := 4) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3052 : OMA.S_oeis_a089348.a 3052 < 10 * 3052 ^ 2 + 1 :=
  a_lt_of (k := 4) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3053 : OMA.S_oeis_a089348.a 3053 < 10 * 3053 ^ 2 + 1 :=
  a_lt_of (k := 3) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3054 : OMA.S_oeis_a089348.a 3054 < 10 * 3054 ^ 2 + 1 :=
  a_lt_of (k := 3) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3055 : OMA.S_oeis_a089348.a 3055 < 10 * 3055 ^ 2 + 1 :=
  a_lt_of (k := 4) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3056 : OMA.S_oeis_a089348.a 3056 < 10 * 3056 ^ 2 + 1 :=
  a_lt_of (k := 2) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3057 : OMA.S_oeis_a089348.a 3057 < 10 * 3057 ^ 2 + 1 :=
  a_lt_of (k := 2) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3058 : OMA.S_oeis_a089348.a 3058 < 10 * 3058 ^ 2 + 1 :=
  a_lt_of (k := 4) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3059 : OMA.S_oeis_a089348.a 3059 < 10 * 3059 ^ 2 + 1 :=
  a_lt_of (k := 3) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3060 : OMA.S_oeis_a089348.a 3060 < 10 * 3060 ^ 2 + 1 :=
  a_lt_of (k := 3) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3061 : OMA.S_oeis_a089348.a 3061 < 10 * 3061 ^ 2 + 1 :=
  a_lt_of (k := 6) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3062 : OMA.S_oeis_a089348.a 3062 < 10 * 3062 ^ 2 + 1 :=
  a_lt_of (k := 9) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3063 : OMA.S_oeis_a089348.a 3063 < 10 * 3063 ^ 2 + 1 :=
  a_lt_of (k := 1) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3064 : OMA.S_oeis_a089348.a 3064 < 10 * 3064 ^ 2 + 1 :=
  a_lt_of (k := 3) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3065 : OMA.S_oeis_a089348.a 3065 < 10 * 3065 ^ 2 + 1 :=
  a_lt_of (k := 3) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3066 : OMA.S_oeis_a089348.a 3066 < 10 * 3066 ^ 2 + 1 :=
  a_lt_of (k := 1) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3067 : OMA.S_oeis_a089348.a 3067 < 10 * 3067 ^ 2 + 1 :=
  a_lt_of (k := 1) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3068 : OMA.S_oeis_a089348.a 3068 < 10 * 3068 ^ 2 + 1 :=
  a_lt_of (k := 3) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3069 : OMA.S_oeis_a089348.a 3069 < 10 * 3069 ^ 2 + 1 :=
  a_lt_of (k := 2) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3070 : OMA.S_oeis_a089348.a 3070 < 10 * 3070 ^ 2 + 1 :=
  a_lt_of (k := 13) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3071 : OMA.S_oeis_a089348.a 3071 < 10 * 3071 ^ 2 + 1 :=
  a_lt_of (k := 8) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3072 : OMA.S_oeis_a089348.a 3072 < 10 * 3072 ^ 2 + 1 :=
  a_lt_of (k := 2) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3073 : OMA.S_oeis_a089348.a 3073 < 10 * 3073 ^ 2 + 1 :=
  a_lt_of (k := 4) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3074 : OMA.S_oeis_a089348.a 3074 < 10 * 3074 ^ 2 + 1 :=
  a_lt_of (k := 3) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3075 : OMA.S_oeis_a089348.a 3075 < 10 * 3075 ^ 2 + 1 :=
  a_lt_of (k := 3) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3076 : OMA.S_oeis_a089348.a 3076 < 10 * 3076 ^ 2 + 1 :=
  a_lt_of (k := 18) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3077 : OMA.S_oeis_a089348.a 3077 < 10 * 3077 ^ 2 + 1 :=
  a_lt_of (k := 3) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3078 : OMA.S_oeis_a089348.a 3078 < 10 * 3078 ^ 2 + 1 :=
  a_lt_of (k := 1) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3079 : OMA.S_oeis_a089348.a 3079 < 10 * 3079 ^ 2 + 1 :=
  a_lt_of (k := 7) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3080 : OMA.S_oeis_a089348.a 3080 < 10 * 3080 ^ 2 + 1 :=
  a_lt_of (k := 3) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3081 : OMA.S_oeis_a089348.a 3081 < 10 * 3081 ^ 2 + 1 :=
  a_lt_of (k := 3) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3082 : OMA.S_oeis_a089348.a 3082 < 10 * 3082 ^ 2 + 1 :=
  a_lt_of (k := 3) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3083 : OMA.S_oeis_a089348.a 3083 < 10 * 3083 ^ 2 + 1 :=
  a_lt_of (k := 8) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3084 : OMA.S_oeis_a089348.a 3084 < 10 * 3084 ^ 2 + 1 :=
  a_lt_of (k := 1) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3085 : OMA.S_oeis_a089348.a 3085 < 10 * 3085 ^ 2 + 1 :=
  a_lt_of (k := 1) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3086 : OMA.S_oeis_a089348.a 3086 < 10 * 3086 ^ 2 + 1 :=
  a_lt_of (k := 3) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3087 : OMA.S_oeis_a089348.a 3087 < 10 * 3087 ^ 2 + 1 :=
  a_lt_of (k := 1) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3088 : OMA.S_oeis_a089348.a 3088 < 10 * 3088 ^ 2 + 1 :=
  a_lt_of (k := 1) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3089 : OMA.S_oeis_a089348.a 3089 < 10 * 3089 ^ 2 + 1 :=
  a_lt_of (k := 2) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3090 : OMA.S_oeis_a089348.a 3090 < 10 * 3090 ^ 2 + 1 :=
  a_lt_of (k := 4) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3091 : OMA.S_oeis_a089348.a 3091 < 10 * 3091 ^ 2 + 1 :=
  a_lt_of (k := 1) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3092 : OMA.S_oeis_a089348.a 3092 < 10 * 3092 ^ 2 + 1 :=
  a_lt_of (k := 3) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3093 : OMA.S_oeis_a089348.a 3093 < 10 * 3093 ^ 2 + 1 :=
  a_lt_of (k := 1) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3094 : OMA.S_oeis_a089348.a 3094 < 10 * 3094 ^ 2 + 1 :=
  a_lt_of (k := 1) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3095 : OMA.S_oeis_a089348.a 3095 < 10 * 3095 ^ 2 + 1 :=
  a_lt_of (k := 8) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3096 : OMA.S_oeis_a089348.a 3096 < 10 * 3096 ^ 2 + 1 :=
  a_lt_of (k := 16) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3097 : OMA.S_oeis_a089348.a 3097 < 10 * 3097 ^ 2 + 1 :=
  a_lt_of (k := 1) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3098 : OMA.S_oeis_a089348.a 3098 < 10 * 3098 ^ 2 + 1 :=
  a_lt_of (k := 2) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3099 : OMA.S_oeis_a089348.a 3099 < 10 * 3099 ^ 2 + 1 :=
  a_lt_of (k := 2) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3100 : OMA.S_oeis_a089348.a 3100 < 10 * 3100 ^ 2 + 1 :=
  a_lt_of (k := 3) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3101 : OMA.S_oeis_a089348.a 3101 < 10 * 3101 ^ 2 + 1 :=
  a_lt_of (k := 12) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3102 : OMA.S_oeis_a089348.a 3102 < 10 * 3102 ^ 2 + 1 :=
  a_lt_of (k := 8) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3103 : OMA.S_oeis_a089348.a 3103 < 10 * 3103 ^ 2 + 1 :=
  a_lt_of (k := 4) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3104 : OMA.S_oeis_a089348.a 3104 < 10 * 3104 ^ 2 + 1 :=
  a_lt_of (k := 2) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3105 : OMA.S_oeis_a089348.a 3105 < 10 * 3105 ^ 2 + 1 :=
  a_lt_of (k := 1) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3106 : OMA.S_oeis_a089348.a 3106 < 10 * 3106 ^ 2 + 1 :=
  a_lt_of (k := 7) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3107 : OMA.S_oeis_a089348.a 3107 < 10 * 3107 ^ 2 + 1 :=
  a_lt_of (k := 2) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3108 : OMA.S_oeis_a089348.a 3108 < 10 * 3108 ^ 2 + 1 :=
  a_lt_of (k := 1) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3109 : OMA.S_oeis_a089348.a 3109 < 10 * 3109 ^ 2 + 1 :=
  a_lt_of (k := 1) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3110 : OMA.S_oeis_a089348.a 3110 < 10 * 3110 ^ 2 + 1 :=
  a_lt_of (k := 2) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3111 : OMA.S_oeis_a089348.a 3111 < 10 * 3111 ^ 2 + 1 :=
  a_lt_of (k := 7) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3112 : OMA.S_oeis_a089348.a 3112 < 10 * 3112 ^ 2 + 1 :=
  a_lt_of (k := 1) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3113 : OMA.S_oeis_a089348.a 3113 < 10 * 3113 ^ 2 + 1 :=
  a_lt_of (k := 12) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3114 : OMA.S_oeis_a089348.a 3114 < 10 * 3114 ^ 2 + 1 :=
  a_lt_of (k := 4) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3115 : OMA.S_oeis_a089348.a 3115 < 10 * 3115 ^ 2 + 1 :=
  a_lt_of (k := 1) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3116 : OMA.S_oeis_a089348.a 3116 < 10 * 3116 ^ 2 + 1 :=
  a_lt_of (k := 3) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3117 : OMA.S_oeis_a089348.a 3117 < 10 * 3117 ^ 2 + 1 :=
  a_lt_of (k := 5) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3118 : OMA.S_oeis_a089348.a 3118 < 10 * 3118 ^ 2 + 1 :=
  a_lt_of (k := 1) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3119 : OMA.S_oeis_a089348.a 3119 < 10 * 3119 ^ 2 + 1 :=
  a_lt_of (k := 6) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3120 : OMA.S_oeis_a089348.a 3120 < 10 * 3120 ^ 2 + 1 :=
  a_lt_of (k := 2) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3121 : OMA.S_oeis_a089348.a 3121 < 10 * 3121 ^ 2 + 1 :=
  a_lt_of (k := 10) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3122 : OMA.S_oeis_a089348.a 3122 < 10 * 3122 ^ 2 + 1 :=
  a_lt_of (k := 12) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3123 : OMA.S_oeis_a089348.a 3123 < 10 * 3123 ^ 2 + 1 :=
  a_lt_of (k := 1) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3124 : OMA.S_oeis_a089348.a 3124 < 10 * 3124 ^ 2 + 1 :=
  a_lt_of (k := 6) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3125 : OMA.S_oeis_a089348.a 3125 < 10 * 3125 ^ 2 + 1 :=
  a_lt_of (k := 2) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3126 : OMA.S_oeis_a089348.a 3126 < 10 * 3126 ^ 2 + 1 :=
  a_lt_of (k := 10) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3127 : OMA.S_oeis_a089348.a 3127 < 10 * 3127 ^ 2 + 1 :=
  a_lt_of (k := 1) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3128 : OMA.S_oeis_a089348.a 3128 < 10 * 3128 ^ 2 + 1 :=
  a_lt_of (k := 18) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3129 : OMA.S_oeis_a089348.a 3129 < 10 * 3129 ^ 2 + 1 :=
  a_lt_of (k := 2) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3130 : OMA.S_oeis_a089348.a 3130 < 10 * 3130 ^ 2 + 1 :=
  a_lt_of (k := 3) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3131 : OMA.S_oeis_a089348.a 3131 < 10 * 3131 ^ 2 + 1 :=
  a_lt_of (k := 6) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3132 : OMA.S_oeis_a089348.a 3132 < 10 * 3132 ^ 2 + 1 :=
  a_lt_of (k := 1) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3133 : OMA.S_oeis_a089348.a 3133 < 10 * 3133 ^ 2 + 1 :=
  a_lt_of (k := 7) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3134 : OMA.S_oeis_a089348.a 3134 < 10 * 3134 ^ 2 + 1 :=
  a_lt_of (k := 8) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3135 : OMA.S_oeis_a089348.a 3135 < 10 * 3135 ^ 2 + 1 :=
  a_lt_of (k := 2) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3136 : OMA.S_oeis_a089348.a 3136 < 10 * 3136 ^ 2 + 1 :=
  a_lt_of (k := 4) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3137 : OMA.S_oeis_a089348.a 3137 < 10 * 3137 ^ 2 + 1 :=
  a_lt_of (k := 3) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3138 : OMA.S_oeis_a089348.a 3138 < 10 * 3138 ^ 2 + 1 :=
  a_lt_of (k := 2) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3139 : OMA.S_oeis_a089348.a 3139 < 10 * 3139 ^ 2 + 1 :=
  a_lt_of (k := 1) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3140 : OMA.S_oeis_a089348.a 3140 < 10 * 3140 ^ 2 + 1 :=
  a_lt_of (k := 2) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3141 : OMA.S_oeis_a089348.a 3141 < 10 * 3141 ^ 2 + 1 :=
  a_lt_of (k := 4) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3142 : OMA.S_oeis_a089348.a 3142 < 10 * 3142 ^ 2 + 1 :=
  a_lt_of (k := 3) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3143 : OMA.S_oeis_a089348.a 3143 < 10 * 3143 ^ 2 + 1 :=
  a_lt_of (k := 2) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3144 : OMA.S_oeis_a089348.a 3144 < 10 * 3144 ^ 2 + 1 :=
  a_lt_of (k := 3) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3145 : OMA.S_oeis_a089348.a 3145 < 10 * 3145 ^ 2 + 1 :=
  a_lt_of (k := 3) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3146 : OMA.S_oeis_a089348.a 3146 < 10 * 3146 ^ 2 + 1 :=
  a_lt_of (k := 2) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3147 : OMA.S_oeis_a089348.a 3147 < 10 * 3147 ^ 2 + 1 :=
  a_lt_of (k := 5) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3148 : OMA.S_oeis_a089348.a 3148 < 10 * 3148 ^ 2 + 1 :=
  a_lt_of (k := 1) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3149 : OMA.S_oeis_a089348.a 3149 < 10 * 3149 ^ 2 + 1 :=
  a_lt_of (k := 2) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_3150 : OMA.S_oeis_a089348.a 3150 < 10 * 3150 ^ 2 + 1 :=
  a_lt_of (k := 4) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_block_3001_3020 (n : ℕ) (hlo : 3001 ≤ n) (hhi : n ≤ 3020) :
    OMA.S_oeis_a089348.a n < 10 * n ^ 2 + 1 := by
  interval_cases n
  · exact exists_3001
  · exact exists_3002
  · exact exists_3003
  · exact exists_3004
  · exact exists_3005
  · exact exists_3006
  · exact exists_3007
  · exact exists_3008
  · exact exists_3009
  · exact exists_3010
  · exact exists_3011
  · exact exists_3012
  · exact exists_3013
  · exact exists_3014
  · exact exists_3015
  · exact exists_3016
  · exact exists_3017
  · exact exists_3018
  · exact exists_3019
  · exact exists_3020
private theorem exists_block_3021_3040 (n : ℕ) (hlo : 3021 ≤ n) (hhi : n ≤ 3040) :
    OMA.S_oeis_a089348.a n < 10 * n ^ 2 + 1 := by
  interval_cases n
  · exact exists_3021
  · exact exists_3022
  · exact exists_3023
  · exact exists_3024
  · exact exists_3025
  · exact exists_3026
  · exact exists_3027
  · exact exists_3028
  · exact exists_3029
  · exact exists_3030
  · exact exists_3031
  · exact exists_3032
  · exact exists_3033
  · exact exists_3034
  · exact exists_3035
  · exact exists_3036
  · exact exists_3037
  · exact exists_3038
  · exact exists_3039
  · exact exists_3040
private theorem exists_block_3041_3060 (n : ℕ) (hlo : 3041 ≤ n) (hhi : n ≤ 3060) :
    OMA.S_oeis_a089348.a n < 10 * n ^ 2 + 1 := by
  interval_cases n
  · exact exists_3041
  · exact exists_3042
  · exact exists_3043
  · exact exists_3044
  · exact exists_3045
  · exact exists_3046
  · exact exists_3047
  · exact exists_3048
  · exact exists_3049
  · exact exists_3050
  · exact exists_3051
  · exact exists_3052
  · exact exists_3053
  · exact exists_3054
  · exact exists_3055
  · exact exists_3056
  · exact exists_3057
  · exact exists_3058
  · exact exists_3059
  · exact exists_3060
private theorem exists_block_3061_3080 (n : ℕ) (hlo : 3061 ≤ n) (hhi : n ≤ 3080) :
    OMA.S_oeis_a089348.a n < 10 * n ^ 2 + 1 := by
  interval_cases n
  · exact exists_3061
  · exact exists_3062
  · exact exists_3063
  · exact exists_3064
  · exact exists_3065
  · exact exists_3066
  · exact exists_3067
  · exact exists_3068
  · exact exists_3069
  · exact exists_3070
  · exact exists_3071
  · exact exists_3072
  · exact exists_3073
  · exact exists_3074
  · exact exists_3075
  · exact exists_3076
  · exact exists_3077
  · exact exists_3078
  · exact exists_3079
  · exact exists_3080
private theorem exists_block_3081_3100 (n : ℕ) (hlo : 3081 ≤ n) (hhi : n ≤ 3100) :
    OMA.S_oeis_a089348.a n < 10 * n ^ 2 + 1 := by
  interval_cases n
  · exact exists_3081
  · exact exists_3082
  · exact exists_3083
  · exact exists_3084
  · exact exists_3085
  · exact exists_3086
  · exact exists_3087
  · exact exists_3088
  · exact exists_3089
  · exact exists_3090
  · exact exists_3091
  · exact exists_3092
  · exact exists_3093
  · exact exists_3094
  · exact exists_3095
  · exact exists_3096
  · exact exists_3097
  · exact exists_3098
  · exact exists_3099
  · exact exists_3100
private theorem exists_block_3101_3120 (n : ℕ) (hlo : 3101 ≤ n) (hhi : n ≤ 3120) :
    OMA.S_oeis_a089348.a n < 10 * n ^ 2 + 1 := by
  interval_cases n
  · exact exists_3101
  · exact exists_3102
  · exact exists_3103
  · exact exists_3104
  · exact exists_3105
  · exact exists_3106
  · exact exists_3107
  · exact exists_3108
  · exact exists_3109
  · exact exists_3110
  · exact exists_3111
  · exact exists_3112
  · exact exists_3113
  · exact exists_3114
  · exact exists_3115
  · exact exists_3116
  · exact exists_3117
  · exact exists_3118
  · exact exists_3119
  · exact exists_3120
private theorem exists_block_3121_3140 (n : ℕ) (hlo : 3121 ≤ n) (hhi : n ≤ 3140) :
    OMA.S_oeis_a089348.a n < 10 * n ^ 2 + 1 := by
  interval_cases n
  · exact exists_3121
  · exact exists_3122
  · exact exists_3123
  · exact exists_3124
  · exact exists_3125
  · exact exists_3126
  · exact exists_3127
  · exact exists_3128
  · exact exists_3129
  · exact exists_3130
  · exact exists_3131
  · exact exists_3132
  · exact exists_3133
  · exact exists_3134
  · exact exists_3135
  · exact exists_3136
  · exact exists_3137
  · exact exists_3138
  · exact exists_3139
  · exact exists_3140
private theorem exists_block_3141_3150 (n : ℕ) (hlo : 3141 ≤ n) (hhi : n ≤ 3150) :
    OMA.S_oeis_a089348.a n < 10 * n ^ 2 + 1 := by
  interval_cases n
  · exact exists_3141
  · exact exists_3142
  · exact exists_3143
  · exact exists_3144
  · exact exists_3145
  · exact exists_3146
  · exact exists_3147
  · exact exists_3148
  · exact exists_3149
  · exact exists_3150

private theorem exists_of_range (n : ℕ) (hn : 3000 < n) (hN : n ≤ 3150) :
    OMA.S_oeis_a089348.a n < 10 * n ^ 2 + 1 := by
  rcases Nat.lt_or_ge n 3021 with h3021 | h3021
  · exact exists_block_3001_3020 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h3021)
  rcases Nat.lt_or_ge n 3041 with h3041 | h3041
  · exact exists_block_3021_3040 n h3021 (Nat.lt_succ_iff.mp h3041)
  rcases Nat.lt_or_ge n 3061 with h3061 | h3061
  · exact exists_block_3041_3060 n h3041 (Nat.lt_succ_iff.mp h3061)
  rcases Nat.lt_or_ge n 3081 with h3081 | h3081
  · exact exists_block_3061_3080 n h3061 (Nat.lt_succ_iff.mp h3081)
  rcases Nat.lt_or_ge n 3101 with h3101 | h3101
  · exact exists_block_3081_3100 n h3081 (Nat.lt_succ_iff.mp h3101)
  rcases Nat.lt_or_ge n 3121 with h3121 | h3121
  · exact exists_block_3101_3120 n h3101 (Nat.lt_succ_iff.mp h3121)
  rcases Nat.lt_or_ge n 3141 with h3141 | h3141
  · exact exists_block_3121_3140 n h3121 (Nat.lt_succ_iff.mp h3141)
  exact exists_block_3141_3150 n h3141 hN

def H1 : Prop :=
  ∀ n : ℕ, 3000 < n → n ≤ 3150 → OMA.S_oeis_a089348.a n < 10 * n ^ 2 + 1

def H2 : Prop :=
  ∀ n : ℕ, 3150 < n → OMA.S_oeis_a089348.a n < 10 * n ^ 2 + 1

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a089348_R1.H2 := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 3150 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a089348_R1_H2_R1
