import OMAReductions.R_oeis_a057368_R1_H2_R1
import Mathlib

/-
  Every n with 3001 ≤ n ≤ 3150: if n is odd and composite some 1 ≤ b ≤ n has n^2 + b^2 prime.
  The leftover is every n > 3150.
-/

namespace OMA.R_oeis_a057368_R1_H2_R1_H2_R1

private theorem exists_3001 (ho : Odd 3001) (hnp : ¬ Nat.Prime 3001) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3001 ∧ (3001 ^ 2 + b ^ 2).Prime :=
  absurd hnp (by norm_num)
private theorem exists_3002 (ho : Odd 3002) (hnp : ¬ Nat.Prime 3002) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3002 ∧ (3002 ^ 2 + b ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_3003 (ho : Odd 3003) (hnp : ¬ Nat.Prime 3003) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3003 ∧ (3003 ^ 2 + b ^ 2).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3004 (ho : Odd 3004) (hnp : ¬ Nat.Prime 3004) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3004 ∧ (3004 ^ 2 + b ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_3005 (ho : Odd 3005) (hnp : ¬ Nat.Prime 3005) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3005 ∧ (3005 ^ 2 + b ^ 2).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3006 (ho : Odd 3006) (hnp : ¬ Nat.Prime 3006) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3006 ∧ (3006 ^ 2 + b ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_3007 (ho : Odd 3007) (hnp : ¬ Nat.Prime 3007) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3007 ∧ (3007 ^ 2 + b ^ 2).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3008 (ho : Odd 3008) (hnp : ¬ Nat.Prime 3008) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3008 ∧ (3008 ^ 2 + b ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_3009 (ho : Odd 3009) (hnp : ¬ Nat.Prime 3009) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3009 ∧ (3009 ^ 2 + b ^ 2).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3010 (ho : Odd 3010) (hnp : ¬ Nat.Prime 3010) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3010 ∧ (3010 ^ 2 + b ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_3011 (ho : Odd 3011) (hnp : ¬ Nat.Prime 3011) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3011 ∧ (3011 ^ 2 + b ^ 2).Prime :=
  absurd hnp (by norm_num)
private theorem exists_3012 (ho : Odd 3012) (hnp : ¬ Nat.Prime 3012) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3012 ∧ (3012 ^ 2 + b ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_3013 (ho : Odd 3013) (hnp : ¬ Nat.Prime 3013) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3013 ∧ (3013 ^ 2 + b ^ 2).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3014 (ho : Odd 3014) (hnp : ¬ Nat.Prime 3014) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3014 ∧ (3014 ^ 2 + b ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_3015 (ho : Odd 3015) (hnp : ¬ Nat.Prime 3015) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3015 ∧ (3015 ^ 2 + b ^ 2).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3016 (ho : Odd 3016) (hnp : ¬ Nat.Prime 3016) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3016 ∧ (3016 ^ 2 + b ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_3017 (ho : Odd 3017) (hnp : ¬ Nat.Prime 3017) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3017 ∧ (3017 ^ 2 + b ^ 2).Prime :=
  ⟨20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3018 (ho : Odd 3018) (hnp : ¬ Nat.Prime 3018) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3018 ∧ (3018 ^ 2 + b ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_3019 (ho : Odd 3019) (hnp : ¬ Nat.Prime 3019) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3019 ∧ (3019 ^ 2 + b ^ 2).Prime :=
  absurd hnp (by norm_num)
private theorem exists_3020 (ho : Odd 3020) (hnp : ¬ Nat.Prime 3020) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3020 ∧ (3020 ^ 2 + b ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_3021 (ho : Odd 3021) (hnp : ¬ Nat.Prime 3021) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3021 ∧ (3021 ^ 2 + b ^ 2).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3022 (ho : Odd 3022) (hnp : ¬ Nat.Prime 3022) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3022 ∧ (3022 ^ 2 + b ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_3023 (ho : Odd 3023) (hnp : ¬ Nat.Prime 3023) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3023 ∧ (3023 ^ 2 + b ^ 2).Prime :=
  absurd hnp (by norm_num)
private theorem exists_3024 (ho : Odd 3024) (hnp : ¬ Nat.Prime 3024) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3024 ∧ (3024 ^ 2 + b ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_3025 (ho : Odd 3025) (hnp : ¬ Nat.Prime 3025) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3025 ∧ (3025 ^ 2 + b ^ 2).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3026 (ho : Odd 3026) (hnp : ¬ Nat.Prime 3026) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3026 ∧ (3026 ^ 2 + b ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_3027 (ho : Odd 3027) (hnp : ¬ Nat.Prime 3027) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3027 ∧ (3027 ^ 2 + b ^ 2).Prime :=
  ⟨58, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3028 (ho : Odd 3028) (hnp : ¬ Nat.Prime 3028) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3028 ∧ (3028 ^ 2 + b ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_3029 (ho : Odd 3029) (hnp : ¬ Nat.Prime 3029) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3029 ∧ (3029 ^ 2 + b ^ 2).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3030 (ho : Odd 3030) (hnp : ¬ Nat.Prime 3030) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3030 ∧ (3030 ^ 2 + b ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_3031 (ho : Odd 3031) (hnp : ¬ Nat.Prime 3031) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3031 ∧ (3031 ^ 2 + b ^ 2).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3032 (ho : Odd 3032) (hnp : ¬ Nat.Prime 3032) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3032 ∧ (3032 ^ 2 + b ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_3033 (ho : Odd 3033) (hnp : ¬ Nat.Prime 3033) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3033 ∧ (3033 ^ 2 + b ^ 2).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3034 (ho : Odd 3034) (hnp : ¬ Nat.Prime 3034) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3034 ∧ (3034 ^ 2 + b ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_3035 (ho : Odd 3035) (hnp : ¬ Nat.Prime 3035) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3035 ∧ (3035 ^ 2 + b ^ 2).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3036 (ho : Odd 3036) (hnp : ¬ Nat.Prime 3036) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3036 ∧ (3036 ^ 2 + b ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_3037 (ho : Odd 3037) (hnp : ¬ Nat.Prime 3037) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3037 ∧ (3037 ^ 2 + b ^ 2).Prime :=
  absurd hnp (by norm_num)
private theorem exists_3038 (ho : Odd 3038) (hnp : ¬ Nat.Prime 3038) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3038 ∧ (3038 ^ 2 + b ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_3039 (ho : Odd 3039) (hnp : ¬ Nat.Prime 3039) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3039 ∧ (3039 ^ 2 + b ^ 2).Prime :=
  ⟨20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3040 (ho : Odd 3040) (hnp : ¬ Nat.Prime 3040) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3040 ∧ (3040 ^ 2 + b ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_3041 (ho : Odd 3041) (hnp : ¬ Nat.Prime 3041) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3041 ∧ (3041 ^ 2 + b ^ 2).Prime :=
  absurd hnp (by norm_num)
private theorem exists_3042 (ho : Odd 3042) (hnp : ¬ Nat.Prime 3042) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3042 ∧ (3042 ^ 2 + b ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_3043 (ho : Odd 3043) (hnp : ¬ Nat.Prime 3043) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3043 ∧ (3043 ^ 2 + b ^ 2).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3044 (ho : Odd 3044) (hnp : ¬ Nat.Prime 3044) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3044 ∧ (3044 ^ 2 + b ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_3045 (ho : Odd 3045) (hnp : ¬ Nat.Prime 3045) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3045 ∧ (3045 ^ 2 + b ^ 2).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3046 (ho : Odd 3046) (hnp : ¬ Nat.Prime 3046) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3046 ∧ (3046 ^ 2 + b ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_3047 (ho : Odd 3047) (hnp : ¬ Nat.Prime 3047) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3047 ∧ (3047 ^ 2 + b ^ 2).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3048 (ho : Odd 3048) (hnp : ¬ Nat.Prime 3048) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3048 ∧ (3048 ^ 2 + b ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_3049 (ho : Odd 3049) (hnp : ¬ Nat.Prime 3049) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3049 ∧ (3049 ^ 2 + b ^ 2).Prime :=
  absurd hnp (by norm_num)
private theorem exists_3050 (ho : Odd 3050) (hnp : ¬ Nat.Prime 3050) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3050 ∧ (3050 ^ 2 + b ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_3051 (ho : Odd 3051) (hnp : ¬ Nat.Prime 3051) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3051 ∧ (3051 ^ 2 + b ^ 2).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3052 (ho : Odd 3052) (hnp : ¬ Nat.Prime 3052) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3052 ∧ (3052 ^ 2 + b ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_3053 (ho : Odd 3053) (hnp : ¬ Nat.Prime 3053) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3053 ∧ (3053 ^ 2 + b ^ 2).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3054 (ho : Odd 3054) (hnp : ¬ Nat.Prime 3054) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3054 ∧ (3054 ^ 2 + b ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_3055 (ho : Odd 3055) (hnp : ¬ Nat.Prime 3055) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3055 ∧ (3055 ^ 2 + b ^ 2).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3056 (ho : Odd 3056) (hnp : ¬ Nat.Prime 3056) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3056 ∧ (3056 ^ 2 + b ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_3057 (ho : Odd 3057) (hnp : ¬ Nat.Prime 3057) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3057 ∧ (3057 ^ 2 + b ^ 2).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3058 (ho : Odd 3058) (hnp : ¬ Nat.Prime 3058) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3058 ∧ (3058 ^ 2 + b ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_3059 (ho : Odd 3059) (hnp : ¬ Nat.Prime 3059) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3059 ∧ (3059 ^ 2 + b ^ 2).Prime :=
  ⟨34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3060 (ho : Odd 3060) (hnp : ¬ Nat.Prime 3060) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3060 ∧ (3060 ^ 2 + b ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_3061 (ho : Odd 3061) (hnp : ¬ Nat.Prime 3061) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3061 ∧ (3061 ^ 2 + b ^ 2).Prime :=
  absurd hnp (by norm_num)
private theorem exists_3062 (ho : Odd 3062) (hnp : ¬ Nat.Prime 3062) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3062 ∧ (3062 ^ 2 + b ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_3063 (ho : Odd 3063) (hnp : ¬ Nat.Prime 3063) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3063 ∧ (3063 ^ 2 + b ^ 2).Prime :=
  ⟨50, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3064 (ho : Odd 3064) (hnp : ¬ Nat.Prime 3064) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3064 ∧ (3064 ^ 2 + b ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_3065 (ho : Odd 3065) (hnp : ¬ Nat.Prime 3065) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3065 ∧ (3065 ^ 2 + b ^ 2).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3066 (ho : Odd 3066) (hnp : ¬ Nat.Prime 3066) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3066 ∧ (3066 ^ 2 + b ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_3067 (ho : Odd 3067) (hnp : ¬ Nat.Prime 3067) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3067 ∧ (3067 ^ 2 + b ^ 2).Prime :=
  absurd hnp (by norm_num)
private theorem exists_3068 (ho : Odd 3068) (hnp : ¬ Nat.Prime 3068) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3068 ∧ (3068 ^ 2 + b ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_3069 (ho : Odd 3069) (hnp : ¬ Nat.Prime 3069) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3069 ∧ (3069 ^ 2 + b ^ 2).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3070 (ho : Odd 3070) (hnp : ¬ Nat.Prime 3070) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3070 ∧ (3070 ^ 2 + b ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_3071 (ho : Odd 3071) (hnp : ¬ Nat.Prime 3071) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3071 ∧ (3071 ^ 2 + b ^ 2).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3072 (ho : Odd 3072) (hnp : ¬ Nat.Prime 3072) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3072 ∧ (3072 ^ 2 + b ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_3073 (ho : Odd 3073) (hnp : ¬ Nat.Prime 3073) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3073 ∧ (3073 ^ 2 + b ^ 2).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3074 (ho : Odd 3074) (hnp : ¬ Nat.Prime 3074) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3074 ∧ (3074 ^ 2 + b ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_3075 (ho : Odd 3075) (hnp : ¬ Nat.Prime 3075) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3075 ∧ (3075 ^ 2 + b ^ 2).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3076 (ho : Odd 3076) (hnp : ¬ Nat.Prime 3076) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3076 ∧ (3076 ^ 2 + b ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_3077 (ho : Odd 3077) (hnp : ¬ Nat.Prime 3077) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3077 ∧ (3077 ^ 2 + b ^ 2).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3078 (ho : Odd 3078) (hnp : ¬ Nat.Prime 3078) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3078 ∧ (3078 ^ 2 + b ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_3079 (ho : Odd 3079) (hnp : ¬ Nat.Prime 3079) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3079 ∧ (3079 ^ 2 + b ^ 2).Prime :=
  absurd hnp (by norm_num)
private theorem exists_3080 (ho : Odd 3080) (hnp : ¬ Nat.Prime 3080) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3080 ∧ (3080 ^ 2 + b ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_3081 (ho : Odd 3081) (hnp : ¬ Nat.Prime 3081) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3081 ∧ (3081 ^ 2 + b ^ 2).Prime :=
  ⟨34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3082 (ho : Odd 3082) (hnp : ¬ Nat.Prime 3082) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3082 ∧ (3082 ^ 2 + b ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_3083 (ho : Odd 3083) (hnp : ¬ Nat.Prime 3083) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3083 ∧ (3083 ^ 2 + b ^ 2).Prime :=
  absurd hnp (by norm_num)
private theorem exists_3084 (ho : Odd 3084) (hnp : ¬ Nat.Prime 3084) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3084 ∧ (3084 ^ 2 + b ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_3085 (ho : Odd 3085) (hnp : ¬ Nat.Prime 3085) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3085 ∧ (3085 ^ 2 + b ^ 2).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3086 (ho : Odd 3086) (hnp : ¬ Nat.Prime 3086) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3086 ∧ (3086 ^ 2 + b ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_3087 (ho : Odd 3087) (hnp : ¬ Nat.Prime 3087) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3087 ∧ (3087 ^ 2 + b ^ 2).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3088 (ho : Odd 3088) (hnp : ¬ Nat.Prime 3088) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3088 ∧ (3088 ^ 2 + b ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_3089 (ho : Odd 3089) (hnp : ¬ Nat.Prime 3089) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3089 ∧ (3089 ^ 2 + b ^ 2).Prime :=
  absurd hnp (by norm_num)
private theorem exists_3090 (ho : Odd 3090) (hnp : ¬ Nat.Prime 3090) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3090 ∧ (3090 ^ 2 + b ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_3091 (ho : Odd 3091) (hnp : ¬ Nat.Prime 3091) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3091 ∧ (3091 ^ 2 + b ^ 2).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3092 (ho : Odd 3092) (hnp : ¬ Nat.Prime 3092) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3092 ∧ (3092 ^ 2 + b ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_3093 (ho : Odd 3093) (hnp : ¬ Nat.Prime 3093) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3093 ∧ (3093 ^ 2 + b ^ 2).Prime :=
  ⟨20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3094 (ho : Odd 3094) (hnp : ¬ Nat.Prime 3094) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3094 ∧ (3094 ^ 2 + b ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_3095 (ho : Odd 3095) (hnp : ¬ Nat.Prime 3095) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3095 ∧ (3095 ^ 2 + b ^ 2).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3096 (ho : Odd 3096) (hnp : ¬ Nat.Prime 3096) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3096 ∧ (3096 ^ 2 + b ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_3097 (ho : Odd 3097) (hnp : ¬ Nat.Prime 3097) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3097 ∧ (3097 ^ 2 + b ^ 2).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3098 (ho : Odd 3098) (hnp : ¬ Nat.Prime 3098) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3098 ∧ (3098 ^ 2 + b ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_3099 (ho : Odd 3099) (hnp : ¬ Nat.Prime 3099) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3099 ∧ (3099 ^ 2 + b ^ 2).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3100 (ho : Odd 3100) (hnp : ¬ Nat.Prime 3100) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3100 ∧ (3100 ^ 2 + b ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_3101 (ho : Odd 3101) (hnp : ¬ Nat.Prime 3101) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3101 ∧ (3101 ^ 2 + b ^ 2).Prime :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3102 (ho : Odd 3102) (hnp : ¬ Nat.Prime 3102) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3102 ∧ (3102 ^ 2 + b ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_3103 (ho : Odd 3103) (hnp : ¬ Nat.Prime 3103) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3103 ∧ (3103 ^ 2 + b ^ 2).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3104 (ho : Odd 3104) (hnp : ¬ Nat.Prime 3104) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3104 ∧ (3104 ^ 2 + b ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_3105 (ho : Odd 3105) (hnp : ¬ Nat.Prime 3105) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3105 ∧ (3105 ^ 2 + b ^ 2).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3106 (ho : Odd 3106) (hnp : ¬ Nat.Prime 3106) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3106 ∧ (3106 ^ 2 + b ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_3107 (ho : Odd 3107) (hnp : ¬ Nat.Prime 3107) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3107 ∧ (3107 ^ 2 + b ^ 2).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3108 (ho : Odd 3108) (hnp : ¬ Nat.Prime 3108) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3108 ∧ (3108 ^ 2 + b ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_3109 (ho : Odd 3109) (hnp : ¬ Nat.Prime 3109) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3109 ∧ (3109 ^ 2 + b ^ 2).Prime :=
  absurd hnp (by norm_num)
private theorem exists_3110 (ho : Odd 3110) (hnp : ¬ Nat.Prime 3110) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3110 ∧ (3110 ^ 2 + b ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_3111 (ho : Odd 3111) (hnp : ¬ Nat.Prime 3111) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3111 ∧ (3111 ^ 2 + b ^ 2).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3112 (ho : Odd 3112) (hnp : ¬ Nat.Prime 3112) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3112 ∧ (3112 ^ 2 + b ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_3113 (ho : Odd 3113) (hnp : ¬ Nat.Prime 3113) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3113 ∧ (3113 ^ 2 + b ^ 2).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3114 (ho : Odd 3114) (hnp : ¬ Nat.Prime 3114) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3114 ∧ (3114 ^ 2 + b ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_3115 (ho : Odd 3115) (hnp : ¬ Nat.Prime 3115) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3115 ∧ (3115 ^ 2 + b ^ 2).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3116 (ho : Odd 3116) (hnp : ¬ Nat.Prime 3116) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3116 ∧ (3116 ^ 2 + b ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_3117 (ho : Odd 3117) (hnp : ¬ Nat.Prime 3117) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3117 ∧ (3117 ^ 2 + b ^ 2).Prime :=
  ⟨40, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3118 (ho : Odd 3118) (hnp : ¬ Nat.Prime 3118) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3118 ∧ (3118 ^ 2 + b ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_3119 (ho : Odd 3119) (hnp : ¬ Nat.Prime 3119) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3119 ∧ (3119 ^ 2 + b ^ 2).Prime :=
  absurd hnp (by norm_num)
private theorem exists_3120 (ho : Odd 3120) (hnp : ¬ Nat.Prime 3120) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3120 ∧ (3120 ^ 2 + b ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_3121 (ho : Odd 3121) (hnp : ¬ Nat.Prime 3121) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3121 ∧ (3121 ^ 2 + b ^ 2).Prime :=
  absurd hnp (by norm_num)
private theorem exists_3122 (ho : Odd 3122) (hnp : ¬ Nat.Prime 3122) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3122 ∧ (3122 ^ 2 + b ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_3123 (ho : Odd 3123) (hnp : ¬ Nat.Prime 3123) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3123 ∧ (3123 ^ 2 + b ^ 2).Prime :=
  ⟨40, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3124 (ho : Odd 3124) (hnp : ¬ Nat.Prime 3124) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3124 ∧ (3124 ^ 2 + b ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_3125 (ho : Odd 3125) (hnp : ¬ Nat.Prime 3125) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3125 ∧ (3125 ^ 2 + b ^ 2).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3126 (ho : Odd 3126) (hnp : ¬ Nat.Prime 3126) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3126 ∧ (3126 ^ 2 + b ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_3127 (ho : Odd 3127) (hnp : ¬ Nat.Prime 3127) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3127 ∧ (3127 ^ 2 + b ^ 2).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3128 (ho : Odd 3128) (hnp : ¬ Nat.Prime 3128) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3128 ∧ (3128 ^ 2 + b ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_3129 (ho : Odd 3129) (hnp : ¬ Nat.Prime 3129) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3129 ∧ (3129 ^ 2 + b ^ 2).Prime :=
  ⟨26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3130 (ho : Odd 3130) (hnp : ¬ Nat.Prime 3130) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3130 ∧ (3130 ^ 2 + b ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_3131 (ho : Odd 3131) (hnp : ¬ Nat.Prime 3131) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3131 ∧ (3131 ^ 2 + b ^ 2).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3132 (ho : Odd 3132) (hnp : ¬ Nat.Prime 3132) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3132 ∧ (3132 ^ 2 + b ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_3133 (ho : Odd 3133) (hnp : ¬ Nat.Prime 3133) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3133 ∧ (3133 ^ 2 + b ^ 2).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3134 (ho : Odd 3134) (hnp : ¬ Nat.Prime 3134) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3134 ∧ (3134 ^ 2 + b ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_3135 (ho : Odd 3135) (hnp : ¬ Nat.Prime 3135) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3135 ∧ (3135 ^ 2 + b ^ 2).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3136 (ho : Odd 3136) (hnp : ¬ Nat.Prime 3136) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3136 ∧ (3136 ^ 2 + b ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_3137 (ho : Odd 3137) (hnp : ¬ Nat.Prime 3137) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3137 ∧ (3137 ^ 2 + b ^ 2).Prime :=
  absurd hnp (by norm_num)
private theorem exists_3138 (ho : Odd 3138) (hnp : ¬ Nat.Prime 3138) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3138 ∧ (3138 ^ 2 + b ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_3139 (ho : Odd 3139) (hnp : ¬ Nat.Prime 3139) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3139 ∧ (3139 ^ 2 + b ^ 2).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3140 (ho : Odd 3140) (hnp : ¬ Nat.Prime 3140) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3140 ∧ (3140 ^ 2 + b ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_3141 (ho : Odd 3141) (hnp : ¬ Nat.Prime 3141) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3141 ∧ (3141 ^ 2 + b ^ 2).Prime :=
  ⟨26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3142 (ho : Odd 3142) (hnp : ¬ Nat.Prime 3142) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3142 ∧ (3142 ^ 2 + b ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_3143 (ho : Odd 3143) (hnp : ¬ Nat.Prime 3143) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3143 ∧ (3143 ^ 2 + b ^ 2).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3144 (ho : Odd 3144) (hnp : ¬ Nat.Prime 3144) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3144 ∧ (3144 ^ 2 + b ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_3145 (ho : Odd 3145) (hnp : ¬ Nat.Prime 3145) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3145 ∧ (3145 ^ 2 + b ^ 2).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3146 (ho : Odd 3146) (hnp : ¬ Nat.Prime 3146) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3146 ∧ (3146 ^ 2 + b ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_3147 (ho : Odd 3147) (hnp : ¬ Nat.Prime 3147) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3147 ∧ (3147 ^ 2 + b ^ 2).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3148 (ho : Odd 3148) (hnp : ¬ Nat.Prime 3148) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3148 ∧ (3148 ^ 2 + b ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_3149 (ho : Odd 3149) (hnp : ¬ Nat.Prime 3149) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3149 ∧ (3149 ^ 2 + b ^ 2).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3150 (ho : Odd 3150) (hnp : ¬ Nat.Prime 3150) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3150 ∧ (3150 ^ 2 + b ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_block_3001_3020 (n : ℕ) (hlo : 3001 ≤ n) (hhi : n ≤ 3020) (ho : Odd n) (hnp : ¬ n.Prime) :
    ∃ b : ℕ, 1 ≤ b ∧ b ≤ n ∧ (n ^ 2 + b ^ 2).Prime := by
  interval_cases n
  · exact exists_3001 ho hnp
  · exact exists_3002 ho hnp
  · exact exists_3003 ho hnp
  · exact exists_3004 ho hnp
  · exact exists_3005 ho hnp
  · exact exists_3006 ho hnp
  · exact exists_3007 ho hnp
  · exact exists_3008 ho hnp
  · exact exists_3009 ho hnp
  · exact exists_3010 ho hnp
  · exact exists_3011 ho hnp
  · exact exists_3012 ho hnp
  · exact exists_3013 ho hnp
  · exact exists_3014 ho hnp
  · exact exists_3015 ho hnp
  · exact exists_3016 ho hnp
  · exact exists_3017 ho hnp
  · exact exists_3018 ho hnp
  · exact exists_3019 ho hnp
  · exact exists_3020 ho hnp
private theorem exists_block_3021_3040 (n : ℕ) (hlo : 3021 ≤ n) (hhi : n ≤ 3040) (ho : Odd n) (hnp : ¬ n.Prime) :
    ∃ b : ℕ, 1 ≤ b ∧ b ≤ n ∧ (n ^ 2 + b ^ 2).Prime := by
  interval_cases n
  · exact exists_3021 ho hnp
  · exact exists_3022 ho hnp
  · exact exists_3023 ho hnp
  · exact exists_3024 ho hnp
  · exact exists_3025 ho hnp
  · exact exists_3026 ho hnp
  · exact exists_3027 ho hnp
  · exact exists_3028 ho hnp
  · exact exists_3029 ho hnp
  · exact exists_3030 ho hnp
  · exact exists_3031 ho hnp
  · exact exists_3032 ho hnp
  · exact exists_3033 ho hnp
  · exact exists_3034 ho hnp
  · exact exists_3035 ho hnp
  · exact exists_3036 ho hnp
  · exact exists_3037 ho hnp
  · exact exists_3038 ho hnp
  · exact exists_3039 ho hnp
  · exact exists_3040 ho hnp
private theorem exists_block_3041_3060 (n : ℕ) (hlo : 3041 ≤ n) (hhi : n ≤ 3060) (ho : Odd n) (hnp : ¬ n.Prime) :
    ∃ b : ℕ, 1 ≤ b ∧ b ≤ n ∧ (n ^ 2 + b ^ 2).Prime := by
  interval_cases n
  · exact exists_3041 ho hnp
  · exact exists_3042 ho hnp
  · exact exists_3043 ho hnp
  · exact exists_3044 ho hnp
  · exact exists_3045 ho hnp
  · exact exists_3046 ho hnp
  · exact exists_3047 ho hnp
  · exact exists_3048 ho hnp
  · exact exists_3049 ho hnp
  · exact exists_3050 ho hnp
  · exact exists_3051 ho hnp
  · exact exists_3052 ho hnp
  · exact exists_3053 ho hnp
  · exact exists_3054 ho hnp
  · exact exists_3055 ho hnp
  · exact exists_3056 ho hnp
  · exact exists_3057 ho hnp
  · exact exists_3058 ho hnp
  · exact exists_3059 ho hnp
  · exact exists_3060 ho hnp
private theorem exists_block_3061_3080 (n : ℕ) (hlo : 3061 ≤ n) (hhi : n ≤ 3080) (ho : Odd n) (hnp : ¬ n.Prime) :
    ∃ b : ℕ, 1 ≤ b ∧ b ≤ n ∧ (n ^ 2 + b ^ 2).Prime := by
  interval_cases n
  · exact exists_3061 ho hnp
  · exact exists_3062 ho hnp
  · exact exists_3063 ho hnp
  · exact exists_3064 ho hnp
  · exact exists_3065 ho hnp
  · exact exists_3066 ho hnp
  · exact exists_3067 ho hnp
  · exact exists_3068 ho hnp
  · exact exists_3069 ho hnp
  · exact exists_3070 ho hnp
  · exact exists_3071 ho hnp
  · exact exists_3072 ho hnp
  · exact exists_3073 ho hnp
  · exact exists_3074 ho hnp
  · exact exists_3075 ho hnp
  · exact exists_3076 ho hnp
  · exact exists_3077 ho hnp
  · exact exists_3078 ho hnp
  · exact exists_3079 ho hnp
  · exact exists_3080 ho hnp
private theorem exists_block_3081_3100 (n : ℕ) (hlo : 3081 ≤ n) (hhi : n ≤ 3100) (ho : Odd n) (hnp : ¬ n.Prime) :
    ∃ b : ℕ, 1 ≤ b ∧ b ≤ n ∧ (n ^ 2 + b ^ 2).Prime := by
  interval_cases n
  · exact exists_3081 ho hnp
  · exact exists_3082 ho hnp
  · exact exists_3083 ho hnp
  · exact exists_3084 ho hnp
  · exact exists_3085 ho hnp
  · exact exists_3086 ho hnp
  · exact exists_3087 ho hnp
  · exact exists_3088 ho hnp
  · exact exists_3089 ho hnp
  · exact exists_3090 ho hnp
  · exact exists_3091 ho hnp
  · exact exists_3092 ho hnp
  · exact exists_3093 ho hnp
  · exact exists_3094 ho hnp
  · exact exists_3095 ho hnp
  · exact exists_3096 ho hnp
  · exact exists_3097 ho hnp
  · exact exists_3098 ho hnp
  · exact exists_3099 ho hnp
  · exact exists_3100 ho hnp
private theorem exists_block_3101_3120 (n : ℕ) (hlo : 3101 ≤ n) (hhi : n ≤ 3120) (ho : Odd n) (hnp : ¬ n.Prime) :
    ∃ b : ℕ, 1 ≤ b ∧ b ≤ n ∧ (n ^ 2 + b ^ 2).Prime := by
  interval_cases n
  · exact exists_3101 ho hnp
  · exact exists_3102 ho hnp
  · exact exists_3103 ho hnp
  · exact exists_3104 ho hnp
  · exact exists_3105 ho hnp
  · exact exists_3106 ho hnp
  · exact exists_3107 ho hnp
  · exact exists_3108 ho hnp
  · exact exists_3109 ho hnp
  · exact exists_3110 ho hnp
  · exact exists_3111 ho hnp
  · exact exists_3112 ho hnp
  · exact exists_3113 ho hnp
  · exact exists_3114 ho hnp
  · exact exists_3115 ho hnp
  · exact exists_3116 ho hnp
  · exact exists_3117 ho hnp
  · exact exists_3118 ho hnp
  · exact exists_3119 ho hnp
  · exact exists_3120 ho hnp
private theorem exists_block_3121_3140 (n : ℕ) (hlo : 3121 ≤ n) (hhi : n ≤ 3140) (ho : Odd n) (hnp : ¬ n.Prime) :
    ∃ b : ℕ, 1 ≤ b ∧ b ≤ n ∧ (n ^ 2 + b ^ 2).Prime := by
  interval_cases n
  · exact exists_3121 ho hnp
  · exact exists_3122 ho hnp
  · exact exists_3123 ho hnp
  · exact exists_3124 ho hnp
  · exact exists_3125 ho hnp
  · exact exists_3126 ho hnp
  · exact exists_3127 ho hnp
  · exact exists_3128 ho hnp
  · exact exists_3129 ho hnp
  · exact exists_3130 ho hnp
  · exact exists_3131 ho hnp
  · exact exists_3132 ho hnp
  · exact exists_3133 ho hnp
  · exact exists_3134 ho hnp
  · exact exists_3135 ho hnp
  · exact exists_3136 ho hnp
  · exact exists_3137 ho hnp
  · exact exists_3138 ho hnp
  · exact exists_3139 ho hnp
  · exact exists_3140 ho hnp
private theorem exists_block_3141_3150 (n : ℕ) (hlo : 3141 ≤ n) (hhi : n ≤ 3150) (ho : Odd n) (hnp : ¬ n.Prime) :
    ∃ b : ℕ, 1 ≤ b ∧ b ≤ n ∧ (n ^ 2 + b ^ 2).Prime := by
  interval_cases n
  · exact exists_3141 ho hnp
  · exact exists_3142 ho hnp
  · exact exists_3143 ho hnp
  · exact exists_3144 ho hnp
  · exact exists_3145 ho hnp
  · exact exists_3146 ho hnp
  · exact exists_3147 ho hnp
  · exact exists_3148 ho hnp
  · exact exists_3149 ho hnp
  · exact exists_3150 ho hnp

private theorem exists_of_range (n : ℕ) (hn : 3000 < n) (hN : n ≤ 3150) (ho : Odd n) (hnp : ¬ n.Prime) :
    ∃ b : ℕ, 1 ≤ b ∧ b ≤ n ∧ (n ^ 2 + b ^ 2).Prime := by
  rcases Nat.lt_or_ge n 3021 with h3021 | h3021
  · exact exists_block_3001_3020 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h3021) ho hnp
  rcases Nat.lt_or_ge n 3041 with h3041 | h3041
  · exact exists_block_3021_3040 n h3021 (Nat.lt_succ_iff.mp h3041) ho hnp
  rcases Nat.lt_or_ge n 3061 with h3061 | h3061
  · exact exists_block_3041_3060 n h3041 (Nat.lt_succ_iff.mp h3061) ho hnp
  rcases Nat.lt_or_ge n 3081 with h3081 | h3081
  · exact exists_block_3061_3080 n h3061 (Nat.lt_succ_iff.mp h3081) ho hnp
  rcases Nat.lt_or_ge n 3101 with h3101 | h3101
  · exact exists_block_3081_3100 n h3081 (Nat.lt_succ_iff.mp h3101) ho hnp
  rcases Nat.lt_or_ge n 3121 with h3121 | h3121
  · exact exists_block_3101_3120 n h3101 (Nat.lt_succ_iff.mp h3121) ho hnp
  rcases Nat.lt_or_ge n 3141 with h3141 | h3141
  · exact exists_block_3121_3140 n h3121 (Nat.lt_succ_iff.mp h3141) ho hnp
  exact exists_block_3141_3150 n h3141 hN ho hnp

def H1 : Prop :=
  ∀ n : ℕ, 3000 < n → n ≤ 3150 → Odd n → ¬ n.Prime → ∃ b : ℕ, 1 ≤ b ∧ b ≤ n ∧ (n ^ 2 + b ^ 2).Prime

def H2 : Prop :=
  ∀ n : ℕ, 3150 < n → Odd n → 3 ≤ n → ¬ n.Prime → ∃ b : ℕ, 1 ≤ b ∧ b ≤ n ∧ (n ^ 2 + b ^ 2).Prime

theorem H1_holds : H1 := by
  intro n hn hN ho hnp
  exact exists_of_range n hn hN ho hnp

theorem main : H1 → H2 → OMA.R_oeis_a057368_R1_H2_R1.H2 := by
  intro h1 h2 n ho h3 hnp hl
  rcases Nat.lt_or_ge 3150 n with h | h
  · exact h2 n h ho h3 hnp
  · exact h1 n hl h ho hnp

end OMA.R_oeis_a057368_R1_H2_R1_H2_R1
