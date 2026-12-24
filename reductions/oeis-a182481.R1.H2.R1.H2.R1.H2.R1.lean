import OMAReductions.R_oeis_a182481_R1_H2_R1_H2_R1
import Mathlib

/-
  Every n with 3001 ≤ n ≤ 3150 satisfies oeis-a182481.R1.H2.R1.H2.R1.H2.
  The leftover is every n > 3150.
-/

namespace OMA.R_oeis_a182481_R1_H2_R1_H2_R1_H2_R1

private theorem exists_3001 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3001 - 1) ∧ Nat.Prime (6 * k * 3001 + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3002 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3002 - 1) ∧ Nat.Prime (6 * k * 3002 + 1) :=
  ⟨25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3003 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3003 - 1) ∧ Nat.Prime (6 * k * 3003 + 1) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3004 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3004 - 1) ∧ Nat.Prime (6 * k * 3004 + 1) :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3005 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3005 - 1) ∧ Nat.Prime (6 * k * 3005 + 1) :=
  ⟨36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3006 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3006 - 1) ∧ Nat.Prime (6 * k * 3006 + 1) :=
  ⟨32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3007 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3007 - 1) ∧ Nat.Prime (6 * k * 3007 + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3008 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3008 - 1) ∧ Nat.Prime (6 * k * 3008 + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3009 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3009 - 1) ∧ Nat.Prime (6 * k * 3009 + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3010 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3010 - 1) ∧ Nat.Prime (6 * k * 3010 + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3011 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3011 - 1) ∧ Nat.Prime (6 * k * 3011 + 1) :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3012 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3012 - 1) ∧ Nat.Prime (6 * k * 3012 + 1) :=
  ⟨75, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3013 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3013 - 1) ∧ Nat.Prime (6 * k * 3013 + 1) :=
  ⟨49, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3014 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3014 - 1) ∧ Nat.Prime (6 * k * 3014 + 1) :=
  ⟨32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3015 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3015 - 1) ∧ Nat.Prime (6 * k * 3015 + 1) :=
  ⟨69, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3016 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3016 - 1) ∧ Nat.Prime (6 * k * 3016 + 1) :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3017 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3017 - 1) ∧ Nat.Prime (6 * k * 3017 + 1) :=
  ⟨26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3018 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3018 - 1) ∧ Nat.Prime (6 * k * 3018 + 1) :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3019 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3019 - 1) ∧ Nat.Prime (6 * k * 3019 + 1) :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3020 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3020 - 1) ∧ Nat.Prime (6 * k * 3020 + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3021 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3021 - 1) ∧ Nat.Prime (6 * k * 3021 + 1) :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3022 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3022 - 1) ∧ Nat.Prime (6 * k * 3022 + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3023 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3023 - 1) ∧ Nat.Prime (6 * k * 3023 + 1) :=
  ⟨80, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3024 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3024 - 1) ∧ Nat.Prime (6 * k * 3024 + 1) :=
  ⟨25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3025 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3025 - 1) ∧ Nat.Prime (6 * k * 3025 + 1) :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3026 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3026 - 1) ∧ Nat.Prime (6 * k * 3026 + 1) :=
  ⟨33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3027 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3027 - 1) ∧ Nat.Prime (6 * k * 3027 + 1) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3028 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3028 - 1) ∧ Nat.Prime (6 * k * 3028 + 1) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3029 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3029 - 1) ∧ Nat.Prime (6 * k * 3029 + 1) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3030 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3030 - 1) ∧ Nat.Prime (6 * k * 3030 + 1) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3031 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3031 - 1) ∧ Nat.Prime (6 * k * 3031 + 1) :=
  ⟨43, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3032 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3032 - 1) ∧ Nat.Prime (6 * k * 3032 + 1) :=
  ⟨35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3033 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3033 - 1) ∧ Nat.Prime (6 * k * 3033 + 1) :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3034 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3034 - 1) ∧ Nat.Prime (6 * k * 3034 + 1) :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3035 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3035 - 1) ∧ Nat.Prime (6 * k * 3035 + 1) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3036 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3036 - 1) ∧ Nat.Prime (6 * k * 3036 + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3037 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3037 - 1) ∧ Nat.Prime (6 * k * 3037 + 1) :=
  ⟨21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3038 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3038 - 1) ∧ Nat.Prime (6 * k * 3038 + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3039 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3039 - 1) ∧ Nat.Prime (6 * k * 3039 + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3040 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3040 - 1) ∧ Nat.Prime (6 * k * 3040 + 1) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3041 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3041 - 1) ∧ Nat.Prime (6 * k * 3041 + 1) :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3042 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3042 - 1) ∧ Nat.Prime (6 * k * 3042 + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3043 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3043 - 1) ∧ Nat.Prime (6 * k * 3043 + 1) :=
  ⟨21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3044 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3044 - 1) ∧ Nat.Prime (6 * k * 3044 + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3045 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3045 - 1) ∧ Nat.Prime (6 * k * 3045 + 1) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3046 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3046 - 1) ∧ Nat.Prime (6 * k * 3046 + 1) :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3047 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3047 - 1) ∧ Nat.Prime (6 * k * 3047 + 1) :=
  ⟨20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3048 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3048 - 1) ∧ Nat.Prime (6 * k * 3048 + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3049 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3049 - 1) ∧ Nat.Prime (6 * k * 3049 + 1) :=
  ⟨27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3050 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3050 - 1) ∧ Nat.Prime (6 * k * 3050 + 1) :=
  ⟨21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3051 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3051 - 1) ∧ Nat.Prime (6 * k * 3051 + 1) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3052 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3052 - 1) ∧ Nat.Prime (6 * k * 3052 + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3053 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3053 - 1) ∧ Nat.Prime (6 * k * 3053 + 1) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3054 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3054 - 1) ∧ Nat.Prime (6 * k * 3054 + 1) :=
  ⟨62, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3055 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3055 - 1) ∧ Nat.Prime (6 * k * 3055 + 1) :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3056 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3056 - 1) ∧ Nat.Prime (6 * k * 3056 + 1) :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3057 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3057 - 1) ∧ Nat.Prime (6 * k * 3057 + 1) :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3058 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3058 - 1) ∧ Nat.Prime (6 * k * 3058 + 1) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3059 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3059 - 1) ∧ Nat.Prime (6 * k * 3059 + 1) :=
  ⟨27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3060 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3060 - 1) ∧ Nat.Prime (6 * k * 3060 + 1) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3061 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3061 - 1) ∧ Nat.Prime (6 * k * 3061 + 1) :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3062 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3062 - 1) ∧ Nat.Prime (6 * k * 3062 + 1) :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3063 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3063 - 1) ∧ Nat.Prime (6 * k * 3063 + 1) :=
  ⟨20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3064 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3064 - 1) ∧ Nat.Prime (6 * k * 3064 + 1) :=
  ⟨47, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3065 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3065 - 1) ∧ Nat.Prime (6 * k * 3065 + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3066 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3066 - 1) ∧ Nat.Prime (6 * k * 3066 + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3067 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3067 - 1) ∧ Nat.Prime (6 * k * 3067 + 1) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3068 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3068 - 1) ∧ Nat.Prime (6 * k * 3068 + 1) :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3069 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3069 - 1) ∧ Nat.Prime (6 * k * 3069 + 1) :=
  ⟨35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3070 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3070 - 1) ∧ Nat.Prime (6 * k * 3070 + 1) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3071 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3071 - 1) ∧ Nat.Prime (6 * k * 3071 + 1) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3072 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3072 - 1) ∧ Nat.Prime (6 * k * 3072 + 1) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3073 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3073 - 1) ∧ Nat.Prime (6 * k * 3073 + 1) :=
  ⟨21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3074 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3074 - 1) ∧ Nat.Prime (6 * k * 3074 + 1) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3075 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3075 - 1) ∧ Nat.Prime (6 * k * 3075 + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3076 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3076 - 1) ∧ Nat.Prime (6 * k * 3076 + 1) :=
  ⟨63, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3077 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3077 - 1) ∧ Nat.Prime (6 * k * 3077 + 1) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3078 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3078 - 1) ∧ Nat.Prime (6 * k * 3078 + 1) :=
  ⟨26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3079 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3079 - 1) ∧ Nat.Prime (6 * k * 3079 + 1) :=
  ⟨52, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3080 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3080 - 1) ∧ Nat.Prime (6 * k * 3080 + 1) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3081 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3081 - 1) ∧ Nat.Prime (6 * k * 3081 + 1) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3082 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3082 - 1) ∧ Nat.Prime (6 * k * 3082 + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3083 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3083 - 1) ∧ Nat.Prime (6 * k * 3083 + 1) :=
  ⟨20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3084 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3084 - 1) ∧ Nat.Prime (6 * k * 3084 + 1) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3085 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3085 - 1) ∧ Nat.Prime (6 * k * 3085 + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3086 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3086 - 1) ∧ Nat.Prime (6 * k * 3086 + 1) :=
  ⟨25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3087 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3087 - 1) ∧ Nat.Prime (6 * k * 3087 + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3088 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3088 - 1) ∧ Nat.Prime (6 * k * 3088 + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3089 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3089 - 1) ∧ Nat.Prime (6 * k * 3089 + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3090 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3090 - 1) ∧ Nat.Prime (6 * k * 3090 + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3091 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3091 - 1) ∧ Nat.Prime (6 * k * 3091 + 1) :=
  ⟨45, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3092 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3092 - 1) ∧ Nat.Prime (6 * k * 3092 + 1) :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3093 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3093 - 1) ∧ Nat.Prime (6 * k * 3093 + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3094 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3094 - 1) ∧ Nat.Prime (6 * k * 3094 + 1) :=
  ⟨23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3095 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3095 - 1) ∧ Nat.Prime (6 * k * 3095 + 1) :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3096 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3096 - 1) ∧ Nat.Prime (6 * k * 3096 + 1) :=
  ⟨23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3097 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3097 - 1) ∧ Nat.Prime (6 * k * 3097 + 1) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3098 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3098 - 1) ∧ Nat.Prime (6 * k * 3098 + 1) :=
  ⟨34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3099 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3099 - 1) ∧ Nat.Prime (6 * k * 3099 + 1) :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3100 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3100 - 1) ∧ Nat.Prime (6 * k * 3100 + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3101 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3101 - 1) ∧ Nat.Prime (6 * k * 3101 + 1) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3102 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3102 - 1) ∧ Nat.Prime (6 * k * 3102 + 1) :=
  ⟨19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3103 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3103 - 1) ∧ Nat.Prime (6 * k * 3103 + 1) :=
  ⟨30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3104 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3104 - 1) ∧ Nat.Prime (6 * k * 3104 + 1) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3105 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3105 - 1) ∧ Nat.Prime (6 * k * 3105 + 1) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3106 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3106 - 1) ∧ Nat.Prime (6 * k * 3106 + 1) :=
  ⟨57, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3107 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3107 - 1) ∧ Nat.Prime (6 * k * 3107 + 1) :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3108 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3108 - 1) ∧ Nat.Prime (6 * k * 3108 + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3109 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3109 - 1) ∧ Nat.Prime (6 * k * 3109 + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3110 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3110 - 1) ∧ Nat.Prime (6 * k * 3110 + 1) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3111 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3111 - 1) ∧ Nat.Prime (6 * k * 3111 + 1) :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3112 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3112 - 1) ∧ Nat.Prime (6 * k * 3112 + 1) :=
  ⟨21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3113 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3113 - 1) ∧ Nat.Prime (6 * k * 3113 + 1) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3114 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3114 - 1) ∧ Nat.Prime (6 * k * 3114 + 1) :=
  ⟨23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3115 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3115 - 1) ∧ Nat.Prime (6 * k * 3115 + 1) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3116 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3116 - 1) ∧ Nat.Prime (6 * k * 3116 + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3117 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3117 - 1) ∧ Nat.Prime (6 * k * 3117 + 1) :=
  ⟨20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3118 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3118 - 1) ∧ Nat.Prime (6 * k * 3118 + 1) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3119 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3119 - 1) ∧ Nat.Prime (6 * k * 3119 + 1) :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3120 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3120 - 1) ∧ Nat.Prime (6 * k * 3120 + 1) :=
  ⟨33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3121 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3121 - 1) ∧ Nat.Prime (6 * k * 3121 + 1) :=
  ⟨23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3122 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3122 - 1) ∧ Nat.Prime (6 * k * 3122 + 1) :=
  ⟨20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3123 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3123 - 1) ∧ Nat.Prime (6 * k * 3123 + 1) :=
  ⟨39, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3124 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3124 - 1) ∧ Nat.Prime (6 * k * 3124 + 1) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3125 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3125 - 1) ∧ Nat.Prime (6 * k * 3125 + 1) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3126 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3126 - 1) ∧ Nat.Prime (6 * k * 3126 + 1) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3127 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3127 - 1) ∧ Nat.Prime (6 * k * 3127 + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3128 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3128 - 1) ∧ Nat.Prime (6 * k * 3128 + 1) :=
  ⟨30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3129 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3129 - 1) ∧ Nat.Prime (6 * k * 3129 + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3130 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3130 - 1) ∧ Nat.Prime (6 * k * 3130 + 1) :=
  ⟨19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3131 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3131 - 1) ∧ Nat.Prime (6 * k * 3131 + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3132 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3132 - 1) ∧ Nat.Prime (6 * k * 3132 + 1) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3133 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3133 - 1) ∧ Nat.Prime (6 * k * 3133 + 1) :=
  ⟨29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3134 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3134 - 1) ∧ Nat.Prime (6 * k * 3134 + 1) :=
  ⟨55, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3135 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3135 - 1) ∧ Nat.Prime (6 * k * 3135 + 1) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3136 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3136 - 1) ∧ Nat.Prime (6 * k * 3136 + 1) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3137 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3137 - 1) ∧ Nat.Prime (6 * k * 3137 + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3138 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3138 - 1) ∧ Nat.Prime (6 * k * 3138 + 1) :=
  ⟨34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3139 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3139 - 1) ∧ Nat.Prime (6 * k * 3139 + 1) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3140 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3140 - 1) ∧ Nat.Prime (6 * k * 3140 + 1) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3141 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3141 - 1) ∧ Nat.Prime (6 * k * 3141 + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3142 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3142 - 1) ∧ Nat.Prime (6 * k * 3142 + 1) :=
  ⟨25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3143 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3143 - 1) ∧ Nat.Prime (6 * k * 3143 + 1) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3144 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3144 - 1) ∧ Nat.Prime (6 * k * 3144 + 1) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3145 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3145 - 1) ∧ Nat.Prime (6 * k * 3145 + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3146 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3146 - 1) ∧ Nat.Prime (6 * k * 3146 + 1) :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3147 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3147 - 1) ∧ Nat.Prime (6 * k * 3147 + 1) :=
  ⟨36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3148 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3148 - 1) ∧ Nat.Prime (6 * k * 3148 + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3149 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3149 - 1) ∧ Nat.Prime (6 * k * 3149 + 1) :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3150 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3150 - 1) ∧ Nat.Prime (6 * k * 3150 + 1) :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_3001_3020 (n : ℕ) (hlo : 3001 ≤ n) (hhi : n ≤ 3020) :
    ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * n - 1) ∧ Nat.Prime (6 * k * n + 1) := by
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
    ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * n - 1) ∧ Nat.Prime (6 * k * n + 1) := by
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
    ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * n - 1) ∧ Nat.Prime (6 * k * n + 1) := by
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
    ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * n - 1) ∧ Nat.Prime (6 * k * n + 1) := by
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
    ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * n - 1) ∧ Nat.Prime (6 * k * n + 1) := by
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
    ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * n - 1) ∧ Nat.Prime (6 * k * n + 1) := by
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
    ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * n - 1) ∧ Nat.Prime (6 * k * n + 1) := by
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
    ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * n - 1) ∧ Nat.Prime (6 * k * n + 1) := by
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
    ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * n - 1) ∧ Nat.Prime (6 * k * n + 1) := by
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
  ∀ n : ℕ, 3000 < n → n ≤ 3150 → ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * n - 1) ∧ Nat.Prime (6 * k * n + 1)

def H2 : Prop :=
  ∀ n : ℕ, 3150 < n → ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * n - 1) ∧ Nat.Prime (6 * k * n + 1)

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a182481_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 3150 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a182481_R1_H2_R1_H2_R1_H2_R1
