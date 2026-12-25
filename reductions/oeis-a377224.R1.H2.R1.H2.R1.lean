import OMAReductions.R_oeis_a377224_R1_H2_R1
import Mathlib

/-
  Every n with 3000 < n ≤ 3150 satisfies the leftover claim H2 of oeis-a377224.R1.H2.R1, by explicit witnesses.
  The leftover is every n > 3150.
-/

namespace OMA.R_oeis_a377224_R1_H2_R1_H2_R1

private theorem exists_3001 (hc0 : 3001 ≠ 1) (hc1 : 3001 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3001 : ℤ) + 2 :=
  by exact ⟨2, 81, 231, by norm_num⟩
private theorem exists_3002 (hc0 : 3002 ≠ 1) (hc1 : 3002 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3002 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3003 (hc0 : 3003 ≠ 1) (hc1 : 3003 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3003 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3004 (hc0 : 3004 ≠ 1) (hc1 : 3004 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3004 : ℤ) + 2 :=
  by exact ⟨1, 156, 189, by norm_num⟩
private theorem exists_3005 (hc0 : 3005 ≠ 1) (hc1 : 3005 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3005 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3006 (hc0 : 3006 ≠ 1) (hc1 : 3006 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3006 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3007 (hc0 : 3007 ≠ 1) (hc1 : 3007 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3007 : ℤ) + 2 :=
  by exact ⟨5, 69, 234, by norm_num⟩
private theorem exists_3008 (hc0 : 3008 ≠ 1) (hc1 : 3008 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3008 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3009 (hc0 : 3009 ≠ 1) (hc1 : 3009 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3009 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3010 (hc0 : 3010 ≠ 1) (hc1 : 3010 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3010 : ℤ) + 2 :=
  by exact ⟨3, 21, 244, by norm_num⟩
private theorem exists_3011 (hc0 : 3011 ≠ 1) (hc1 : 3011 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3011 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3012 (hc0 : 3012 ≠ 1) (hc1 : 3012 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3012 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3013 (hc0 : 3013 ≠ 1) (hc1 : 3013 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3013 : ℤ) + 2 :=
  by exact ⟨3, 54, 239, by norm_num⟩
private theorem exists_3014 (hc0 : 3014 ≠ 1) (hc1 : 3014 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3014 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3015 (hc0 : 3015 ≠ 1) (hc1 : 3015 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3015 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3016 (hc0 : 3016 ≠ 1) (hc1 : 3016 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3016 : ℤ) + 2 :=
  by exact ⟨0, 129, 209, by norm_num⟩
private theorem exists_3017 (hc0 : 3017 ≠ 1) (hc1 : 3017 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3017 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3018 (hc0 : 3018 ≠ 1) (hc1 : 3018 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3018 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3019 (hc0 : 3019 ≠ 1) (hc1 : 3019 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3019 : ℤ) + 2 :=
  by exact ⟨2, 111, 219, by norm_num⟩
private theorem exists_3020 (hc0 : 3020 ≠ 1) (hc1 : 3020 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3020 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3021 (hc0 : 3021 ≠ 1) (hc1 : 3021 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3021 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3022 (hc0 : 3022 ≠ 1) (hc1 : 3022 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3022 : ℤ) + 2 :=
  by exact ⟨1, 84, 231, by norm_num⟩
private theorem exists_3023 (hc0 : 3023 ≠ 1) (hc1 : 3023 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3023 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3024 (hc0 : 3024 ≠ 1) (hc1 : 3024 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3024 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3025 (hc0 : 3025 ≠ 1) (hc1 : 3025 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3025 : ℤ) + 2 :=
  by exact ⟨5, 159, 186, by norm_num⟩
private theorem exists_3026 (hc0 : 3026 ≠ 1) (hc1 : 3026 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3026 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3027 (hc0 : 3027 ≠ 1) (hc1 : 3027 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3027 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3028 (hc0 : 3028 ≠ 1) (hc1 : 3028 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3028 : ℤ) + 2 :=
  by exact ⟨3, 144, 199, by norm_num⟩
private theorem exists_3029 (hc0 : 3029 ≠ 1) (hc1 : 3029 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3029 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3030 (hc0 : 3030 ≠ 1) (hc1 : 3030 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3030 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3031 (hc0 : 3031 ≠ 1) (hc1 : 3031 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3031 : ℤ) + 2 :=
  by exact ⟨1, 9, 246, by norm_num⟩
private theorem exists_3032 (hc0 : 3032 ≠ 1) (hc1 : 3032 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3032 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3033 (hc0 : 3033 ≠ 1) (hc1 : 3033 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3033 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3034 (hc0 : 3034 ≠ 1) (hc1 : 3034 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3034 : ℤ) + 2 :=
  by exact ⟨0, 51, 241, by norm_num⟩
private theorem exists_3035 (hc0 : 3035 ≠ 1) (hc1 : 3035 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3035 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3036 (hc0 : 3036 ≠ 1) (hc1 : 3036 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3036 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3037 (hc0 : 3037 ≠ 1) (hc1 : 3037 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3037 : ℤ) + 2 :=
  by exact ⟨3, 1, 246, by norm_num⟩
private theorem exists_3038 (hc0 : 3038 ≠ 1) (hc1 : 3038 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3038 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3039 (hc0 : 3039 ≠ 1) (hc1 : 3039 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3039 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3040 (hc0 : 3040 ≠ 1) (hc1 : 3040 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3040 : ℤ) + 2 :=
  by exact ⟨9, 104, 219, by norm_num⟩
private theorem exists_3041 (hc0 : 3041 ≠ 1) (hc1 : 3041 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3041 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3042 (hc0 : 3042 ≠ 1) (hc1 : 3042 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3042 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3043 (hc0 : 3043 ≠ 1) (hc1 : 3043 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3043 : ℤ) + 2 :=
  by exact ⟨3, 11, 246, by norm_num⟩
private theorem exists_3044 (hc0 : 3044 ≠ 1) (hc1 : 3044 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3044 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3045 (hc0 : 3045 ≠ 1) (hc1 : 3045 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3045 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3046 (hc0 : 3046 ≠ 1) (hc1 : 3046 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3046 : ℤ) + 2 :=
  by exact ⟨9, 136, 201, by norm_num⟩
private theorem exists_3047 (hc0 : 3047 ≠ 1) (hc1 : 3047 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3047 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3048 (hc0 : 3048 ≠ 1) (hc1 : 3048 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3048 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3049 (hc0 : 3049 ≠ 1) (hc1 : 3049 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3049 : ℤ) + 2 :=
  by exact ⟨1, 21, 246, by norm_num⟩
private theorem exists_3050 (hc0 : 3050 ≠ 1) (hc1 : 3050 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3050 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3051 (hc0 : 3051 ≠ 1) (hc1 : 3051 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3051 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3052 (hc0 : 3052 ≠ 1) (hc1 : 3052 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3052 : ℤ) + 2 :=
  by exact ⟨3, 119, 216, by norm_num⟩
private theorem exists_3053 (hc0 : 3053 ≠ 1) (hc1 : 3053 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3053 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3054 (hc0 : 3054 ≠ 1) (hc1 : 3054 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3054 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3055 (hc0 : 3055 ≠ 1) (hc1 : 3055 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3055 : ℤ) + 2 :=
  by exact ⟨2, 159, 189, by norm_num⟩
private theorem exists_3056 (hc0 : 3056 ≠ 1) (hc1 : 3056 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3056 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3057 (hc0 : 3057 ≠ 1) (hc1 : 3057 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3057 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3058 (hc0 : 3058 ≠ 1) (hc1 : 3058 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3058 : ℤ) + 2 :=
  by exact ⟨0, 111, 221, by norm_num⟩
private theorem exists_3059 (hc0 : 3059 ≠ 1) (hc1 : 3059 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3059 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3060 (hc0 : 3060 ≠ 1) (hc1 : 3060 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3060 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3061 (hc0 : 3061 ≠ 1) (hc1 : 3061 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3061 : ℤ) + 2 :=
  by exact ⟨3, 54, 241, by norm_num⟩
private theorem exists_3062 (hc0 : 3062 ≠ 1) (hc1 : 3062 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3062 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3063 (hc0 : 3063 ≠ 1) (hc1 : 3063 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3063 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3064 (hc0 : 3064 ≠ 1) (hc1 : 3064 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3064 : ℤ) + 2 :=
  by exact ⟨0, 89, 231, by norm_num⟩
private theorem exists_3065 (hc0 : 3065 ≠ 1) (hc1 : 3065 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3065 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3066 (hc0 : 3066 ≠ 1) (hc1 : 3066 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3066 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3067 (hc0 : 3067 ≠ 1) (hc1 : 3067 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3067 : ℤ) + 2 :=
  by exact ⟨1, 81, 234, by norm_num⟩
private theorem exists_3068 (hc0 : 3068 ≠ 1) (hc1 : 3068 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3068 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3069 (hc0 : 3069 ≠ 1) (hc1 : 3069 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3069 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3070 (hc0 : 3070 ≠ 1) (hc1 : 3070 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3070 : ℤ) + 2 :=
  by exact ⟨4, 159, 189, by norm_num⟩
private theorem exists_3071 (hc0 : 3071 ≠ 1) (hc1 : 3071 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3071 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3072 (hc0 : 3072 ≠ 1) (hc1 : 3072 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3072 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3073 (hc0 : 3073 ≠ 1) (hc1 : 3073 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3073 : ℤ) + 2 :=
  by exact ⟨9, 154, 189, by norm_num⟩
private theorem exists_3074 (hc0 : 3074 ≠ 1) (hc1 : 3074 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3074 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3075 (hc0 : 3075 ≠ 1) (hc1 : 3075 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3075 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3076 (hc0 : 3076 ≠ 1) (hc1 : 3076 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3076 : ℤ) + 2 :=
  by exact ⟨1, 141, 204, by norm_num⟩
private theorem exists_3077 (hc0 : 3077 ≠ 1) (hc1 : 3077 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3077 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3078 (hc0 : 3078 ≠ 1) (hc1 : 3078 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3078 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3079 (hc0 : 3079 ≠ 1) (hc1 : 3079 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3079 : ℤ) + 2 :=
  by exact ⟨3, 29, 246, by norm_num⟩
private theorem exists_3080 (hc0 : 3080 ≠ 1) (hc1 : 3080 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3080 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3081 (hc0 : 3081 ≠ 1) (hc1 : 3081 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3081 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3082 (hc0 : 3082 ≠ 1) (hc1 : 3082 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3082 : ℤ) + 2 :=
  by exact ⟨0, 91, 231, by norm_num⟩
private theorem exists_3083 (hc0 : 3083 ≠ 1) (hc1 : 3083 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3083 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3084 (hc0 : 3084 ≠ 1) (hc1 : 3084 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3084 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3085 (hc0 : 3085 ≠ 1) (hc1 : 3085 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3085 : ℤ) + 2 :=
  by exact ⟨3, 31, 246, by norm_num⟩
private theorem exists_3086 (hc0 : 3086 ≠ 1) (hc1 : 3086 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3086 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3087 (hc0 : 3087 ≠ 1) (hc1 : 3087 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3087 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3088 (hc0 : 3088 ≠ 1) (hc1 : 3088 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3088 : ℤ) + 2 :=
  by exact ⟨0, 159, 191, by norm_num⟩
private theorem exists_3089 (hc0 : 3089 ≠ 1) (hc1 : 3089 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3089 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3090 (hc0 : 3090 ≠ 1) (hc1 : 3090 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3090 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3091 (hc0 : 3091 ≠ 1) (hc1 : 3091 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3091 : ℤ) + 2 :=
  by exact ⟨7, 9, 246, by norm_num⟩
private theorem exists_3092 (hc0 : 3092 ≠ 1) (hc1 : 3092 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3092 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3093 (hc0 : 3093 ≠ 1) (hc1 : 3093 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3093 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3094 (hc0 : 3094 ≠ 1) (hc1 : 3094 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3094 : ℤ) + 2 :=
  by exact ⟨0, 69, 239, by norm_num⟩
private theorem exists_3095 (hc0 : 3095 ≠ 1) (hc1 : 3095 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3095 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3096 (hc0 : 3096 ≠ 1) (hc1 : 3096 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3096 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3097 (hc0 : 3097 ≠ 1) (hc1 : 3097 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3097 : ℤ) + 2 :=
  by exact ⟨3, 146, 201, by norm_num⟩
private theorem exists_3098 (hc0 : 3098 ≠ 1) (hc1 : 3098 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3098 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3099 (hc0 : 3099 ≠ 1) (hc1 : 3099 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3099 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3100 (hc0 : 3100 ≠ 1) (hc1 : 3100 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3100 : ℤ) + 2 :=
  by exact ⟨0, 1, 249, by norm_num⟩
private theorem exists_3101 (hc0 : 3101 ≠ 1) (hc1 : 3101 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3101 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3102 (hc0 : 3102 ≠ 1) (hc1 : 3102 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3102 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3103 (hc0 : 3103 ≠ 1) (hc1 : 3103 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3103 : ℤ) + 2 :=
  by exact ⟨1, 6, 249, by norm_num⟩
private theorem exists_3104 (hc0 : 3104 ≠ 1) (hc1 : 3104 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3104 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3105 (hc0 : 3105 ≠ 1) (hc1 : 3105 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3105 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3106 (hc0 : 3106 ≠ 1) (hc1 : 3106 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3106 : ℤ) + 2 :=
  by exact ⟨0, 11, 249, by norm_num⟩
private theorem exists_3107 (hc0 : 3107 ≠ 1) (hc1 : 3107 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3107 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3108 (hc0 : 3108 ≠ 1) (hc1 : 3108 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3108 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3109 (hc0 : 3109 ≠ 1) (hc1 : 3109 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3109 : ℤ) + 2 :=
  by exact ⟨2, 9, 249, by norm_num⟩
private theorem exists_3110 (hc0 : 3110 ≠ 1) (hc1 : 3110 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3110 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3111 (hc0 : 3111 ≠ 1) (hc1 : 3111 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3111 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3112 (hc0 : 3112 ≠ 1) (hc1 : 3112 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3112 : ℤ) + 2 :=
  by exact ⟨0, 99, 229, by norm_num⟩
private theorem exists_3113 (hc0 : 3113 ≠ 1) (hc1 : 3113 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3113 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3114 (hc0 : 3114 ≠ 1) (hc1 : 3114 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3114 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3115 (hc0 : 3115 ≠ 1) (hc1 : 3115 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3115 : ℤ) + 2 :=
  by exact ⟨15, 114, 209, by norm_num⟩
private theorem exists_3116 (hc0 : 3116 ≠ 1) (hc1 : 3116 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3116 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3117 (hc0 : 3117 ≠ 1) (hc1 : 3117 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3117 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3118 (hc0 : 3118 ≠ 1) (hc1 : 3118 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3118 : ℤ) + 2 :=
  by exact ⟨0, 19, 249, by norm_num⟩
private theorem exists_3119 (hc0 : 3119 ≠ 1) (hc1 : 3119 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3119 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3120 (hc0 : 3120 ≠ 1) (hc1 : 3120 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3120 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3121 (hc0 : 3121 ≠ 1) (hc1 : 3121 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3121 : ℤ) + 2 :=
  by exact ⟨3, 14, 249, by norm_num⟩
private theorem exists_3122 (hc0 : 3122 ≠ 1) (hc1 : 3122 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3122 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3123 (hc0 : 3123 ≠ 1) (hc1 : 3123 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3123 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3124 (hc0 : 3124 ≠ 1) (hc1 : 3124 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3124 : ℤ) + 2 :=
  by exact ⟨3, 16, 249, by norm_num⟩
private theorem exists_3125 (hc0 : 3125 ≠ 1) (hc1 : 3125 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3125 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3126 (hc0 : 3126 ≠ 1) (hc1 : 3126 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3126 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3127 (hc0 : 3127 ≠ 1) (hc1 : 3127 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3127 : ℤ) + 2 :=
  by exact ⟨2, 21, 249, by norm_num⟩
private theorem exists_3128 (hc0 : 3128 ≠ 1) (hc1 : 3128 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3128 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3129 (hc0 : 3129 ≠ 1) (hc1 : 3129 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3129 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3130 (hc0 : 3130 ≠ 1) (hc1 : 3130 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3130 : ℤ) + 2 :=
  by exact ⟨0, 121, 219, by norm_num⟩
private theorem exists_3131 (hc0 : 3131 ≠ 1) (hc1 : 3131 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3131 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3132 (hc0 : 3132 ≠ 1) (hc1 : 3132 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3132 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3133 (hc0 : 3133 ≠ 1) (hc1 : 3133 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3133 : ℤ) + 2 :=
  by exact ⟨3, 66, 241, by norm_num⟩
private theorem exists_3134 (hc0 : 3134 ≠ 1) (hc1 : 3134 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3134 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3135 (hc0 : 3135 ≠ 1) (hc1 : 3135 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3135 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3136 (hc0 : 3136 ≠ 1) (hc1 : 3136 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3136 : ℤ) + 2 :=
  by exact ⟨3, 111, 224, by norm_num⟩
private theorem exists_3137 (hc0 : 3137 ≠ 1) (hc1 : 3137 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3137 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3138 (hc0 : 3138 ≠ 1) (hc1 : 3138 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3138 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3139 (hc0 : 3139 ≠ 1) (hc1 : 3139 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3139 : ℤ) + 2 :=
  by exact ⟨6, 69, 239, by norm_num⟩
private theorem exists_3140 (hc0 : 3140 ≠ 1) (hc1 : 3140 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3140 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3141 (hc0 : 3141 ≠ 1) (hc1 : 3141 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3141 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3142 (hc0 : 3142 ≠ 1) (hc1 : 3142 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3142 : ℤ) + 2 :=
  by exact ⟨0, 29, 249, by norm_num⟩
private theorem exists_3143 (hc0 : 3143 ≠ 1) (hc1 : 3143 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3143 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3144 (hc0 : 3144 ≠ 1) (hc1 : 3144 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3144 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3145 (hc0 : 3145 ≠ 1) (hc1 : 3145 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3145 : ℤ) + 2 :=
  by exact ⟨3, 26, 249, by norm_num⟩
private theorem exists_3146 (hc0 : 3146 ≠ 1) (hc1 : 3146 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3146 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3147 (hc0 : 3147 ≠ 1) (hc1 : 3147 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3147 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3148 (hc0 : 3148 ≠ 1) (hc1 : 3148 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3148 : ℤ) + 2 :=
  by exact ⟨0, 31, 249, by norm_num⟩
private theorem exists_3149 (hc0 : 3149 ≠ 1) (hc1 : 3149 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3149 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3150 (hc0 : 3150 ≠ 1) (hc1 : 3150 % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (3150 : ℤ) + 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_block_3001_3020 (n : ℕ) (hlo : 3001 ≤ n) (hhi : n ≤ 3020) (hc0p : n ≠ 1) (hc1p : n % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (n : ℤ) + 2 := by
  interval_cases n
  · exact exists_3001 hc0p hc1p
  · exact exists_3002 hc0p hc1p
  · exact exists_3003 hc0p hc1p
  · exact exists_3004 hc0p hc1p
  · exact exists_3005 hc0p hc1p
  · exact exists_3006 hc0p hc1p
  · exact exists_3007 hc0p hc1p
  · exact exists_3008 hc0p hc1p
  · exact exists_3009 hc0p hc1p
  · exact exists_3010 hc0p hc1p
  · exact exists_3011 hc0p hc1p
  · exact exists_3012 hc0p hc1p
  · exact exists_3013 hc0p hc1p
  · exact exists_3014 hc0p hc1p
  · exact exists_3015 hc0p hc1p
  · exact exists_3016 hc0p hc1p
  · exact exists_3017 hc0p hc1p
  · exact exists_3018 hc0p hc1p
  · exact exists_3019 hc0p hc1p
  · exact exists_3020 hc0p hc1p
private theorem exists_block_3021_3040 (n : ℕ) (hlo : 3021 ≤ n) (hhi : n ≤ 3040) (hc0p : n ≠ 1) (hc1p : n % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (n : ℤ) + 2 := by
  interval_cases n
  · exact exists_3021 hc0p hc1p
  · exact exists_3022 hc0p hc1p
  · exact exists_3023 hc0p hc1p
  · exact exists_3024 hc0p hc1p
  · exact exists_3025 hc0p hc1p
  · exact exists_3026 hc0p hc1p
  · exact exists_3027 hc0p hc1p
  · exact exists_3028 hc0p hc1p
  · exact exists_3029 hc0p hc1p
  · exact exists_3030 hc0p hc1p
  · exact exists_3031 hc0p hc1p
  · exact exists_3032 hc0p hc1p
  · exact exists_3033 hc0p hc1p
  · exact exists_3034 hc0p hc1p
  · exact exists_3035 hc0p hc1p
  · exact exists_3036 hc0p hc1p
  · exact exists_3037 hc0p hc1p
  · exact exists_3038 hc0p hc1p
  · exact exists_3039 hc0p hc1p
  · exact exists_3040 hc0p hc1p
private theorem exists_block_3041_3060 (n : ℕ) (hlo : 3041 ≤ n) (hhi : n ≤ 3060) (hc0p : n ≠ 1) (hc1p : n % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (n : ℤ) + 2 := by
  interval_cases n
  · exact exists_3041 hc0p hc1p
  · exact exists_3042 hc0p hc1p
  · exact exists_3043 hc0p hc1p
  · exact exists_3044 hc0p hc1p
  · exact exists_3045 hc0p hc1p
  · exact exists_3046 hc0p hc1p
  · exact exists_3047 hc0p hc1p
  · exact exists_3048 hc0p hc1p
  · exact exists_3049 hc0p hc1p
  · exact exists_3050 hc0p hc1p
  · exact exists_3051 hc0p hc1p
  · exact exists_3052 hc0p hc1p
  · exact exists_3053 hc0p hc1p
  · exact exists_3054 hc0p hc1p
  · exact exists_3055 hc0p hc1p
  · exact exists_3056 hc0p hc1p
  · exact exists_3057 hc0p hc1p
  · exact exists_3058 hc0p hc1p
  · exact exists_3059 hc0p hc1p
  · exact exists_3060 hc0p hc1p
private theorem exists_block_3061_3080 (n : ℕ) (hlo : 3061 ≤ n) (hhi : n ≤ 3080) (hc0p : n ≠ 1) (hc1p : n % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (n : ℤ) + 2 := by
  interval_cases n
  · exact exists_3061 hc0p hc1p
  · exact exists_3062 hc0p hc1p
  · exact exists_3063 hc0p hc1p
  · exact exists_3064 hc0p hc1p
  · exact exists_3065 hc0p hc1p
  · exact exists_3066 hc0p hc1p
  · exact exists_3067 hc0p hc1p
  · exact exists_3068 hc0p hc1p
  · exact exists_3069 hc0p hc1p
  · exact exists_3070 hc0p hc1p
  · exact exists_3071 hc0p hc1p
  · exact exists_3072 hc0p hc1p
  · exact exists_3073 hc0p hc1p
  · exact exists_3074 hc0p hc1p
  · exact exists_3075 hc0p hc1p
  · exact exists_3076 hc0p hc1p
  · exact exists_3077 hc0p hc1p
  · exact exists_3078 hc0p hc1p
  · exact exists_3079 hc0p hc1p
  · exact exists_3080 hc0p hc1p
private theorem exists_block_3081_3100 (n : ℕ) (hlo : 3081 ≤ n) (hhi : n ≤ 3100) (hc0p : n ≠ 1) (hc1p : n % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (n : ℤ) + 2 := by
  interval_cases n
  · exact exists_3081 hc0p hc1p
  · exact exists_3082 hc0p hc1p
  · exact exists_3083 hc0p hc1p
  · exact exists_3084 hc0p hc1p
  · exact exists_3085 hc0p hc1p
  · exact exists_3086 hc0p hc1p
  · exact exists_3087 hc0p hc1p
  · exact exists_3088 hc0p hc1p
  · exact exists_3089 hc0p hc1p
  · exact exists_3090 hc0p hc1p
  · exact exists_3091 hc0p hc1p
  · exact exists_3092 hc0p hc1p
  · exact exists_3093 hc0p hc1p
  · exact exists_3094 hc0p hc1p
  · exact exists_3095 hc0p hc1p
  · exact exists_3096 hc0p hc1p
  · exact exists_3097 hc0p hc1p
  · exact exists_3098 hc0p hc1p
  · exact exists_3099 hc0p hc1p
  · exact exists_3100 hc0p hc1p
private theorem exists_block_3101_3120 (n : ℕ) (hlo : 3101 ≤ n) (hhi : n ≤ 3120) (hc0p : n ≠ 1) (hc1p : n % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (n : ℤ) + 2 := by
  interval_cases n
  · exact exists_3101 hc0p hc1p
  · exact exists_3102 hc0p hc1p
  · exact exists_3103 hc0p hc1p
  · exact exists_3104 hc0p hc1p
  · exact exists_3105 hc0p hc1p
  · exact exists_3106 hc0p hc1p
  · exact exists_3107 hc0p hc1p
  · exact exists_3108 hc0p hc1p
  · exact exists_3109 hc0p hc1p
  · exact exists_3110 hc0p hc1p
  · exact exists_3111 hc0p hc1p
  · exact exists_3112 hc0p hc1p
  · exact exists_3113 hc0p hc1p
  · exact exists_3114 hc0p hc1p
  · exact exists_3115 hc0p hc1p
  · exact exists_3116 hc0p hc1p
  · exact exists_3117 hc0p hc1p
  · exact exists_3118 hc0p hc1p
  · exact exists_3119 hc0p hc1p
  · exact exists_3120 hc0p hc1p
private theorem exists_block_3121_3140 (n : ℕ) (hlo : 3121 ≤ n) (hhi : n ≤ 3140) (hc0p : n ≠ 1) (hc1p : n % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (n : ℤ) + 2 := by
  interval_cases n
  · exact exists_3121 hc0p hc1p
  · exact exists_3122 hc0p hc1p
  · exact exists_3123 hc0p hc1p
  · exact exists_3124 hc0p hc1p
  · exact exists_3125 hc0p hc1p
  · exact exists_3126 hc0p hc1p
  · exact exists_3127 hc0p hc1p
  · exact exists_3128 hc0p hc1p
  · exact exists_3129 hc0p hc1p
  · exact exists_3130 hc0p hc1p
  · exact exists_3131 hc0p hc1p
  · exact exists_3132 hc0p hc1p
  · exact exists_3133 hc0p hc1p
  · exact exists_3134 hc0p hc1p
  · exact exists_3135 hc0p hc1p
  · exact exists_3136 hc0p hc1p
  · exact exists_3137 hc0p hc1p
  · exact exists_3138 hc0p hc1p
  · exact exists_3139 hc0p hc1p
  · exact exists_3140 hc0p hc1p
private theorem exists_block_3141_3150 (n : ℕ) (hlo : 3141 ≤ n) (hhi : n ≤ 3150) (hc0p : n ≠ 1) (hc1p : n % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (n : ℤ) + 2 := by
  interval_cases n
  · exact exists_3141 hc0p hc1p
  · exact exists_3142 hc0p hc1p
  · exact exists_3143 hc0p hc1p
  · exact exists_3144 hc0p hc1p
  · exact exists_3145 hc0p hc1p
  · exact exists_3146 hc0p hc1p
  · exact exists_3147 hc0p hc1p
  · exact exists_3148 hc0p hc1p
  · exact exists_3149 hc0p hc1p
  · exact exists_3150 hc0p hc1p

private theorem exists_of_range (n : ℕ) (hn : 3000 < n) (hN : n ≤ 3150) (hc0p : n ≠ 1) (hc1p : n % 3 = 1) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (n : ℤ) + 2 := by
  rcases Nat.lt_or_ge n 3021 with h3021 | h3021
  · exact exists_block_3001_3020 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h3021) hc0p hc1p
  rcases Nat.lt_or_ge n 3041 with h3041 | h3041
  · exact exists_block_3021_3040 n h3021 (Nat.lt_succ_iff.mp h3041) hc0p hc1p
  rcases Nat.lt_or_ge n 3061 with h3061 | h3061
  · exact exists_block_3041_3060 n h3041 (Nat.lt_succ_iff.mp h3061) hc0p hc1p
  rcases Nat.lt_or_ge n 3081 with h3081 | h3081
  · exact exists_block_3061_3080 n h3061 (Nat.lt_succ_iff.mp h3081) hc0p hc1p
  rcases Nat.lt_or_ge n 3101 with h3101 | h3101
  · exact exists_block_3081_3100 n h3081 (Nat.lt_succ_iff.mp h3101) hc0p hc1p
  rcases Nat.lt_or_ge n 3121 with h3121 | h3121
  · exact exists_block_3101_3120 n h3101 (Nat.lt_succ_iff.mp h3121) hc0p hc1p
  rcases Nat.lt_or_ge n 3141 with h3141 | h3141
  · exact exists_block_3121_3140 n h3121 (Nat.lt_succ_iff.mp h3141) hc0p hc1p
  exact exists_block_3141_3150 n h3141 hN hc0p hc1p

def H1 : Prop :=
  ∀ n : ℕ, 3000 < n → n ≤ 3150 → n ≠ 1 → n % 3 = 1 →
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (n : ℤ) + 2

def H2 : Prop :=
  ∀ n : ℕ, 3150 < n → n ≠ 1 → n % 3 = 1 →
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (n : ℤ) + 2

theorem H1_holds : H1 := by
  intro n hn hN hc0p hc1p
  exact exists_of_range n hn hN hc0p hc1p

theorem main : H1 → H2 → OMA.R_oeis_a377224_R1_H2_R1.H2 := by
  intro h1 h2 n hc0p hc1p hn
  rcases Nat.lt_or_ge 3150 n with h | h
  · exact h2 n h hc0p hc1p
  · exact h1 n hn h hc0p hc1p

end OMA.R_oeis_a377224_R1_H2_R1_H2_R1
