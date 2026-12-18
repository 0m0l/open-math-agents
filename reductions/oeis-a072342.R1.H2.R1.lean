import OMAReductions.R_oeis_a072342_R1
import Mathlib

/-
  Every n with 3000 < n ≤ 3150 has some k ≤ n with k times the digit reversal of n, plus 1, prime.
  The leftover is every n > 3150.
-/

namespace OMA.R_oeis_a072342_R1_H2_R1

open OMA.S_oeis_a072342

private theorem exists_3001 : ∃ k : ℕ, k ≤ 3001 ∧ Nat.Prime (k * reverseDigits 3001 + 1) := by
  have hr : reverseDigits 3001 = 1003 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨4, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3002 : ∃ k : ℕ, k ≤ 3002 ∧ Nat.Prime (k * reverseDigits 3002 + 1) := by
  have hr : reverseDigits 3002 = 2003 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨2, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3003 : ∃ k : ℕ, k ≤ 3003 ∧ Nat.Prime (k * reverseDigits 3003 + 1) := by
  have hr : reverseDigits 3003 = 3003 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨2, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3004 : ∃ k : ℕ, k ≤ 3004 ∧ Nat.Prime (k * reverseDigits 3004 + 1) := by
  have hr : reverseDigits 3004 = 4003 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨6, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3005 : ∃ k : ℕ, k ≤ 3005 ∧ Nat.Prime (k * reverseDigits 3005 + 1) := by
  have hr : reverseDigits 3005 = 5003 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨2, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3006 : ∃ k : ℕ, k ≤ 3006 ∧ Nat.Prime (k * reverseDigits 3006 + 1) := by
  have hr : reverseDigits 3006 = 6003 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨2, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3007 : ∃ k : ℕ, k ≤ 3007 ∧ Nat.Prime (k * reverseDigits 3007 + 1) := by
  have hr : reverseDigits 3007 = 7003 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨6, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3008 : ∃ k : ℕ, k ≤ 3008 ∧ Nat.Prime (k * reverseDigits 3008 + 1) := by
  have hr : reverseDigits 3008 = 8003 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨2, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3009 : ∃ k : ℕ, k ≤ 3009 ∧ Nat.Prime (k * reverseDigits 3009 + 1) := by
  have hr : reverseDigits 3009 = 9003 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨4, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3010 : ∃ k : ℕ, k ≤ 3010 ∧ Nat.Prime (k * reverseDigits 3010 + 1) := by
  have hr : reverseDigits 3010 = 103 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨6, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3011 : ∃ k : ℕ, k ≤ 3011 ∧ Nat.Prime (k * reverseDigits 3011 + 1) := by
  have hr : reverseDigits 3011 = 1103 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨2, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3012 : ∃ k : ℕ, k ≤ 3012 ∧ Nat.Prime (k * reverseDigits 3012 + 1) := by
  have hr : reverseDigits 3012 = 2103 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨6, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3013 : ∃ k : ℕ, k ≤ 3013 ∧ Nat.Prime (k * reverseDigits 3013 + 1) := by
  have hr : reverseDigits 3013 = 3103 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨4, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3014 : ∃ k : ℕ, k ≤ 3014 ∧ Nat.Prime (k * reverseDigits 3014 + 1) := by
  have hr : reverseDigits 3014 = 4103 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨24, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3015 : ∃ k : ℕ, k ≤ 3015 ∧ Nat.Prime (k * reverseDigits 3015 + 1) := by
  have hr : reverseDigits 3015 = 5103 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨10, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3016 : ∃ k : ℕ, k ≤ 3016 ∧ Nat.Prime (k * reverseDigits 3016 + 1) := by
  have hr : reverseDigits 3016 = 6103 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨4, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3017 : ∃ k : ℕ, k ≤ 3017 ∧ Nat.Prime (k * reverseDigits 3017 + 1) := by
  have hr : reverseDigits 3017 = 7103 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨2, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3018 : ∃ k : ℕ, k ≤ 3018 ∧ Nat.Prime (k * reverseDigits 3018 + 1) := by
  have hr : reverseDigits 3018 = 8103 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨4, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3019 : ∃ k : ℕ, k ≤ 3019 ∧ Nat.Prime (k * reverseDigits 3019 + 1) := by
  have hr : reverseDigits 3019 = 9103 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨34, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3020 : ∃ k : ℕ, k ≤ 3020 ∧ Nat.Prime (k * reverseDigits 3020 + 1) := by
  have hr : reverseDigits 3020 = 203 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨12, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3021 : ∃ k : ℕ, k ≤ 3021 ∧ Nat.Prime (k * reverseDigits 3021 + 1) := by
  have hr : reverseDigits 3021 = 1203 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨4, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3022 : ∃ k : ℕ, k ≤ 3022 ∧ Nat.Prime (k * reverseDigits 3022 + 1) := by
  have hr : reverseDigits 3022 = 2203 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨6, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3023 : ∃ k : ℕ, k ≤ 3023 ∧ Nat.Prime (k * reverseDigits 3023 + 1) := by
  have hr : reverseDigits 3023 = 3203 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨6, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3024 : ∃ k : ℕ, k ≤ 3024 ∧ Nat.Prime (k * reverseDigits 3024 + 1) := by
  have hr : reverseDigits 3024 = 4203 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨6, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3025 : ∃ k : ℕ, k ≤ 3025 ∧ Nat.Prime (k * reverseDigits 3025 + 1) := by
  have hr : reverseDigits 3025 = 5203 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨6, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3026 : ∃ k : ℕ, k ≤ 3026 ∧ Nat.Prime (k * reverseDigits 3026 + 1) := by
  have hr : reverseDigits 3026 = 6203 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨14, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3027 : ∃ k : ℕ, k ≤ 3027 ∧ Nat.Prime (k * reverseDigits 3027 + 1) := by
  have hr : reverseDigits 3027 = 7203 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨2, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3028 : ∃ k : ℕ, k ≤ 3028 ∧ Nat.Prime (k * reverseDigits 3028 + 1) := by
  have hr : reverseDigits 3028 = 8203 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨10, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3029 : ∃ k : ℕ, k ≤ 3029 ∧ Nat.Prime (k * reverseDigits 3029 + 1) := by
  have hr : reverseDigits 3029 = 9203 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨6, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3030 : ∃ k : ℕ, k ≤ 3030 ∧ Nat.Prime (k * reverseDigits 3030 + 1) := by
  have hr : reverseDigits 3030 = 303 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨2, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3031 : ∃ k : ℕ, k ≤ 3031 ∧ Nat.Prime (k * reverseDigits 3031 + 1) := by
  have hr : reverseDigits 3031 = 1303 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨16, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3032 : ∃ k : ℕ, k ≤ 3032 ∧ Nat.Prime (k * reverseDigits 3032 + 1) := by
  have hr : reverseDigits 3032 = 2303 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨20, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3033 : ∃ k : ℕ, k ≤ 3033 ∧ Nat.Prime (k * reverseDigits 3033 + 1) := by
  have hr : reverseDigits 3033 = 3303 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨2, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3034 : ∃ k : ℕ, k ≤ 3034 ∧ Nat.Prime (k * reverseDigits 3034 + 1) := by
  have hr : reverseDigits 3034 = 4303 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨6, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3035 : ∃ k : ℕ, k ≤ 3035 ∧ Nat.Prime (k * reverseDigits 3035 + 1) := by
  have hr : reverseDigits 3035 = 5303 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨2, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3036 : ∃ k : ℕ, k ≤ 3036 ∧ Nat.Prime (k * reverseDigits 3036 + 1) := by
  have hr : reverseDigits 3036 = 6303 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨10, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3037 : ∃ k : ℕ, k ≤ 3037 ∧ Nat.Prime (k * reverseDigits 3037 + 1) := by
  have hr : reverseDigits 3037 = 7303 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨16, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3038 : ∃ k : ℕ, k ≤ 3038 ∧ Nat.Prime (k * reverseDigits 3038 + 1) := by
  have hr : reverseDigits 3038 = 8303 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨2, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3039 : ∃ k : ℕ, k ≤ 3039 ∧ Nat.Prime (k * reverseDigits 3039 + 1) := by
  have hr : reverseDigits 3039 = 9303 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨6, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3040 : ∃ k : ℕ, k ≤ 3040 ∧ Nat.Prime (k * reverseDigits 3040 + 1) := by
  have hr : reverseDigits 3040 = 403 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨4, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3041 : ∃ k : ℕ, k ≤ 3041 ∧ Nat.Prime (k * reverseDigits 3041 + 1) := by
  have hr : reverseDigits 3041 = 1403 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨6, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3042 : ∃ k : ℕ, k ≤ 3042 ∧ Nat.Prime (k * reverseDigits 3042 + 1) := by
  have hr : reverseDigits 3042 = 2403 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨4, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3043 : ∃ k : ℕ, k ≤ 3043 ∧ Nat.Prime (k * reverseDigits 3043 + 1) := by
  have hr : reverseDigits 3043 = 3403 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨4, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3044 : ∃ k : ℕ, k ≤ 3044 ∧ Nat.Prime (k * reverseDigits 3044 + 1) := by
  have hr : reverseDigits 3044 = 4403 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨2, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3045 : ∃ k : ℕ, k ≤ 3045 ∧ Nat.Prime (k * reverseDigits 3045 + 1) := by
  have hr : reverseDigits 3045 = 5403 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨4, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3046 : ∃ k : ℕ, k ≤ 3046 ∧ Nat.Prime (k * reverseDigits 3046 + 1) := by
  have hr : reverseDigits 3046 = 6403 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨12, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3047 : ∃ k : ℕ, k ≤ 3047 ∧ Nat.Prime (k * reverseDigits 3047 + 1) := by
  have hr : reverseDigits 3047 = 7403 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨14, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3048 : ∃ k : ℕ, k ≤ 3048 ∧ Nat.Prime (k * reverseDigits 3048 + 1) := by
  have hr : reverseDigits 3048 = 8403 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨4, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3049 : ∃ k : ℕ, k ≤ 3049 ∧ Nat.Prime (k * reverseDigits 3049 + 1) := by
  have hr : reverseDigits 3049 = 9403 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨30, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3050 : ∃ k : ℕ, k ≤ 3050 ∧ Nat.Prime (k * reverseDigits 3050 + 1) := by
  have hr : reverseDigits 3050 = 503 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨6, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3051 : ∃ k : ℕ, k ≤ 3051 ∧ Nat.Prime (k * reverseDigits 3051 + 1) := by
  have hr : reverseDigits 3051 = 1503 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨10, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3052 : ∃ k : ℕ, k ≤ 3052 ∧ Nat.Prime (k * reverseDigits 3052 + 1) := by
  have hr : reverseDigits 3052 = 2503 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨10, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3053 : ∃ k : ℕ, k ≤ 3053 ∧ Nat.Prime (k * reverseDigits 3053 + 1) := by
  have hr : reverseDigits 3053 = 3503 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨6, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3054 : ∃ k : ℕ, k ≤ 3054 ∧ Nat.Prime (k * reverseDigits 3054 + 1) := by
  have hr : reverseDigits 3054 = 4503 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨2, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3055 : ∃ k : ℕ, k ≤ 3055 ∧ Nat.Prime (k * reverseDigits 3055 + 1) := by
  have hr : reverseDigits 3055 = 5503 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨4, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3056 : ∃ k : ℕ, k ≤ 3056 ∧ Nat.Prime (k * reverseDigits 3056 + 1) := by
  have hr : reverseDigits 3056 = 6503 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨2, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3057 : ∃ k : ℕ, k ≤ 3057 ∧ Nat.Prime (k * reverseDigits 3057 + 1) := by
  have hr : reverseDigits 3057 = 7503 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨4, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3058 : ∃ k : ℕ, k ≤ 3058 ∧ Nat.Prime (k * reverseDigits 3058 + 1) := by
  have hr : reverseDigits 3058 = 8503 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨22, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3059 : ∃ k : ℕ, k ≤ 3059 ∧ Nat.Prime (k * reverseDigits 3059 + 1) := by
  have hr : reverseDigits 3059 = 9503 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨30, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3060 : ∃ k : ℕ, k ≤ 3060 ∧ Nat.Prime (k * reverseDigits 3060 + 1) := by
  have hr : reverseDigits 3060 = 603 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨12, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3061 : ∃ k : ℕ, k ≤ 3061 ∧ Nat.Prime (k * reverseDigits 3061 + 1) := by
  have hr : reverseDigits 3061 = 1603 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨6, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3062 : ∃ k : ℕ, k ≤ 3062 ∧ Nat.Prime (k * reverseDigits 3062 + 1) := by
  have hr : reverseDigits 3062 = 2603 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨6, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3063 : ∃ k : ℕ, k ≤ 3063 ∧ Nat.Prime (k * reverseDigits 3063 + 1) := by
  have hr : reverseDigits 3063 = 3603 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨2, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3064 : ∃ k : ℕ, k ≤ 3064 ∧ Nat.Prime (k * reverseDigits 3064 + 1) := by
  have hr : reverseDigits 3064 = 4603 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨4, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3065 : ∃ k : ℕ, k ≤ 3065 ∧ Nat.Prime (k * reverseDigits 3065 + 1) := by
  have hr : reverseDigits 3065 = 5603 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨6, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3066 : ∃ k : ℕ, k ≤ 3066 ∧ Nat.Prime (k * reverseDigits 3066 + 1) := by
  have hr : reverseDigits 3066 = 6603 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨6, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3067 : ∃ k : ℕ, k ≤ 3067 ∧ Nat.Prime (k * reverseDigits 3067 + 1) := by
  have hr : reverseDigits 3067 = 7603 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨10, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3068 : ∃ k : ℕ, k ≤ 3068 ∧ Nat.Prime (k * reverseDigits 3068 + 1) := by
  have hr : reverseDigits 3068 = 8603 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨2, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3069 : ∃ k : ℕ, k ≤ 3069 ∧ Nat.Prime (k * reverseDigits 3069 + 1) := by
  have hr : reverseDigits 3069 = 9603 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨2, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3070 : ∃ k : ℕ, k ≤ 3070 ∧ Nat.Prime (k * reverseDigits 3070 + 1) := by
  have hr : reverseDigits 3070 = 703 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨6, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3071 : ∃ k : ℕ, k ≤ 3071 ∧ Nat.Prime (k * reverseDigits 3071 + 1) := by
  have hr : reverseDigits 3071 = 1703 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨2, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3072 : ∃ k : ℕ, k ≤ 3072 ∧ Nat.Prime (k * reverseDigits 3072 + 1) := by
  have hr : reverseDigits 3072 = 2703 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨2, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3073 : ∃ k : ℕ, k ≤ 3073 ∧ Nat.Prime (k * reverseDigits 3073 + 1) := by
  have hr : reverseDigits 3073 = 3703 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨4, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3074 : ∃ k : ℕ, k ≤ 3074 ∧ Nat.Prime (k * reverseDigits 3074 + 1) := by
  have hr : reverseDigits 3074 = 4703 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨6, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3075 : ∃ k : ℕ, k ≤ 3075 ∧ Nat.Prime (k * reverseDigits 3075 + 1) := by
  have hr : reverseDigits 3075 = 5703 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨12, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3076 : ∃ k : ℕ, k ≤ 3076 ∧ Nat.Prime (k * reverseDigits 3076 + 1) := by
  have hr : reverseDigits 3076 = 6703 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨4, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3077 : ∃ k : ℕ, k ≤ 3077 ∧ Nat.Prime (k * reverseDigits 3077 + 1) := by
  have hr : reverseDigits 3077 = 7703 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨6, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3078 : ∃ k : ℕ, k ≤ 3078 ∧ Nat.Prime (k * reverseDigits 3078 + 1) := by
  have hr : reverseDigits 3078 = 8703 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨14, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3079 : ∃ k : ℕ, k ≤ 3079 ∧ Nat.Prime (k * reverseDigits 3079 + 1) := by
  have hr : reverseDigits 3079 = 9703 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨12, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3080 : ∃ k : ℕ, k ≤ 3080 ∧ Nat.Prime (k * reverseDigits 3080 + 1) := by
  have hr : reverseDigits 3080 = 803 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨2, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3081 : ∃ k : ℕ, k ≤ 3081 ∧ Nat.Prime (k * reverseDigits 3081 + 1) := by
  have hr : reverseDigits 3081 = 1803 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨2, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3082 : ∃ k : ℕ, k ≤ 3082 ∧ Nat.Prime (k * reverseDigits 3082 + 1) := by
  have hr : reverseDigits 3082 = 2803 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨4, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3083 : ∃ k : ℕ, k ≤ 3083 ∧ Nat.Prime (k * reverseDigits 3083 + 1) := by
  have hr : reverseDigits 3083 = 3803 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨2, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3084 : ∃ k : ℕ, k ≤ 3084 ∧ Nat.Prime (k * reverseDigits 3084 + 1) := by
  have hr : reverseDigits 3084 = 4803 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨4, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3085 : ∃ k : ℕ, k ≤ 3085 ∧ Nat.Prime (k * reverseDigits 3085 + 1) := by
  have hr : reverseDigits 3085 = 5803 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨6, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3086 : ∃ k : ℕ, k ≤ 3086 ∧ Nat.Prime (k * reverseDigits 3086 + 1) := by
  have hr : reverseDigits 3086 = 6803 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨6, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3087 : ∃ k : ℕ, k ≤ 3087 ∧ Nat.Prime (k * reverseDigits 3087 + 1) := by
  have hr : reverseDigits 3087 = 7803 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨2, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3088 : ∃ k : ℕ, k ≤ 3088 ∧ Nat.Prime (k * reverseDigits 3088 + 1) := by
  have hr : reverseDigits 3088 = 8803 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨30, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3089 : ∃ k : ℕ, k ≤ 3089 ∧ Nat.Prime (k * reverseDigits 3089 + 1) := by
  have hr : reverseDigits 3089 = 9803 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨24, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3090 : ∃ k : ℕ, k ≤ 3090 ∧ Nat.Prime (k * reverseDigits 3090 + 1) := by
  have hr : reverseDigits 3090 = 903 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨4, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3091 : ∃ k : ℕ, k ≤ 3091 ∧ Nat.Prime (k * reverseDigits 3091 + 1) := by
  have hr : reverseDigits 3091 = 1903 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨10, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3092 : ∃ k : ℕ, k ≤ 3092 ∧ Nat.Prime (k * reverseDigits 3092 + 1) := by
  have hr : reverseDigits 3092 = 2903 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨2, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3093 : ∃ k : ℕ, k ≤ 3093 ∧ Nat.Prime (k * reverseDigits 3093 + 1) := by
  have hr : reverseDigits 3093 = 3903 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨32, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3094 : ∃ k : ℕ, k ≤ 3094 ∧ Nat.Prime (k * reverseDigits 3094 + 1) := by
  have hr : reverseDigits 3094 = 4903 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨10, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3095 : ∃ k : ℕ, k ≤ 3095 ∧ Nat.Prime (k * reverseDigits 3095 + 1) := by
  have hr : reverseDigits 3095 = 5903 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨2, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3096 : ∃ k : ℕ, k ≤ 3096 ∧ Nat.Prime (k * reverseDigits 3096 + 1) := by
  have hr : reverseDigits 3096 = 6903 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨2, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3097 : ∃ k : ℕ, k ≤ 3097 ∧ Nat.Prime (k * reverseDigits 3097 + 1) := by
  have hr : reverseDigits 3097 = 7903 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨6, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3098 : ∃ k : ℕ, k ≤ 3098 ∧ Nat.Prime (k * reverseDigits 3098 + 1) := by
  have hr : reverseDigits 3098 = 8903 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨2, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3099 : ∃ k : ℕ, k ≤ 3099 ∧ Nat.Prime (k * reverseDigits 3099 + 1) := by
  have hr : reverseDigits 3099 = 9903 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨6, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3100 : ∃ k : ℕ, k ≤ 3100 ∧ Nat.Prime (k * reverseDigits 3100 + 1) := by
  have hr : reverseDigits 3100 = 13 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨4, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3101 : ∃ k : ℕ, k ≤ 3101 ∧ Nat.Prime (k * reverseDigits 3101 + 1) := by
  have hr : reverseDigits 3101 = 1013 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨2, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3102 : ∃ k : ℕ, k ≤ 3102 ∧ Nat.Prime (k * reverseDigits 3102 + 1) := by
  have hr : reverseDigits 3102 = 2013 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨2, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3103 : ∃ k : ℕ, k ≤ 3103 ∧ Nat.Prime (k * reverseDigits 3103 + 1) := by
  have hr : reverseDigits 3103 = 3013 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨24, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3104 : ∃ k : ℕ, k ≤ 3104 ∧ Nat.Prime (k * reverseDigits 3104 + 1) := by
  have hr : reverseDigits 3104 = 4013 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨12, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3105 : ∃ k : ℕ, k ≤ 3105 ∧ Nat.Prime (k * reverseDigits 3105 + 1) := by
  have hr : reverseDigits 3105 = 5013 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨10, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3106 : ∃ k : ℕ, k ≤ 3106 ∧ Nat.Prime (k * reverseDigits 3106 + 1) := by
  have hr : reverseDigits 3106 = 6013 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨22, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3107 : ∃ k : ℕ, k ≤ 3107 ∧ Nat.Prime (k * reverseDigits 3107 + 1) := by
  have hr : reverseDigits 3107 = 7013 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨26, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3108 : ∃ k : ℕ, k ≤ 3108 ∧ Nat.Prime (k * reverseDigits 3108 + 1) := by
  have hr : reverseDigits 3108 = 8013 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨6, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3109 : ∃ k : ℕ, k ≤ 3109 ∧ Nat.Prime (k * reverseDigits 3109 + 1) := by
  have hr : reverseDigits 3109 = 9013 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨36, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3110 : ∃ k : ℕ, k ≤ 3110 ∧ Nat.Prime (k * reverseDigits 3110 + 1) := by
  have hr : reverseDigits 3110 = 113 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨2, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3111 : ∃ k : ℕ, k ≤ 3111 ∧ Nat.Prime (k * reverseDigits 3111 + 1) := by
  have hr : reverseDigits 3111 = 1113 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨6, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3112 : ∃ k : ℕ, k ≤ 3112 ∧ Nat.Prime (k * reverseDigits 3112 + 1) := by
  have hr : reverseDigits 3112 = 2113 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨12, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3113 : ∃ k : ℕ, k ≤ 3113 ∧ Nat.Prime (k * reverseDigits 3113 + 1) := by
  have hr : reverseDigits 3113 = 3113 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨6, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3114 : ∃ k : ℕ, k ≤ 3114 ∧ Nat.Prime (k * reverseDigits 3114 + 1) := by
  have hr : reverseDigits 3114 = 4113 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨4, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3115 : ∃ k : ℕ, k ≤ 3115 ∧ Nat.Prime (k * reverseDigits 3115 + 1) := by
  have hr : reverseDigits 3115 = 5113 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨10, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3116 : ∃ k : ℕ, k ≤ 3116 ∧ Nat.Prime (k * reverseDigits 3116 + 1) := by
  have hr : reverseDigits 3116 = 6113 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨2, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3117 : ∃ k : ℕ, k ≤ 3117 ∧ Nat.Prime (k * reverseDigits 3117 + 1) := by
  have hr : reverseDigits 3117 = 7113 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨16, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3118 : ∃ k : ℕ, k ≤ 3118 ∧ Nat.Prime (k * reverseDigits 3118 + 1) := by
  have hr : reverseDigits 3118 = 8113 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨6, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3119 : ∃ k : ℕ, k ≤ 3119 ∧ Nat.Prime (k * reverseDigits 3119 + 1) := by
  have hr : reverseDigits 3119 = 9113 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨6, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3120 : ∃ k : ℕ, k ≤ 3120 ∧ Nat.Prime (k * reverseDigits 3120 + 1) := by
  have hr : reverseDigits 3120 = 213 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨4, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3121 : ∃ k : ℕ, k ≤ 3121 ∧ Nat.Prime (k * reverseDigits 3121 + 1) := by
  have hr : reverseDigits 3121 = 1213 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨12, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3122 : ∃ k : ℕ, k ≤ 3122 ∧ Nat.Prime (k * reverseDigits 3122 + 1) := by
  have hr : reverseDigits 3122 = 2213 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨12, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3123 : ∃ k : ℕ, k ≤ 3123 ∧ Nat.Prime (k * reverseDigits 3123 + 1) := by
  have hr : reverseDigits 3123 = 3213 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨2, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3124 : ∃ k : ℕ, k ≤ 3124 ∧ Nat.Prime (k * reverseDigits 3124 + 1) := by
  have hr : reverseDigits 3124 = 4213 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨10, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3125 : ∃ k : ℕ, k ≤ 3125 ∧ Nat.Prime (k * reverseDigits 3125 + 1) := by
  have hr : reverseDigits 3125 = 5213 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨2, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3126 : ∃ k : ℕ, k ≤ 3126 ∧ Nat.Prime (k * reverseDigits 3126 + 1) := by
  have hr : reverseDigits 3126 = 6213 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨10, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3127 : ∃ k : ℕ, k ≤ 3127 ∧ Nat.Prime (k * reverseDigits 3127 + 1) := by
  have hr : reverseDigits 3127 = 7213 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨60, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3128 : ∃ k : ℕ, k ≤ 3128 ∧ Nat.Prime (k * reverseDigits 3128 + 1) := by
  have hr : reverseDigits 3128 = 8213 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨2, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3129 : ∃ k : ℕ, k ≤ 3129 ∧ Nat.Prime (k * reverseDigits 3129 + 1) := by
  have hr : reverseDigits 3129 = 9213 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨2, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3130 : ∃ k : ℕ, k ≤ 3130 ∧ Nat.Prime (k * reverseDigits 3130 + 1) := by
  have hr : reverseDigits 3130 = 313 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨6, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3131 : ∃ k : ℕ, k ≤ 3131 ∧ Nat.Prime (k * reverseDigits 3131 + 1) := by
  have hr : reverseDigits 3131 = 1313 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨6, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3132 : ∃ k : ℕ, k ≤ 3132 ∧ Nat.Prime (k * reverseDigits 3132 + 1) := by
  have hr : reverseDigits 3132 = 2313 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨6, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3133 : ∃ k : ℕ, k ≤ 3133 ∧ Nat.Prime (k * reverseDigits 3133 + 1) := by
  have hr : reverseDigits 3133 = 3313 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨30, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3134 : ∃ k : ℕ, k ≤ 3134 ∧ Nat.Prime (k * reverseDigits 3134 + 1) := by
  have hr : reverseDigits 3134 = 4313 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨2, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3135 : ∃ k : ℕ, k ≤ 3135 ∧ Nat.Prime (k * reverseDigits 3135 + 1) := by
  have hr : reverseDigits 3135 = 5313 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨2, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3136 : ∃ k : ℕ, k ≤ 3136 ∧ Nat.Prime (k * reverseDigits 3136 + 1) := by
  have hr : reverseDigits 3136 = 6313 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨4, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3137 : ∃ k : ℕ, k ≤ 3137 ∧ Nat.Prime (k * reverseDigits 3137 + 1) := by
  have hr : reverseDigits 3137 = 7313 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨2, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3138 : ∃ k : ℕ, k ≤ 3138 ∧ Nat.Prime (k * reverseDigits 3138 + 1) := by
  have hr : reverseDigits 3138 = 8313 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨22, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3139 : ∃ k : ℕ, k ≤ 3139 ∧ Nat.Prime (k * reverseDigits 3139 + 1) := by
  have hr : reverseDigits 3139 = 9313 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨4, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3140 : ∃ k : ℕ, k ≤ 3140 ∧ Nat.Prime (k * reverseDigits 3140 + 1) := by
  have hr : reverseDigits 3140 = 413 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨2, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3141 : ∃ k : ℕ, k ≤ 3141 ∧ Nat.Prime (k * reverseDigits 3141 + 1) := by
  have hr : reverseDigits 3141 = 1413 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨4, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3142 : ∃ k : ℕ, k ≤ 3142 ∧ Nat.Prime (k * reverseDigits 3142 + 1) := by
  have hr : reverseDigits 3142 = 2413 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨6, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3143 : ∃ k : ℕ, k ≤ 3143 ∧ Nat.Prime (k * reverseDigits 3143 + 1) := by
  have hr : reverseDigits 3143 = 3413 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨2, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3144 : ∃ k : ℕ, k ≤ 3144 ∧ Nat.Prime (k * reverseDigits 3144 + 1) := by
  have hr : reverseDigits 3144 = 4413 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨6, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3145 : ∃ k : ℕ, k ≤ 3145 ∧ Nat.Prime (k * reverseDigits 3145 + 1) := by
  have hr : reverseDigits 3145 = 5413 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨6, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3146 : ∃ k : ℕ, k ≤ 3146 ∧ Nat.Prime (k * reverseDigits 3146 + 1) := by
  have hr : reverseDigits 3146 = 6413 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨14, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3147 : ∃ k : ℕ, k ≤ 3147 ∧ Nat.Prime (k * reverseDigits 3147 + 1) := by
  have hr : reverseDigits 3147 = 7413 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨2, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3148 : ∃ k : ℕ, k ≤ 3148 ∧ Nat.Prime (k * reverseDigits 3148 + 1) := by
  have hr : reverseDigits 3148 = 8413 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨10, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3149 : ∃ k : ℕ, k ≤ 3149 ∧ Nat.Prime (k * reverseDigits 3149 + 1) := by
  have hr : reverseDigits 3149 = 9413 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨6, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_3150 : ∃ k : ℕ, k ≤ 3150 ∧ Nat.Prime (k * reverseDigits 3150 + 1) := by
  have hr : reverseDigits 3150 = 513 := by norm_num [reverseDigits, Nat.ofDigits_cons, Nat.ofDigits_nil]
  exact ⟨4, by norm_num, by rw [hr]; norm_num⟩
private theorem exists_block_3001_3020 (n : ℕ) (hlo : 3001 ≤ n) (hhi : n ≤ 3020) :
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * reverseDigits n + 1) := by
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
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * reverseDigits n + 1) := by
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
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * reverseDigits n + 1) := by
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
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * reverseDigits n + 1) := by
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
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * reverseDigits n + 1) := by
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
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * reverseDigits n + 1) := by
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
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * reverseDigits n + 1) := by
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
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * reverseDigits n + 1) := by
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
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * reverseDigits n + 1) := by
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
  ∀ n : ℕ, 3000 < n → n ≤ 3150 → ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * reverseDigits n + 1)

def H2 : Prop :=
  ∀ n : ℕ, 3150 < n → ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * reverseDigits n + 1)

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a072342_R1.H2 := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 3150 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a072342_R1_H2_R1
