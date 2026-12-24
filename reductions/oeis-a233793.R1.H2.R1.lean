import OMAReductions.R_oeis_a233793_R1
import Mathlib

/-
  Every n with 3000 < n ≤ 3150 has odd prime p and k > 0 with p + sigma(k) = 2n.
  The leftover is every n > 3150.
-/

namespace OMA.R_oeis_a233793_R1_H2_R1

private theorem sig_1 : ArithmeticFunction.sigma 1 1 = 1 := by rw [ArithmeticFunction.sigma_apply]; decide
private theorem sig_2 : ArithmeticFunction.sigma 1 2 = 3 := by rw [ArithmeticFunction.sigma_apply]; decide
private theorem sig_4 : ArithmeticFunction.sigma 1 4 = 7 := by rw [ArithmeticFunction.sigma_apply]; decide
private theorem sig_8 : ArithmeticFunction.sigma 1 8 = 15 := by rw [ArithmeticFunction.sigma_apply]; decide
private theorem sig_9 : ArithmeticFunction.sigma 1 9 = 13 := by rw [ArithmeticFunction.sigma_apply]; decide
private theorem sig_16 : ArithmeticFunction.sigma 1 16 = 31 := by rw [ArithmeticFunction.sigma_apply]; decide
private theorem sig_18 : ArithmeticFunction.sigma 1 18 = 39 := by rw [ArithmeticFunction.sigma_apply]; decide
private theorem sig_32 : ArithmeticFunction.sigma 1 32 = 63 := by rw [ArithmeticFunction.sigma_apply]; decide
private theorem sig_36 : ArithmeticFunction.sigma 1 36 = 91 := by rw [ArithmeticFunction.sigma_apply]; decide
private theorem sig_49 : ArithmeticFunction.sigma 1 49 = 57 := by rw [ArithmeticFunction.sigma_apply]; decide
private theorem sig_64 : ArithmeticFunction.sigma 1 64 = 127 := by rw [ArithmeticFunction.sigma_apply]; decide
private theorem sig_72 : ArithmeticFunction.sigma 1 72 = 195 := by rw [ArithmeticFunction.sigma_apply]; decide
private theorem sig_81 : ArithmeticFunction.sigma 1 81 = 121 := by rw [ArithmeticFunction.sigma_apply]; decide
private theorem sig_98 : ArithmeticFunction.sigma 1 98 = 171 := by rw [ArithmeticFunction.sigma_apply]; decide
private theorem sig_100 : ArithmeticFunction.sigma 1 100 = 217 := by rw [ArithmeticFunction.sigma_apply]; decide
private theorem sig_128 : ArithmeticFunction.sigma 1 128 = 255 := by rw [ArithmeticFunction.sigma_apply]; decide

private theorem exists_3001 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3001 :=
  ⟨5987, 8, by norm_num, by norm_num, by norm_num, by rw [sig_8]⟩
private theorem exists_3002 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3002 :=
  ⟨5749, 128, by norm_num, by norm_num, by norm_num, by rw [sig_128]⟩
private theorem exists_3003 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3003 :=
  ⟨5879, 64, by norm_num, by norm_num, by norm_num, by rw [sig_64]⟩
private theorem exists_3004 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3004 :=
  ⟨6007, 1, by norm_num, by norm_num, by norm_num, by rw [sig_1]⟩
private theorem exists_3005 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3005 :=
  ⟨6007, 2, by norm_num, by norm_num, by norm_num, by rw [sig_2]⟩
private theorem exists_3006 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3006 :=
  ⟨6011, 1, by norm_num, by norm_num, by norm_num, by rw [sig_1]⟩
private theorem exists_3007 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3007 :=
  ⟨6011, 2, by norm_num, by norm_num, by norm_num, by rw [sig_2]⟩
private theorem exists_3008 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3008 :=
  ⟨5953, 32, by norm_num, by norm_num, by norm_num, by rw [sig_32]⟩
private theorem exists_3009 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3009 :=
  ⟨6011, 4, by norm_num, by norm_num, by norm_num, by rw [sig_4]⟩
private theorem exists_3010 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3010 :=
  ⟨6007, 9, by norm_num, by norm_num, by norm_num, by rw [sig_9]⟩
private theorem exists_3011 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3011 :=
  ⟨6007, 8, by norm_num, by norm_num, by norm_num, by rw [sig_8]⟩
private theorem exists_3012 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3012 :=
  ⟨6011, 9, by norm_num, by norm_num, by norm_num, by rw [sig_9]⟩
private theorem exists_3013 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3013 :=
  ⟨6011, 8, by norm_num, by norm_num, by norm_num, by rw [sig_8]⟩
private theorem exists_3014 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3014 :=
  ⟨5857, 98, by norm_num, by norm_num, by norm_num, by rw [sig_98]⟩
private theorem exists_3015 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3015 :=
  ⟨6029, 1, by norm_num, by norm_num, by norm_num, by rw [sig_1]⟩
private theorem exists_3016 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3016 :=
  ⟨6029, 2, by norm_num, by norm_num, by norm_num, by rw [sig_2]⟩
private theorem exists_3017 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3017 :=
  ⟨5839, 72, by norm_num, by norm_num, by norm_num, by rw [sig_72]⟩
private theorem exists_3018 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3018 :=
  ⟨6029, 4, by norm_num, by norm_num, by norm_num, by rw [sig_4]⟩
private theorem exists_3019 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3019 :=
  ⟨6037, 1, by norm_num, by norm_num, by norm_num, by rw [sig_1]⟩
private theorem exists_3020 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3020 :=
  ⟨6037, 2, by norm_num, by norm_num, by norm_num, by rw [sig_2]⟩
private theorem exists_3021 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3021 :=
  ⟨6029, 9, by norm_num, by norm_num, by norm_num, by rw [sig_9]⟩
private theorem exists_3022 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3022 :=
  ⟨6043, 1, by norm_num, by norm_num, by norm_num, by rw [sig_1]⟩
private theorem exists_3023 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3023 :=
  ⟨6043, 2, by norm_num, by norm_num, by norm_num, by rw [sig_2]⟩
private theorem exists_3024 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3024 :=
  ⟨6047, 1, by norm_num, by norm_num, by norm_num, by rw [sig_1]⟩
private theorem exists_3025 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3025 :=
  ⟨6047, 2, by norm_num, by norm_num, by norm_num, by rw [sig_2]⟩
private theorem exists_3026 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3026 :=
  ⟨6037, 8, by norm_num, by norm_num, by norm_num, by rw [sig_8]⟩
private theorem exists_3027 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3027 :=
  ⟨6053, 1, by norm_num, by norm_num, by norm_num, by rw [sig_1]⟩
private theorem exists_3028 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3028 :=
  ⟨6053, 2, by norm_num, by norm_num, by norm_num, by rw [sig_2]⟩
private theorem exists_3029 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3029 :=
  ⟨6043, 8, by norm_num, by norm_num, by norm_num, by rw [sig_8]⟩
private theorem exists_3030 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3030 :=
  ⟨6053, 4, by norm_num, by norm_num, by norm_num, by rw [sig_4]⟩
private theorem exists_3031 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3031 :=
  ⟨6047, 8, by norm_num, by norm_num, by norm_num, by rw [sig_8]⟩
private theorem exists_3032 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3032 :=
  ⟨6007, 49, by norm_num, by norm_num, by norm_num, by rw [sig_49]⟩
private theorem exists_3033 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3033 :=
  ⟨6053, 9, by norm_num, by norm_num, by norm_num, by rw [sig_9]⟩
private theorem exists_3034 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3034 :=
  ⟨6067, 1, by norm_num, by norm_num, by norm_num, by rw [sig_1]⟩
private theorem exists_3035 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3035 :=
  ⟨6067, 2, by norm_num, by norm_num, by norm_num, by rw [sig_2]⟩
private theorem exists_3036 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3036 :=
  ⟨5981, 36, by norm_num, by norm_num, by norm_num, by rw [sig_36]⟩
private theorem exists_3037 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3037 :=
  ⟨6073, 1, by norm_num, by norm_num, by norm_num, by rw [sig_1]⟩
private theorem exists_3038 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3038 :=
  ⟨6073, 2, by norm_num, by norm_num, by norm_num, by rw [sig_2]⟩
private theorem exists_3039 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3039 :=
  ⟨6047, 16, by norm_num, by norm_num, by norm_num, by rw [sig_16]⟩
private theorem exists_3040 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3040 :=
  ⟨6079, 1, by norm_num, by norm_num, by norm_num, by rw [sig_1]⟩
private theorem exists_3041 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3041 :=
  ⟨6079, 2, by norm_num, by norm_num, by norm_num, by rw [sig_2]⟩
private theorem exists_3042 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3042 :=
  ⟨6053, 16, by norm_num, by norm_num, by norm_num, by rw [sig_16]⟩
private theorem exists_3043 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3043 :=
  ⟨6079, 4, by norm_num, by norm_num, by norm_num, by rw [sig_4]⟩
private theorem exists_3044 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3044 :=
  ⟨6073, 8, by norm_num, by norm_num, by norm_num, by rw [sig_8]⟩
private theorem exists_3045 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3045 :=
  ⟨6089, 1, by norm_num, by norm_num, by norm_num, by rw [sig_1]⟩
private theorem exists_3046 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3046 :=
  ⟨6091, 1, by norm_num, by norm_num, by norm_num, by rw [sig_1]⟩
private theorem exists_3047 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3047 :=
  ⟨6091, 2, by norm_num, by norm_num, by norm_num, by rw [sig_2]⟩
private theorem exists_3048 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3048 :=
  ⟨6089, 4, by norm_num, by norm_num, by norm_num, by rw [sig_4]⟩
private theorem exists_3049 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3049 :=
  ⟨6091, 4, by norm_num, by norm_num, by norm_num, by rw [sig_4]⟩
private theorem exists_3050 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3050 :=
  ⟨6037, 32, by norm_num, by norm_num, by norm_num, by rw [sig_32]⟩
private theorem exists_3051 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3051 :=
  ⟨6101, 1, by norm_num, by norm_num, by norm_num, by rw [sig_1]⟩
private theorem exists_3052 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3052 :=
  ⟨6101, 2, by norm_num, by norm_num, by norm_num, by rw [sig_2]⟩
private theorem exists_3053 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3053 :=
  ⟨6091, 8, by norm_num, by norm_num, by norm_num, by rw [sig_8]⟩
private theorem exists_3054 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3054 :=
  ⟨6101, 4, by norm_num, by norm_num, by norm_num, by rw [sig_4]⟩
private theorem exists_3055 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3055 :=
  ⟨6079, 16, by norm_num, by norm_num, by norm_num, by rw [sig_16]⟩
private theorem exists_3056 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3056 :=
  ⟨6073, 18, by norm_num, by norm_num, by norm_num, by rw [sig_18]⟩
private theorem exists_3057 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3057 :=
  ⟨6113, 1, by norm_num, by norm_num, by norm_num, by rw [sig_1]⟩
private theorem exists_3058 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3058 :=
  ⟨6113, 2, by norm_num, by norm_num, by norm_num, by rw [sig_2]⟩
private theorem exists_3059 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3059 :=
  ⟨6079, 18, by norm_num, by norm_num, by norm_num, by rw [sig_18]⟩
private theorem exists_3060 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3060 :=
  ⟨6113, 4, by norm_num, by norm_num, by norm_num, by rw [sig_4]⟩
private theorem exists_3061 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3061 :=
  ⟨6121, 1, by norm_num, by norm_num, by norm_num, by rw [sig_1]⟩
private theorem exists_3062 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3062 :=
  ⟨6121, 2, by norm_num, by norm_num, by norm_num, by rw [sig_2]⟩
private theorem exists_3063 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3063 :=
  ⟨6113, 9, by norm_num, by norm_num, by norm_num, by rw [sig_9]⟩
private theorem exists_3064 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3064 :=
  ⟨6121, 4, by norm_num, by norm_num, by norm_num, by rw [sig_4]⟩
private theorem exists_3065 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3065 :=
  ⟨6091, 18, by norm_num, by norm_num, by norm_num, by rw [sig_18]⟩
private theorem exists_3066 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3066 :=
  ⟨6131, 1, by norm_num, by norm_num, by norm_num, by rw [sig_1]⟩
private theorem exists_3067 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3067 :=
  ⟨6133, 1, by norm_num, by norm_num, by norm_num, by rw [sig_1]⟩
private theorem exists_3068 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3068 :=
  ⟨6133, 2, by norm_num, by norm_num, by norm_num, by rw [sig_2]⟩
private theorem exists_3069 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3069 :=
  ⟨6131, 4, by norm_num, by norm_num, by norm_num, by rw [sig_4]⟩
private theorem exists_3070 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3070 :=
  ⟨6133, 4, by norm_num, by norm_num, by norm_num, by rw [sig_4]⟩
private theorem exists_3071 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3071 :=
  ⟨6079, 32, by norm_num, by norm_num, by norm_num, by rw [sig_32]⟩
private theorem exists_3072 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3072 :=
  ⟨6143, 1, by norm_num, by norm_num, by norm_num, by rw [sig_1]⟩
private theorem exists_3073 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3073 :=
  ⟨6143, 2, by norm_num, by norm_num, by norm_num, by rw [sig_2]⟩
private theorem exists_3074 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3074 :=
  ⟨6133, 8, by norm_num, by norm_num, by norm_num, by rw [sig_8]⟩
private theorem exists_3075 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3075 :=
  ⟨6143, 4, by norm_num, by norm_num, by norm_num, by rw [sig_4]⟩
private theorem exists_3076 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3076 :=
  ⟨6151, 1, by norm_num, by norm_num, by norm_num, by rw [sig_1]⟩
private theorem exists_3077 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3077 :=
  ⟨6151, 2, by norm_num, by norm_num, by norm_num, by rw [sig_2]⟩
private theorem exists_3078 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3078 :=
  ⟨6143, 9, by norm_num, by norm_num, by norm_num, by rw [sig_9]⟩
private theorem exists_3079 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3079 :=
  ⟨6151, 4, by norm_num, by norm_num, by norm_num, by rw [sig_4]⟩
private theorem exists_3080 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3080 :=
  ⟨6121, 18, by norm_num, by norm_num, by norm_num, by rw [sig_18]⟩
private theorem exists_3081 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3081 :=
  ⟨6131, 16, by norm_num, by norm_num, by norm_num, by rw [sig_16]⟩
private theorem exists_3082 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3082 :=
  ⟨6163, 1, by norm_num, by norm_num, by norm_num, by rw [sig_1]⟩
private theorem exists_3083 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3083 :=
  ⟨6163, 2, by norm_num, by norm_num, by norm_num, by rw [sig_2]⟩
private theorem exists_3084 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3084 :=
  ⟨6047, 81, by norm_num, by norm_num, by norm_num, by rw [sig_81]⟩
private theorem exists_3085 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3085 :=
  ⟨6163, 4, by norm_num, by norm_num, by norm_num, by rw [sig_4]⟩
private theorem exists_3086 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3086 :=
  ⟨6133, 18, by norm_num, by norm_num, by norm_num, by rw [sig_18]⟩
private theorem exists_3087 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3087 :=
  ⟨6173, 1, by norm_num, by norm_num, by norm_num, by rw [sig_1]⟩
private theorem exists_3088 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3088 :=
  ⟨6173, 2, by norm_num, by norm_num, by norm_num, by rw [sig_2]⟩
private theorem exists_3089 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3089 :=
  ⟨6163, 8, by norm_num, by norm_num, by norm_num, by rw [sig_8]⟩
private theorem exists_3090 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3090 :=
  ⟨6173, 4, by norm_num, by norm_num, by norm_num, by rw [sig_4]⟩
private theorem exists_3091 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3091 :=
  ⟨6151, 16, by norm_num, by norm_num, by norm_num, by rw [sig_16]⟩
private theorem exists_3092 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3092 :=
  ⟨6121, 32, by norm_num, by norm_num, by norm_num, by rw [sig_32]⟩
private theorem exists_3093 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3093 :=
  ⟨6173, 9, by norm_num, by norm_num, by norm_num, by rw [sig_9]⟩
private theorem exists_3094 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3094 :=
  ⟨6173, 8, by norm_num, by norm_num, by norm_num, by rw [sig_8]⟩
private theorem exists_3095 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3095 :=
  ⟨6151, 18, by norm_num, by norm_num, by norm_num, by rw [sig_18]⟩
private theorem exists_3096 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3096 :=
  ⟨6101, 36, by norm_num, by norm_num, by norm_num, by rw [sig_36]⟩
private theorem exists_3097 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3097 :=
  ⟨6163, 16, by norm_num, by norm_num, by norm_num, by rw [sig_16]⟩
private theorem exists_3098 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3098 :=
  ⟨6133, 32, by norm_num, by norm_num, by norm_num, by rw [sig_32]⟩
private theorem exists_3099 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3099 :=
  ⟨6197, 1, by norm_num, by norm_num, by norm_num, by rw [sig_1]⟩
private theorem exists_3100 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3100 :=
  ⟨6199, 1, by norm_num, by norm_num, by norm_num, by rw [sig_1]⟩
private theorem exists_3101 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3101 :=
  ⟨6199, 2, by norm_num, by norm_num, by norm_num, by rw [sig_2]⟩
private theorem exists_3102 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3102 :=
  ⟨6203, 1, by norm_num, by norm_num, by norm_num, by rw [sig_1]⟩
private theorem exists_3103 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3103 :=
  ⟨6203, 2, by norm_num, by norm_num, by norm_num, by rw [sig_2]⟩
private theorem exists_3104 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3104 :=
  ⟨6151, 49, by norm_num, by norm_num, by norm_num, by rw [sig_49]⟩
private theorem exists_3105 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3105 :=
  ⟨6203, 4, by norm_num, by norm_num, by norm_num, by rw [sig_4]⟩
private theorem exists_3106 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3106 :=
  ⟨6211, 1, by norm_num, by norm_num, by norm_num, by rw [sig_1]⟩
private theorem exists_3107 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3107 :=
  ⟨6211, 2, by norm_num, by norm_num, by norm_num, by rw [sig_2]⟩
private theorem exists_3108 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3108 :=
  ⟨6203, 9, by norm_num, by norm_num, by norm_num, by rw [sig_9]⟩
private theorem exists_3109 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3109 :=
  ⟨6217, 1, by norm_num, by norm_num, by norm_num, by rw [sig_1]⟩
private theorem exists_3110 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3110 :=
  ⟨6217, 2, by norm_num, by norm_num, by norm_num, by rw [sig_2]⟩
private theorem exists_3111 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3111 :=
  ⟨6221, 1, by norm_num, by norm_num, by norm_num, by rw [sig_1]⟩
private theorem exists_3112 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3112 :=
  ⟨6221, 2, by norm_num, by norm_num, by norm_num, by rw [sig_2]⟩
private theorem exists_3113 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3113 :=
  ⟨6211, 8, by norm_num, by norm_num, by norm_num, by rw [sig_8]⟩
private theorem exists_3114 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3114 :=
  ⟨6221, 4, by norm_num, by norm_num, by norm_num, by rw [sig_4]⟩
private theorem exists_3115 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3115 :=
  ⟨6229, 1, by norm_num, by norm_num, by norm_num, by rw [sig_1]⟩
private theorem exists_3116 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3116 :=
  ⟨6229, 2, by norm_num, by norm_num, by norm_num, by rw [sig_2]⟩
private theorem exists_3117 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3117 :=
  ⟨6221, 9, by norm_num, by norm_num, by norm_num, by rw [sig_9]⟩
private theorem exists_3118 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3118 :=
  ⟨6229, 4, by norm_num, by norm_num, by norm_num, by rw [sig_4]⟩
private theorem exists_3119 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3119 :=
  ⟨6199, 18, by norm_num, by norm_num, by norm_num, by rw [sig_18]⟩
private theorem exists_3120 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3120 :=
  ⟨6113, 64, by norm_num, by norm_num, by norm_num, by rw [sig_64]⟩
private theorem exists_3121 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3121 :=
  ⟨6229, 9, by norm_num, by norm_num, by norm_num, by rw [sig_9]⟩
private theorem exists_3122 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3122 :=
  ⟨6229, 8, by norm_num, by norm_num, by norm_num, by rw [sig_8]⟩
private theorem exists_3123 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3123 :=
  ⟨6029, 100, by norm_num, by norm_num, by norm_num, by rw [sig_100]⟩
private theorem exists_3124 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3124 :=
  ⟨6247, 1, by norm_num, by norm_num, by norm_num, by rw [sig_1]⟩
private theorem exists_3125 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3125 :=
  ⟨6247, 2, by norm_num, by norm_num, by norm_num, by rw [sig_2]⟩
private theorem exists_3126 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3126 :=
  ⟨6221, 16, by norm_num, by norm_num, by norm_num, by rw [sig_16]⟩
private theorem exists_3127 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3127 :=
  ⟨6247, 4, by norm_num, by norm_num, by norm_num, by rw [sig_4]⟩
private theorem exists_3128 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3128 :=
  ⟨6217, 18, by norm_num, by norm_num, by norm_num, by rw [sig_18]⟩
private theorem exists_3129 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3129 :=
  ⟨6257, 1, by norm_num, by norm_num, by norm_num, by rw [sig_1]⟩
private theorem exists_3130 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3130 :=
  ⟨6257, 2, by norm_num, by norm_num, by norm_num, by rw [sig_2]⟩
private theorem exists_3131 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3131 :=
  ⟨6247, 8, by norm_num, by norm_num, by norm_num, by rw [sig_8]⟩
private theorem exists_3132 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3132 :=
  ⟨6263, 1, by norm_num, by norm_num, by norm_num, by rw [sig_1]⟩
private theorem exists_3133 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3133 :=
  ⟨6263, 2, by norm_num, by norm_num, by norm_num, by rw [sig_2]⟩
private theorem exists_3134 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3134 :=
  ⟨6229, 18, by norm_num, by norm_num, by norm_num, by rw [sig_18]⟩
private theorem exists_3135 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3135 :=
  ⟨6269, 1, by norm_num, by norm_num, by norm_num, by rw [sig_1]⟩
private theorem exists_3136 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3136 :=
  ⟨6271, 1, by norm_num, by norm_num, by norm_num, by rw [sig_1]⟩
private theorem exists_3137 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3137 :=
  ⟨6271, 2, by norm_num, by norm_num, by norm_num, by rw [sig_2]⟩
private theorem exists_3138 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3138 :=
  ⟨6269, 4, by norm_num, by norm_num, by norm_num, by rw [sig_4]⟩
private theorem exists_3139 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3139 :=
  ⟨6277, 1, by norm_num, by norm_num, by norm_num, by rw [sig_1]⟩
private theorem exists_3140 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3140 :=
  ⟨6277, 2, by norm_num, by norm_num, by norm_num, by rw [sig_2]⟩
private theorem exists_3141 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3141 :=
  ⟨6269, 9, by norm_num, by norm_num, by norm_num, by rw [sig_9]⟩
private theorem exists_3142 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3142 :=
  ⟨6277, 4, by norm_num, by norm_num, by norm_num, by rw [sig_4]⟩
private theorem exists_3143 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3143 :=
  ⟨6271, 8, by norm_num, by norm_num, by norm_num, by rw [sig_8]⟩
private theorem exists_3144 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3144 :=
  ⟨6287, 1, by norm_num, by norm_num, by norm_num, by rw [sig_1]⟩
private theorem exists_3145 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3145 :=
  ⟨6287, 2, by norm_num, by norm_num, by norm_num, by rw [sig_2]⟩
private theorem exists_3146 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3146 :=
  ⟨6277, 8, by norm_num, by norm_num, by norm_num, by rw [sig_8]⟩
private theorem exists_3147 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3147 :=
  ⟨6287, 4, by norm_num, by norm_num, by norm_num, by rw [sig_4]⟩
private theorem exists_3148 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3148 :=
  ⟨6257, 18, by norm_num, by norm_num, by norm_num, by rw [sig_18]⟩
private theorem exists_3149 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3149 :=
  ⟨6043, 128, by norm_num, by norm_num, by norm_num, by rw [sig_128]⟩
private theorem exists_3150 : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * 3150 :=
  ⟨6299, 1, by norm_num, by norm_num, by norm_num, by rw [sig_1]⟩
private theorem exists_block_3001_3020 (n : ℕ) (hlo : 3001 ≤ n) (hhi : n ≤ 3020) :
    ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * n := by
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
    ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * n := by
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
    ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * n := by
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
    ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * n := by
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
    ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * n := by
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
    ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * n := by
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
    ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * n := by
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
    ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * n := by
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
    ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * n := by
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
  ∀ n : ℕ, 3000 < n → n ≤ 3150 → ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * n

def H2 : Prop :=
  ∀ n : ℕ, 3150 < n → ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * n

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a233793_R1.H2 := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 3150 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a233793_R1_H2_R1
