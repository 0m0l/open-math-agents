import OMAReductions.R_oeis_a204065_R1
import Mathlib

/-
  Every n with 3000 < n ≤ 3150 has k < sqrt(n)*log(n) with n+k and n+k^2 prime, using sqrt(n)*log(n) > 270.
  The leftover is every n > 3150.
-/

namespace OMA.R_oeis_a204065_R1_H2_R1

private lemma bound_270 (n : ℕ) (hn : 3000 < n) : (270 : ℝ) < Real.sqrt (n : ℝ) * Real.log (n : ℝ) := by
  have hnR : (3000 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsq : (54 : ℝ) < Real.sqrt (n : ℝ) := by
    rw [Real.lt_sqrt (by norm_num)]; linarith
  have hexp : Real.exp 5 < (n : ℝ) := by
    have h1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h5 : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h5]
    have : Real.exp 1 ^ 5 < (3 : ℝ) ^ 5 := pow_lt_pow_left₀ h1 (by positivity) (by norm_num)
    linarith [show (3 : ℝ) ^ 5 = 243 by norm_num]
  have hlog : (5 : ℝ) < Real.log (n : ℝ) := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]; exact hexp
  nlinarith

private theorem exists_3001 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3001 * Real.log 3001 ∧ (3001 + k).Prime ∧ (3001 + k ^ 2).Prime := by
  refine ⟨36, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3001 : ℝ) * Real.log (3001 : ℝ) := bound_270 3001 (by norm_num)
  push_cast; linarith
private theorem exists_3002 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3002 * Real.log 3002 ∧ (3002 + k).Prime ∧ (3002 + k ^ 2).Prime := by
  refine ⟨9, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3002 : ℝ) * Real.log (3002 : ℝ) := bound_270 3002 (by norm_num)
  push_cast; linarith
private theorem exists_3003 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3003 * Real.log 3003 ∧ (3003 + k).Prime ∧ (3003 + k ^ 2).Prime := by
  refine ⟨8, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3003 : ℝ) * Real.log (3003 : ℝ) := bound_270 3003 (by norm_num)
  push_cast; linarith
private theorem exists_3004 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3004 * Real.log 3004 ∧ (3004 + k).Prime ∧ (3004 + k ^ 2).Prime := by
  refine ⟨15, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3004 : ℝ) * Real.log (3004 : ℝ) := bound_270 3004 (by norm_num)
  push_cast; linarith
private theorem exists_3005 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3005 * Real.log 3005 ∧ (3005 + k).Prime ∧ (3005 + k ^ 2).Prime := by
  refine ⟨6, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3005 : ℝ) * Real.log (3005 : ℝ) := bound_270 3005 (by norm_num)
  push_cast; linarith
private theorem exists_3006 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3006 * Real.log 3006 ∧ (3006 + k).Prime ∧ (3006 + k ^ 2).Prime := by
  refine ⟨31, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3006 : ℝ) * Real.log (3006 : ℝ) := bound_270 3006 (by norm_num)
  push_cast; linarith
private theorem exists_3007 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3007 * Real.log 3007 ∧ (3007 + k).Prime ∧ (3007 + k ^ 2).Prime := by
  refine ⟨4, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3007 : ℝ) * Real.log (3007 : ℝ) := bound_270 3007 (by norm_num)
  push_cast; linarith
private theorem exists_3008 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3008 * Real.log 3008 ∧ (3008 + k).Prime ∧ (3008 + k ^ 2).Prime := by
  refine ⟨111, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3008 : ℝ) * Real.log (3008 : ℝ) := bound_270 3008 (by norm_num)
  push_cast; linarith
private theorem exists_3009 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3009 * Real.log 3009 ∧ (3009 + k).Prime ∧ (3009 + k ^ 2).Prime := by
  refine ⟨10, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3009 : ℝ) * Real.log (3009 : ℝ) := bound_270 3009 (by norm_num)
  push_cast; linarith
private theorem exists_3010 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3010 * Real.log 3010 ∧ (3010 + k).Prime ∧ (3010 + k ^ 2).Prime := by
  refine ⟨1, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3010 : ℝ) * Real.log (3010 : ℝ) := bound_270 3010 (by norm_num)
  push_cast; linarith
private theorem exists_3011 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3011 * Real.log 3011 ∧ (3011 + k).Prime ∧ (3011 + k ^ 2).Prime := by
  refine ⟨30, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3011 : ℝ) * Real.log (3011 : ℝ) := bound_270 3011 (by norm_num)
  push_cast; linarith
private theorem exists_3012 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3012 * Real.log 3012 ∧ (3012 + k).Prime ∧ (3012 + k ^ 2).Prime := by
  refine ⟨7, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3012 : ℝ) * Real.log (3012 : ℝ) := bound_270 3012 (by norm_num)
  push_cast; linarith
private theorem exists_3013 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3013 * Real.log 3013 ∧ (3013 + k).Prime ∧ (3013 + k ^ 2).Prime := by
  refine ⟨6, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3013 : ℝ) * Real.log (3013 : ℝ) := bound_270 3013 (by norm_num)
  push_cast; linarith
private theorem exists_3014 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3014 * Real.log 3014 ∧ (3014 + k).Prime ∧ (3014 + k ^ 2).Prime := by
  refine ⟨123, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3014 : ℝ) * Real.log (3014 : ℝ) := bound_270 3014 (by norm_num)
  push_cast; linarith
private theorem exists_3015 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3015 * Real.log 3015 ∧ (3015 + k).Prime ∧ (3015 + k ^ 2).Prime := by
  refine ⟨8, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3015 : ℝ) * Real.log (3015 : ℝ) := bound_270 3015 (by norm_num)
  push_cast; linarith
private theorem exists_3016 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3016 * Real.log 3016 ∧ (3016 + k).Prime ∧ (3016 + k ^ 2).Prime := by
  refine ⟨21, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3016 : ℝ) * Real.log (3016 : ℝ) := bound_270 3016 (by norm_num)
  push_cast; linarith
private theorem exists_3017 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3017 * Real.log 3017 ∧ (3017 + k).Prime ∧ (3017 + k ^ 2).Prime := by
  refine ⟨24, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3017 : ℝ) * Real.log (3017 : ℝ) := bound_270 3017 (by norm_num)
  push_cast; linarith
private theorem exists_3018 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3018 * Real.log 3018 ∧ (3018 + k).Prime ∧ (3018 + k ^ 2).Prime := by
  refine ⟨1, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3018 : ℝ) * Real.log (3018 : ℝ) := bound_270 3018 (by norm_num)
  push_cast; linarith
private theorem exists_3019 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3019 * Real.log 3019 ∧ (3019 + k).Prime ∧ (3019 + k ^ 2).Prime := by
  refine ⟨18, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3019 : ℝ) * Real.log (3019 : ℝ) := bound_270 3019 (by norm_num)
  push_cast; linarith
private theorem exists_3020 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3020 * Real.log 3020 ∧ (3020 + k).Prime ∧ (3020 + k ^ 2).Prime := by
  refine ⟨21, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3020 : ℝ) * Real.log (3020 : ℝ) := bound_270 3020 (by norm_num)
  push_cast; linarith
private theorem exists_3021 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3021 * Real.log 3021 ∧ (3021 + k).Prime ∧ (3021 + k ^ 2).Prime := by
  refine ⟨40, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3021 : ℝ) * Real.log (3021 : ℝ) := bound_270 3021 (by norm_num)
  push_cast; linarith
private theorem exists_3022 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3022 * Real.log 3022 ∧ (3022 + k).Prime ∧ (3022 + k ^ 2).Prime := by
  refine ⟨1, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3022 : ℝ) * Real.log (3022 : ℝ) := bound_270 3022 (by norm_num)
  push_cast; linarith
private theorem exists_3023 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3023 * Real.log 3023 ∧ (3023 + k).Prime ∧ (3023 + k ^ 2).Prime := by
  refine ⟨18, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3023 : ℝ) * Real.log (3023 : ℝ) := bound_270 3023 (by norm_num)
  push_cast; linarith
private theorem exists_3024 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3024 * Real.log 3024 ∧ (3024 + k).Prime ∧ (3024 + k ^ 2).Prime := by
  refine ⟨17, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3024 : ℝ) * Real.log (3024 : ℝ) := bound_270 3024 (by norm_num)
  push_cast; linarith
private theorem exists_3025 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3025 * Real.log 3025 ∧ (3025 + k).Prime ∧ (3025 + k ^ 2).Prime := by
  refine ⟨12, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3025 : ℝ) * Real.log (3025 : ℝ) := bound_270 3025 (by norm_num)
  push_cast; linarith
private theorem exists_3026 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3026 * Real.log 3026 ∧ (3026 + k).Prime ∧ (3026 + k ^ 2).Prime := by
  refine ⟨15, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3026 : ℝ) * Real.log (3026 : ℝ) := bound_270 3026 (by norm_num)
  push_cast; linarith
private theorem exists_3027 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3027 * Real.log 3027 ∧ (3027 + k).Prime ∧ (3027 + k ^ 2).Prime := by
  refine ⟨22, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3027 : ℝ) * Real.log (3027 : ℝ) := bound_270 3027 (by norm_num)
  push_cast; linarith
private theorem exists_3028 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3028 * Real.log 3028 ∧ (3028 + k).Prime ∧ (3028 + k ^ 2).Prime := by
  refine ⟨9, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3028 : ℝ) * Real.log (3028 : ℝ) := bound_270 3028 (by norm_num)
  push_cast; linarith
private theorem exists_3029 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3029 * Real.log 3029 ∧ (3029 + k).Prime ∧ (3029 + k ^ 2).Prime := by
  refine ⟨138, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3029 : ℝ) * Real.log (3029 : ℝ) := bound_270 3029 (by norm_num)
  push_cast; linarith
private theorem exists_3030 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3030 * Real.log 3030 ∧ (3030 + k).Prime ∧ (3030 + k ^ 2).Prime := by
  refine ⟨7, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3030 : ℝ) * Real.log (3030 : ℝ) := bound_270 3030 (by norm_num)
  push_cast; linarith
private theorem exists_3031 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3031 * Real.log 3031 ∧ (3031 + k).Prime ∧ (3031 + k ^ 2).Prime := by
  refine ⟨6, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3031 : ℝ) * Real.log (3031 : ℝ) := bound_270 3031 (by norm_num)
  push_cast; linarith
private theorem exists_3032 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3032 * Real.log 3032 ∧ (3032 + k).Prime ∧ (3032 + k ^ 2).Prime := by
  refine ⟨87, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3032 : ℝ) * Real.log (3032 : ℝ) := bound_270 3032 (by norm_num)
  push_cast; linarith
private theorem exists_3033 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3033 * Real.log 3033 ∧ (3033 + k).Prime ∧ (3033 + k ^ 2).Prime := by
  refine ⟨4, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3033 : ℝ) * Real.log (3033 : ℝ) := bound_270 3033 (by norm_num)
  push_cast; linarith
private theorem exists_3034 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3034 * Real.log 3034 ∧ (3034 + k).Prime ∧ (3034 + k ^ 2).Prime := by
  refine ⟨7, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3034 : ℝ) * Real.log (3034 : ℝ) := bound_270 3034 (by norm_num)
  push_cast; linarith
private theorem exists_3035 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3035 * Real.log 3035 ∧ (3035 + k).Prime ∧ (3035 + k ^ 2).Prime := by
  refine ⟨84, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3035 : ℝ) * Real.log (3035 : ℝ) := bound_270 3035 (by norm_num)
  push_cast; linarith
private theorem exists_3036 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3036 * Real.log 3036 ∧ (3036 + k).Prime ∧ (3036 + k ^ 2).Prime := by
  refine ⟨1, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3036 : ℝ) * Real.log (3036 : ℝ) := bound_270 3036 (by norm_num)
  push_cast; linarith
private theorem exists_3037 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3037 * Real.log 3037 ∧ (3037 + k).Prime ∧ (3037 + k ^ 2).Prime := by
  refine ⟨12, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3037 : ℝ) * Real.log (3037 : ℝ) := bound_270 3037 (by norm_num)
  push_cast; linarith
private theorem exists_3038 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3038 * Real.log 3038 ∧ (3038 + k).Prime ∧ (3038 + k ^ 2).Prime := by
  refine ⟨51, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3038 : ℝ) * Real.log (3038 : ℝ) := bound_270 3038 (by norm_num)
  push_cast; linarith
private theorem exists_3039 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3039 * Real.log 3039 ∧ (3039 + k).Prime ∧ (3039 + k ^ 2).Prime := by
  refine ⟨28, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3039 : ℝ) * Real.log (3039 : ℝ) := bound_270 3039 (by norm_num)
  push_cast; linarith
private theorem exists_3040 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3040 * Real.log 3040 ∧ (3040 + k).Prime ∧ (3040 + k ^ 2).Prime := by
  refine ⟨1, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3040 : ℝ) * Real.log (3040 : ℝ) := bound_270 3040 (by norm_num)
  push_cast; linarith
private theorem exists_3041 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3041 * Real.log 3041 ∧ (3041 + k).Prime ∧ (3041 + k ^ 2).Prime := by
  refine ⟨126, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3041 : ℝ) * Real.log (3041 : ℝ) := bound_270 3041 (by norm_num)
  push_cast; linarith
private theorem exists_3042 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3042 * Real.log 3042 ∧ (3042 + k).Prime ∧ (3042 + k ^ 2).Prime := by
  refine ⟨41, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3042 : ℝ) * Real.log (3042 : ℝ) := bound_270 3042 (by norm_num)
  push_cast; linarith
private theorem exists_3043 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3043 * Real.log 3043 ∧ (3043 + k).Prime ∧ (3043 + k ^ 2).Prime := by
  refine ⟨6, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3043 : ℝ) * Real.log (3043 : ℝ) := bound_270 3043 (by norm_num)
  push_cast; linarith
private theorem exists_3044 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3044 * Real.log 3044 ∧ (3044 + k).Prime ∧ (3044 + k ^ 2).Prime := by
  refine ⟨75, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3044 : ℝ) * Real.log (3044 : ℝ) := bound_270 3044 (by norm_num)
  push_cast; linarith
private theorem exists_3045 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3045 * Real.log 3045 ∧ (3045 + k).Prime ∧ (3045 + k ^ 2).Prime := by
  refine ⟨4, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3045 : ℝ) * Real.log (3045 : ℝ) := bound_270 3045 (by norm_num)
  push_cast; linarith
private theorem exists_3046 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3046 * Real.log 3046 ∧ (3046 + k).Prime ∧ (3046 + k ^ 2).Prime := by
  refine ⟨15, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3046 : ℝ) * Real.log (3046 : ℝ) := bound_270 3046 (by norm_num)
  push_cast; linarith
private theorem exists_3047 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3047 * Real.log 3047 ∧ (3047 + k).Prime ∧ (3047 + k ^ 2).Prime := by
  refine ⟨72, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3047 : ℝ) * Real.log (3047 : ℝ) := bound_270 3047 (by norm_num)
  push_cast; linarith
private theorem exists_3048 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3048 * Real.log 3048 ∧ (3048 + k).Prime ∧ (3048 + k ^ 2).Prime := by
  refine ⟨1, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3048 : ℝ) * Real.log (3048 : ℝ) := bound_270 3048 (by norm_num)
  push_cast; linarith
private theorem exists_3049 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3049 * Real.log 3049 ∧ (3049 + k).Prime ∧ (3049 + k ^ 2).Prime := by
  refine ⟨18, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3049 : ℝ) * Real.log (3049 : ℝ) := bound_270 3049 (by norm_num)
  push_cast; linarith
private theorem exists_3050 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3050 * Real.log 3050 ∧ (3050 + k).Prime ∧ (3050 + k ^ 2).Prime := by
  refine ⟨33, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3050 : ℝ) * Real.log (3050 : ℝ) := bound_270 3050 (by norm_num)
  push_cast; linarith
private theorem exists_3051 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3051 * Real.log 3051 ∧ (3051 + k).Prime ∧ (3051 + k ^ 2).Prime := by
  refine ⟨16, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3051 : ℝ) * Real.log (3051 : ℝ) := bound_270 3051 (by norm_num)
  push_cast; linarith
private theorem exists_3052 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3052 * Real.log 3052 ∧ (3052 + k).Prime ∧ (3052 + k ^ 2).Prime := by
  refine ⟨31, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3052 : ℝ) * Real.log (3052 : ℝ) := bound_270 3052 (by norm_num)
  push_cast; linarith
private theorem exists_3053 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3053 * Real.log 3053 ∧ (3053 + k).Prime ∧ (3053 + k ^ 2).Prime := by
  refine ⟨36, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3053 : ℝ) * Real.log (3053 : ℝ) := bound_270 3053 (by norm_num)
  push_cast; linarith
private theorem exists_3054 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3054 * Real.log 3054 ∧ (3054 + k).Prime ∧ (3054 + k ^ 2).Prime := by
  refine ⟨55, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3054 : ℝ) * Real.log (3054 : ℝ) := bound_270 3054 (by norm_num)
  push_cast; linarith
private theorem exists_3055 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3055 * Real.log 3055 ∧ (3055 + k).Prime ∧ (3055 + k ^ 2).Prime := by
  refine ⟨24, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3055 : ℝ) * Real.log (3055 : ℝ) := bound_270 3055 (by norm_num)
  push_cast; linarith
private theorem exists_3056 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3056 * Real.log 3056 ∧ (3056 + k).Prime ∧ (3056 + k ^ 2).Prime := by
  refine ⟨111, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3056 : ℝ) * Real.log (3056 : ℝ) := bound_270 3056 (by norm_num)
  push_cast; linarith
private theorem exists_3057 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3057 * Real.log 3057 ∧ (3057 + k).Prime ∧ (3057 + k ^ 2).Prime := by
  refine ⟨22, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3057 : ℝ) * Real.log (3057 : ℝ) := bound_270 3057 (by norm_num)
  push_cast; linarith
private theorem exists_3058 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3058 * Real.log 3058 ∧ (3058 + k).Prime ∧ (3058 + k ^ 2).Prime := by
  refine ⟨3, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3058 : ℝ) * Real.log (3058 : ℝ) := bound_270 3058 (by norm_num)
  push_cast; linarith
private theorem exists_3059 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3059 * Real.log 3059 ∧ (3059 + k).Prime ∧ (3059 + k ^ 2).Prime := by
  refine ⟨60, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3059 : ℝ) * Real.log (3059 : ℝ) := bound_270 3059 (by norm_num)
  push_cast; linarith
private theorem exists_3060 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3060 * Real.log 3060 ∧ (3060 + k).Prime ∧ (3060 + k ^ 2).Prime := by
  refine ⟨1, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3060 : ℝ) * Real.log (3060 : ℝ) := bound_270 3060 (by norm_num)
  push_cast; linarith
private theorem exists_3061 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3061 * Real.log 3061 ∧ (3061 + k).Prime ∧ (3061 + k ^ 2).Prime := by
  refine ⟨60, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3061 : ℝ) * Real.log (3061 : ℝ) := bound_270 3061 (by norm_num)
  push_cast; linarith
private theorem exists_3062 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3062 * Real.log 3062 ∧ (3062 + k).Prime ∧ (3062 + k ^ 2).Prime := by
  refine ⟨57, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3062 : ℝ) * Real.log (3062 : ℝ) := bound_270 3062 (by norm_num)
  push_cast; linarith
private theorem exists_3063 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3063 * Real.log 3063 ∧ (3063 + k).Prime ∧ (3063 + k ^ 2).Prime := by
  refine ⟨4, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3063 : ℝ) * Real.log (3063 : ℝ) := bound_270 3063 (by norm_num)
  push_cast; linarith
private theorem exists_3064 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3064 * Real.log 3064 ∧ (3064 + k).Prime ∧ (3064 + k ^ 2).Prime := by
  refine ⟨55, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3064 : ℝ) * Real.log (3064 : ℝ) := bound_270 3064 (by norm_num)
  push_cast; linarith
private theorem exists_3065 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3065 * Real.log 3065 ∧ (3065 + k).Prime ∧ (3065 + k ^ 2).Prime := by
  refine ⟨18, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3065 : ℝ) * Real.log (3065 : ℝ) := bound_270 3065 (by norm_num)
  push_cast; linarith
private theorem exists_3066 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3066 * Real.log 3066 ∧ (3066 + k).Prime ∧ (3066 + k ^ 2).Prime := by
  refine ⟨1, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3066 : ℝ) * Real.log (3066 : ℝ) := bound_270 3066 (by norm_num)
  push_cast; linarith
private theorem exists_3067 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3067 * Real.log 3067 ∧ (3067 + k).Prime ∧ (3067 + k ^ 2).Prime := by
  refine ⟨16, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3067 : ℝ) * Real.log (3067 : ℝ) := bound_270 3067 (by norm_num)
  push_cast; linarith
private theorem exists_3068 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3068 * Real.log 3068 ∧ (3068 + k).Prime ∧ (3068 + k ^ 2).Prime := by
  refine ⟨51, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3068 : ℝ) * Real.log (3068 : ℝ) := bound_270 3068 (by norm_num)
  push_cast; linarith
private theorem exists_3069 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3069 * Real.log 3069 ∧ (3069 + k).Prime ∧ (3069 + k ^ 2).Prime := by
  refine ⟨10, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3069 : ℝ) * Real.log (3069 : ℝ) := bound_270 3069 (by norm_num)
  push_cast; linarith
private theorem exists_3070 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3070 * Real.log 3070 ∧ (3070 + k).Prime ∧ (3070 + k ^ 2).Prime := by
  refine ⟨39, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3070 : ℝ) * Real.log (3070 : ℝ) := bound_270 3070 (by norm_num)
  push_cast; linarith
private theorem exists_3071 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3071 * Real.log 3071 ∧ (3071 + k).Prime ∧ (3071 + k ^ 2).Prime := by
  refine ⟨120, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3071 : ℝ) * Real.log (3071 : ℝ) := bound_270 3071 (by norm_num)
  push_cast; linarith
private theorem exists_3072 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3072 * Real.log 3072 ∧ (3072 + k).Prime ∧ (3072 + k ^ 2).Prime := by
  refine ⟨7, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3072 : ℝ) * Real.log (3072 : ℝ) := bound_270 3072 (by norm_num)
  push_cast; linarith
private theorem exists_3073 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3073 * Real.log 3073 ∧ (3073 + k).Prime ∧ (3073 + k ^ 2).Prime := by
  refine ⟨6, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3073 : ℝ) * Real.log (3073 : ℝ) := bound_270 3073 (by norm_num)
  push_cast; linarith
private theorem exists_3074 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3074 * Real.log 3074 ∧ (3074 + k).Prime ∧ (3074 + k ^ 2).Prime := by
  refine ⟨15, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3074 : ℝ) * Real.log (3074 : ℝ) := bound_270 3074 (by norm_num)
  push_cast; linarith
private theorem exists_3075 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3075 * Real.log 3075 ∧ (3075 + k).Prime ∧ (3075 + k ^ 2).Prime := by
  refine ⟨14, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3075 : ℝ) * Real.log (3075 : ℝ) := bound_270 3075 (by norm_num)
  push_cast; linarith
private theorem exists_3076 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3076 * Real.log 3076 ∧ (3076 + k).Prime ∧ (3076 + k ^ 2).Prime := by
  refine ⟨45, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3076 : ℝ) * Real.log (3076 : ℝ) := bound_270 3076 (by norm_num)
  push_cast; linarith
private theorem exists_3077 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3077 * Real.log 3077 ∧ (3077 + k).Prime ∧ (3077 + k ^ 2).Prime := by
  refine ⟨12, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3077 : ℝ) * Real.log (3077 : ℝ) := bound_270 3077 (by norm_num)
  push_cast; linarith
private theorem exists_3078 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3078 * Real.log 3078 ∧ (3078 + k).Prime ∧ (3078 + k ^ 2).Prime := by
  refine ⟨1, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3078 : ℝ) * Real.log (3078 : ℝ) := bound_270 3078 (by norm_num)
  push_cast; linarith
private theorem exists_3079 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3079 * Real.log 3079 ∧ (3079 + k).Prime ∧ (3079 + k ^ 2).Prime := by
  refine ⟨40, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3079 : ℝ) * Real.log (3079 : ℝ) := bound_270 3079 (by norm_num)
  push_cast; linarith
private theorem exists_3080 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3080 * Real.log 3080 ∧ (3080 + k).Prime ∧ (3080 + k ^ 2).Prime := by
  refine ⟨3, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3080 : ℝ) * Real.log (3080 : ℝ) := bound_270 3080 (by norm_num)
  push_cast; linarith
private theorem exists_3081 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3081 * Real.log 3081 ∧ (3081 + k).Prime ∧ (3081 + k ^ 2).Prime := by
  refine ⟨56, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3081 : ℝ) * Real.log (3081 : ℝ) := bound_270 3081 (by norm_num)
  push_cast; linarith
private theorem exists_3082 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3082 * Real.log 3082 ∧ (3082 + k).Prime ∧ (3082 + k ^ 2).Prime := by
  refine ⟨1, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3082 : ℝ) * Real.log (3082 : ℝ) := bound_270 3082 (by norm_num)
  push_cast; linarith
private theorem exists_3083 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3083 * Real.log 3083 ∧ (3083 + k).Prime ∧ (3083 + k ^ 2).Prime := by
  refine ⟨6, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3083 : ℝ) * Real.log (3083 : ℝ) := bound_270 3083 (by norm_num)
  push_cast; linarith
private theorem exists_3084 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3084 * Real.log 3084 ∧ (3084 + k).Prime ∧ (3084 + k ^ 2).Prime := by
  refine ⟨5, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3084 : ℝ) * Real.log (3084 : ℝ) := bound_270 3084 (by norm_num)
  push_cast; linarith
private theorem exists_3085 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3085 * Real.log 3085 ∧ (3085 + k).Prime ∧ (3085 + k ^ 2).Prime := by
  refine ⟨34, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3085 : ℝ) * Real.log (3085 : ℝ) := bound_270 3085 (by norm_num)
  push_cast; linarith
private theorem exists_3086 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3086 * Real.log 3086 ∧ (3086 + k).Prime ∧ (3086 + k ^ 2).Prime := by
  refine ⟨171, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3086 : ℝ) * Real.log (3086 : ℝ) := bound_270 3086 (by norm_num)
  push_cast; linarith
private theorem exists_3087 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3087 * Real.log 3087 ∧ (3087 + k).Prime ∧ (3087 + k ^ 2).Prime := by
  refine ⟨22, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3087 : ℝ) * Real.log (3087 : ℝ) := bound_270 3087 (by norm_num)
  push_cast; linarith
private theorem exists_3088 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3088 * Real.log 3088 ∧ (3088 + k).Prime ∧ (3088 + k ^ 2).Prime := by
  refine ⟨1, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3088 : ℝ) * Real.log (3088 : ℝ) := bound_270 3088 (by norm_num)
  push_cast; linarith
private theorem exists_3089 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3089 * Real.log 3089 ∧ (3089 + k).Prime ∧ (3089 + k ^ 2).Prime := by
  refine ⟨30, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3089 : ℝ) * Real.log (3089 : ℝ) := bound_270 3089 (by norm_num)
  push_cast; linarith
private theorem exists_3090 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3090 * Real.log 3090 ∧ (3090 + k).Prime ∧ (3090 + k ^ 2).Prime := by
  refine ⟨29, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3090 : ℝ) * Real.log (3090 : ℝ) := bound_270 3090 (by norm_num)
  push_cast; linarith
private theorem exists_3091 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3091 * Real.log 3091 ∧ (3091 + k).Prime ∧ (3091 + k ^ 2).Prime := by
  refine ⟨76, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3091 : ℝ) * Real.log (3091 : ℝ) := bound_270 3091 (by norm_num)
  push_cast; linarith
private theorem exists_3092 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3092 * Real.log 3092 ∧ (3092 + k).Prime ∧ (3092 + k ^ 2).Prime := by
  refine ⟨27, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3092 : ℝ) * Real.log (3092 : ℝ) := bound_270 3092 (by norm_num)
  push_cast; linarith
private theorem exists_3093 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3093 * Real.log 3093 ∧ (3093 + k).Prime ∧ (3093 + k ^ 2).Prime := by
  refine ⟨26, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3093 : ℝ) * Real.log (3093 : ℝ) := bound_270 3093 (by norm_num)
  push_cast; linarith
private theorem exists_3094 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3094 * Real.log 3094 ∧ (3094 + k).Prime ∧ (3094 + k ^ 2).Prime := by
  refine ⟨15, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3094 : ℝ) * Real.log (3094 : ℝ) := bound_270 3094 (by norm_num)
  push_cast; linarith
private theorem exists_3095 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3095 * Real.log 3095 ∧ (3095 + k).Prime ∧ (3095 + k ^ 2).Prime := by
  refine ⟨24, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3095 : ℝ) * Real.log (3095 : ℝ) := bound_270 3095 (by norm_num)
  push_cast; linarith
private theorem exists_3096 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3096 * Real.log 3096 ∧ (3096 + k).Prime ∧ (3096 + k ^ 2).Prime := by
  refine ⟨85, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3096 : ℝ) * Real.log (3096 : ℝ) := bound_270 3096 (by norm_num)
  push_cast; linarith
private theorem exists_3097 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3097 * Real.log 3097 ∧ (3097 + k).Prime ∧ (3097 + k ^ 2).Prime := by
  refine ⟨22, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3097 : ℝ) * Real.log (3097 : ℝ) := bound_270 3097 (by norm_num)
  push_cast; linarith
private theorem exists_3098 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3098 * Real.log 3098 ∧ (3098 + k).Prime ∧ (3098 + k ^ 2).Prime := by
  refine ⟨21, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3098 : ℝ) * Real.log (3098 : ℝ) := bound_270 3098 (by norm_num)
  push_cast; linarith
private theorem exists_3099 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3099 * Real.log 3099 ∧ (3099 + k).Prime ∧ (3099 + k ^ 2).Prime := by
  refine ⟨20, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3099 : ℝ) * Real.log (3099 : ℝ) := bound_270 3099 (by norm_num)
  push_cast; linarith
private theorem exists_3100 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3100 * Real.log 3100 ∧ (3100 + k).Prime ∧ (3100 + k ^ 2).Prime := by
  refine ⟨9, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3100 : ℝ) * Real.log (3100 : ℝ) := bound_270 3100 (by norm_num)
  push_cast; linarith
private theorem exists_3101 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3101 * Real.log 3101 ∧ (3101 + k).Prime ∧ (3101 + k ^ 2).Prime := by
  refine ⟨36, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3101 : ℝ) * Real.log (3101 : ℝ) := bound_270 3101 (by norm_num)
  push_cast; linarith
private theorem exists_3102 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3102 * Real.log 3102 ∧ (3102 + k).Prime ∧ (3102 + k ^ 2).Prime := by
  refine ⟨17, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3102 : ℝ) * Real.log (3102 : ℝ) := bound_270 3102 (by norm_num)
  push_cast; linarith
private theorem exists_3103 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3103 * Real.log 3103 ∧ (3103 + k).Prime ∧ (3103 + k ^ 2).Prime := by
  refine ⟨16, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3103 : ℝ) * Real.log (3103 : ℝ) := bound_270 3103 (by norm_num)
  push_cast; linarith
private theorem exists_3104 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3104 * Real.log 3104 ∧ (3104 + k).Prime ∧ (3104 + k ^ 2).Prime := by
  refine ⟨15, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3104 : ℝ) * Real.log (3104 : ℝ) := bound_270 3104 (by norm_num)
  push_cast; linarith
private theorem exists_3105 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3105 * Real.log 3105 ∧ (3105 + k).Prime ∧ (3105 + k ^ 2).Prime := by
  refine ⟨4, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3105 : ℝ) * Real.log (3105 : ℝ) := bound_270 3105 (by norm_num)
  push_cast; linarith
private theorem exists_3106 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3106 * Real.log 3106 ∧ (3106 + k).Prime ∧ (3106 + k ^ 2).Prime := by
  refine ⟨15, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3106 : ℝ) * Real.log (3106 : ℝ) := bound_270 3106 (by norm_num)
  push_cast; linarith
private theorem exists_3107 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3107 * Real.log 3107 ∧ (3107 + k).Prime ∧ (3107 + k ^ 2).Prime := by
  refine ⟨12, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3107 : ℝ) * Real.log (3107 : ℝ) := bound_270 3107 (by norm_num)
  push_cast; linarith
private theorem exists_3108 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3108 * Real.log 3108 ∧ (3108 + k).Prime ∧ (3108 + k ^ 2).Prime := by
  refine ⟨1, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3108 : ℝ) * Real.log (3108 : ℝ) := bound_270 3108 (by norm_num)
  push_cast; linarith
private theorem exists_3109 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3109 * Real.log 3109 ∧ (3109 + k).Prime ∧ (3109 + k ^ 2).Prime := by
  refine ⟨10, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3109 : ℝ) * Real.log (3109 : ℝ) := bound_270 3109 (by norm_num)
  push_cast; linarith
private theorem exists_3110 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3110 * Real.log 3110 ∧ (3110 + k).Prime ∧ (3110 + k ^ 2).Prime := by
  refine ⟨9, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3110 : ℝ) * Real.log (3110 : ℝ) := bound_270 3110 (by norm_num)
  push_cast; linarith
private theorem exists_3111 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3111 * Real.log 3111 ∧ (3111 + k).Prime ∧ (3111 + k ^ 2).Prime := by
  refine ⟨56, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3111 : ℝ) * Real.log (3111 : ℝ) := bound_270 3111 (by norm_num)
  push_cast; linarith
private theorem exists_3112 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3112 * Real.log 3112 ∧ (3112 + k).Prime ∧ (3112 + k ^ 2).Prime := by
  refine ⟨57, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3112 : ℝ) * Real.log (3112 : ℝ) := bound_270 3112 (by norm_num)
  push_cast; linarith
private theorem exists_3113 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3113 * Real.log 3113 ∧ (3113 + k).Prime ∧ (3113 + k ^ 2).Prime := by
  refine ⟨54, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3113 : ℝ) * Real.log (3113 : ℝ) := bound_270 3113 (by norm_num)
  push_cast; linarith
private theorem exists_3114 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3114 * Real.log 3114 ∧ (3114 + k).Prime ∧ (3114 + k ^ 2).Prime := by
  refine ⟨7, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3114 : ℝ) * Real.log (3114 : ℝ) := bound_270 3114 (by norm_num)
  push_cast; linarith
private theorem exists_3115 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3115 * Real.log 3115 ∧ (3115 + k).Prime ∧ (3115 + k ^ 2).Prime := by
  refine ⟨48, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3115 : ℝ) * Real.log (3115 : ℝ) := bound_270 3115 (by norm_num)
  push_cast; linarith
private theorem exists_3116 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3116 * Real.log 3116 ∧ (3116 + k).Prime ∧ (3116 + k ^ 2).Prime := by
  refine ⟨21, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3116 : ℝ) * Real.log (3116 : ℝ) := bound_270 3116 (by norm_num)
  push_cast; linarith
private theorem exists_3117 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3117 * Real.log 3117 ∧ (3117 + k).Prime ∧ (3117 + k ^ 2).Prime := by
  refine ⟨2, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3117 : ℝ) * Real.log (3117 : ℝ) := bound_270 3117 (by norm_num)
  push_cast; linarith
private theorem exists_3118 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3118 * Real.log 3118 ∧ (3118 + k).Prime ∧ (3118 + k ^ 2).Prime := by
  refine ⟨1, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3118 : ℝ) * Real.log (3118 : ℝ) := bound_270 3118 (by norm_num)
  push_cast; linarith
private theorem exists_3119 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3119 * Real.log 3119 ∧ (3119 + k).Prime ∧ (3119 + k ^ 2).Prime := by
  refine ⟨102, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3119 : ℝ) * Real.log (3119 : ℝ) := bound_270 3119 (by norm_num)
  push_cast; linarith
private theorem exists_3120 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3120 * Real.log 3120 ∧ (3120 + k).Prime ∧ (3120 + k ^ 2).Prime := by
  refine ⟨1, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3120 : ℝ) * Real.log (3120 : ℝ) := bound_270 3120 (by norm_num)
  push_cast; linarith
private theorem exists_3121 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3121 * Real.log 3121 ∧ (3121 + k).Prime ∧ (3121 + k ^ 2).Prime := by
  refine ⟨46, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3121 : ℝ) * Real.log (3121 : ℝ) := bound_270 3121 (by norm_num)
  push_cast; linarith
private theorem exists_3122 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3122 * Real.log 3122 ∧ (3122 + k).Prime ∧ (3122 + k ^ 2).Prime := by
  refine ⟨15, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3122 : ℝ) * Real.log (3122 : ℝ) := bound_270 3122 (by norm_num)
  push_cast; linarith
private theorem exists_3123 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3123 * Real.log 3123 ∧ (3123 + k).Prime ∧ (3123 + k ^ 2).Prime := by
  refine ⟨14, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3123 : ℝ) * Real.log (3123 : ℝ) := bound_270 3123 (by norm_num)
  push_cast; linarith
private theorem exists_3124 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3124 * Real.log 3124 ∧ (3124 + k).Prime ∧ (3124 + k ^ 2).Prime := by
  refine ⟨43, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3124 : ℝ) * Real.log (3124 : ℝ) := bound_270 3124 (by norm_num)
  push_cast; linarith
private theorem exists_3125 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3125 * Real.log 3125 ∧ (3125 + k).Prime ∧ (3125 + k ^ 2).Prime := by
  refine ⟨42, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3125 : ℝ) * Real.log (3125 : ℝ) := bound_270 3125 (by norm_num)
  push_cast; linarith
private theorem exists_3126 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3126 * Real.log 3126 ∧ (3126 + k).Prime ∧ (3126 + k ^ 2).Prime := by
  refine ⟨55, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3126 : ℝ) * Real.log (3126 : ℝ) := bound_270 3126 (by norm_num)
  push_cast; linarith
private theorem exists_3127 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3127 * Real.log 3127 ∧ (3127 + k).Prime ∧ (3127 + k ^ 2).Prime := by
  refine ⟨36, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3127 : ℝ) * Real.log (3127 : ℝ) := bound_270 3127 (by norm_num)
  push_cast; linarith
private theorem exists_3128 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3128 * Real.log 3128 ∧ (3128 + k).Prime ∧ (3128 + k ^ 2).Prime := by
  refine ⟨9, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3128 : ℝ) * Real.log (3128 : ℝ) := bound_270 3128 (by norm_num)
  push_cast; linarith
private theorem exists_3129 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3129 * Real.log 3129 ∧ (3129 + k).Prime ∧ (3129 + k ^ 2).Prime := by
  refine ⟨40, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3129 : ℝ) * Real.log (3129 : ℝ) := bound_270 3129 (by norm_num)
  push_cast; linarith
private theorem exists_3130 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3130 * Real.log 3130 ∧ (3130 + k).Prime ∧ (3130 + k ^ 2).Prime := by
  refine ⟨33, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3130 : ℝ) * Real.log (3130 : ℝ) := bound_270 3130 (by norm_num)
  push_cast; linarith
private theorem exists_3131 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3131 * Real.log 3131 ∧ (3131 + k).Prime ∧ (3131 + k ^ 2).Prime := by
  refine ⟨6, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3131 : ℝ) * Real.log (3131 : ℝ) := bound_270 3131 (by norm_num)
  push_cast; linarith
private theorem exists_3132 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3132 * Real.log 3132 ∧ (3132 + k).Prime ∧ (3132 + k ^ 2).Prime := by
  refine ⟨31, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3132 : ℝ) * Real.log (3132 : ℝ) := bound_270 3132 (by norm_num)
  push_cast; linarith
private theorem exists_3133 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3133 * Real.log 3133 ∧ (3133 + k).Prime ∧ (3133 + k ^ 2).Prime := by
  refine ⟨34, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3133 : ℝ) * Real.log (3133 : ℝ) := bound_270 3133 (by norm_num)
  push_cast; linarith
private theorem exists_3134 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3134 * Real.log 3134 ∧ (3134 + k).Prime ∧ (3134 + k ^ 2).Prime := by
  refine ⟨117, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3134 : ℝ) * Real.log (3134 : ℝ) := bound_270 3134 (by norm_num)
  push_cast; linarith
private theorem exists_3135 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3135 * Real.log 3135 ∧ (3135 + k).Prime ∧ (3135 + k ^ 2).Prime := by
  refine ⟨28, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3135 : ℝ) * Real.log (3135 : ℝ) := bound_270 3135 (by norm_num)
  push_cast; linarith
private theorem exists_3136 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3136 * Real.log 3136 ∧ (3136 + k).Prime ∧ (3136 + k ^ 2).Prime := by
  refine ⟨1, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3136 : ℝ) * Real.log (3136 : ℝ) := bound_270 3136 (by norm_num)
  push_cast; linarith
private theorem exists_3137 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3137 * Real.log 3137 ∧ (3137 + k).Prime ∧ (3137 + k ^ 2).Prime := by
  refine ⟨54, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3137 : ℝ) * Real.log (3137 : ℝ) := bound_270 3137 (by norm_num)
  push_cast; linarith
private theorem exists_3138 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3138 * Real.log 3138 ∧ (3138 + k).Prime ∧ (3138 + k ^ 2).Prime := by
  refine ⟨31, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3138 : ℝ) * Real.log (3138 : ℝ) := bound_270 3138 (by norm_num)
  push_cast; linarith
private theorem exists_3139 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3139 * Real.log 3139 ∧ (3139 + k).Prime ∧ (3139 + k ^ 2).Prime := by
  refine ⟨28, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3139 : ℝ) * Real.log (3139 : ℝ) := bound_270 3139 (by norm_num)
  push_cast; linarith
private theorem exists_3140 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3140 * Real.log 3140 ∧ (3140 + k).Prime ∧ (3140 + k ^ 2).Prime := by
  refine ⟨51, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3140 : ℝ) * Real.log (3140 : ℝ) := bound_270 3140 (by norm_num)
  push_cast; linarith
private theorem exists_3141 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3141 * Real.log 3141 ∧ (3141 + k).Prime ∧ (3141 + k ^ 2).Prime := by
  refine ⟨50, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3141 : ℝ) * Real.log (3141 : ℝ) := bound_270 3141 (by norm_num)
  push_cast; linarith
private theorem exists_3142 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3142 * Real.log 3142 ∧ (3142 + k).Prime ∧ (3142 + k ^ 2).Prime := by
  refine ⟨21, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3142 : ℝ) * Real.log (3142 : ℝ) := bound_270 3142 (by norm_num)
  push_cast; linarith
private theorem exists_3143 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3143 * Real.log 3143 ∧ (3143 + k).Prime ∧ (3143 + k ^ 2).Prime := by
  refine ⟨24, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3143 : ℝ) * Real.log (3143 : ℝ) := bound_270 3143 (by norm_num)
  push_cast; linarith
private theorem exists_3144 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3144 * Real.log 3144 ∧ (3144 + k).Prime ∧ (3144 + k ^ 2).Prime := by
  refine ⟨23, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3144 : ℝ) * Real.log (3144 : ℝ) := bound_270 3144 (by norm_num)
  push_cast; linarith
private theorem exists_3145 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3145 * Real.log 3145 ∧ (3145 + k).Prime ∧ (3145 + k ^ 2).Prime := by
  refine ⟨18, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3145 : ℝ) * Real.log (3145 : ℝ) := bound_270 3145 (by norm_num)
  push_cast; linarith
private theorem exists_3146 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3146 * Real.log 3146 ∧ (3146 + k).Prime ∧ (3146 + k ^ 2).Prime := by
  refine ⟨45, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3146 : ℝ) * Real.log (3146 : ℝ) := bound_270 3146 (by norm_num)
  push_cast; linarith
private theorem exists_3147 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3147 * Real.log 3147 ∧ (3147 + k).Prime ∧ (3147 + k ^ 2).Prime := by
  refine ⟨20, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3147 : ℝ) * Real.log (3147 : ℝ) := bound_270 3147 (by norm_num)
  push_cast; linarith
private theorem exists_3148 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3148 * Real.log 3148 ∧ (3148 + k).Prime ∧ (3148 + k ^ 2).Prime := by
  refine ⟨15, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3148 : ℝ) * Real.log (3148 : ℝ) := bound_270 3148 (by norm_num)
  push_cast; linarith
private theorem exists_3149 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3149 * Real.log 3149 ∧ (3149 + k).Prime ∧ (3149 + k ^ 2).Prime := by
  refine ⟨102, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3149 : ℝ) * Real.log (3149 : ℝ) := bound_270 3149 (by norm_num)
  push_cast; linarith
private theorem exists_3150 : ∃ k : ℕ, (k : ℝ) < Real.sqrt 3150 * Real.log 3150 ∧ (3150 + k).Prime ∧ (3150 + k ^ 2).Prime := by
  refine ⟨13, ?_, by norm_num, by norm_num⟩
  have hb : (270 : ℝ) < Real.sqrt (3150 : ℝ) * Real.log (3150 : ℝ) := bound_270 3150 (by norm_num)
  push_cast; linarith
private theorem exists_block_3001_3020 (n : ℕ) (hlo : 3001 ≤ n) (hhi : n ≤ 3020) :
    ∃ k : ℕ, (k : ℝ) < Real.sqrt n * Real.log n ∧ (n + k).Prime ∧ (n + k ^ 2).Prime := by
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
    ∃ k : ℕ, (k : ℝ) < Real.sqrt n * Real.log n ∧ (n + k).Prime ∧ (n + k ^ 2).Prime := by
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
    ∃ k : ℕ, (k : ℝ) < Real.sqrt n * Real.log n ∧ (n + k).Prime ∧ (n + k ^ 2).Prime := by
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
    ∃ k : ℕ, (k : ℝ) < Real.sqrt n * Real.log n ∧ (n + k).Prime ∧ (n + k ^ 2).Prime := by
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
    ∃ k : ℕ, (k : ℝ) < Real.sqrt n * Real.log n ∧ (n + k).Prime ∧ (n + k ^ 2).Prime := by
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
    ∃ k : ℕ, (k : ℝ) < Real.sqrt n * Real.log n ∧ (n + k).Prime ∧ (n + k ^ 2).Prime := by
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
    ∃ k : ℕ, (k : ℝ) < Real.sqrt n * Real.log n ∧ (n + k).Prime ∧ (n + k ^ 2).Prime := by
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
    ∃ k : ℕ, (k : ℝ) < Real.sqrt n * Real.log n ∧ (n + k).Prime ∧ (n + k ^ 2).Prime := by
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
    ∃ k : ℕ, (k : ℝ) < Real.sqrt n * Real.log n ∧ (n + k).Prime ∧ (n + k ^ 2).Prime := by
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
  ∀ n : ℕ, 3000 < n → n ≤ 3150 → ∃ k : ℕ, (k : ℝ) < Real.sqrt n * Real.log n ∧ (n + k).Prime ∧ (n + k ^ 2).Prime

def H2 : Prop :=
  ∀ n : ℕ, 3150 < n → n ≠ 1 → n ≠ 21 → n ≠ 326 → n ≠ 341 → n ≠ 626 → ∃ k : ℕ, (k : ℝ) < Real.sqrt n * Real.log n ∧ (n + k).Prime ∧ (n + k ^ 2).Prime

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a204065_R1.H2 := by
  intro h1 h2 n hn h1n h21 h326 h341 h626
  rcases Nat.lt_or_ge 3150 n with h | h
  · exact h2 n h h1n h21 h326 h341 h626
  · exact h1 n hn h

end OMA.R_oeis_a204065_R1_H2_R1
