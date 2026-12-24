import OMAReductions.R_oeis_a218754_R1
import Mathlib

/-
  Every n with 3000 < n ≤ 3150 has primes p, q with n = p + c n * q, 2q ≤ n, and p^2+3pq+q^2 prime.
  The leftover is every n > 3150.
-/

namespace OMA.R_oeis_a218754_R1_H2_R1

private theorem exists_3001 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3001 = p + OMA.S_oeis_a218754.c 3001 * q ∧ 2 * q ≤ 3001 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2543, 229, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3002 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3002 = p + OMA.S_oeis_a218754.c 3002 * q ∧ 2 * q ≤ 3002 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2803, 199, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3003 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3003 = p + OMA.S_oeis_a218754.c 3003 * q ∧ 2 * q ≤ 3003 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2969, 17, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3004 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3004 = p + OMA.S_oeis_a218754.c 3004 * q ∧ 2 * q ≤ 3004 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3001, 3, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3005 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3005 = p + OMA.S_oeis_a218754.c 3005 * q ∧ 2 * q ≤ 3005 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3001, 2, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3006 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3006 = p + OMA.S_oeis_a218754.c 3006 * q ∧ 2 * q ≤ 3006 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2969, 37, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3007 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3007 = p + OMA.S_oeis_a218754.c 3007 * q ∧ 2 * q ≤ 3007 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3001, 3, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3008 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3008 = p + OMA.S_oeis_a218754.c 3008 * q ∧ 2 * q ≤ 3008 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2851, 157, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3009 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3009 = p + OMA.S_oeis_a218754.c 3009 * q ∧ 2 * q ≤ 3009 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2971, 19, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3010 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3010 = p + OMA.S_oeis_a218754.c 3010 * q ∧ 2 * q ≤ 3010 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2999, 11, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3011 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3011 = p + OMA.S_oeis_a218754.c 3011 * q ∧ 2 * q ≤ 3011 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2953, 29, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3012 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3012 = p + OMA.S_oeis_a218754.c 3012 * q ∧ 2 * q ≤ 3012 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2953, 59, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3013 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3013 = p + OMA.S_oeis_a218754.c 3013 * q ∧ 2 * q ≤ 3013 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2699, 157, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3014 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3014 = p + OMA.S_oeis_a218754.c 3014 * q ∧ 2 * q ≤ 3014 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2971, 43, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3015 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3015 = p + OMA.S_oeis_a218754.c 3015 * q ∧ 2 * q ≤ 3015 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2953, 31, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3016 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3016 = p + OMA.S_oeis_a218754.c 3016 * q ∧ 2 * q ≤ 3016 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2819, 197, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3017 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3017 = p + OMA.S_oeis_a218754.c 3017 * q ∧ 2 * q ≤ 3017 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2803, 107, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3018 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3018 = p + OMA.S_oeis_a218754.c 3018 * q ∧ 2 * q ≤ 3018 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3011, 7, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3019 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3019 = p + OMA.S_oeis_a218754.c 3019 * q ∧ 2 * q ≤ 3019 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2741, 139, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3020 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3020 = p + OMA.S_oeis_a218754.c 3020 * q ∧ 2 * q ≤ 3020 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2791, 229, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3021 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3021 = p + OMA.S_oeis_a218754.c 3021 * q ∧ 2 * q ≤ 3021 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2999, 11, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3022 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3022 = p + OMA.S_oeis_a218754.c 3022 * q ∧ 2 * q ≤ 3022 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3019, 3, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3023 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3023 = p + OMA.S_oeis_a218754.c 3023 * q ∧ 2 * q ≤ 3023 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2917, 53, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3024 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3024 = p + OMA.S_oeis_a218754.c 3024 * q ∧ 2 * q ≤ 3024 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2963, 61, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3025 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3025 = p + OMA.S_oeis_a218754.c 3025 * q ∧ 2 * q ≤ 3025 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3019, 3, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3026 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3026 = p + OMA.S_oeis_a218754.c 3026 * q ∧ 2 * q ≤ 3026 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2917, 109, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3027 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3027 = p + OMA.S_oeis_a218754.c 3027 * q ∧ 2 * q ≤ 3027 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2633, 197, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3028 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3028 = p + OMA.S_oeis_a218754.c 3028 * q ∧ 2 * q ≤ 3028 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3023, 5, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3029 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3029 = p + OMA.S_oeis_a218754.c 3029 * q ∧ 2 * q ≤ 3029 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2011, 509, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3030 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3030 = p + OMA.S_oeis_a218754.c 3030 * q ∧ 2 * q ≤ 3030 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3019, 11, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3031 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3031 = p + OMA.S_oeis_a218754.c 3031 * q ∧ 2 * q ≤ 3031 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2909, 61, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3032 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3032 = p + OMA.S_oeis_a218754.c 3032 * q ∧ 2 * q ≤ 3032 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2953, 79, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3033 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3033 = p + OMA.S_oeis_a218754.c 3033 * q ∧ 2 * q ≤ 3033 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3023, 5, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3034 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3034 = p + OMA.S_oeis_a218754.c 3034 * q ∧ 2 * q ≤ 3034 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3023, 11, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3035 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3035 = p + OMA.S_oeis_a218754.c 3035 * q ∧ 2 * q ≤ 3035 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2677, 179, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3036 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3036 = p + OMA.S_oeis_a218754.c 3036 * q ∧ 2 * q ≤ 3036 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2957, 79, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3037 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3037 = p + OMA.S_oeis_a218754.c 3037 * q ∧ 2 * q ≤ 3037 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2843, 97, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3038 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3038 = p + OMA.S_oeis_a218754.c 3038 * q ∧ 2 * q ≤ 3038 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3001, 37, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3039 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3039 = p + OMA.S_oeis_a218754.c 3039 * q ∧ 2 * q ≤ 3039 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2861, 89, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3040 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3040 = p + OMA.S_oeis_a218754.c 3040 * q ∧ 2 * q ≤ 3040 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2861, 179, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3041 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3041 = p + OMA.S_oeis_a218754.c 3041 * q ∧ 2 * q ≤ 3041 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3019, 11, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3042 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3042 = p + OMA.S_oeis_a218754.c 3042 * q ∧ 2 * q ≤ 3042 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3037, 5, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3043 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3043 = p + OMA.S_oeis_a218754.c 3043 * q ∧ 2 * q ≤ 3043 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2969, 37, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3044 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3044 = p + OMA.S_oeis_a218754.c 3044 * q ∧ 2 * q ≤ 3044 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2293, 751, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3045 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3045 = p + OMA.S_oeis_a218754.c 3045 * q ∧ 2 * q ≤ 3045 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3023, 11, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3046 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3046 = p + OMA.S_oeis_a218754.c 3046 * q ∧ 2 * q ≤ 3046 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3041, 5, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3047 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3047 = p + OMA.S_oeis_a218754.c 3047 * q ∧ 2 * q ≤ 3047 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3037, 5, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3048 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3048 = p + OMA.S_oeis_a218754.c 3048 * q ∧ 2 * q ≤ 3048 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3041, 7, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3049 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3049 = p + OMA.S_oeis_a218754.c 3049 * q ∧ 2 * q ≤ 3049 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3011, 19, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3050 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3050 = p + OMA.S_oeis_a218754.c 3050 * q ∧ 2 * q ≤ 3050 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2857, 193, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3051 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3051 = p + OMA.S_oeis_a218754.c 3051 * q ∧ 2 * q ≤ 3051 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3041, 5, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3052 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3052 = p + OMA.S_oeis_a218754.c 3052 * q ∧ 2 * q ≤ 3052 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2969, 83, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3053 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3053 = p + OMA.S_oeis_a218754.c 3053 * q ∧ 2 * q ≤ 3053 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3049, 2, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3054 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3054 = p + OMA.S_oeis_a218754.c 3054 * q ∧ 2 * q ≤ 3054 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3049, 5, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3055 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3055 = p + OMA.S_oeis_a218754.c 3055 * q ∧ 2 * q ≤ 3055 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3041, 7, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3056 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3056 = p + OMA.S_oeis_a218754.c 3056 * q ∧ 2 * q ≤ 3056 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3049, 7, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3057 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3057 = p + OMA.S_oeis_a218754.c 3057 * q ∧ 2 * q ≤ 3057 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3011, 23, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3058 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3058 = p + OMA.S_oeis_a218754.c 3058 * q ∧ 2 * q ≤ 3058 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3041, 17, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3059 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3059 = p + OMA.S_oeis_a218754.c 3059 * q ∧ 2 * q ≤ 3059 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3049, 5, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3060 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3060 = p + OMA.S_oeis_a218754.c 3060 * q ∧ 2 * q ≤ 3060 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3049, 11, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3061 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3061 = p + OMA.S_oeis_a218754.c 3061 * q ∧ 2 * q ≤ 3061 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2699, 181, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3062 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3062 = p + OMA.S_oeis_a218754.c 3062 * q ∧ 2 * q ≤ 3062 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2833, 229, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3063 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3063 = p + OMA.S_oeis_a218754.c 3063 * q ∧ 2 * q ≤ 3063 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3049, 7, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3064 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3064 = p + OMA.S_oeis_a218754.c 3064 * q ∧ 2 * q ≤ 3064 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3011, 53, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3065 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3065 = p + OMA.S_oeis_a218754.c 3065 * q ∧ 2 * q ≤ 3065 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3061, 2, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3066 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3066 = p + OMA.S_oeis_a218754.c 3066 * q ∧ 2 * q ≤ 3066 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2927, 139, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3067 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3067 = p + OMA.S_oeis_a218754.c 3067 * q ∧ 2 * q ≤ 3067 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2861, 103, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3068 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3068 = p + OMA.S_oeis_a218754.c 3068 * q ∧ 2 * q ≤ 3068 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2521, 547, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3069 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3069 = p + OMA.S_oeis_a218754.c 3069 * q ∧ 2 * q ≤ 3069 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2927, 71, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3070 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3070 = p + OMA.S_oeis_a218754.c 3070 * q ∧ 2 * q ≤ 3070 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2969, 101, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3071 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3071 = p + OMA.S_oeis_a218754.c 3071 * q ∧ 2 * q ≤ 3071 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3049, 11, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3072 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3072 = p + OMA.S_oeis_a218754.c 3072 * q ∧ 2 * q ≤ 3072 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2999, 73, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3073 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3073 = p + OMA.S_oeis_a218754.c 3073 * q ∧ 2 * q ≤ 3073 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2879, 97, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3074 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3074 = p + OMA.S_oeis_a218754.c 3074 * q ∧ 2 * q ≤ 3074 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2851, 223, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3075 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3075 = p + OMA.S_oeis_a218754.c 3075 * q ∧ 2 * q ≤ 3075 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3041, 17, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3076 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3076 = p + OMA.S_oeis_a218754.c 3076 * q ∧ 2 * q ≤ 3076 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2609, 467, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3077 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3077 = p + OMA.S_oeis_a218754.c 3077 * q ∧ 2 * q ≤ 3077 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2803, 137, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3078 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3078 = p + OMA.S_oeis_a218754.c 3078 * q ∧ 2 * q ≤ 3078 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3067, 11, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3079 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3079 = p + OMA.S_oeis_a218754.c 3079 * q ∧ 2 * q ≤ 3079 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2417, 331, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3080 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3080 = p + OMA.S_oeis_a218754.c 3080 * q ∧ 2 * q ≤ 3080 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3067, 13, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3081 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3081 = p + OMA.S_oeis_a218754.c 3081 * q ∧ 2 * q ≤ 3081 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2699, 191, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3082 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3082 = p + OMA.S_oeis_a218754.c 3082 * q ∧ 2 * q ≤ 3082 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3023, 59, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3083 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3083 = p + OMA.S_oeis_a218754.c 3083 * q ∧ 2 * q ≤ 3083 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3079, 2, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3084 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3084 = p + OMA.S_oeis_a218754.c 3084 * q ∧ 2 * q ≤ 3084 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3023, 61, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3085 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3085 = p + OMA.S_oeis_a218754.c 3085 * q ∧ 2 * q ≤ 3085 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3023, 31, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3086 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3086 = p + OMA.S_oeis_a218754.c 3086 * q ∧ 2 * q ≤ 3086 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3067, 19, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3087 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3087 = p + OMA.S_oeis_a218754.c 3087 * q ∧ 2 * q ≤ 3087 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2753, 167, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3088 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3088 = p + OMA.S_oeis_a218754.c 3088 * q ∧ 2 * q ≤ 3088 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3083, 5, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3089 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3089 = p + OMA.S_oeis_a218754.c 3089 * q ∧ 2 * q ≤ 3089 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3067, 11, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3090 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3090 = p + OMA.S_oeis_a218754.c 3090 * q ∧ 2 * q ≤ 3090 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3037, 53, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3091 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3091 = p + OMA.S_oeis_a218754.c 3091 * q ∧ 2 * q ≤ 3091 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2693, 199, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3092 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3092 = p + OMA.S_oeis_a218754.c 3092 * q ∧ 2 * q ≤ 3092 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3019, 73, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3093 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3093 = p + OMA.S_oeis_a218754.c 3093 * q ∧ 2 * q ≤ 3093 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3083, 5, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3094 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3094 = p + OMA.S_oeis_a218754.c 3094 * q ∧ 2 * q ≤ 3094 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3089, 5, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3095 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3095 = p + OMA.S_oeis_a218754.c 3095 * q ∧ 2 * q ≤ 3095 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2713, 191, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3096 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3096 = p + OMA.S_oeis_a218754.c 3096 * q ∧ 2 * q ≤ 3096 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3049, 47, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3097 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3097 = p + OMA.S_oeis_a218754.c 3097 * q ∧ 2 * q ≤ 3097 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3023, 37, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3098 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3098 = p + OMA.S_oeis_a218754.c 3098 * q ∧ 2 * q ≤ 3098 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2791, 307, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3099 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3099 = p + OMA.S_oeis_a218754.c 3099 * q ∧ 2 * q ≤ 3099 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3089, 5, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3100 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3100 = p + OMA.S_oeis_a218754.c 3100 * q ∧ 2 * q ≤ 3100 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3041, 59, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3101 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3101 = p + OMA.S_oeis_a218754.c 3101 * q ∧ 2 * q ≤ 3101 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2203, 449, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3102 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3102 = p + OMA.S_oeis_a218754.c 3102 * q ∧ 2 * q ≤ 3102 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3089, 13, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3103 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3103 = p + OMA.S_oeis_a218754.c 3103 * q ∧ 2 * q ≤ 3103 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2909, 97, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3104 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3104 = p + OMA.S_oeis_a218754.c 3104 * q ∧ 2 * q ≤ 3104 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2833, 271, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3105 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3105 = p + OMA.S_oeis_a218754.c 3105 * q ∧ 2 * q ≤ 3105 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3067, 19, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3106 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3106 = p + OMA.S_oeis_a218754.c 3106 * q ∧ 2 * q ≤ 3106 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3089, 17, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3107 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3107 = p + OMA.S_oeis_a218754.c 3107 * q ∧ 2 * q ≤ 3107 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2521, 293, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3108 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3108 = p + OMA.S_oeis_a218754.c 3108 * q ∧ 2 * q ≤ 3108 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3067, 41, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3109 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3109 = p + OMA.S_oeis_a218754.c 3109 * q ∧ 2 * q ≤ 3109 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2267, 421, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3110 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3110 = p + OMA.S_oeis_a218754.c 3110 * q ∧ 2 * q ≤ 3110 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3049, 61, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3111 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3111 = p + OMA.S_oeis_a218754.c 3111 * q ∧ 2 * q ≤ 3111 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3049, 31, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3112 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3112 = p + OMA.S_oeis_a218754.c 3112 * q ∧ 2 * q ≤ 3112 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2939, 173, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3113 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3113 = p + OMA.S_oeis_a218754.c 3113 * q ∧ 2 * q ≤ 3113 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2767, 173, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3114 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3114 = p + OMA.S_oeis_a218754.c 3114 * q ∧ 2 * q ≤ 3114 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2851, 263, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3115 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3115 = p + OMA.S_oeis_a218754.c 3115 * q ∧ 2 * q ≤ 3115 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3089, 13, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3116 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3116 = p + OMA.S_oeis_a218754.c 3116 * q ∧ 2 * q ≤ 3116 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2617, 499, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3117 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3117 = p + OMA.S_oeis_a218754.c 3117 * q ∧ 2 * q ≤ 3117 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3011, 53, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3118 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3118 = p + OMA.S_oeis_a218754.c 3118 * q ∧ 2 * q ≤ 3118 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2237, 881, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3119 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3119 = p + OMA.S_oeis_a218754.c 3119 * q ∧ 2 * q ≤ 3119 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2857, 131, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3120 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3120 = p + OMA.S_oeis_a218754.c 3120 * q ∧ 2 * q ≤ 3120 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3109, 11, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3121 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3121 = p + OMA.S_oeis_a218754.c 3121 * q ∧ 2 * q ≤ 3121 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2843, 139, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3122 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3122 = p + OMA.S_oeis_a218754.c 3122 * q ∧ 2 * q ≤ 3122 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3079, 43, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3123 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3123 = p + OMA.S_oeis_a218754.c 3123 * q ∧ 2 * q ≤ 3123 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3089, 17, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3124 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3124 = p + OMA.S_oeis_a218754.c 3124 * q ∧ 2 * q ≤ 3124 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3121, 3, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3125 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3125 = p + OMA.S_oeis_a218754.c 3125 * q ∧ 2 * q ≤ 3125 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3121, 2, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3126 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3126 = p + OMA.S_oeis_a218754.c 3126 * q ∧ 2 * q ≤ 3126 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3089, 37, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3127 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3127 = p + OMA.S_oeis_a218754.c 3127 * q ∧ 2 * q ≤ 3127 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3121, 3, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3128 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3128 = p + OMA.S_oeis_a218754.c 3128 * q ∧ 2 * q ≤ 3128 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3121, 7, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3129 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3129 = p + OMA.S_oeis_a218754.c 3129 * q ∧ 2 * q ≤ 3129 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3119, 5, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3130 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3130 = p + OMA.S_oeis_a218754.c 3130 * q ∧ 2 * q ≤ 3130 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3023, 107, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3131 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3131 = p + OMA.S_oeis_a218754.c 3131 * q ∧ 2 * q ≤ 3131 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3109, 11, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3132 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3132 = p + OMA.S_oeis_a218754.c 3132 * q ∧ 2 * q ≤ 3132 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3049, 83, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3133 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3133 = p + OMA.S_oeis_a218754.c 3133 * q ∧ 2 * q ≤ 3133 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2939, 97, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3134 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3134 = p + OMA.S_oeis_a218754.c 3134 * q ∧ 2 * q ≤ 3134 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3121, 13, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3135 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3135 = p + OMA.S_oeis_a218754.c 3135 * q ∧ 2 * q ≤ 3135 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3121, 7, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3136 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3136 = p + OMA.S_oeis_a218754.c 3136 * q ∧ 2 * q ≤ 3136 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2999, 137, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3137 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3137 = p + OMA.S_oeis_a218754.c 3137 * q ∧ 2 * q ≤ 3137 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2203, 467, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3138 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3138 = p + OMA.S_oeis_a218754.c 3138 * q ∧ 2 * q ≤ 3138 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3121, 17, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3139 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3139 = p + OMA.S_oeis_a218754.c 3139 * q ∧ 2 * q ≤ 3139 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨1997, 571, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3140 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3140 = p + OMA.S_oeis_a218754.c 3140 * q ∧ 2 * q ≤ 3140 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2917, 223, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3141 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3141 = p + OMA.S_oeis_a218754.c 3141 * q ∧ 2 * q ≤ 3141 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3023, 59, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3142 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3142 = p + OMA.S_oeis_a218754.c 3142 * q ∧ 2 * q ≤ 3142 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3089, 53, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3143 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3143 = p + OMA.S_oeis_a218754.c 3143 * q ∧ 2 * q ≤ 3143 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3049, 47, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3144 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3144 = p + OMA.S_oeis_a218754.c 3144 * q ∧ 2 * q ≤ 3144 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3041, 103, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3145 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3145 = p + OMA.S_oeis_a218754.c 3145 * q ∧ 2 * q ≤ 3145 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3023, 61, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3146 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3146 = p + OMA.S_oeis_a218754.c 3146 * q ∧ 2 * q ≤ 3146 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3067, 79, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3147 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3147 = p + OMA.S_oeis_a218754.c 3147 * q ∧ 2 * q ≤ 3147 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3121, 13, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3148 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3148 = p + OMA.S_oeis_a218754.c 3148 * q ∧ 2 * q ≤ 3148 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2837, 311, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3149 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3149 = p + OMA.S_oeis_a218754.c 3149 * q ∧ 2 * q ≤ 3149 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3067, 41, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_3150 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3150 = p + OMA.S_oeis_a218754.c 3150 * q ∧ 2 * q ≤ 3150 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3137, 13, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_block_3001_3020 (n : ℕ) (hlo : 3001 ≤ n) (hhi : n ≤ 3020) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + OMA.S_oeis_a218754.c n * q ∧ 2 * q ≤ n ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + OMA.S_oeis_a218754.c n * q ∧ 2 * q ≤ n ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + OMA.S_oeis_a218754.c n * q ∧ 2 * q ≤ n ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + OMA.S_oeis_a218754.c n * q ∧ 2 * q ≤ n ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + OMA.S_oeis_a218754.c n * q ∧ 2 * q ≤ n ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + OMA.S_oeis_a218754.c n * q ∧ 2 * q ≤ n ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + OMA.S_oeis_a218754.c n * q ∧ 2 * q ≤ n ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + OMA.S_oeis_a218754.c n * q ∧ 2 * q ≤ n ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + OMA.S_oeis_a218754.c n * q ∧ 2 * q ≤ n ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime := by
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
  ∀ n : ℕ, 3000 < n → n ≤ 3150 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + OMA.S_oeis_a218754.c n * q ∧ 2 * q ≤ n ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime

def H2 : Prop :=
  ∀ n : ℕ, 3150 < n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + OMA.S_oeis_a218754.c n * q ∧ 2 * q ≤ n ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a218754_R1.H2 := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 3150 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a218754_R1_H2_R1
