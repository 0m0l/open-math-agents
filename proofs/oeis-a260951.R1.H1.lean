import OMAReductions.R_oeis_a260951_R1

namespace A260951Sol
open OMA.S_oeis_a260951

def L : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541]

def f (i : ℕ) : ℕ := L.getD i 0

theorem f_prime : ∀ i < 100, (f i).Prime := by decide +kernel

theorem f_lt : ∀ i < 99, f i < f (i + 1) := by decide +kernel

theorem f_gap : ∀ i < 99, Nat.count (fun k => Nat.Prime (f i + k)) (f (i + 1) - f i) = 1 := by decide +kernel

theorem count_f : ∀ i < 100, Nat.count Nat.Prime (f i) = i := by
  intro i hi
  induction i with
  | zero => decide
  | succ i ih =>
    have h1 := ih (by omega)
    have h2 := f_gap i (by omega)
    have h3 := f_lt i (by omega)
    have e : f (i + 1) = f i + (f (i + 1) - f i) := by omega
    rw [e, Nat.count_add, h1, h2]

theorem nth_f (i : ℕ) (hi : i < 100) : Nat.nth Nat.Prime i = f i := by
  have := Nat.nth_count (f_prime i hi)
  rwa [count_f i hi] at this

theorem primorial_f (k : ℕ) (hk : k ≤ 100) : OMA.S_oeis_a260951.primorial k = ∏ i ∈ Finset.range k, f i := by
  unfold OMA.S_oeis_a260951.primorial
  exact Finset.prod_congr rfl fun i hi => nth_f i (by simp at hi; omega)

theorem bigPrime : Nat.Prime 1115881660253397921934830547 := by
  apply lucas_primality _ (2 : ZMod 1115881660253397921934830547)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro q hq hqd
    rw [show 1115881660253397921934830547 - 1 = 2 * (3 * (13 * (911 * (1201 * (2953 * (11317 * (79943 * (4894259)))))))) by norm_num] at hqd
    rcases (Nat.Prime.dvd_mul hq).mp hqd with hqd' | hqd
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp hqd'
      norm_num only [Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide
    rcases (Nat.Prime.dvd_mul hq).mp hqd with hqd' | hqd
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp hqd'
      norm_num only [Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide
    rcases (Nat.Prime.dvd_mul hq).mp hqd with hqd' | hqd
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 13)).mp hqd'
      norm_num only [Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide
    rcases (Nat.Prime.dvd_mul hq).mp hqd with hqd' | hqd
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 911)).mp hqd'
      norm_num only [Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide
    rcases (Nat.Prime.dvd_mul hq).mp hqd with hqd' | hqd
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 1201)).mp hqd'
      norm_num only [Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide
    rcases (Nat.Prime.dvd_mul hq).mp hqd with hqd' | hqd
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2953)).mp hqd'
      norm_num only [Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide
    rcases (Nat.Prime.dvd_mul hq).mp hqd with hqd' | hqd
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 11317)).mp hqd'
      norm_num only [Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide
    rcases (Nat.Prime.dvd_mul hq).mp hqd with hqd' | hqd
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 79943)).mp hqd'
      norm_num only [Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 4894259)).mp hqd
      norm_num only [Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

end A260951Sol

open OMA.S_oeis_a260951 A260951Sol in
theorem OMA.solution : OMA.R_oeis_a260951_R1.H1 := by
  intro _ n h1 h2
  interval_cases n
  · refine ⟨7, by norm_num, ?_⟩
    have hq : Nat.nth Nat.Prime (39 - 1) = 167 := (nth_f _ (by norm_num)).trans rfl
    have hp : OMA.S_oeis_a260951.primorial 7 = 510510 := (primorial_f _ (by norm_num)).trans (by decide)
    unfold Good; rw [hq, hp]
    exact ⟨by norm_num, by norm_num⟩
  · refine ⟨5, by norm_num, ?_⟩
    have hq : Nat.nth Nat.Prime (40 - 1) = 173 := (nth_f _ (by norm_num)).trans rfl
    have hp : OMA.S_oeis_a260951.primorial 5 = 2310 := (primorial_f _ (by norm_num)).trans (by decide)
    unfold Good; rw [hq, hp]
    exact ⟨by norm_num, by norm_num⟩
  · refine ⟨4, by norm_num, ?_⟩
    have hq : Nat.nth Nat.Prime (41 - 1) = 179 := (nth_f _ (by norm_num)).trans rfl
    have hp : OMA.S_oeis_a260951.primorial 4 = 210 := (primorial_f _ (by norm_num)).trans (by decide)
    unfold Good; rw [hq, hp]
    exact ⟨by norm_num, by norm_num⟩
  · refine ⟨4, by norm_num, ?_⟩
    have hq : Nat.nth Nat.Prime (42 - 1) = 181 := (nth_f _ (by norm_num)).trans rfl
    have hp : OMA.S_oeis_a260951.primorial 4 = 210 := (primorial_f _ (by norm_num)).trans (by decide)
    unfold Good; rw [hq, hp]
    exact ⟨by norm_num, by norm_num⟩
  · refine ⟨4, by norm_num, ?_⟩
    have hq : Nat.nth Nat.Prime (43 - 1) = 191 := (nth_f _ (by norm_num)).trans rfl
    have hp : OMA.S_oeis_a260951.primorial 4 = 210 := (primorial_f _ (by norm_num)).trans (by decide)
    unfold Good; rw [hq, hp]
    exact ⟨by norm_num, by norm_num⟩
  · refine ⟨4, by norm_num, ?_⟩
    have hq : Nat.nth Nat.Prime (44 - 1) = 193 := (nth_f _ (by norm_num)).trans rfl
    have hp : OMA.S_oeis_a260951.primorial 4 = 210 := (primorial_f _ (by norm_num)).trans (by decide)
    unfold Good; rw [hq, hp]
    exact ⟨by norm_num, by norm_num⟩
  · refine ⟨4, by norm_num, ?_⟩
    have hq : Nat.nth Nat.Prime (45 - 1) = 197 := (nth_f _ (by norm_num)).trans rfl
    have hp : OMA.S_oeis_a260951.primorial 4 = 210 := (primorial_f _ (by norm_num)).trans (by decide)
    unfold Good; rw [hq, hp]
    exact ⟨by norm_num, by norm_num⟩
  · refine ⟨5, by norm_num, ?_⟩
    have hq : Nat.nth Nat.Prime (46 - 1) = 199 := (nth_f _ (by norm_num)).trans rfl
    have hp : OMA.S_oeis_a260951.primorial 5 = 2310 := (primorial_f _ (by norm_num)).trans (by decide)
    unfold Good; rw [hq, hp]
    exact ⟨by norm_num, by norm_num⟩
  · refine ⟨5, by norm_num, ?_⟩
    have hq : Nat.nth Nat.Prime (47 - 1) = 211 := (nth_f _ (by norm_num)).trans rfl
    have hp : OMA.S_oeis_a260951.primorial 5 = 2310 := (primorial_f _ (by norm_num)).trans (by decide)
    unfold Good; rw [hq, hp]
    exact ⟨by norm_num, by norm_num⟩
  · refine ⟨4, by norm_num, ?_⟩
    have hq : Nat.nth Nat.Prime (48 - 1) = 223 := (nth_f _ (by norm_num)).trans rfl
    have hp : OMA.S_oeis_a260951.primorial 4 = 210 := (primorial_f _ (by norm_num)).trans (by decide)
    unfold Good; rw [hq, hp]
    exact ⟨by norm_num, by norm_num⟩
  · refine ⟨4, by norm_num, ?_⟩
    have hq : Nat.nth Nat.Prime (49 - 1) = 227 := (nth_f _ (by norm_num)).trans rfl
    have hp : OMA.S_oeis_a260951.primorial 4 = 210 := (primorial_f _ (by norm_num)).trans (by decide)
    unfold Good; rw [hq, hp]
    exact ⟨by norm_num, by norm_num⟩
  · refine ⟨4, by norm_num, ?_⟩
    have hq : Nat.nth Nat.Prime (50 - 1) = 229 := (nth_f _ (by norm_num)).trans rfl
    have hp : OMA.S_oeis_a260951.primorial 4 = 210 := (primorial_f _ (by norm_num)).trans (by decide)
    unfold Good; rw [hq, hp]
    exact ⟨by norm_num, by norm_num⟩
  · refine ⟨20, by norm_num, ?_⟩
    have hq : Nat.nth Nat.Prime (51 - 1) = 233 := (nth_f _ (by norm_num)).trans rfl
    have hp : OMA.S_oeis_a260951.primorial 20 = 557940830126698960967415390 := (primorial_f _ (by norm_num)).trans (by decide)
    unfold Good; rw [hq, hp]
    exact ⟨by norm_num, by rw [show 2 * 557940830126698960967415390 - 233 = 1115881660253397921934830547 by norm_num]; exact bigPrime⟩
  · refine ⟨4, by norm_num, ?_⟩
    have hq : Nat.nth Nat.Prime (52 - 1) = 239 := (nth_f _ (by norm_num)).trans rfl
    have hp : OMA.S_oeis_a260951.primorial 4 = 210 := (primorial_f _ (by norm_num)).trans (by decide)
    unfold Good; rw [hq, hp]
    exact ⟨by norm_num, by norm_num⟩
  · refine ⟨4, by norm_num, ?_⟩
    have hq : Nat.nth Nat.Prime (53 - 1) = 241 := (nth_f _ (by norm_num)).trans rfl
    have hp : OMA.S_oeis_a260951.primorial 4 = 210 := (primorial_f _ (by norm_num)).trans (by decide)
    unfold Good; rw [hq, hp]
    exact ⟨by norm_num, by norm_num⟩
  · refine ⟨6, by norm_num, ?_⟩
    have hq : Nat.nth Nat.Prime (54 - 1) = 251 := (nth_f _ (by norm_num)).trans rfl
    have hp : OMA.S_oeis_a260951.primorial 6 = 30030 := (primorial_f _ (by norm_num)).trans (by decide)
    unfold Good; rw [hq, hp]
    exact ⟨by norm_num, by norm_num⟩
  · refine ⟨4, by norm_num, ?_⟩
    have hq : Nat.nth Nat.Prime (55 - 1) = 257 := (nth_f _ (by norm_num)).trans rfl
    have hp : OMA.S_oeis_a260951.primorial 4 = 210 := (primorial_f _ (by norm_num)).trans (by decide)
    unfold Good; rw [hq, hp]
    exact ⟨by norm_num, by norm_num⟩
  · refine ⟨4, by norm_num, ?_⟩
    have hq : Nat.nth Nat.Prime (56 - 1) = 263 := (nth_f _ (by norm_num)).trans rfl
    have hp : OMA.S_oeis_a260951.primorial 4 = 210 := (primorial_f _ (by norm_num)).trans (by decide)
    unfold Good; rw [hq, hp]
    exact ⟨by norm_num, by norm_num⟩
  · refine ⟨4, by norm_num, ?_⟩
    have hq : Nat.nth Nat.Prime (57 - 1) = 269 := (nth_f _ (by norm_num)).trans rfl
    have hp : OMA.S_oeis_a260951.primorial 4 = 210 := (primorial_f _ (by norm_num)).trans (by decide)
    unfold Good; rw [hq, hp]
    exact ⟨by norm_num, by norm_num⟩
  · refine ⟨4, by norm_num, ?_⟩
    have hq : Nat.nth Nat.Prime (58 - 1) = 271 := (nth_f _ (by norm_num)).trans rfl
    have hp : OMA.S_oeis_a260951.primorial 4 = 210 := (primorial_f _ (by norm_num)).trans (by decide)
    unfold Good; rw [hq, hp]
    exact ⟨by norm_num, by norm_num⟩
  · refine ⟨7, by norm_num, ?_⟩
    have hq : Nat.nth Nat.Prime (59 - 1) = 277 := (nth_f _ (by norm_num)).trans rfl
    have hp : OMA.S_oeis_a260951.primorial 7 = 510510 := (primorial_f _ (by norm_num)).trans (by decide)
    unfold Good; rw [hq, hp]
    exact ⟨by norm_num, by norm_num⟩
  · refine ⟨4, by norm_num, ?_⟩
    have hq : Nat.nth Nat.Prime (60 - 1) = 281 := (nth_f _ (by norm_num)).trans rfl
    have hp : OMA.S_oeis_a260951.primorial 4 = 210 := (primorial_f _ (by norm_num)).trans (by decide)
    unfold Good; rw [hq, hp]
    exact ⟨by norm_num, by norm_num⟩
  · refine ⟨4, by norm_num, ?_⟩
    have hq : Nat.nth Nat.Prime (61 - 1) = 283 := (nth_f _ (by norm_num)).trans rfl
    have hp : OMA.S_oeis_a260951.primorial 4 = 210 := (primorial_f _ (by norm_num)).trans (by decide)
    unfold Good; rw [hq, hp]
    exact ⟨by norm_num, by norm_num⟩
  · refine ⟨4, by norm_num, ?_⟩
    have hq : Nat.nth Nat.Prime (62 - 1) = 293 := (nth_f _ (by norm_num)).trans rfl
    have hp : OMA.S_oeis_a260951.primorial 4 = 210 := (primorial_f _ (by norm_num)).trans (by decide)
    unfold Good; rw [hq, hp]
    exact ⟨by norm_num, by norm_num⟩
  · refine ⟨4, by norm_num, ?_⟩
    have hq : Nat.nth Nat.Prime (63 - 1) = 307 := (nth_f _ (by norm_num)).trans rfl
    have hp : OMA.S_oeis_a260951.primorial 4 = 210 := (primorial_f _ (by norm_num)).trans (by decide)
    unfold Good; rw [hq, hp]
    exact ⟨by norm_num, by norm_num⟩
  · refine ⟨4, by norm_num, ?_⟩
    have hq : Nat.nth Nat.Prime (64 - 1) = 311 := (nth_f _ (by norm_num)).trans rfl
    have hp : OMA.S_oeis_a260951.primorial 4 = 210 := (primorial_f _ (by norm_num)).trans (by decide)
    unfold Good; rw [hq, hp]
    exact ⟨by norm_num, by norm_num⟩
  · refine ⟨4, by norm_num, ?_⟩
    have hq : Nat.nth Nat.Prime (65 - 1) = 313 := (nth_f _ (by norm_num)).trans rfl
    have hp : OMA.S_oeis_a260951.primorial 4 = 210 := (primorial_f _ (by norm_num)).trans (by decide)
    unfold Good; rw [hq, hp]
    exact ⟨by norm_num, by norm_num⟩
  · refine ⟨4, by norm_num, ?_⟩
    have hq : Nat.nth Nat.Prime (66 - 1) = 317 := (nth_f _ (by norm_num)).trans rfl
    have hp : OMA.S_oeis_a260951.primorial 4 = 210 := (primorial_f _ (by norm_num)).trans (by decide)
    unfold Good; rw [hq, hp]
    exact ⟨by norm_num, by norm_num⟩
  · refine ⟨4, by norm_num, ?_⟩
    have hq : Nat.nth Nat.Prime (67 - 1) = 331 := (nth_f _ (by norm_num)).trans rfl
    have hp : OMA.S_oeis_a260951.primorial 4 = 210 := (primorial_f _ (by norm_num)).trans (by decide)
    unfold Good; rw [hq, hp]
    exact ⟨by norm_num, by norm_num⟩
  · refine ⟨4, by norm_num, ?_⟩
    have hq : Nat.nth Nat.Prime (68 - 1) = 337 := (nth_f _ (by norm_num)).trans rfl
    have hp : OMA.S_oeis_a260951.primorial 4 = 210 := (primorial_f _ (by norm_num)).trans (by decide)
    unfold Good; rw [hq, hp]
    exact ⟨by norm_num, by norm_num⟩
  · refine ⟨4, by norm_num, ?_⟩
    have hq : Nat.nth Nat.Prime (69 - 1) = 347 := (nth_f _ (by norm_num)).trans rfl
    have hp : OMA.S_oeis_a260951.primorial 4 = 210 := (primorial_f _ (by norm_num)).trans (by decide)
    unfold Good; rw [hq, hp]
    exact ⟨by norm_num, by norm_num⟩
  · refine ⟨4, by norm_num, ?_⟩
    have hq : Nat.nth Nat.Prime (70 - 1) = 349 := (nth_f _ (by norm_num)).trans rfl
    have hp : OMA.S_oeis_a260951.primorial 4 = 210 := (primorial_f _ (by norm_num)).trans (by decide)
    unfold Good; rw [hq, hp]
    exact ⟨by norm_num, by norm_num⟩
  · refine ⟨4, by norm_num, ?_⟩
    have hq : Nat.nth Nat.Prime (71 - 1) = 353 := (nth_f _ (by norm_num)).trans rfl
    have hp : OMA.S_oeis_a260951.primorial 4 = 210 := (primorial_f _ (by norm_num)).trans (by decide)
    unfold Good; rw [hq, hp]
    exact ⟨by norm_num, by norm_num⟩
  · refine ⟨4, by norm_num, ?_⟩
    have hq : Nat.nth Nat.Prime (72 - 1) = 359 := (nth_f _ (by norm_num)).trans rfl
    have hp : OMA.S_oeis_a260951.primorial 4 = 210 := (primorial_f _ (by norm_num)).trans (by decide)
    unfold Good; rw [hq, hp]
    exact ⟨by norm_num, by norm_num⟩
  · refine ⟨4, by norm_num, ?_⟩
    have hq : Nat.nth Nat.Prime (73 - 1) = 367 := (nth_f _ (by norm_num)).trans rfl
    have hp : OMA.S_oeis_a260951.primorial 4 = 210 := (primorial_f _ (by norm_num)).trans (by decide)
    unfold Good; rw [hq, hp]
    exact ⟨by norm_num, by norm_num⟩
  · refine ⟨4, by norm_num, ?_⟩
    have hq : Nat.nth Nat.Prime (74 - 1) = 373 := (nth_f _ (by norm_num)).trans rfl
    have hp : OMA.S_oeis_a260951.primorial 4 = 210 := (primorial_f _ (by norm_num)).trans (by decide)
    unfold Good; rw [hq, hp]
    exact ⟨by norm_num, by norm_num⟩
  · refine ⟨4, by norm_num, ?_⟩
    have hq : Nat.nth Nat.Prime (75 - 1) = 379 := (nth_f _ (by norm_num)).trans rfl
    have hp : OMA.S_oeis_a260951.primorial 4 = 210 := (primorial_f _ (by norm_num)).trans (by decide)
    unfold Good; rw [hq, hp]
    exact ⟨by norm_num, by norm_num⟩
  · refine ⟨4, by norm_num, ?_⟩
    have hq : Nat.nth Nat.Prime (76 - 1) = 383 := (nth_f _ (by norm_num)).trans rfl
    have hp : OMA.S_oeis_a260951.primorial 4 = 210 := (primorial_f _ (by norm_num)).trans (by decide)
    unfold Good; rw [hq, hp]
    exact ⟨by norm_num, by norm_num⟩
  · refine ⟨4, by norm_num, ?_⟩
    have hq : Nat.nth Nat.Prime (77 - 1) = 389 := (nth_f _ (by norm_num)).trans rfl
    have hp : OMA.S_oeis_a260951.primorial 4 = 210 := (primorial_f _ (by norm_num)).trans (by decide)
    unfold Good; rw [hq, hp]
    exact ⟨by norm_num, by norm_num⟩
  · refine ⟨4, by norm_num, ?_⟩
    have hq : Nat.nth Nat.Prime (78 - 1) = 397 := (nth_f _ (by norm_num)).trans rfl
    have hp : OMA.S_oeis_a260951.primorial 4 = 210 := (primorial_f _ (by norm_num)).trans (by decide)
    unfold Good; rw [hq, hp]
    exact ⟨by norm_num, by norm_num⟩
  · refine ⟨4, by norm_num, ?_⟩
    have hq : Nat.nth Nat.Prime (79 - 1) = 401 := (nth_f _ (by norm_num)).trans rfl
    have hp : OMA.S_oeis_a260951.primorial 4 = 210 := (primorial_f _ (by norm_num)).trans (by decide)
    unfold Good; rw [hq, hp]
    exact ⟨by norm_num, by norm_num⟩
  · refine ⟨4, by norm_num, ?_⟩
    have hq : Nat.nth Nat.Prime (80 - 1) = 409 := (nth_f _ (by norm_num)).trans rfl
    have hp : OMA.S_oeis_a260951.primorial 4 = 210 := (primorial_f _ (by norm_num)).trans (by decide)
    unfold Good; rw [hq, hp]
    exact ⟨by norm_num, by norm_num⟩
  · refine ⟨5, by norm_num, ?_⟩
    have hq : Nat.nth Nat.Prime (81 - 1) = 419 := (nth_f _ (by norm_num)).trans rfl
    have hp : OMA.S_oeis_a260951.primorial 5 = 2310 := (primorial_f _ (by norm_num)).trans (by decide)
    unfold Good; rw [hq, hp]
    exact ⟨by norm_num, by norm_num⟩
  · refine ⟨7, by norm_num, ?_⟩
    have hq : Nat.nth Nat.Prime (82 - 1) = 421 := (nth_f _ (by norm_num)).trans rfl
    have hp : OMA.S_oeis_a260951.primorial 7 = 510510 := (primorial_f _ (by norm_num)).trans (by decide)
    unfold Good; rw [hq, hp]
    exact ⟨by norm_num, by norm_num⟩
  · refine ⟨6, by norm_num, ?_⟩
    have hq : Nat.nth Nat.Prime (83 - 1) = 431 := (nth_f _ (by norm_num)).trans rfl
    have hp : OMA.S_oeis_a260951.primorial 6 = 30030 := (primorial_f _ (by norm_num)).trans (by decide)
    unfold Good; rw [hq, hp]
    exact ⟨by norm_num, by norm_num⟩
  · refine ⟨6, by norm_num, ?_⟩
    have hq : Nat.nth Nat.Prime (84 - 1) = 433 := (nth_f _ (by norm_num)).trans rfl
    have hp : OMA.S_oeis_a260951.primorial 6 = 30030 := (primorial_f _ (by norm_num)).trans (by decide)
    unfold Good; rw [hq, hp]
    exact ⟨by norm_num, by norm_num⟩
  · refine ⟨6, by norm_num, ?_⟩
    have hq : Nat.nth Nat.Prime (85 - 1) = 439 := (nth_f _ (by norm_num)).trans rfl
    have hp : OMA.S_oeis_a260951.primorial 6 = 30030 := (primorial_f _ (by norm_num)).trans (by decide)
    unfold Good; rw [hq, hp]
    exact ⟨by norm_num, by norm_num⟩
  · refine ⟨5, by norm_num, ?_⟩
    have hq : Nat.nth Nat.Prime (86 - 1) = 443 := (nth_f _ (by norm_num)).trans rfl
    have hp : OMA.S_oeis_a260951.primorial 5 = 2310 := (primorial_f _ (by norm_num)).trans (by decide)
    unfold Good; rw [hq, hp]
    exact ⟨by norm_num, by norm_num⟩
  · refine ⟨6, by norm_num, ?_⟩
    have hq : Nat.nth Nat.Prime (87 - 1) = 449 := (nth_f _ (by norm_num)).trans rfl
    have hp : OMA.S_oeis_a260951.primorial 6 = 30030 := (primorial_f _ (by norm_num)).trans (by decide)
    unfold Good; rw [hq, hp]
    exact ⟨by norm_num, by norm_num⟩
  · refine ⟨8, by norm_num, ?_⟩
    have hq : Nat.nth Nat.Prime (88 - 1) = 457 := (nth_f _ (by norm_num)).trans rfl
    have hp : OMA.S_oeis_a260951.primorial 8 = 9699690 := (primorial_f _ (by norm_num)).trans (by decide)
    unfold Good; rw [hq, hp]
    exact ⟨by norm_num, by norm_num⟩
  · refine ⟨5, by norm_num, ?_⟩
    have hq : Nat.nth Nat.Prime (89 - 1) = 461 := (nth_f _ (by norm_num)).trans rfl
    have hp : OMA.S_oeis_a260951.primorial 5 = 2310 := (primorial_f _ (by norm_num)).trans (by decide)
    unfold Good; rw [hq, hp]
    exact ⟨by norm_num, by norm_num⟩
  · refine ⟨5, by norm_num, ?_⟩
    have hq : Nat.nth Nat.Prime (90 - 1) = 463 := (nth_f _ (by norm_num)).trans rfl
    have hp : OMA.S_oeis_a260951.primorial 5 = 2310 := (primorial_f _ (by norm_num)).trans (by decide)
    unfold Good; rw [hq, hp]
    exact ⟨by norm_num, by norm_num⟩
  · refine ⟨5, by norm_num, ?_⟩
    have hq : Nat.nth Nat.Prime (91 - 1) = 467 := (nth_f _ (by norm_num)).trans rfl
    have hp : OMA.S_oeis_a260951.primorial 5 = 2310 := (primorial_f _ (by norm_num)).trans (by decide)
    unfold Good; rw [hq, hp]
    exact ⟨by norm_num, by norm_num⟩
  · refine ⟨6, by norm_num, ?_⟩
    have hq : Nat.nth Nat.Prime (92 - 1) = 479 := (nth_f _ (by norm_num)).trans rfl
    have hp : OMA.S_oeis_a260951.primorial 6 = 30030 := (primorial_f _ (by norm_num)).trans (by decide)
    unfold Good; rw [hq, hp]
    exact ⟨by norm_num, by norm_num⟩
  · refine ⟨5, by norm_num, ?_⟩
    have hq : Nat.nth Nat.Prime (93 - 1) = 487 := (nth_f _ (by norm_num)).trans rfl
    have hp : OMA.S_oeis_a260951.primorial 5 = 2310 := (primorial_f _ (by norm_num)).trans (by decide)
    unfold Good; rw [hq, hp]
    exact ⟨by norm_num, by norm_num⟩
  · refine ⟨5, by norm_num, ?_⟩
    have hq : Nat.nth Nat.Prime (94 - 1) = 491 := (nth_f _ (by norm_num)).trans rfl
    have hp : OMA.S_oeis_a260951.primorial 5 = 2310 := (primorial_f _ (by norm_num)).trans (by decide)
    unfold Good; rw [hq, hp]
    exact ⟨by norm_num, by norm_num⟩
  · refine ⟨6, by norm_num, ?_⟩
    have hq : Nat.nth Nat.Prime (95 - 1) = 499 := (nth_f _ (by norm_num)).trans rfl
    have hp : OMA.S_oeis_a260951.primorial 6 = 30030 := (primorial_f _ (by norm_num)).trans (by decide)
    unfold Good; rw [hq, hp]
    exact ⟨by norm_num, by norm_num⟩
  · refine ⟨6, by norm_num, ?_⟩
    have hq : Nat.nth Nat.Prime (96 - 1) = 503 := (nth_f _ (by norm_num)).trans rfl
    have hp : OMA.S_oeis_a260951.primorial 6 = 30030 := (primorial_f _ (by norm_num)).trans (by decide)
    unfold Good; rw [hq, hp]
    exact ⟨by norm_num, by norm_num⟩
  · refine ⟨5, by norm_num, ?_⟩
    have hq : Nat.nth Nat.Prime (97 - 1) = 509 := (nth_f _ (by norm_num)).trans rfl
    have hp : OMA.S_oeis_a260951.primorial 5 = 2310 := (primorial_f _ (by norm_num)).trans (by decide)
    unfold Good; rw [hq, hp]
    exact ⟨by norm_num, by norm_num⟩
  · refine ⟨5, by norm_num, ?_⟩
    have hq : Nat.nth Nat.Prime (98 - 1) = 521 := (nth_f _ (by norm_num)).trans rfl
    have hp : OMA.S_oeis_a260951.primorial 5 = 2310 := (primorial_f _ (by norm_num)).trans (by decide)
    unfold Good; rw [hq, hp]
    exact ⟨by norm_num, by norm_num⟩
  · refine ⟨8, by norm_num, ?_⟩
    have hq : Nat.nth Nat.Prime (99 - 1) = 523 := (nth_f _ (by norm_num)).trans rfl
    have hp : OMA.S_oeis_a260951.primorial 8 = 9699690 := (primorial_f _ (by norm_num)).trans (by decide)
    unfold Good; rw [hq, hp]
    exact ⟨by norm_num, by norm_num⟩
  · refine ⟨5, by norm_num, ?_⟩
    have hq : Nat.nth Nat.Prime (100 - 1) = 541 := (nth_f _ (by norm_num)).trans rfl
    have hp : OMA.S_oeis_a260951.primorial 5 = 2310 := (primorial_f _ (by norm_num)).trans (by decide)
    unfold Good; rw [hq, hp]
    exact ⟨by norm_num, by norm_num⟩
