import OMAReductions.R_oeis_a337497_R1

/-!
# oeis-a337497.R1.H1: an effective divisor bound

Proof (proverW64 for @YevhenDiachenko0). Write `L = log n`, `t = log L ≥ 2000`, `m = k + 1 ≤ 2 L^(√2 L)`.
Split the prime factors of `m` at `Y = ⌈e^(0.99 t)⌉`: below `Y` there are at most `Y` primes, each exponent is at
most `log₂ m`, so they contribute at most `(log₂ m + 1)^Y ≤ e^(2tY)`; the exponents `J` of the primes `≥ Y`
satisfy `Y^J ≤ m` and contribute at most `2^J` (`a + 1 ≤ 2^a`). Then `2tY ≤ 0.004 L` (from `1000 t ≤ e^(0.01 t)`)
and `J log 2 ≤ log 2 · log m / (0.99 t) ≤ 0.991 L` (since `√2 · log 2 < 0.9804`), so `d(m) ≤ e^(0.995 L)`.
-/

namespace A337497H1

open Real Finset

theorem div_bound (m Y : ℕ) (hm : m ≠ 0) :
    ∃ J : ℕ, Y ^ J ≤ m ∧ m.divisors.card ≤ (Nat.log 2 m + 1) ^ Y * 2 ^ J := by
  classical
  refine ⟨∑ p ∈ m.primeFactors.filter (fun p => ¬ p < Y), m.factorization p, ?_, ?_⟩
  · calc Y ^ (∑ p ∈ m.primeFactors.filter (fun p => ¬ p < Y), m.factorization p)
        = ∏ p ∈ m.primeFactors.filter (fun p => ¬ p < Y), Y ^ m.factorization p :=
          (prod_pow_eq_pow_sum _ _ _).symm
      _ ≤ ∏ p ∈ m.primeFactors.filter (fun p => ¬ p < Y), p ^ m.factorization p := by
          apply prod_le_prod' 
          intro p hp
          exact Nat.pow_le_pow_left (not_lt.mp (mem_filter.mp hp).2) _
      _ ≤ ∏ p ∈ m.primeFactors, p ^ m.factorization p :=
          prod_le_prod_of_subset_of_one_le' (filter_subset _ _)
            (fun p hp _ => Nat.one_le_pow _ _ (Nat.pos_of_mem_primeFactors hp))
      _ = m := (Nat.prod_primeFactors_pow_factorization hm).symm
  · rw [Nat.card_divisors hm, ← prod_filter_mul_prod_filter_not m.primeFactors (fun p => p < Y)]
    apply Nat.mul_le_mul
    · calc ∏ p ∈ m.primeFactors.filter (fun p => p < Y), (m.factorization p + 1)
          ≤ ∏ p ∈ m.primeFactors.filter (fun p => p < Y), (Nat.log 2 m + 1) := by
            apply prod_le_prod'
            intro p hp
            have hp' := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
            have h1 : 2 ^ m.factorization p ≤ m :=
              le_trans (Nat.pow_le_pow_left hp'.two_le _) (Nat.ordProj_le p hm)
            have := Nat.le_log_of_pow_le (by norm_num) h1
            omega
        _ = (Nat.log 2 m + 1) ^ (m.primeFactors.filter (fun p => p < Y)).card := prod_const _
        _ ≤ (Nat.log 2 m + 1) ^ Y := by
            apply Nat.pow_le_pow_right (by omega)
            calc (m.primeFactors.filter (fun p => p < Y)).card ≤ (range Y).card :=
                  card_le_card (fun p hp => mem_range.mpr (mem_filter.mp hp).2)
              _ = Y := card_range Y
    · calc ∏ p ∈ m.primeFactors.filter (fun p => ¬ p < Y), (m.factorization p + 1)
          ≤ ∏ p ∈ m.primeFactors.filter (fun p => ¬ p < Y), 2 ^ m.factorization p := by
            apply prod_le_prod'
            intro p _
            exact Nat.lt_two_pow_self
        _ = 2 ^ ∑ p ∈ m.primeFactors.filter (fun p => ¬ p < Y), m.factorization p :=
            prod_pow_eq_pow_sum _ _ _

theorem exp_big (t : ℝ) (ht : 2000 ≤ t) : 1000 * t ≤ exp (0.01 * t) := by
  have hx : (0:ℝ) ≤ 0.01 * t := by positivity
  have h := Real.pow_div_factorial_le_exp _ hx 10
  have hf : ((10 : ℕ).factorial : ℝ) = 3628800 := by norm_num [Nat.factorial]
  rw [hf] at h
  have hx20 : (20:ℝ) ≤ 0.01 * t := by linarith
  set x := 0.01 * t with hxdef
  have ht' : t = 100 * x := by rw [hxdef]; ring
  rw [ht']
  have h9 : (20:ℝ)^9 ≤ x^9 := pow_le_pow_left₀ (by norm_num) hx20 9
  have : x ^ 10 = x * x ^ 9 := by ring
  nlinarith


set_option maxHeartbeats 1000000 in
theorem H1_holds : OMA.R_oeis_a337497_R1.H1 := by
  intro n k hn ht hk
  have hn1 : (1:ℝ) < n := by exact_mod_cast hn
  have hLpos0 : 0 < Real.log (n:ℝ) := Real.log_pos hn1
  generalize hL : Real.log (n:ℝ) = L at ht hk hLpos0 ⊢
  rw [rpow_def_of_pos hLpos0] at hk
  generalize htd : Real.log L = t at ht hk
  have ht2 : (2000:ℝ) ≤ t := ht
  have ht0 : 0 < t := by linarith
  have hLe : exp t = L := by rw [← htd]; exact exp_log hLpos0
  have hs : sqrt 2 < 1.4143 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs0 : 0 ≤ sqrt 2 := Real.sqrt_nonneg 2
  have hl2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hl2' : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  -- size of m = k + 1
  have hE : 1 ≤ exp (sqrt 2 * L * t) := one_le_exp (by positivity)
  have hk2 : (k:ℝ) ≤ exp (sqrt 2 * L * t) := by
    calc (k:ℝ) ≤ exp (t * (sqrt 2 * L)) := hk
      _ = exp (sqrt 2 * L * t) := by ring_nf
  have hm_le : ((k+1:ℕ):ℝ) ≤ 2 * exp (sqrt 2 * L * t) := by push_cast; linarith
  have hm_pos : (0:ℝ) < ((k+1:ℕ):ℝ) := by positivity
  have hlogm : Real.log ((k+1:ℕ):ℝ) ≤ Real.log 2 + sqrt 2 * L * t := by
    calc Real.log ((k+1:ℕ):ℝ) ≤ Real.log (2 * exp (sqrt 2 * L * t)) := Real.log_le_log hm_pos hm_le
      _ = Real.log 2 + sqrt 2 * L * t := by
          rw [Real.log_mul (by norm_num) (exp_pos _).ne', Real.log_exp]
  -- the split point Y
  obtain ⟨J, hJ, hd⟩ := div_bound (k+1) ⌈exp (0.99 * t)⌉₊ (by omega)
  set Y := ⌈exp (0.99 * t)⌉₊ with hYdef
  have hYge : exp (0.99*t) ≤ (Y:ℝ) := Nat.le_ceil _
  have hYle : (Y:ℝ) < exp (0.99*t) + 1 := Nat.ceil_lt_add_one (exp_pos _).le
  have hYpos : (0:ℝ) < Y := lt_of_lt_of_le (exp_pos _) hYge
  have hlogY : 0.99 * t ≤ Real.log Y := by
    rw [← Real.log_exp (0.99*t)]
    exact Real.log_le_log (exp_pos _) hYge
  have hJ' : (J:ℝ) * Real.log Y ≤ Real.log ((k+1:ℕ):ℝ) := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by positivity)
    exact_mod_cast hJ
  have hJ0 : (0:ℝ) ≤ J := Nat.cast_nonneg J
  have hJt : (J:ℝ) * (0.99 * t) ≤ Real.log 2 + sqrt 2 * L * t :=
    le_trans (mul_le_mul_of_nonneg_left hlogY hJ0) (le_trans hJ' hlogm)
  -- exponent bound A = log2 m
  have hA1 : ((Nat.log 2 (k+1) : ℕ):ℝ) * Real.log 2 ≤ Real.log ((k+1:ℕ):ℝ) := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by positivity)
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : k+1 ≠ 0)
  have hLt : 3 * t + 2 ≤ L := by
    rw [← hLe]
    have := Real.pow_div_factorial_le_exp _ ht0.le 2
    norm_num [Nat.factorial] at this
    nlinarith
  have hA2 : (((Nat.log 2 (k+1) + 1 : ℕ)) : ℝ) ≤ exp (2*t) := by
    have hL2 : exp (2*t) = L * L := by rw [show 2*t = t + t by ring, exp_add, hLe]
    rw [hL2]
    have hA0 : (0:ℝ) ≤ ((Nat.log 2 (k+1) : ℕ):ℝ) := Nat.cast_nonneg _
    have hc : ((Nat.log 2 (k+1) : ℕ):ℝ) * 0.69 ≤ 0.7 + 1.4143 * L * t := by
      have h1 : ((Nat.log 2 (k+1) : ℕ):ℝ) * 0.69 ≤ ((Nat.log 2 (k+1) : ℕ):ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_left (by linarith) hA0
      have h2 : sqrt 2 * L * t ≤ 1.4143 * L * t := by
        have : 0 ≤ L * t := by positivity
        nlinarith
      linarith
    push_cast
    nlinarith
  -- assemble
  have hdR : (((k+1).divisors.card : ℕ) : ℝ) ≤ (((Nat.log 2 (k+1) + 1 : ℕ)) : ℝ)^Y * 2^J := by
    exact_mod_cast hd
  have hAY : (((Nat.log 2 (k+1) + 1 : ℕ)) : ℝ)^Y ≤ exp (Y * (2*t)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) hA2 Y
  have h2J : (2:ℝ)^J = exp (J * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have hd2 : (((k+1).divisors.card : ℕ) : ℝ) ≤ exp (Y * (2*t) + J * Real.log 2) := by
    rw [exp_add, ← h2J]
    exact le_trans hdR (mul_le_mul_of_nonneg_right hAY (by positivity))
  -- Y * 2t ≤ 0.004 L
  have hbig := exp_big t ht2
  have he1 : 1 ≤ exp (0.99 * t) := one_le_exp (by positivity)
  have hYt : (Y:ℝ) * (2*t) ≤ 0.004 * L := by
    have h1 : (Y:ℝ) * (2*t) ≤ 4 * t * exp (0.99 * t) := by nlinarith
    have h2 : exp (0.01 * t) * exp (0.99 * t) = L := by rw [← exp_add, ← hLe]; ring_nf
    have h3 : 1000 * t * exp (0.99 * t) ≤ exp (0.01 * t) * exp (0.99 * t) :=
      mul_le_mul_of_nonneg_right hbig (exp_pos _).le
    linarith
  -- J log 2 ≤ 0.991 L
  have hJl : (J:ℝ) * Real.log 2 ≤ 0.991 * L := by
    have hl20 : 0 < Real.log 2 := by linarith
    have hp : Real.log 2 * sqrt 2 ≤ 0.9804 := by nlinarith
    have hLt0 : 0 < L * t := by positivity
    have h1 : ((J:ℝ) * Real.log 2) * (0.99 * t) ≤ Real.log 2 * (Real.log 2 + sqrt 2 * L * t) := by
      have := mul_le_mul_of_nonneg_left hJt hl20.le
      linarith
    have h2 : Real.log 2 * (Real.log 2 + sqrt 2 * L * t) ≤ 0.49 + 0.9804 * (L * t) := by
      have : Real.log 2 * (sqrt 2 * L * t) = (Real.log 2 * sqrt 2) * (L * t) := by ring
      nlinarith
    have h3 : 0.49 + 0.9804 * (L * t) ≤ (0.991 * L) * (0.99 * t) := by nlinarith
    have h4 : ((J:ℝ) * Real.log 2) * (0.99 * t) ≤ (0.991 * L) * (0.99 * t) := by linarith
    exact le_of_mul_le_mul_right h4 (by positivity)
  calc (((k+1).divisors.card : ℕ) : ℝ) ≤ exp (Y * (2*t) + J * Real.log 2) := hd2
    _ ≤ exp (0.995 * L) := by
        apply exp_le_exp.mpr
        linarith

end A337497H1

theorem OMA.solution : OMA.R_oeis_a337497_R1.H1 := A337497H1.H1_holds
