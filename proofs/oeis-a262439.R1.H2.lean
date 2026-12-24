import OMAReductions.R_oeis_a262439_R1

/-!
An elementary Chebyshev bound and a finite prime-count certificate prove H2.
Released under the Apache 2.0 license.
-/

/-! An elementary factorial form of the improved Chebyshev lower bound. -/

open Finset

namespace TriangularPrimeBounds

private theorem floor_23530 (t : ℕ) :
    t + t / 30 ≤ 1 + t / 2 + t / 3 + t / 5 := by
  omega

theorem factorial_lcm_bound (n : ℕ) :
    n.factorial * (n / 30).factorial ∣
      Nat.lcmUpto n * (n / 2).factorial * (n / 3).factorial * (n / 5).factorial := by
  have hlcm : 0 < Nat.lcmUpto n := Nat.lcmUpto_pos n
  apply (Nat.factorization_le_iff_dvd (by positivity) (by positivity [Nat.lcmUpto_pos n])).mp
  intro p
  by_cases hp : p.Prime
  · simp only [Nat.factorization_mul (by positivity : n.factorial ≠ 0)
        (by positivity : (n / 30).factorial ≠ 0),
      Nat.factorization_mul (by positivity : Nat.lcmUpto n * (n / 2).factorial * (n / 3).factorial ≠ 0)
        (by positivity : (n / 5).factorial ≠ 0),
      Nat.factorization_mul (by positivity : Nat.lcmUpto n * (n / 2).factorial ≠ 0)
        (by positivity : (n / 3).factorial ≠ 0),
      Nat.factorization_mul (Nat.lcmUpto_ne_zero n) (by positivity : (n / 2).factorial ≠ 0),
      Finsupp.add_apply, Nat.factorization_lcmUpto n hp]
    have hf (d : ℕ) : ((n / d).factorial).factorization p =
        ∑ i ∈ Ico 1 (Nat.log p n + 1), (n / d) / p ^ i :=
      Nat.factorization_factorial hp ((Nat.log_mono_right (Nat.div_le_self n d)).trans_lt (Nat.lt_succ_self _))
    rw [Nat.factorization_factorial hp (Nat.lt_succ_self (Nat.log p n)), hf 30, hf 2, hf 3, hf 5]
    have hsum := Finset.sum_le_sum (s := Ico 1 (Nat.log p n + 1)) fun i hi =>
      floor_23530 (n / p ^ i)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel,
      smul_eq_mul, mul_one] at hsum
    simpa only [Nat.div_div_eq_div_mul, Nat.mul_comm, Nat.succ_eq_add_one] using hsum
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

theorem factorial_log_lower_psi (n : ℕ) :
    Real.log (n.factorial : ℝ) + Real.log ((n / 30).factorial : ℝ) -
      Real.log ((n / 2).factorial : ℝ) - Real.log ((n / 3).factorial : ℝ) -
      Real.log ((n / 5).factorial : ℝ) ≤ Chebyshev.psi n := by
  have hlcm : 0 < Nat.lcmUpto n := Nat.lcmUpto_pos n
  have hn := Nat.le_of_dvd (by positivity :
      0 < Nat.lcmUpto n * (n / 2).factorial * (n / 3).factorial * (n / 5).factorial)
    (factorial_lcm_bound n)
  have hnR : (n.factorial : ℝ) * (n / 30).factorial ≤
      (Nat.lcmUpto n : ℝ) * (n / 2).factorial * (n / 3).factorial * (n / 5).factorial := by
    exact_mod_cast hn
  have hlog := Real.log_le_log (by positivity : 0 < (n.factorial : ℝ) * (n / 30).factorial) hnR
  simp only [Real.log_mul (by positivity : (n.factorial : ℝ) ≠ 0)
      (by positivity : ((n / 30).factorial : ℝ) ≠ 0),
    Real.log_mul (by positivity : (Nat.lcmUpto n : ℝ) * (n / 2).factorial * (n / 3).factorial ≠ 0)
      (by positivity : ((n / 5).factorial : ℝ) ≠ 0),
    Real.log_mul (by positivity : (Nat.lcmUpto n : ℝ) * (n / 2).factorial ≠ 0)
      (by positivity : ((n / 3).factorial : ℝ) ≠ 0),
    Real.log_mul (by positivity : (Nat.lcmUpto n : ℝ) ≠ 0)
      (by positivity : ((n / 2).factorial : ℝ) ≠ 0)] at hlog
  rw [Chebyshev.psi_eq_log_lcmUpto]
  linarith

theorem factorial_log_lower_psi_mul30 (m : ℕ) :
    Real.log ((30 * m).factorial : ℝ) + Real.log (m.factorial : ℝ) -
      Real.log ((15 * m).factorial : ℝ) - Real.log ((10 * m).factorial : ℝ) -
      Real.log ((6 * m).factorial : ℝ) ≤ Chebyshev.psi (30 * m) := by
  have h30 : 30 * m / 30 = m := by omega
  have h2 : 30 * m / 2 = 15 * m := by omega
  have h3 : 30 * m / 3 = 10 * m := by omega
  have h5 : 30 * m / 5 = 6 * m := by omega
  simpa only [h30, h2, h3, h5, Nat.cast_mul, Nat.cast_ofNat] using
    factorial_log_lower_psi (30 * m)

end TriangularPrimeBounds

namespace TriangularPrimeBound

open Real

lemma log_factorial_lower (n : ℕ) (hn : 0 < n) :
    (n : ℝ) * log n - n ≤ log (n.factorial : ℝ) := by
  have h := Stirling.le_log_factorial_stirling (Nat.ne_of_gt hn)
  have hl : 0 ≤ log (n : ℝ) := log_nonneg (by exact_mod_cast hn)
  have hp : 0 ≤ log (2 * Real.pi) := log_nonneg (by linarith [Real.two_le_pi])
  linarith

lemma log_factorial_upper (n : ℕ) (hn : 0 < n) :
    log (n.factorial : ℝ) ≤ (n : ℝ) * log n - n + log n / 2 + 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have h := Stirling.log_stirlingSeq'_antitone (show 0 ≤ k by omega)
  change log (Stirling.stirlingSeq (k + 1)) ≤ log (Stirling.stirlingSeq 1) at h
  rw [Stirling.log_stirlingSeq_formula, Stirling.stirlingSeq_one] at h
  simp only [log_div (by positivity : rexp 1 ≠ 0) (by positivity : √(2 : ℝ) ≠ 0),
    log_exp, log_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h
  rw [log_mul (by norm_num) (by positivity), log_div (by positivity) (by positivity), log_exp] at h
  push_cast at h ⊢
  linarith

lemma chebyshev_coefficient :
    (138 : ℝ) / 5 ≤ 14 * log 2 + 9 * log 3 + 5 * log 5 := by
  linarith [Real.log_two_gt_d9, Real.log_three_gt_d9, Real.log_five_gt_d9]

end TriangularPrimeBound

namespace TriangularPrimeBound

open Real

lemma psi_mul30_lower (m : ℕ) (hm : 0 < m) :
    (23 : ℝ) / 25 * (30 * m) - 3 / 2 * log (30 * m) - 3 ≤
      Chebyshev.psi (30 * m) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have h0 := log_factorial_lower (30 * m) (by omega)
  have h1 := log_factorial_lower m hm
  have h2 := log_factorial_upper (15 * m) (by omega)
  have h3 := log_factorial_upper (10 * m) (by omega)
  have h5 := log_factorial_upper (6 * m) (by omega)
  have hq := TriangularPrimeBounds.factorial_log_lower_psi_mul30 m
  have hl2 : log (15 * (m : ℝ)) ≤ log (30 * m) :=
    log_le_log (by positivity) (by linarith)
  have hl3 : log (10 * (m : ℝ)) ≤ log (30 * m) :=
    log_le_log (by positivity) (by linarith)
  have hl5 : log (6 * (m : ℝ)) ≤ log (30 * m) :=
    log_le_log (by positivity) (by linarith)
  have hl30 : log (30 : ℝ) = log 2 + log 3 + log 5 := by
    rw [show (30 : ℝ) = 2 * 3 * 5 by norm_num,
      log_mul (by norm_num) (by norm_num), log_mul (by norm_num) (by norm_num)]
  have hl15 : log (15 : ℝ) = log 3 + log 5 := by
    rw [show (15 : ℝ) = 3 * 5 by norm_num, log_mul (by norm_num) (by norm_num)]
  have hl10 : log (10 : ℝ) = log 2 + log 5 := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num, log_mul (by norm_num) (by norm_num)]
  have hl6 : log (6 : ℝ) = log 2 + log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, log_mul (by norm_num) (by norm_num)]
  have hc := mul_le_mul_of_nonneg_right chebyshev_coefficient hmR.le
  norm_num only [Nat.cast_mul, Nat.cast_ofNat] at h0 h2 h3 h5 hq
  simp only [log_mul (by norm_num : (30 : ℝ) ≠ 0) hmR.ne',
    log_mul (by norm_num : (15 : ℝ) ≠ 0) hmR.ne',
    log_mul (by norm_num : (10 : ℝ) ≠ 0) hmR.ne',
    log_mul (by norm_num : (6 : ℝ) ≠ 0) hmR.ne',
    hl30, hl15, hl10, hl6] at h0 h2 h3 h5 hl2 hl3 hl5 ⊢
  nlinarith

lemma psi_lower (N : ℕ) (hN : 16384 ≤ N) :
    (229 : ℝ) / 250 * N ≤ Chebyshev.psi N := by
  let m := N / 30
  have hm : 0 < m := by dsimp [m]; omega
  have hmN : 30 * m ≤ N := by dsimp [m]; omega
  have hNm : N < 30 * m + 30 := by dsimp [m]; omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hNR : (16384 : ℝ) ≤ N := by exact_mod_cast hN
  have hmNR : (30 : ℝ) * m ≤ N := by exact_mod_cast hmN
  have hNmR : (N : ℝ) < 30 * m + 30 := by exact_mod_cast hNm
  have hq := psi_mul30_lower m hm
  have hmono : Chebyshev.psi (30 * (m : ℝ)) ≤ Chebyshev.psi N :=
    Chebyshev.psi_mono hmNR
  have hlog : log (30 * (m : ℝ)) ≤ log N :=
    log_le_log (by positivity) hmNR
  have htan := log_le_sub_one_of_pos (show (0 : ℝ) < N / 4096 by positivity)
  rw [log_div (by positivity) (by norm_num)] at htan
  have hl4096 : log (4096 : ℝ) ≤ 9 := by
    rw [show (4096 : ℝ) = 2 ^ 12 by norm_num, log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith [Real.log_two_lt_d9]
  have hlogN : log (N : ℝ) ≤ N / 4096 + 8 := by linarith
  nlinarith

lemma weighted_pi_large (N : ℕ) (hN : 16384 ≤ N) :
    (687 : ℝ) / 1000 * N ≤ (Nat.primeCounting N : ℝ) * log (Nat.primeCounting N) := by
  let t := √(√(N : ℝ))
  have hNR : (16384 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hs : (121 : ℝ) ≤ √(N : ℝ) := (le_sqrt (by norm_num) hNpos.le).mpr (by nlinarith)
  have ht : (11 : ℝ) ≤ t := (le_sqrt (by norm_num) (sqrt_nonneg _)).mpr (by nlinarith)
  have htpos : 0 < t := by linarith
  have ht2 : t ^ 2 = √(N : ℝ) := sq_sqrt (sqrt_nonneg _)
  have ht4 : t ^ 4 = N := by
    calc
      t ^ 4 = (t ^ 2) ^ 2 := by ring
      _ = (√(N : ℝ)) ^ 2 := by rw [ht2]
      _ = N := sq_sqrt hNpos.le
  have hlogt : log (N : ℝ) = 4 * log t := by
    dsimp [t]
    rw [log_sqrt (sqrt_nonneg _), log_sqrt hNpos.le]
    ring
  have htan := log_le_sub_one_of_pos (show 0 < t / 16 by positivity)
  rw [log_div htpos.ne' (by norm_num)] at htan
  have hl16 : log (16 : ℝ) ≤ 14 / 5 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith [Real.log_two_lt_d9]
  have hl : log (N : ℝ) ≤ (229 : ℝ) / 250 * t := by nlinarith
  have hp0 : (0 : ℝ) ≤ Nat.primeCounting N := Nat.cast_nonneg _
  have hp := (psi_lower N (by omega)).trans (Chebyshev.psi_le_primeCounting_mul_log N)
  have hp1 : t ^ 3 ≤ (Nat.primeCounting N : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hl hp0
    have hz : 0 ≤ ((Nat.primeCounting N : ℝ) - t ^ 3) * t := by nlinarith
    exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_right htpos).mp hz)
  have hpLog := log_le_log (by positivity : 0 < t ^ 3) hp1
  rw [log_pow] at hpLog
  norm_num only [Nat.cast_ofNat] at hpLog
  have hm := mul_le_mul_of_nonneg_left hpLog hp0
  rw [hlogt] at hp
  nlinarith

lemma triangular_large (n : ℕ) (hn : 200 ≤ n) :
    (n + 1 : ℝ) / 3 + 2 ≤
      (Nat.primeCounting (1 + n * (n + 1) / 2) : ℝ) *
        log (Nat.primeCounting (1 + n * (n + 1) / 2)) / n := by
  let N := 1 + n * (n + 1) / 2
  have hN : n * (n + 1) ≤ 2 * N := by dsimp [N]; omega
  have hnprod : 200 * (200 + 1) ≤ n * (n + 1) :=
    Nat.mul_le_mul hn (Nat.add_le_add_right hn 1)
  have hlarge : 16384 ≤ N := by omega
  have hNR : (n : ℝ) * (n + 1) ≤ 2 * N := by exact_mod_cast hN
  have hnR : (200 : ℝ) ≤ n := by exact_mod_cast hn
  have hp := weighted_pi_large N hlarge
  have hnpos : (0 : ℝ) < n := by linarith
  change ((n : ℝ) + 1) / 3 + 2 ≤
    (Nat.primeCounting N : ℝ) * log (Nat.primeCounting N) / n
  apply (le_div_iff₀ hnpos).mpr
  nlinarith [mul_nonneg hnpos.le (show (0 : ℝ) ≤ 61 * n - 11939 by linarith)]

end TriangularPrimeBound

namespace TriangularPrimeBounds

private def trialAux (p : ℕ) : ℕ → ℕ → Bool
  | 0, d => decide (p < d * d)
  | fuel + 1, d =>
      if p < d * d then true
      else decide (p % d ≠ 0) && trialAux p fuel (d + 1)

private theorem trialAux_sound (p fuel d : ℕ) (h : trialAux p fuel d = true) :
    ∀ m : ℕ, d ≤ m → m * m ≤ p → ¬m ∣ p := by
  induction fuel generalizing d with
  | zero =>
    simp only [trialAux, decide_eq_true_eq] at h
    intro m hdm hmp
    have := Nat.mul_self_le_mul_self hdm
    omega
  | succ fuel ih =>
    simp only [trialAux] at h
    split_ifs at h with hstop
    · intro m hdm hmp
      have := Nat.mul_self_le_mul_self hdm
      omega
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      intro m hdm hmp
      by_cases hmd : m = d
      · subst m
        simpa only [Nat.dvd_iff_mod_eq_zero] using h.1
      · exact ih (d + 1) h.2 m (by omega) hmp

private def trialPrime (p : ℕ) : Bool := decide (2 ≤ p) && trialAux p 160 2

private theorem trialPrime_sound (p : ℕ) (h : trialPrime p = true) : p.Prime := by
  simp only [trialPrime, Bool.and_eq_true, decide_eq_true_eq] at h
  refine Nat.prime_def_le_sqrt.mpr ⟨h.1, ?_⟩
  intro m hm hs
  exact trialAux_sound p 160 2 h.2 m hm
    ((Nat.mul_self_le_mul_self hs).trans (Nat.sqrt_le p))

private theorem count_trial_le (n : ℕ) :
    Nat.count (fun p => trialPrime p = true) (n + 1) ≤ Nat.primeCounting n := by
  apply Nat.count_mono_left
  intro p hp h
  exact trialPrime_sound p h

private def countBalanced : ℕ → ℕ → ℕ → ℕ
  | 0, start, len => if len = 0 then 0 else if trialPrime start = true then 1 else 0
  | depth + 1, start, len =>
      let half := 2 ^ depth
      if len ≤ half then countBalanced depth start len
      else countBalanced depth start half + countBalanced depth (start + half) (len - half)

private theorem countBalanced_eq (depth start len : ℕ) (hlen : len ≤ 2 ^ depth) :
    countBalanced depth start len = Nat.count (fun p => trialPrime (start + p) = true) len := by
  induction depth generalizing start len with
  | zero =>
    have : len = 0 ∨ len = 1 := by norm_num at hlen; omega
    rcases this with rfl | rfl <;> simp [countBalanced, Nat.count_one]
  | succ depth ih =>
    simp only [countBalanced]
    split_ifs with hsmall
    · exact ih start len hsmall
    · have hrem : len - 2 ^ depth ≤ 2 ^ depth := by
        rw [pow_succ] at hlen
        omega
      rw [ih start (2 ^ depth) (le_refl _), ih (start + 2 ^ depth) (len - 2 ^ depth) hrem]
      conv_rhs => rw [show len = 2 ^ depth + (len - 2 ^ depth) by omega, Nat.count_add]
      simp only [Nat.add_assoc]

private abbrev PrimeBlock := ℕ × ℕ × ℕ × ℕ

private def primeBlocks : List PrimeBlock :=
  [(64, 68, 313, 8), (69, 73, 358, 8), (74, 78, 403, 8),
   (79, 82, 446, 8), (83, 86, 487, 8), (87, 96, 531, 9),
   (97, 105, 640, 9), (106, 114, 747, 9), (115, 123, 859, 9),
   (124, 131, 982, 9), (132, 147, 1094, 10), (148, 162, 1337, 10),
   (163, 177, 1586, 10), (178, 192, 1857, 10), (193, 217, 2137, 11)]


private def blockCounts (start acc : ℕ) : List PrimeBlock → Bool
  | [] => true
  | b :: bs =>
      let stop := 2 + b.1 * (b.1 + 1) / 2
      let tally := acc + countBalanced 12 start (stop - start)
      decide (start ≤ stop ∧ stop - start ≤ 2 ^ 12 ∧ b.2.2.1 ≤ tally) && blockCounts stop b.2.2.1 bs

private theorem blockCounts_sound (start acc : ℕ) (bs : List PrimeBlock)
    (hacc : acc ≤ Nat.count Nat.Prime start) (h : blockCounts start acc bs = true) :
    ∀ b ∈ bs, b.2.2.1 ≤ Nat.primeCounting (1 + b.1 * (b.1 + 1) / 2) := by
  induction bs generalizing start acc with
  | nil => simp
  | cons b bs ih =>
    simp only [blockCounts, Bool.and_eq_true, decide_eq_true_eq] at h
    let stop := 2 + b.1 * (b.1 + 1) / 2
    let tally := acc + countBalanced 12 start (stop - start)
    have hstop : start ≤ stop := h.1.1
    have htally : tally ≤ Nat.count Nat.Prime stop := by
      dsimp [tally]
      rw [countBalanced_eq 12 start (stop - start) h.1.2.1]
      have hs : stop = start + (stop - start) := by omega
      conv_rhs => rw [hs, Nat.count_add]
      exact Nat.add_le_add hacc (Nat.count_mono_left (fun p hp hprime =>
        trialPrime_sound (start + p) hprime))
    intro c hc
    rcases List.mem_cons.mp hc with hcb | hcb
    · subst c
      have hb : b.2.2.1 ≤ Nat.count Nat.Prime stop := h.1.2.2.trans htally
      have hs : stop = 1 + b.1 * (b.1 + 1) / 2 + 1 := by dsimp [stop]; omega
      change b.2.2.1 ≤ Nat.count Nat.Prime (1 + b.1 * (b.1 + 1) / 2 + 1)
      rw [← hs]
      exact hb
    · exact ih stop b.2.2.1 (h.1.2.2.trans htally) h.2 c hcb

/- Each interval has its own kernel-checked certificate. The next interval starts
   from the certified lower bound, which may underestimate the true count. -/
private def segmentOK (start acc : ℕ) (b : PrimeBlock) : Bool :=
  let stop := 2 + b.1 * (b.1 + 1) / 2
  let tally := acc + countBalanced 12 start (stop - start)
  decide (start ≤ stop ∧ stop - start ≤ 2 ^ 12 ∧ b.2.2.1 ≤ tally)

private theorem prependOK {start acc : ℕ} {b : PrimeBlock} {bs : List PrimeBlock}
    (h : segmentOK start acc b = true)
    (ht : blockCounts (2 + b.1 * (b.1 + 1) / 2) b.2.2.1 bs = true) :
    blockCounts start acc (b :: bs) = true :=
  by
    simp only [blockCounts, Bool.and_eq_true]
    exact ⟨h, ht⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem piece0 : segmentOK 0 0 (64, 68, 313, 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem piece1 : segmentOK 2082 313 (69, 73, 358, 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem piece2 : segmentOK 2417 358 (74, 78, 403, 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem piece3 : segmentOK 2777 403 (79, 82, 446, 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem piece4 : segmentOK 3162 446 (83, 86, 487, 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem piece5 : segmentOK 3488 487 (87, 96, 531, 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem piece6 : segmentOK 3830 531 (97, 105, 640, 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem piece7 : segmentOK 4755 640 (106, 114, 747, 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem piece8 : segmentOK 5673 747 (115, 123, 859, 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem piece9 : segmentOK 6672 859 (124, 131, 982, 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem piece10 : segmentOK 7752 982 (132, 147, 1094, 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem piece11 : segmentOK 8780 1094 (148, 162, 1337, 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem piece12 : segmentOK 11028 1337 (163, 177, 1586, 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem piece13 : segmentOK 13368 1586 (178, 192, 1857, 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem piece14 : segmentOK 15933 1857 (193, 217, 2137, 11) = true := by
  decide +kernel

private theorem blockCounts_checked : blockCounts 0 0 primeBlocks = true :=
  (prependOK piece0
    (prependOK piece1
    (prependOK piece2
    (prependOK piece3
    (prependOK piece4
    (prependOK piece5
    (prependOK piece6
    (prependOK piece7
    (prependOK piece8
    (prependOK piece9
    (prependOK piece10
    (prependOK piece11
    (prependOK piece12
    (prependOK piece13
    (prependOK piece14
    rfl)))))))))))))))

set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
private theorem blocks_cover : ∀ n < 200, 64 ≤ n →
    primeBlocks.any (fun b => decide (b.1 ≤ n ∧ n ≤ b.2.1 ∧
      2 ^ b.2.2.2 ≤ b.2.2.1 ∧
      100 * b.2.1 * (b.2.1 + 7) ≤ 207 * b.2.2.1 * b.2.2.2)) = true := by
  decide +kernel

private theorem finite_block (n lo hi A r : ℕ) (hn : 0 < n)
    (hlo : lo ≤ n) (hhi : n ≤ hi)
    (hcount : A ≤ Nat.primeCounting (1 + lo * (lo + 1) / 2))
    (hr : 2 ^ r ≤ A) (hnum : 100 * hi * (hi + 7) ≤ 207 * A * r) :
    ((n : ℝ) + 1) / 3 + 2 ≤
      (Nat.primeCounting (1 + n * (n + 1) / 2) : ℝ) *
        Real.log (Nat.primeCounting (1 + n * (n + 1) / 2)) / n := by
  let P := Nat.primeCounting (1 + n * (n + 1) / 2)
  have hX : 1 + lo * (lo + 1) / 2 ≤ 1 + n * (n + 1) / 2 := by
    gcongr
  have hAP : A ≤ P := hcount.trans (Nat.monotone_primeCounting hX)
  have hpow : (2 : ℝ) ^ r ≤ P := by exact_mod_cast hr.trans hAP
  have hlog : (r : ℝ) * (69 / 100) ≤ Real.log P := by
    calc
      (r : ℝ) * (69 / 100) ≤ (r : ℝ) * Real.log 2 := by
        gcongr
        linarith [Real.log_two_gt_d9]
      _ = Real.log ((2 : ℝ) ^ r) := (Real.log_pow 2 r).symm
      _ ≤ Real.log P := Real.log_le_log (by positivity) hpow
  have hAP' : (A : ℝ) ≤ P := by exact_mod_cast hAP
  have hnum' : 100 * (hi : ℝ) * (hi + 7) ≤ 207 * A * r := by exact_mod_cast hnum
  have hhi' : (n : ℝ) ≤ hi := by exact_mod_cast hhi
  have hmul : (A : ℝ) * ((r : ℝ) * (69 / 100)) ≤ (P : ℝ) * Real.log P :=
    (mul_le_mul_of_nonneg_right hAP' (by positivity)).trans
      (mul_le_mul_of_nonneg_left hlog (by positivity))
  apply (le_div_iff₀ (show (0 : ℝ) < n by exact_mod_cast hn)).mpr
  change (((n : ℝ) + 1) / 3 + 2) * n ≤ (P : ℝ) * Real.log P
  have hquad : (n : ℝ) * (n + 7) ≤ (hi : ℝ) * (hi + 7) := by gcongr
  nlinarith

theorem finite_prime_count_bound (n : ℕ) (hn : 64 ≤ n) (hsmall : n < 200) :
    ((n : ℝ) + 1) / 3 + 2 ≤
      (Nat.primeCounting (1 + n * (n + 1) / 2) : ℝ) *
        Real.log (Nat.primeCounting (1 + n * (n + 1) / 2)) / n := by
  obtain ⟨b, hb, h⟩ := List.any_eq_true.mp (blocks_cover n hsmall hn)
  have hc : b.1 ≤ n ∧ n ≤ b.2.1 ∧ 2 ^ b.2.2.2 ≤ b.2.2.1 ∧
      100 * b.2.1 * (b.2.1 + 7) ≤ 207 * b.2.2.1 * b.2.2.2 := of_decide_eq_true h
  exact finite_block n b.1 b.2.1 b.2.2.1 b.2.2.2 (by omega) hc.1 hc.2.1
    (blockCounts_sound 0 0 primeBlocks (by simp) blockCounts_checked b hb) hc.2.2.1 hc.2.2.2

end TriangularPrimeBounds

theorem OMA.solution : OMA.R_oeis_a262439_R1.H2 := by
  intro n hn
  change ((n : ℝ) + 1) / 3 + 2 ≤
    (Nat.primeCounting (1 + n * (n + 1) / 2) : ℝ) *
      Real.log (Nat.primeCounting (1 + n * (n + 1) / 2)) / n
  by_cases hsmall : n < 200
  · exact TriangularPrimeBounds.finite_prime_count_bound n hn hsmall
  · exact TriangularPrimeBound.triangular_large n (by omega)
