import OMAReductions.R_oeis_a152451_R1

namespace OMA.P_oeis_a152451_R1_H1

open OMA.R_oeis_a152451_R1

private def allMaskN (N : ℕ) : ℕ := 2 ^ N - 1
private def allMask : ℕ := allMaskN 50001

private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
   73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151,
   157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223]

private def coverPrimes : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
   79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157,
   163, 173, 193, 211]

private def mults (p : ℕ) : ℕ :=
  (2 ^ (p * (50000 / p + 1)) - 2 ^ (2 * p)) / (2 ^ p - 1)

private def compMask : ℕ :=
  (smallPrimes.foldl (fun acc p => acc ||| mults p) 3) &&& allMask

private def primeMask : ℕ := allMask ^^^ compMask

private def covered : ℕ :=
  coverPrimes.foldl (fun acc p => acc ||| (primeMask * 2 ^ p)) 0

private def evenMask : ℕ := (2 ^ 50002 - 2 ^ 506) / 3

private theorem geom_sum_mul (p a b : ℕ) (hab : a ≤ b) :
    (∑ j ∈ Finset.Ico a b, 2 ^ (j * p)) * (2 ^ p - 1) = 2 ^ (b * p) - 2 ^ (a * p) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm, add_mul, ih]
    have h1 : 2 ^ (a * p) ≤ 2 ^ (m * p) := Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right p hm)
    have h3 : 2 ^ (m * p) * (2 ^ p - 1) = 2 ^ ((m + 1) * p) - 2 ^ (m * p) := by
      rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, add_mul, one_mul]
    rw [h3]
    have h4 : 2 ^ (m * p) ≤ 2 ^ ((m + 1) * p) :=
      Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right p (Nat.le_succ m))
    omega

private theorem geom_div_eq_sum (p a b : ℕ) (hp : 1 ≤ p) (hab : a ≤ b) :
    (2 ^ (b * p) - 2 ^ (a * p)) / (2 ^ p - 1) =
      ∑ j ∈ Finset.Ico a b, 2 ^ (j * p) := by
  have hpos : 0 < 2 ^ p - 1 := by
    have : 2 ≤ 2 ^ p := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ p := Nat.pow_le_pow_right (by omega) hp
    omega
  rw [← geom_sum_mul p a b hab, Nat.mul_div_cancel _ hpos]

private theorem geom_sum_lt (p a b : ℕ) (hp : 1 ≤ p) :
    ∑ j ∈ Finset.Ico a b, 2 ^ (j * p) < 2 ^ (b * p) := by
  induction b with
  | zero => simp
  | succ m ih =>
    by_cases h : a ≤ m
    · rw [Finset.sum_Ico_succ_top h]
      have h2 : 2 ^ (m * p) + 2 ^ (m * p) ≤ 2 ^ ((m + 1) * p) := by
        rw [← two_mul, ← pow_succ']
        apply Nat.pow_le_pow_right (by omega)
        rw [add_mul, one_mul]
        omega
      omega
    · have : Finset.Ico a (m + 1) = ∅ := Finset.Ico_eq_empty (by omega)
      rw [this, Finset.sum_empty]
      exact Nat.pow_pos (by omega)

private theorem testBit_geom_sum (p a b j : ℕ) (hp : 1 ≤ p) (ha : a ≤ j) (hb : j < b) :
    (∑ i ∈ Finset.Ico a b, 2 ^ (i * p)).testBit (j * p) = true := by
  induction b with
  | zero => omega
  | succ m ih =>
    have hm : a ≤ m := by omega
    rw [Finset.sum_Ico_succ_top hm]
    have hlt : ∑ i ∈ Finset.Ico a m, 2 ^ (i * p) < 2 ^ (m * p) := geom_sum_lt p a m hp
    have hadd : (∑ i ∈ Finset.Ico a m, 2 ^ (i * p)) + 2 ^ (m * p) =
        (∑ i ∈ Finset.Ico a m, 2 ^ (i * p)) ||| 2 ^ (m * p) := by
      have h1 : 2 ^ (m * p) * 1 + ∑ i ∈ Finset.Ico a m, 2 ^ (i * p) =
          (2 ^ (m * p) * 1) ||| (∑ i ∈ Finset.Ico a m, 2 ^ (i * p)) := by
        rw [Nat.two_pow_add_eq_or_of_lt hlt]
      rw [mul_one] at h1
      rw [add_comm, h1, Nat.or_comm]
    rw [hadd, Nat.testBit_or]
    by_cases hjm : j = m
    · subst hjm
      simp [Nat.testBit_two_pow_self]
    · have hjlt : j < m := by omega
      rw [ih hjlt]
      simp

private theorem testBit_mults (p k : ℕ) (hp : 2 ≤ p) (hdvd : p ∣ k) (hlt : p < k) (hle : k ≤ 50000) :
    (mults p).testBit k = true := by
  obtain ⟨j, rfl⟩ := hdvd
  have hj2 : 2 ≤ j := by
    by_contra h
    push Not at h
    have : j ≤ 1 := by omega
    nlinarith
  have hjb : j < 50000 / p + 1 := by
    have : j ≤ 50000 / p := Nat.le_div_iff_mul_le (by omega) |>.mpr (by rw [mul_comm]; exact hle)
    omega
  have h2b : 2 ≤ 50000 / p + 1 := by omega
  unfold mults
  rw [mul_comm p (50000 / p + 1), geom_div_eq_sum p 2 (50000 / p + 1) (by omega) h2b]
  rw [mul_comm]
  exact testBit_geom_sum p 2 (50000 / p + 1) j (by omega) hj2 hjb

private theorem testBit_foldl_or {α : Type*} (f : α → ℕ) (L : List α) (init k : ℕ) :
    (L.foldl (fun acc x => acc ||| f x) init).testBit k =
      (init.testBit k || L.any (fun x => (f x).testBit k)) := by
  induction L generalizing init with
  | nil => simp
  | cons a L ih =>
    simp only [List.foldl_cons, List.any_cons, ih, Nat.testBit_or, Bool.or_assoc]

private theorem testBit_allMaskN (N k : ℕ) : (allMaskN N).testBit k = decide (k < N) :=
  Nat.testBit_two_pow_sub_one N k

private theorem testBit_allMask (k : ℕ) : allMask.testBit k = decide (k < 50001) :=
  testBit_allMaskN 50001 k

private theorem mem_smallPrimes (p : ℕ) (hp : p.Prime) (hle : p ≤ 223) : p ∈ smallPrimes := by
  have h : ∀ n : Fin 224, n.1.Prime → n.1 ∈ smallPrimes := by decide +kernel
  exact h ⟨p, by omega⟩ hp

private theorem prime_of_testBit_primeMask (k : ℕ) (hk : primeMask.testBit k = true) : k.Prime := by
  unfold primeMask at hk
  rw [Nat.testBit_xor] at hk
  have hall : allMask.testBit k = true := by
    by_contra h
    have hf : allMask.testBit k = false := by cases h' : allMask.testBit k <;> simp_all
    have hcf : compMask.testBit k = false := by
      unfold compMask
      rw [Nat.testBit_and, hf, Bool.and_false]
    simp [hf, hcf] at hk
  have hk_lt : k < 50001 := by
    rw [testBit_allMask] at hall
    exact of_decide_eq_true hall
  have hcomp_false : compMask.testBit k = false := by
    rw [hall] at hk
    cases hc : compMask.testBit k <;> simp_all
  have hfold_false : (smallPrimes.foldl (fun acc p => acc ||| mults p) 3).testBit k = false := by
    unfold compMask at hcomp_false
    rw [Nat.testBit_and, hall, Bool.and_true] at hcomp_false
    exact hcomp_false
  rw [testBit_foldl_or] at hfold_false
  have h3 : (3 : ℕ).testBit k = false := by
    cases h : (3 : ℕ).testBit k <;> simp_all
  have hno_p : ∀ p ∈ smallPrimes, (mults p).testBit k = false := by
    intro p hp
    have hany : smallPrimes.any (fun p => (mults p).testBit k) = false := by
      cases h : smallPrimes.any (fun p => (mults p).testBit k) <;> simp_all
    by_contra hne
    have ht : (mults p).testBit k = true := by cases hm : (mults p).testBit k <;> simp_all
    have : smallPrimes.any (fun p => (mults p).testBit k) = true :=
      List.any_eq_true.mpr ⟨p, hp, ht⟩
    rw [this] at hany
    exact Bool.noConfusion hany
  have hk2 : 2 ≤ k := by
    by_contra hlt2
    interval_cases k
    · exact Bool.noConfusion ((show (3 : ℕ).testBit 0 = true by decide).symm.trans h3)
    · exact Bool.noConfusion ((show (3 : ℕ).testBit 1 = true by decide).symm.trans h3)
  by_contra hnp
  let p := k.minFac
  have hp_prime : p.Prime := Nat.minFac_prime (by omega)
  have hp_dvd : p ∣ k := Nat.minFac_dvd k
  have hp_sq : p * p ≤ k := by
    have := Nat.minFac_sq_le_self (by omega) hnp
    simpa [sq] using this
  have hp_lt : p < k := by
    have h2 : 2 ≤ p := hp_prime.two_le
    nlinarith
  have hp_le : p ≤ 223 := by
    by_contra hgt
    have : 224 ≤ p := by omega
    nlinarith
  have hp_mem : p ∈ smallPrimes := mem_smallPrimes p hp_prime hp_le
  have hmt : (mults p).testBit k = true :=
    testBit_mults p k hp_prime.two_le hp_dvd hp_lt (by omega)
  have hmf : (mults p).testBit k = false := hno_p p hp_mem
  rw [hmt] at hmf
  exact Bool.noConfusion hmf

private theorem testBit_evenMask (n : ℕ) (hlo : 506 ≤ n) (hhi : n ≤ 50000) (heven : Even n) :
    evenMask.testBit n = true := by
  obtain ⟨m, rfl⟩ := heven
  have hmn : m + m = m * 2 := by omega
  rw [hmn]
  unfold evenMask
  have h3 : (3 : ℕ) = 2 ^ 2 - 1 := by norm_num
  have h506 : (506 : ℕ) = 253 * 2 := by norm_num
  have h50002 : (50002 : ℕ) = 25001 * 2 := by norm_num
  rw [h3, h506, h50002, geom_div_eq_sum 2 253 25001 (by omega) (by omega)]
  exact testBit_geom_sum 2 253 25001 m (by omega) (by omega) (by omega)

private theorem covered_and_evenMask : (covered &&& evenMask) = evenMask := by
  decide +kernel

private theorem prime_of_mem_coverPrimes (p : ℕ) (hp : p ∈ coverPrimes) : p.Prime := by
  have h : ∀ q ∈ coverPrimes, q.Prime := by decide +kernel
  exact h p hp

private theorem goldbach_band (n : ℕ) (hlo : 506 ≤ n) (hhi : n ≤ 50000) (heven : Even n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = n := by
  have hev : evenMask.testBit n = true := testBit_evenMask n hlo hhi heven
  have hcov : covered.testBit n = true := by
    have h := congrArg (fun x => x.testBit n) covered_and_evenMask
    rw [Nat.testBit_and, hev, Bool.and_true] at h
    exact h
  unfold covered at hcov
  rw [testBit_foldl_or] at hcov
  simp only [Nat.zero_testBit, Bool.false_or, List.any_eq_true] at hcov
  obtain ⟨p, hp_mem, hp_bit⟩ := hcov
  rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft] at hp_bit
  have hp_le : p ≤ n := by
    by_contra hgt
    have : ¬ (n ≥ p) := by omega
    simp [this] at hp_bit
  have hq_bit : primeMask.testBit (n - p) = true := by
    simpa [hp_le] using hp_bit
  have hp_prime : p.Prime := prime_of_mem_coverPrimes p hp_mem
  have hq_prime : (n - p).Prime := prime_of_testBit_primeMask (n - p) hq_bit
  by_cases hle : p ≤ n - p
  · exact ⟨p, n - p, hp_prime, hq_prime, hle, by omega⟩
  · exact ⟨n - p, p, hq_prime, hp_prime, by omega, by omega⟩

private theorem log_prod_ge_one (n : ℕ) (hlo : 506 ≤ n) :
    1 ≤ (Real.log (n : ℝ)) ^ 2 * Real.log (Real.log (n : ℝ)) := by
  have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he3 : Real.exp 3 < (n : ℝ) := by
    have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h3]
    have hpow : (Real.exp 1) ^ 3 < (3 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
    have hn : (27 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 27 ≤ n by omega)
    linarith [show (3 : ℝ) ^ 3 = 27 by norm_num]
  have hlog_ge3 : (3 : ℝ) ≤ Real.log (n : ℝ) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    exact he3.le
  have hloglog_ge1 : (1 : ℝ) ≤ Real.log (Real.log (n : ℝ)) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith
  nlinarith

end OMA.P_oeis_a152451_R1_H1

theorem OMA.solution : OMA.R_oeis_a152451_R1.H1 := by
  refine ⟨50000, by norm_num, fun n hlo hhi heven => ?_⟩
  obtain ⟨p, q, hp, hq, hpq, hsum⟩ := OMA.P_oeis_a152451_R1_H1.goldbach_band n hlo hhi heven
  refine ⟨p, q, hp, hq, hpq, hsum, ?_⟩
  have hlog := OMA.P_oeis_a152451_R1_H1.log_prod_ge_one n hlo
  have hple : (p : ℝ) ≤ 50000 := by
    have : p ≤ 50000 := by omega
    exact_mod_cast this
  nlinarith
