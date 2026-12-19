import OMAReductions.R_mse_511808_R1

-- Credit: @Oceanswave

/-!
# Proof of `mse-511808.R1.H3`

We prove the Chebyshev–Mertens lower bound
`∃ c > 0, ∀ᶠ x in atTop, c * x / (log x)^2 ≤ π(x) * ∏_{2 < q ≤ (x+2)^{1/21}} (1 - 1 / (q - 1))`.
From `∏_{p ≤ N} p ^ (N / p) ∣ N! ≤ N^N` and Mathlib's `Chebyshev.theta_le_log4_mul_x`, we get
`∑_{p ≤ N} (log p) / p ≤ log N + log 4`. Discrete Abel summation then gives
`∑_{3 ≤ p ≤ N} 1 / p ≤ log(log N) + 3`, whence `∏_{3 ≤ q ≤ N} (1 - 1 / (q - 1)) ≥ exp(-5) / log N`.
Enlarging the product to `3 ≤ q ≤ x + 2` and multiplying by `Chebyshev.pi_ge` closes the proof.
-/

namespace OMAProof.Mse511808H3

open Finset Filter

private lemma prime_pow_div_dvd_factorial {p N : ℕ} (hp : p.Prime) :
    p ^ (N / p) ∣ N.factorial := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.factorial_succ]
    have hdm : p * (N / p) + N % p = N := Nat.div_add_mod N p
    have hmod : N % p < p := Nat.mod_lt N hp.pos
    by_cases hd : p ∣ N + 1
    · obtain ⟨k, hk⟩ := hd
      have h1 : N / p < k := lt_of_mul_lt_mul_left (by omega : p * (N / p) < p * k) (Nat.zero_le p)
      have h2 : k ≤ N / p + 1 :=
        le_of_mul_le_mul_left (by rw [Nat.mul_add, mul_one]; omega : p * k ≤ p * (N / p + 1)) hp.pos
      have hq : (N + 1) / p = N / p + 1 := by
        rw [hk, Nat.mul_div_cancel_left _ hp.pos]; omega
      rw [hq, pow_succ']; exact Nat.mul_dvd_mul ⟨k, hk⟩ ih
    · have hlt : N % p + 1 < p := by
        by_contra hge; exact hd ⟨N / p + 1, by rw [Nat.mul_add, mul_one]; omega⟩
      have hq : (N + 1) / p = N / p := by
        rw [show N + 1 = (N % p + 1) + p * (N / p) by omega,
          Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt hlt, zero_add]
      rw [hq]; exact dvd_mul_of_dvd_right ih (N + 1)

private lemma prod_prime_pow_dvd {s : Finset ℕ} {f : ℕ → ℕ} {M : ℕ}
    (hp : ∀ p ∈ s, p.Prime) (hd : ∀ p ∈ s, p ^ f p ∣ M) : (∏ p ∈ s, p ^ f p) ∣ M := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons]
    have hap : a.Prime := hp a (Finset.mem_cons.mpr (Or.inl rfl))
    have hcop : (a ^ f a).Coprime (∏ p ∈ s, p ^ f p) := Nat.Coprime.prod_right fun p hp' =>
      ((Nat.coprime_primes hap (hp p (Finset.mem_cons.mpr (Or.inr hp')))).mpr
        (fun h => ha (h ▸ hp'))).pow _ _
    exact hcop.mul_dvd_of_dvd_of_dvd (hd a (Finset.mem_cons.mpr (Or.inl rfl)))
      (ih (fun p hp' => hp p (Finset.mem_cons.mpr (Or.inr hp')))
          (fun p hp' => hd p (Finset.mem_cons.mpr (Or.inr hp'))))

private lemma sum_log_div_prime_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ p ∈ Nat.primesLE N, Real.log (p : ℝ) / (p : ℝ) ≤ Real.log (N : ℝ) + Real.log 4 := by
  have hdvd : (∏ p ∈ Nat.primesLE N, p ^ (N / p)) ∣ N.factorial :=
    prod_prime_pow_dvd (fun _ hp => Nat.prime_of_mem_primesLE hp)
      (fun _ hp => prime_pow_div_dvd_factorial (Nat.prime_of_mem_primesLE hp))
  have hle_real : (∏ p ∈ Nat.primesLE N, (p : ℝ) ^ (N / p)) ≤ (N : ℝ) ^ N := by
    exact_mod_cast (Nat.le_of_dvd (Nat.factorial_pos N) hdvd).trans (Nat.factorial_le_pow N)
  have hlog := Real.log_le_log (Finset.prod_pos fun _ hp =>
    pow_pos (Nat.cast_pos.mpr (Nat.prime_of_mem_primesLE hp).pos) _) hle_real
  rw [Real.log_prod fun _ hp => pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primesLE hp).ne_zero),
      Real.log_pow] at hlog
  simp_rw [Real.log_pow] at hlog
  have hstep : ∑ p ∈ Nat.primesLE N, ((N : ℝ) / (p : ℝ) - 1) * Real.log (p : ℝ) ≤
      ∑ p ∈ Nat.primesLE N, ((N / p : ℕ) : ℝ) * Real.log (p : ℝ) := Finset.sum_le_sum fun p hp => by
    have hp_prime := Nat.prime_of_mem_primesLE hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
    refine mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg (by exact_mod_cast hp_prime.one_le))
    have hdm := Nat.div_add_mod N p; have hmlt := Nat.mod_lt N hp_prime.pos
    have hreal : (N : ℝ) ≤ (p : ℝ) * ((N / p : ℕ) : ℝ) + (p : ℝ) := by
      exact_mod_cast (by omega : N ≤ p * (N / p) + p)
    rw [sub_le_iff_le_add, div_le_iff₀ hp_pos]
    linarith [show (((N / p : ℕ) : ℝ) + 1) * (p : ℝ) = (p : ℝ) * ((N / p : ℕ) : ℝ) + (p : ℝ) by ring]
  have hexpand : ∑ p ∈ Nat.primesLE N, ((N : ℝ) / (p : ℝ) - 1) * Real.log (p : ℝ) =
      (N : ℝ) * (∑ p ∈ Nat.primesLE N, Real.log (p : ℝ) / (p : ℝ)) -
        ∑ p ∈ Nat.primesLE N, Real.log (p : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
  have htheta : ∑ p ∈ Nat.primesLE N, Real.log (p : ℝ) ≤ Real.log 4 * (N : ℝ) := by
    rw [← Chebyshev.theta_eq_sum_primesLE_log]; exact Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg N)
  exact le_of_mul_le_mul_left (by linarith) (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < (N : ℝ))

private lemma sum_Ico_sub_eq {a b : ℕ} (hab : a ≤ b) (g : ℕ → ℝ) :
    ∑ k ∈ Finset.Ico a b, (g (k + 1) - g k) = g b - g a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih => rw [Finset.sum_Ico_succ_top hab, ih]; ring

private lemma abel_sum_Icc (a : ℕ → ℝ) (N : ℕ) (hN : 3 ≤ N) :
    ∑ k ∈ Finset.Icc 3 N, a k / Real.log (k : ℝ) =
      (∑ j ∈ Finset.Icc 3 N, a j) / Real.log (N : ℝ) +
        ∑ k ∈ Finset.Ico 3 N,
          (∑ j ∈ Finset.Icc 3 k, a j) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k : ℝ) + 1)) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega),
      Finset.sum_Ico_succ_top hN, ih]; push_cast; ring

private lemma sum_inv_primes_Icc_le (N : ℕ) (hN : 3 ≤ N) :
    ∑ p ∈ (Finset.Icc 3 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      Real.log (Real.log (N : ℝ)) + 3 := by
  let a : ℕ → ℝ := fun k => if k.Prime then Real.log (k : ℝ) / (k : ℝ) else 0
  have hrew : ∑ p ∈ (Finset.Icc 3 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) =
      ∑ k ∈ Finset.Icc 3 N, a k / Real.log (k : ℝ) := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun k hk => ?_
    dsimp only [a]; split_ifs with hp
    · have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by have := (Finset.mem_Icc.mp hk).1; omega : 1 < k)
      field_simp [(Real.log_pos hk1).ne', (by linarith : (k : ℝ) ≠ 0)]
    · simp
  have hB : ∀ k, 3 ≤ k → ∑ j ∈ Finset.Icc 3 k, a j ≤ Real.log (k : ℝ) + Real.log 4 := by
    intro k hk
    rw [show ∑ j ∈ Finset.Icc 3 k, a j =
        ∑ p ∈ (Finset.Icc 3 k).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) by rw [Finset.sum_filter]]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun p hp _ =>
      div_nonneg (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le))
        (Nat.cast_nonneg p))).trans (sum_log_div_prime_le k (by omega))
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp
    exact Nat.mem_primesLE.mpr ⟨hp.1.2, hp.2⟩
  have hlog3 : (1 : ℝ) < Real.log 3 := by
    rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hlogN : (1 : ℝ) < Real.log (N : ℝ) :=
    hlog3.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hN))
  have hhead : (∑ j ∈ Finset.Icc 3 N, a j) / Real.log (N : ℝ) ≤
      1 + Real.log 4 / Real.log (N : ℝ) := by
    calc (∑ j ∈ Finset.Icc 3 N, a j) / Real.log (N : ℝ)
        ≤ (Real.log (N : ℝ) + Real.log 4) / Real.log (N : ℝ) :=
          div_le_div_of_nonneg_right (hB N hN) (by linarith)
      _ = 1 + Real.log 4 / Real.log (N : ℝ) := by rw [add_div, div_self (by linarith)]
  have htail : ∑ k ∈ Finset.Ico 3 N,
      (∑ j ∈ Finset.Icc 3 k, a j) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k : ℝ) + 1)) ≤
      (Real.log (Real.log (N : ℝ)) - Real.log (Real.log 3)) +
        Real.log 4 * (1 / Real.log 3 - 1 / Real.log (N : ℝ)) := by
    have hterm : ∀ k ∈ Finset.Ico 3 N,
        (∑ j ∈ Finset.Icc 3 k, a j) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k : ℝ) + 1)) ≤
          (Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ))) +
            Real.log 4 * (-(1 / Real.log ((k + 1 : ℕ) : ℝ)) - -(1 / Real.log (k : ℝ))) := fun k hk => by
      have hk3 : 3 ≤ k := (Finset.mem_Ico.mp hk).1
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hlk_pos : 0 < Real.log (k : ℝ) := by
        linarith [hlog3.trans_le (Real.log_le_log (by norm_num) (show (3 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk3))]
      have hlk1 : Real.log (k : ℝ) ≤ Real.log ((k : ℝ) + 1) := Real.log_le_log hk_pos (by linarith)
      have hlk1_pos : 0 < Real.log ((k : ℝ) + 1) := by linarith
      have h1 := mul_le_mul_of_nonneg_right (hB k hk3)
        (sub_nonneg.mpr (one_div_le_one_div_of_le hlk_pos hlk1))
      have h2 : 1 - (Real.log ((k : ℝ) + 1) / Real.log (k : ℝ))⁻¹ ≤
          Real.log (Real.log ((k : ℝ) + 1)) - Real.log (Real.log (k : ℝ)) := by
        rw [← Real.log_div hlk1_pos.ne' hlk_pos.ne']
        exact Real.one_sub_inv_le_log_of_pos (div_pos hlk1_pos hlk_pos)
      have h3 : (Real.log (k : ℝ) + Real.log 4) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k : ℝ) + 1)) =
          (1 - (Real.log ((k : ℝ) + 1) / Real.log (k : ℝ))⁻¹) +
            Real.log 4 * (-(1 / Real.log ((k : ℝ) + 1)) - -(1 / Real.log (k : ℝ))) := by
        rw [inv_div]; field_simp [hlk_pos.ne', hlk1_pos.ne']; ring
      push_cast; linarith
    calc ∑ k ∈ Finset.Ico 3 N,
            (∑ j ∈ Finset.Icc 3 k, a j) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k : ℝ) + 1))
        ≤ (∑ k ∈ Finset.Ico 3 N, (Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ)))) +
          Real.log 4 * ∑ k ∈ Finset.Ico 3 N, (-(1 / Real.log ((k + 1 : ℕ) : ℝ)) - -(1 / Real.log (k : ℝ))) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_le_sum hterm
      _ = (Real.log (Real.log (N : ℝ)) - Real.log (Real.log 3)) +
          Real.log 4 * (1 / Real.log 3 - 1 / Real.log (N : ℝ)) := by
          rw [sum_Ico_sub_eq hN (fun k => Real.log (Real.log (k : ℝ))),
            sum_Ico_sub_eq hN (fun k => -(1 / Real.log (k : ℝ)))]; norm_num; ring
  have hlog4_le : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlog4_div3 : Real.log 4 * (1 / Real.log 3) ≤ 2 := by
    linarith [mul_le_mul_of_nonneg_left ((div_le_one (by linarith)).mpr hlog3.le)
      (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4))]
  have hll3_nn : 0 ≤ Real.log (Real.log 3) := Real.log_nonneg hlog3.le
  rw [hrew, abel_sum_Icc a N hN]
  linarith [show Real.log 4 * (1 / Real.log 3 - 1 / Real.log (N : ℝ)) =
    Real.log 4 * (1 / Real.log 3) - Real.log 4 / Real.log (N : ℝ) by ring]

private lemma prod_one_sub_inv_pred_ge (N : ℕ) (hN : 3 ≤ N) :
    Real.exp (-5) / Real.log (N : ℝ) ≤
      ∏ q ∈ (Finset.Icc 3 N).filter Nat.Prime, (1 - 1 / ((q : ℝ) - 1)) := by
  let S := (Finset.Icc 3 N).filter Nat.Prime
  let extra : ℕ → ℝ := fun k => if k = 3 then 1 else 2 * (1 / ((k : ℝ) - 2) - 1 / ((k : ℝ) - 1))
  have hpos : ∀ q ∈ S, 0 < 1 - 1 / ((q : ℝ) - 1) := fun q hq => by
    have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
    have hlt : (1 : ℝ) / ((q : ℝ) - 1) < 1 := (div_lt_one (by linarith : (0 : ℝ) < (q : ℝ) - 1)).mpr (by linarith)
    linarith
  have hterm : ∀ q ∈ S, -Real.log (1 - 1 / ((q : ℝ) - 1)) ≤ (1 : ℝ) / (q : ℝ) + extra q := by
    intro q hq
    have hq3N : 3 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
    dsimp only [extra]; by_cases hq3 : q = 3
    · subst hq3; rw [if_pos rfl, show (1 : ℝ) - 1 / (((3 : ℕ) : ℝ) - 1) = (2 : ℝ)⁻¹ by norm_num,
        Real.log_inv, neg_neg]
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); norm_num at this ⊢; linarith
    · rw [if_neg hq3]
      have hq4 : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 4 ≤ q)
      have hq0 : (0 : ℝ) < (q : ℝ) := by linarith
      have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
      have hq2 : (0 : ℝ) < (q : ℝ) - 2 := by linarith
      rw [show 1 - 1 / ((q : ℝ) - 1) = (((q : ℝ) - 1) / ((q : ℝ) - 2))⁻¹ by
        rw [inv_div]; field_simp [hq1.ne']; ring, Real.log_inv, neg_neg]
      have h1 := Real.log_le_sub_one_of_pos (div_pos hq1 hq2)
      have h2 : (1 / (q : ℝ) + 2 * (1 / ((q : ℝ) - 2) - 1 / ((q : ℝ) - 1))) -
            (((q : ℝ) - 1) / ((q : ℝ) - 2) - 1) = 2 / ((q : ℝ) * ((q : ℝ) - 1) * ((q : ℝ) - 2)) := by
        field_simp [hq0.ne', hq1.ne', hq2.ne']; ring
      have h3 : (0 : ℝ) ≤ 2 / ((q : ℝ) * ((q : ℝ) - 1) * ((q : ℝ) - 2)) := by positivity
      linarith
  have hextra_sum : ∑ q ∈ S, extra q ≤ 2 := by
    have hle1 : ∑ q ∈ S, extra q ≤ ∑ k ∈ Finset.Icc 3 N, extra k := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k hk _ => ?_
      have hk3 : 3 ≤ k := (Finset.mem_Icc.mp hk).1
      dsimp only [extra]; split_ifs with h
      · norm_num
      · have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 4 ≤ k)
        linarith [one_div_le_one_div_of_le (by linarith : (0 : ℝ) < (k : ℝ) - 2) (by linarith : (k : ℝ) - 2 ≤ (k : ℝ) - 1)]
    have hsplit : Finset.Icc 3 N = insert 3 (Finset.Icc 4 N) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have htail_le : ∑ k ∈ Finset.Icc 4 N, extra k ≤ 1 := by
      by_cases hN4 : 4 ≤ N
      · rw [show Finset.Icc 4 N = Finset.Ico 4 (N + 1) by ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega]
        have hcongr : ∑ k ∈ Finset.Ico 4 (N + 1), extra k =
            2 * ∑ k ∈ Finset.Ico 4 (N + 1), (-(1 / (((k + 1 : ℕ) : ℝ) - 2)) - -(1 / ((k : ℝ) - 2))) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk => ?_
          have hk4 : 4 ≤ k := (Finset.mem_Ico.mp hk).1
          dsimp only [extra]; rw [if_neg (by omega)]; push_cast; ring
        rw [hcongr, sum_Ico_sub_eq (by omega : 4 ≤ N + 1) (fun k => -(1 / ((k : ℝ) - 2)))]
        have hden_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) - 2 := by
          push_cast; linarith [show (4 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN4]
        have hinv_nn : 0 ≤ 1 / (((N + 1 : ℕ) : ℝ) - 2) := by positivity
        rw [show (1 : ℝ) / (((4 : ℕ) : ℝ) - 2) = 1 / 2 by norm_num]; linarith
      · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; norm_num
    rw [hsplit, Finset.sum_insert (by simp)] at hle1
    linarith [show extra 3 = 1 by simp [extra]]
  have hsum_neg : -∑ q ∈ S, Real.log (1 - 1 / ((q : ℝ) - 1)) ≤ Real.log (Real.log (N : ℝ)) + 5 := by
    rw [← Finset.sum_neg_distrib]
    calc ∑ q ∈ S, -Real.log (1 - 1 / ((q : ℝ) - 1))
        ≤ (∑ q ∈ S, (1 : ℝ) / (q : ℝ)) + ∑ q ∈ S, extra q := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum hterm
      _ ≤ (Real.log (Real.log (N : ℝ)) + 3) + 2 := add_le_add (sum_inv_primes_Icc_le N hN) hextra_sum
      _ = Real.log (Real.log (N : ℝ)) + 5 := by ring
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hexp_eq : Real.exp (-(Real.log (Real.log (N : ℝ)) + 5)) = Real.exp (-5) / Real.log (N : ℝ) := by
    rw [show -(Real.log (Real.log (N : ℝ)) + 5) = -5 + -Real.log (Real.log (N : ℝ)) by ring,
      Real.exp_add, Real.exp_neg (Real.log (Real.log (N : ℝ))), Real.exp_log hlogN_pos, div_eq_mul_inv]
  have hprod_eq : ∏ q ∈ S, (1 - 1 / ((q : ℝ) - 1)) =
      Real.exp (∑ q ∈ S, Real.log (1 - 1 / ((q : ℝ) - 1))) := by
    rw [Real.exp_sum]; exact Finset.prod_congr rfl fun q hq => (Real.exp_log (hpos q hq)).symm
  rw [← hexp_eq, hprod_eq]
  exact Real.exp_le_exp.mpr (by linarith)

end OMAProof.Mse511808H3

theorem OMA.solution : OMA.R_mse_511808_R1.H3 := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨Real.log 2 * Real.exp (-5) / 4, by positivity, Filter.eventually_atTop.mpr ⟨17, fun x hx => ?_⟩⟩
  have hxR : (17 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hlogx_pos : (0 : ℝ) < Real.log (x : ℝ) := Real.log_pos (by linarith)
  have hlog2_lb : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2); norm_num at this; linarith
  have hlog2_ub : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlogx1 : Real.log ((x : ℝ) + 1) ≤ (x : ℝ) * Real.log 2 / 2 := by
    have hdiv_pos : (0 : ℝ) < ((x : ℝ) + 1) / 8 := by linarith
    have hsplit : Real.log ((x : ℝ) + 1) = Real.log (((x : ℝ) + 1) / 8) + 3 * Real.log 2 := by
      rw [← show Real.log (8 : ℝ) = 3 * Real.log 2 by
        rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num,
        ← Real.log_mul hdiv_pos.ne' (by norm_num)]; congr 1; ring
    nlinarith [Real.log_le_sub_one_of_pos hdiv_pos]
  have hpi : (Real.log 2 / 2) * (x : ℝ) / Real.log (x : ℝ) ≤ (Nat.primeCounting x : ℝ) :=
    (div_le_div_of_nonneg_right (by linarith) hlogx_pos.le).trans (Chebyshev.pi_ge x)
  let Sx := (Finset.range (x + 3)).filter (fun q => q.Prime ∧ 2 < q ∧ q ^ 21 ≤ x + 2)
  have hsub : Sx ⊆ (Finset.Icc 3 (x + 2)).filter Nat.Prime := fun q hq => by
    simp only [Sx, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hq ⊢; exact ⟨⟨by omega, by omega⟩, hq.2.1⟩
  have hprod_sub : ∏ q ∈ (Finset.Icc 3 (x + 2)).filter Nat.Prime, (1 - 1 / ((q : ℝ) - 1)) ≤
      ∏ q ∈ Sx, (1 - 1 / ((q : ℝ) - 1)) := by
    refine Finset.prod_le_prod_of_subset_of_le_one hsub (fun q hq => ?_) (fun q hq _ => ?_)
    · have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
      have hle : (1 : ℝ) / ((q : ℝ) - 1) ≤ 1 := (div_le_one (by linarith : (0 : ℝ) < (q : ℝ) - 1)).mpr (by linarith)
      linarith
    · have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
      have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
      linarith [show (0 : ℝ) ≤ 1 / ((q : ℝ) - 1) by positivity]
  have hlogx2 : Real.log ((x + 2 : ℕ) : ℝ) ≤ 2 * Real.log (x : ℝ) := by
    calc Real.log ((x + 2 : ℕ) : ℝ) ≤ Real.log ((x : ℝ) ^ 2) :=
          Real.log_le_log (by push_cast; linarith) (by push_cast; nlinarith)
      _ = 2 * Real.log (x : ℝ) := by rw [Real.log_pow]; norm_num
  have hprod : (Real.exp (-5) / 2) / Real.log (x : ℝ) ≤ ∏ q ∈ Sx, (1 - 1 / ((q : ℝ) - 1)) :=
    calc (Real.exp (-5) / 2) / Real.log (x : ℝ)
        = Real.exp (-5) / (2 * Real.log (x : ℝ)) := by ring
      _ ≤ Real.exp (-5) / Real.log ((x + 2 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_left (Real.exp_pos (-5)).le (Real.log_pos (by push_cast; linarith)) hlogx2
      _ ≤ ∏ q ∈ (Finset.Icc 3 (x + 2)).filter Nat.Prime, (1 - 1 / ((q : ℝ) - 1)) :=
          OMAProof.Mse511808H3.prod_one_sub_inv_pred_ge (x + 2) (by omega)
      _ ≤ ∏ q ∈ Sx, (1 - 1 / ((q : ℝ) - 1)) := hprod_sub
  calc Real.log 2 * Real.exp (-5) / 4 * (x : ℝ) / Real.log (x : ℝ) ^ 2
      = ((Real.log 2 / 2) * (x : ℝ) / Real.log (x : ℝ)) * ((Real.exp (-5) / 2) / Real.log (x : ℝ)) := by ring
    _ ≤ (Nat.primeCounting x : ℝ) * ∏ q ∈ Sx, (1 - 1 / ((q : ℝ) - 1)) :=
        mul_le_mul hpi hprod (by positivity) (Nat.cast_nonneg _)
