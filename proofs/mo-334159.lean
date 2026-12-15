import OMAStatements.S_mo_334159

open OMA.S_mo_334159
open Filter Topology MeasureTheory Finset

namespace OMA.P_mo_334159

open Classical

private lemma fin_Iio_zero {k : ℕ} : Finset.Iio (0 : Fin (k + 1)) = ∅ := by
  ext x; simp

/-! ### Section 1: Mertens First Theorem -/

private lemma log_factorial_ge (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * Real.log n - n ≤ Real.log (Nat.factorial n) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hlog_step : (k : ℝ) * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log k) ≤ 1 := by
      have h1 : Real.log ((k + 1 : ℕ) : ℝ) - Real.log k = Real.log (((k + 1 : ℕ) : ℝ) / k) :=
        (Real.log_div (by positivity) (by positivity)).symm
      rw [h1]
      have h2 := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < (k + 1 : ℕ)) hk_pos)
      have h3 : ((k + 1 : ℕ) : ℝ) / k - 1 = 1 / k := by
        push_cast; field_simp; ring
      rw [h3] at h2
      calc (k : ℝ) * Real.log (((k + 1 : ℕ) : ℝ) / k)
          ≤ (k : ℝ) * (1 / k) := mul_le_mul_of_nonneg_left h2 hk_pos.le
        _ = 1 := by field_simp
    push_cast at hlog_step ⊢
    linarith

private lemma log_factorial_le (n : ℕ) (hn : 1 ≤ n) :
    Real.log (Nat.factorial n) ≤ (n : ℝ) * Real.log n := by
  have h1 : (Nat.factorial n : ℝ) ≤ (n : ℝ) ^ n := by
    exact_mod_cast Nat.factorial_le_pow n
  calc Real.log (Nat.factorial n)
      ≤ Real.log ((n : ℝ) ^ n) := Real.log_le_log (by positivity) h1
    _ = (n : ℝ) * Real.log n := by rw [Real.log_pow]

private lemma log_factorial_eq_sum_factorization (n : ℕ) :
    Real.log (Nat.factorial n) =
      ∑ p ∈ Nat.primesLE n, ((Nat.factorial n).factorization p : ℝ) * Real.log p := by
  have hne : Nat.factorial n ≠ 0 := Nat.factorial_ne_zero n
  have hprod : (Nat.factorial n : ℝ) =
      ∏ p ∈ (Nat.factorial n).primeFactors, ((p : ℝ) ^ ((Nat.factorial n).factorization p)) := by
    have h := Nat.factorization_prod_pow_eq_self hne
    rw [Finsupp.prod] at h
    have h' : ((∏ p ∈ (Nat.factorial n).factorization.support,
        p ^ (Nat.factorial n).factorization p : ℕ) : ℝ) = (Nat.factorial n : ℝ) := by
      exact_mod_cast h
    rw [← h', Nat.support_factorization, Nat.cast_prod]
    exact Finset.prod_congr rfl fun p _ => by simp
  rw [hprod, Real.log_prod]
  · simp_rw [Real.log_pow]
    refine Finset.sum_subset ?_ ?_
    · intro p hp
      rw [Nat.mem_primeFactors] at hp
      rw [Nat.mem_primesLE]
      refine ⟨?_, hp.1⟩
      exact hp.1.dvd_factorial.mp hp.2.1
    · intro p _ hp
      rw [Nat.mem_primeFactors, not_and_or] at hp
      have : (Nat.factorial n).factorization p = 0 := by
        by_contra h0
        have hmem : p ∈ (Nat.factorial n).primeFactors := by
          rw [← Nat.support_factorization, Finsupp.mem_support_iff]
          exact h0
        rw [Nat.mem_primeFactors] at hmem
        exact hp.elim (fun h => h hmem.1) (fun h => h hmem.2)
      simp [this]
  · intro p hp
    have hp' := (Nat.mem_primeFactors.mp hp).1
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr hp'.ne_zero)

private lemma sum_log_div_mul_pred_le (n : ℕ) :
    ∑ p ∈ Nat.primesLE n, Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 8 := by
  have hterm : ∀ p ∈ Nat.primesLE n,
      Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) ≤
        8 * (1 / Real.sqrt (p - 1 : ℕ) - 1 / Real.sqrt p) := by
    intro p hp
    have hp_prime : p.Prime := (Nat.mem_primesLE.mp hp).2
    have hp2 : 2 ≤ p := hp_prime.two_le
    have hp_pos : (0 : ℝ) < p := by positivity
    have hpm1_pos : (0 : ℝ) < (p - 1 : ℕ) := by
      have : 1 ≤ p - 1 := by omega
      positivity
    have hpm1_cast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    have hlog : Real.log p ≤ 2 * Real.sqrt p := by
      have hsq : Real.log p = 2 * Real.log (Real.sqrt p) := by
        rw [Real.log_sqrt hp_pos.le]; ring
      rw [hsq]
      have hle := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hp_pos)
      linarith
    have hpm1_ge : (p : ℝ) / 2 ≤ (p : ℝ) - 1 := by
      have : (2 : ℝ) ≤ p := by exact_mod_cast hp2
      linarith
    have h1 : Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 4 / ((p : ℝ) * Real.sqrt p) := by
      have hden1 : (0 : ℝ) < (p : ℝ) * ((p : ℝ) - 1) := by nlinarith
      have hden2 : (0 : ℝ) < (p : ℝ) * Real.sqrt p := by positivity
      rw [div_le_div_iff₀ hden1 hden2]
      have hsqrt_sq : Real.sqrt p * Real.sqrt p = (p : ℝ) := Real.mul_self_sqrt hp_pos.le
      nlinarith
    have h2 : 1 / ((p : ℝ) * Real.sqrt p) ≤ 2 * (1 / Real.sqrt (p - 1 : ℕ) - 1 / Real.sqrt p) := by
      have hs1 : 0 < Real.sqrt (p - 1 : ℕ) := Real.sqrt_pos.mpr hpm1_pos
      have hs2 : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
      have hs_le : Real.sqrt (p - 1 : ℕ) ≤ Real.sqrt p := by
        apply Real.sqrt_le_sqrt
        rw [hpm1_cast]; linarith
      have hsq1 : Real.sqrt p * Real.sqrt p = (p : ℝ) := Real.mul_self_sqrt hp_pos.le
      have hsq2 : Real.sqrt (p - 1 : ℕ) * Real.sqrt (p - 1 : ℕ) = (p : ℝ) - 1 := by
        rw [Real.mul_self_sqrt hpm1_pos.le, hpm1_cast]
      have hdiff : (Real.sqrt p - Real.sqrt (p - 1 : ℕ)) * (Real.sqrt p + Real.sqrt (p - 1 : ℕ)) = 1 := by
        linear_combination hsq1 - hsq2
      have hsub : 1 / Real.sqrt (p - 1 : ℕ) - 1 / Real.sqrt p =
          (Real.sqrt p - Real.sqrt (p - 1 : ℕ)) / (Real.sqrt (p - 1 : ℕ) * Real.sqrt p) := by
        field_simp
      rw [hsub]
      have hprod_le : Real.sqrt (p - 1 : ℕ) * Real.sqrt p * (Real.sqrt p + Real.sqrt (p - 1 : ℕ)) ≤
          2 * (p : ℝ) * Real.sqrt p := by
        have : Real.sqrt (p - 1 : ℕ) * Real.sqrt p ≤ p := by nlinarith
        nlinarith
      have hmul := mul_le_mul_of_nonneg_left hprod_le
        (show 0 ≤ Real.sqrt p - Real.sqrt (p - 1 : ℕ) by linarith)
      have h3 : (Real.sqrt p - Real.sqrt (p - 1 : ℕ)) *
          (Real.sqrt (p - 1 : ℕ) * Real.sqrt p * (Real.sqrt p + Real.sqrt (p - 1 : ℕ))) =
          Real.sqrt (p - 1 : ℕ) * Real.sqrt p := by
        linear_combination (Real.sqrt (p - 1 : ℕ) * Real.sqrt p) * hdiff
      rw [← mul_div_assoc, div_le_div_iff₀ (mul_pos hp_pos hs2) (mul_pos hs1 hs2)]
      linarith
    have h4 : 4 / ((p : ℝ) * Real.sqrt p) = 4 * (1 / ((p : ℝ) * Real.sqrt p)) := by ring
    linarith
  calc ∑ p ∈ Nat.primesLE n, Real.log p / ((p : ℝ) * ((p : ℝ) - 1))
      ≤ ∑ p ∈ Nat.primesLE n, 8 * (1 / Real.sqrt (p - 1 : ℕ) - 1 / Real.sqrt p) :=
        Finset.sum_le_sum hterm
    _ ≤ ∑ m ∈ Finset.Icc 2 n, 8 * (1 / Real.sqrt (m - 1 : ℕ) - 1 / Real.sqrt m) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro p hp
          rw [Nat.mem_primesLE] at hp
          rw [Finset.mem_Icc]
          exact ⟨hp.2.two_le, hp.1⟩
        · intro m hm _
          rw [Finset.mem_Icc] at hm
          have h1 : 0 < Real.sqrt (m - 1 : ℕ) := Real.sqrt_pos.mpr (by
            have : 1 ≤ m - 1 := by omega
            positivity)
          have h2 : Real.sqrt (m - 1 : ℕ) ≤ Real.sqrt m := by
            apply Real.sqrt_le_sqrt
            exact_mod_cast Nat.sub_le m 1
          have : 1 / Real.sqrt m ≤ 1 / Real.sqrt (m - 1 : ℕ) :=
            one_div_le_one_div_of_le h1 h2
          linarith
    _ = 8 * ∑ m ∈ Finset.Icc 2 n, (1 / Real.sqrt (m - 1 : ℕ) - 1 / Real.sqrt m) := by
        rw [Finset.mul_sum]
    _ ≤ 8 := by
        have htel : ∀ k : ℕ, ∑ m ∈ Finset.Icc 2 k, (1 / Real.sqrt (m - 1 : ℕ) - 1 / Real.sqrt m) ≤ 1 := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            by_cases hk : k = 0
            · subst hk; simp
            · by_cases hk1 : k = 1
              · subst hk1
                simp only [Nat.reduceAdd, Finset.Icc_self, Finset.sum_singleton,
                  Nat.add_one_sub_one, Nat.cast_one, Real.sqrt_one, div_one]
                have : 0 ≤ 1 / Real.sqrt 2 := by positivity
                linarith
              · have hk2 : 2 ≤ k := by omega
                have hIcc : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
                  ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                rw [hIcc, Finset.sum_insert (by simp)]
                have htel_eq : ∀ j : ℕ, 2 ≤ j →
                    ∑ m ∈ Finset.Icc 2 j, (1 / Real.sqrt (m - 1 : ℕ) - 1 / Real.sqrt m) =
                      1 - 1 / Real.sqrt j := by
                  intro j hj
                  induction j, hj using Nat.le_induction with
                  | base => simp
                  | succ r hr ihr =>
                    have hI : Finset.Icc 2 (r + 1) = insert (r + 1) (Finset.Icc 2 r) := by
                      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                    rw [hI, Finset.sum_insert (by simp), ihr]
                    simp only [Nat.add_one_sub_one]
                    ring
                rw [htel_eq k hk2]
                simp only [Nat.add_one_sub_one]
                have : 0 ≤ 1 / Real.sqrt (k + 1 : ℕ) := by positivity
                linarith
        nlinarith [htel n]

private lemma mertens_first_nat (n : ℕ) (hn : 1 ≤ n) :
    |∑ p ∈ Nat.primesLE n, Real.log p / p - Real.log n| ≤ 10 + Real.log 4 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlow_fac : ∀ p ∈ Nat.primesLE n,
      ((n : ℝ) / p - 1) * Real.log p ≤ ((Nat.factorial n).factorization p : ℝ) * Real.log p := by
    intro p hp
    have hp_le : p ≤ n := (Nat.mem_primesLE.mp hp).1
    have hp_prime : p.Prime := (Nat.mem_primesLE.mp hp).2
    have hlog_nonneg : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp_prime.one_lt.le)
    apply mul_le_mul_of_nonneg_right _ hlog_nonneg
    have hge_div : n / p ≤ (Nat.factorial n).factorization p := by
      rw [Nat.factorization_factorial hp_prime (Nat.lt_add_one (Nat.log p n))]
      have h1_mem : 1 ∈ Finset.Ico 1 (Nat.log p n + 1) := by
        rw [Finset.mem_Ico]
        exact ⟨le_rfl, Nat.lt_add_one_iff.mpr (Nat.log_pos hp_prime.one_lt hp_le)⟩
      calc n / p = n / p ^ 1 := by simp
        _ ≤ ∑ i ∈ Finset.Ico 1 (Nat.log p n + 1), n / p ^ i :=
          Finset.single_le_sum (f := fun i => n / p ^ i) (fun _ _ => Nat.zero_le _) h1_mem
    have hdiv_real : (n : ℝ) / p - 1 ≤ ((n / p : ℕ) : ℝ) := by
      have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_prime.pos
      have hmod : (n : ℝ) = ((n / p : ℕ) : ℝ) * p + ((n % p : ℕ) : ℝ) := by
        exact_mod_cast (Nat.div_add_mod' n p).symm
      have hrem : ((n % p : ℕ) : ℝ) < p := by
        exact_mod_cast Nat.mod_lt n hp_prime.pos
      rw [sub_le_iff_le_add, div_le_iff₀ hp_pos]
      linarith
    exact hdiv_real.trans (by exact_mod_cast hge_div)
  have hhigh_fac : ∀ p ∈ Nat.primesLE n,
      ((Nat.factorial n).factorization p : ℝ) * Real.log p ≤
        ((n : ℝ) / p + (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) * Real.log p := by
    intro p hp
    have hp_prime : p.Prime := (Nat.mem_primesLE.mp hp).2
    have hp2 : 2 ≤ p := hp_prime.two_le
    have hlog_nonneg : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp_prime.one_lt.le)
    apply mul_le_mul_of_nonneg_right _ hlog_nonneg
    have hsub := Nat.sub_one_mul_factorization_factorial (n := n) hp_prime
    have hle : (p - 1) * (Nat.factorial n).factorization p ≤ n := by
      rw [hsub]; exact Nat.sub_le _ _
    have hle_r : ((p : ℝ) - 1) * ((Nat.factorial n).factorization p : ℝ) ≤ n := by
      have : (((p - 1) * (Nat.factorial n).factorization p : ℕ) : ℝ) ≤ n := by exact_mod_cast hle
      rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one] at this
      exact this
    have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
      have : (2 : ℝ) ≤ p := by exact_mod_cast hp2
      linarith
    have hdiv_le : ((Nat.factorial n).factorization p : ℝ) ≤ (n : ℝ) / ((p : ℝ) - 1) :=
      (le_div_iff₀ hp1_pos).mpr (by linarith)
    have hsplit : (n : ℝ) / ((p : ℝ) - 1) = (n : ℝ) / p + (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
      have hp_ne : (p : ℝ) ≠ 0 := by positivity
      have hp1_ne : (p : ℝ) - 1 ≠ 0 := hp1_pos.ne'
      field_simp; ring
    linarith
  have hsum_low : (n : ℝ) * (∑ p ∈ Nat.primesLE n, Real.log p / p) - Chebyshev.theta n ≤
      Real.log (Nat.factorial n) := by
    rw [log_factorial_eq_sum_factorization, Chebyshev.theta_eq_sum_primesLE_log]
    have h1 := Finset.sum_le_sum hlow_fac
    have h2 : ∑ p ∈ Nat.primesLE n, ((n : ℝ) / p - 1) * Real.log p =
        (n : ℝ) * (∑ p ∈ Nat.primesLE n, Real.log p / p) - ∑ p ∈ Nat.primesLE n, Real.log p := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      ring
    linarith
  have hsum_high : Real.log (Nat.factorial n) ≤
      (n : ℝ) * (∑ p ∈ Nat.primesLE n, Real.log p / p) + 8 * n := by
    rw [log_factorial_eq_sum_factorization]
    have h1 := Finset.sum_le_sum hhigh_fac
    have h2 : ∑ p ∈ Nat.primesLE n,
        ((n : ℝ) / p + (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) * Real.log p =
        (n : ℝ) * (∑ p ∈ Nat.primesLE n, Real.log p / p) +
        (n : ℝ) * (∑ p ∈ Nat.primesLE n, Real.log p / ((p : ℝ) * ((p : ℝ) - 1))) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      ring
    have h3 := sum_log_div_mul_pred_le n
    nlinarith
  have htheta : Chebyshev.theta n ≤ Real.log 4 * n := Chebyshev.theta_le_log4_mul_x hn_pos.le
  have hfac_ge := log_factorial_ge n hn
  have hfac_le := log_factorial_le n hn
  have hupper : (n : ℝ) * (∑ p ∈ Nat.primesLE n, Real.log p / p - Real.log n) ≤
      (10 + Real.log 4) * n := by
    nlinarith
  have hlower : -(10 + Real.log 4) * n ≤
      (n : ℝ) * (∑ p ∈ Nat.primesLE n, Real.log p / p - Real.log n) := by
    have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    nlinarith
  rw [abs_le]
  constructor <;> nlinarith

private lemma mertens_first :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x →
      |∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log p / p - Real.log x| ≤ C := by
  refine ⟨12 + Real.log 4, by positivity, fun x hx => ?_⟩
  have hfl : 1 ≤ ⌊x⌋₊ := (Nat.one_le_floor_iff x).mpr hx
  have hnat := mertens_first_nat ⌊x⌋₊ hfl
  have hfl_pos : (0 : ℝ) < ⌊x⌋₊ := Nat.cast_pos.mpr hfl
  have hlog_diff : |Real.log x - Real.log ⌊x⌋₊| ≤ 1 := by
    have hle : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
    have hlt : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
    have hge0 : 0 ≤ Real.log x - Real.log ⌊x⌋₊ :=
      sub_nonneg.mpr (Real.log_le_log hfl_pos hle)
    rw [abs_of_nonneg hge0, ← Real.log_div (by linarith) hfl_pos.ne']
    have h1 := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < x) hfl_pos)
    have h2 : x / (⌊x⌋₊ : ℝ) - 1 ≤ 1 := by
      rw [sub_le_iff_le_add, div_le_iff₀ hfl_pos]
      have : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hfl
      linarith
    linarith
  have htri := abs_sub_le (∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log p / p) (Real.log ⌊x⌋₊) (Real.log x)
  rw [abs_sub_comm (Real.log ⌊x⌋₊) (Real.log x)] at htri
  linarith

private lemma mertens_interval {C : ℝ}
    (hC : ∀ x : ℝ, 1 ≤ x → |∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log p / p - Real.log x| ≤ C)
    {Y a b : ℝ} (hY : 1 < Y) (ha : 0 ≤ a) (hab : a ≤ b) :
    |∑ p ∈ (Nat.primesLE ⌊Y ^ b⌋₊).filter (fun p : ℕ => Y ^ a < (p : ℝ)),
        Real.log p / ((p : ℝ) * Real.log Y) - (b - a)| ≤ 2 * C / Real.log Y := by
  have hlogY : 0 < Real.log Y := Real.log_pos hY
  have hYa : 1 ≤ Y ^ a := Real.one_le_rpow hY.le ha
  have hYb : 1 ≤ Y ^ b := Real.one_le_rpow hY.le (ha.trans hab)
  have hYa_le_Yb : Y ^ a ≤ Y ^ b := Real.rpow_le_rpow_of_exponent_le hY.le hab
  have hsub : Nat.primesLE ⌊Y ^ a⌋₊ ⊆ Nat.primesLE ⌊Y ^ b⌋₊ := by
    intro p hp
    rw [Nat.mem_primesLE] at hp ⊢
    exact ⟨hp.1.trans (Nat.floor_mono hYa_le_Yb), hp.2⟩
  have hfilt : (Nat.primesLE ⌊Y ^ b⌋₊).filter (fun p : ℕ => Y ^ a < (p : ℝ)) =
      Nat.primesLE ⌊Y ^ b⌋₊ \ Nat.primesLE ⌊Y ^ a⌋₊ := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_sdiff, Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨hpb, hp⟩, hpa⟩
      refine ⟨⟨hpb, hp⟩, fun ⟨hpa', _⟩ => ?_⟩
      have : (p : ℝ) ≤ Y ^ a := (Nat.le_floor_iff (by linarith)).mp hpa'
      linarith
    · rintro ⟨⟨hpb, hp⟩, hnot⟩
      refine ⟨⟨hpb, hp⟩, ?_⟩
      by_contra hle
      push Not at hle
      exact hnot ⟨(Nat.le_floor_iff (by linarith)).mpr hle, hp⟩
  rw [hfilt]
  have hsum_eq : ∑ p ∈ Nat.primesLE ⌊Y ^ b⌋₊ \ Nat.primesLE ⌊Y ^ a⌋₊,
      Real.log p / ((p : ℝ) * Real.log Y) =
      (∑ p ∈ Nat.primesLE ⌊Y ^ b⌋₊, Real.log p / p -
        ∑ p ∈ Nat.primesLE ⌊Y ^ a⌋₊, Real.log p / p) / Real.log Y := by
    rw [Finset.sum_sdiff_eq_sub hsub, sub_div, Finset.sum_div, Finset.sum_div]
    simp only [div_div]
  rw [hsum_eq]
  have hba : b - a = (Real.log (Y ^ b) - Real.log (Y ^ a)) / Real.log Y := by
    rw [Real.log_rpow (by linarith), Real.log_rpow (by linarith)]
    field_simp
  rw [hba, ← sub_div, abs_div, abs_of_pos hlogY]
  apply div_le_div_of_nonneg_right _ hlogY.le
  have h1 := hC (Y ^ b) hYb
  have h2 := hC (Y ^ a) hYa
  have hrew : (∑ p ∈ Nat.primesLE ⌊Y ^ b⌋₊, Real.log p / p -
      ∑ p ∈ Nat.primesLE ⌊Y ^ a⌋₊, Real.log p / p) - (Real.log (Y ^ b) - Real.log (Y ^ a)) =
      (∑ p ∈ Nat.primesLE ⌊Y ^ b⌋₊, Real.log p / p - Real.log (Y ^ b)) -
      (∑ p ∈ Nat.primesLE ⌊Y ^ a⌋₊, Real.log p / p - Real.log (Y ^ a)) := by ring
  rw [hrew]
  exact (abs_sub _ _).trans (by linarith)

/-! ### Section 2: Squarefree Counting and Cofactor Counting -/

private lemma sum_moebius_sq_dvd (n : ℕ) (hn : 1 ≤ n) :
    (∑ d ∈ (Finset.Icc 1 n).filter (fun d => d ^ 2 ∣ n),
      (ArithmeticFunction.moebius d : ℝ)) = if Squarefree n then 1 else 0 := by
  have hne : n ≠ 0 := by omega
  let m := n.factorization.prod (fun p e => p ^ (e / 2))
  have hm_pos : 1 ≤ m := by
    have : m ≠ 0 := by
      dsimp only [m]
      rw [Finsupp.prod]
      exact Finset.prod_ne_zero_iff.mpr fun p hp =>
        pow_ne_zero _ (Nat.prime_of_mem_primeFactors (by rwa [← Nat.support_factorization])).ne_zero
    omega
  have hd_iff : ∀ d : ℕ, d ∈ (Finset.Icc 1 n).filter (fun d => d ^ 2 ∣ n) ↔ d ∈ m.divisors := by
    intro d
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hd1, _⟩, hd2⟩
      refine ⟨?_, by omega⟩
      have hd_ne : d ≠ 0 := by omega
      rw [← Nat.factorization_le_iff_dvd hd_ne (by omega)]
      intro p
      have hfac_m : m.factorization p = n.factorization p / 2 := by
        dsimp only [m]
        rw [Finsupp.prod]
        rw [Nat.factorization_prod (fun q hq =>
          pow_ne_zero _ (Nat.prime_of_mem_primeFactors (by rwa [← Nat.support_factorization])).ne_zero)]
        simp only [Finsupp.coe_finset_sum, Finset.sum_apply]
        by_cases hp : p ∈ n.factorization.support
        · rw [Finset.sum_eq_single p]
          · have hp_prime : p.Prime :=
              Nat.prime_of_mem_primeFactors (by rwa [← Nat.support_factorization])
            rw [hp_prime.factorization_pow, Finsupp.single_eq_same]
          · intro q hq hqp
            have hq_prime : q.Prime :=
              Nat.prime_of_mem_primeFactors (by rwa [← Nat.support_factorization])
            rw [hq_prime.factorization_pow, Finsupp.single_eq_of_ne hqp.symm]
          · intro h; exact absurd hp h
        · rw [Finset.sum_eq_zero]
          · rw [Finsupp.notMem_support_iff.mp hp]; simp
          · intro q hq
            have hq_prime : q.Prime :=
              Nat.prime_of_mem_primeFactors (by rwa [← Nat.support_factorization])
            have hqp : q ≠ p := fun h => hp (h ▸ hq)
            rw [hq_prime.factorization_pow, Finsupp.single_eq_of_ne hqp.symm]
      rw [hfac_m]
      have h2 := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hd_ne) hne).mpr hd2 p
      rw [Nat.factorization_pow] at h2
      simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at h2
      omega
    · rintro ⟨hdm, _⟩
      have hd_ne : d ≠ 0 := ne_zero_of_dvd_ne_zero (by omega) hdm
      have hd2 : d ^ 2 ∣ n := by
        rw [← Nat.factorization_le_iff_dvd (pow_ne_zero 2 hd_ne) hne]
        intro p
        have hfac_m : m.factorization p = n.factorization p / 2 := by
          dsimp only [m]
          rw [Finsupp.prod]
          rw [Nat.factorization_prod (fun q hq =>
            pow_ne_zero _ (Nat.prime_of_mem_primeFactors (by rwa [← Nat.support_factorization])).ne_zero)]
          simp only [Finsupp.coe_finset_sum, Finset.sum_apply]
          by_cases hp : p ∈ n.factorization.support
          · rw [Finset.sum_eq_single p]
            · have hp_prime : p.Prime :=
                Nat.prime_of_mem_primeFactors (by rwa [← Nat.support_factorization])
              rw [hp_prime.factorization_pow, Finsupp.single_eq_same]
            · intro q hq hqp
              have hq_prime : q.Prime :=
                Nat.prime_of_mem_primeFactors (by rwa [← Nat.support_factorization])
              rw [hq_prime.factorization_pow, Finsupp.single_eq_of_ne hqp.symm]
            · intro h; exact absurd hp h
          · rw [Finset.sum_eq_zero]
            · rw [Finsupp.notMem_support_iff.mp hp]; simp
            · intro q hq
              have hq_prime : q.Prime :=
                Nat.prime_of_mem_primeFactors (by rwa [← Nat.support_factorization])
              have hqp : q ≠ p := fun h => hp (h ▸ hq)
              rw [hq_prime.factorization_pow, Finsupp.single_eq_of_ne hqp.symm]
        have hle := (Nat.factorization_le_iff_dvd hd_ne (by omega)).mpr hdm p
        rw [hfac_m] at hle
        rw [Nat.factorization_pow]
        simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
        omega
      refine ⟨⟨by omega, ?_⟩, hd2⟩
      exact (Nat.le_self_pow (by norm_num : 2 ≠ 0) d).trans (Nat.le_of_dvd (by omega) hd2)
  have hset : (Finset.Icc 1 n).filter (fun d => d ^ 2 ∣ n) = m.divisors := by
    ext d; exact hd_iff d
  rw [hset]
  have hm_one : m = 1 ↔ Squarefree n := by
    rw [Nat.squarefree_iff_factorization_le_one hne]
    constructor
    · intro hm1 p
      have hfac_m : m.factorization p = n.factorization p / 2 := by
        dsimp only [m]
        rw [Finsupp.prod]
        rw [Nat.factorization_prod (fun q hq =>
          pow_ne_zero _ (Nat.prime_of_mem_primeFactors (by rwa [← Nat.support_factorization])).ne_zero)]
        simp only [Finsupp.coe_finset_sum, Finset.sum_apply]
        by_cases hp : p ∈ n.factorization.support
        · rw [Finset.sum_eq_single p]
          · have hp_prime : p.Prime :=
              Nat.prime_of_mem_primeFactors (by rwa [← Nat.support_factorization])
            rw [hp_prime.factorization_pow, Finsupp.single_eq_same]
          · intro q hq hqp
            have hq_prime : q.Prime :=
              Nat.prime_of_mem_primeFactors (by rwa [← Nat.support_factorization])
            rw [hq_prime.factorization_pow, Finsupp.single_eq_of_ne hqp.symm]
          · intro h; exact absurd hp h
        · rw [Finset.sum_eq_zero]
          · rw [Finsupp.notMem_support_iff.mp hp]; simp
          · intro q hq
            have hq_prime : q.Prime :=
              Nat.prime_of_mem_primeFactors (by rwa [← Nat.support_factorization])
            have hqp : q ≠ p := fun h => hp (h ▸ hq)
            rw [hq_prime.factorization_pow, Finsupp.single_eq_of_ne hqp.symm]
      rw [hm1, Nat.factorization_one, Finsupp.coe_zero, Pi.zero_apply] at hfac_m
      omega
    · intro hle
      dsimp only [m]
      rw [Finsupp.prod]
      apply Finset.prod_eq_one
      intro p _
      have := hle p
      have : n.factorization p / 2 = 0 := by omega
      rw [this, pow_zero]
  have hmu_int : (∑ d ∈ m.divisors, ArithmeticFunction.moebius d) = if m = 1 then 1 else 0 := by
    have h := congr_arg (fun f : ArithmeticFunction ℤ => f m) ArithmeticFunction.moebius_mul_coe_zeta
    simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
    exact h
  have hcast : (∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ)) =
      ((∑ d ∈ m.divisors, ArithmeticFunction.moebius d : ℤ) : ℝ) := by
    push_cast; rfl
  rw [hcast, hmu_int]
  by_cases hsq : Squarefree n
  · rw [if_pos (hm_one.mpr hsq), if_pos hsq]; simp
  · rw [if_neg (mt hm_one.mp hsq), if_neg hsq]; simp

private lemma tsum_split_gt {f : ℕ → ℝ} (hf : Summable f) (K : ℕ) :
    Summable (fun d : ℕ => if K < d then f d else 0) ∧
    ∑' d : ℕ, f d = ∑ d ∈ Finset.range (K + 1), f d + ∑' d : ℕ, (if K < d then f d else 0) := by
  have hs : Summable (fun d : ℕ => if K < d then f d else 0) :=
    Summable.of_norm_bounded hf.norm (fun d => by split_ifs <;> simp)
  refine ⟨hs, ?_⟩
  have h1 := hf.sum_add_tsum_nat_add (K + 1)
  have h2 := hs.sum_add_tsum_nat_add (K + 1)
  have hz : ∑ i ∈ Finset.range (K + 1), (if K < i then f i else 0) = 0 := by
    apply Finset.sum_eq_zero; intro i hi; rw [Finset.mem_range] at hi; rw [if_neg (by omega)]
  have hT : ∑' i : ℕ, f (i + (K + 1)) =
      ∑' i : ℕ, (if K < i + (K + 1) then f (i + (K + 1)) else 0) :=
    tsum_congr (fun d => by rw [if_pos (by omega)])
  linarith

private lemma sum_inv_sq_tail (K : ℕ) (hK : 1 ≤ K) :
    ∑' d : ℕ, (if K < d then (1 : ℝ) / (d : ℝ) ^ 2 else 0) ≤ 1 / (K : ℝ) := by
  have hsumm : Summable (fun d : ℕ => if K < d then (1 : ℝ) / (d : ℝ) ^ 2 else 0) := by
    apply Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
      (fun d => by split_ifs; exact le_rfl; positivity)
    exact Real.summable_one_div_nat_pow.mpr (by norm_num)
  apply Real.tsum_le_of_sum_range_le (fun _ => by split_ifs <;> positivity)
  intro N
  have hterm : ∀ d ∈ Finset.range N,
      (if K < d then (1 : ℝ) / (d : ℝ) ^ 2 else 0) ≤
        if K < d then (1 : ℝ) / (d - 1 : ℕ) - 1 / (d : ℝ) else 0 := by
    intro d _
    split_ifs with hd
    · have hd2 : 2 ≤ d := by omega
      have hdm1_pos : (0 : ℝ) < (d - 1 : ℕ) := by
        have : 1 ≤ d - 1 := by omega
        positivity
      have hd_pos : (0 : ℝ) < d := by positivity
      have hdm1_eq : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      rw [hdm1_eq] at hdm1_pos ⊢
      have hsub : 1 / ((d : ℝ) - 1) - 1 / (d : ℝ) = 1 / (((d : ℝ) - 1) * d) := by
        field_simp; ring
      rw [hsub]
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
    · exact le_rfl
  calc ∑ d ∈ Finset.range N, (if K < d then (1 : ℝ) / (d : ℝ) ^ 2 else 0)
      ≤ ∑ d ∈ Finset.range N, (if K < d then (1 : ℝ) / (d - 1 : ℕ) - 1 / (d : ℝ) else 0) :=
        Finset.sum_le_sum hterm
    _ ≤ 1 / (K : ℝ) := by
        induction N with
        | zero => simp
        | succ N ih =>
          by_cases hN : N ≤ K
          · rw [Finset.sum_eq_zero]
            · positivity
            · intro d hd
              rw [Finset.mem_range] at hd
              rw [if_neg (by omega)]
          · have htel : ∀ M : ℕ, K < M →
                ∑ d ∈ Finset.range (M + 1),
                  (if K < d then (1 : ℝ) / (d - 1 : ℕ) - 1 / (d : ℝ) else 0) =
                  1 / (K : ℝ) - 1 / (M : ℝ) := by
              intro M hM
              induction M, hM using Nat.le_induction with
              | base =>
                rw [Finset.sum_range_succ, Finset.sum_eq_zero]
                · simp
                · intro d hd
                  rw [Finset.mem_range] at hd
                  rw [if_neg (by omega)]
              | succ r hr ihr =>
                rw [Finset.sum_range_succ, ihr, if_pos (by omega)]
                simp only [Nat.add_one_sub_one]
                ring
            by_cases hNK : K < N
            · rw [htel N hNK]
              have : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
              linarith
            · omega

private lemma squarefree_count :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ Y : ℕ,
      |(((Finset.Icc 1 Y).filter Squarefree).card : ℝ) - c * (Y : ℝ)| ≤ C * Real.sqrt Y := by
  let f : ℕ → ℝ := fun d => if d = 0 then 0 else (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2
  have hf_bound : ∀ d : ℕ, ‖f d‖ ≤ 1 / (d : ℝ) ^ 2 := by
    intro d
    dsimp only [f]
    split_ifs with hd
    · rw [norm_zero]; positivity
    · rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ (d : ℝ))]
      have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
      exact div_le_div_of_nonneg_right hmu (by positivity)
  have hf_summ : Summable f :=
    Summable.of_norm_bounded (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)) hf_bound
  have htail_bound : ∀ K : ℕ, 1 ≤ K →
      |∑' d : ℕ, (if K < d then f d else 0)| ≤ 1 / (K : ℝ) := by
    intro K hK
    have hsumm_t := (tsum_split_gt hf_summ K).1
    have hsumm_b : Summable (fun d : ℕ => if K < d then (1 : ℝ) / (d : ℝ) ^ 2 else 0) :=
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).of_nonneg_of_le
        (fun _ => by split_ifs <;> positivity) (fun _ => by split_ifs; exact le_rfl; positivity)
    calc |∑' d : ℕ, (if K < d then f d else 0)|
        ≤ ∑' d : ℕ, ‖if K < d then f d else 0‖ := norm_tsum_le_tsum_norm hsumm_t.norm
      _ ≤ ∑' d : ℕ, (if K < d then (1 : ℝ) / (d : ℝ) ^ 2 else 0) := by
          apply hsumm_t.norm.tsum_le_tsum _ hsumm_b
          intro d
          split_ifs with hd
          · exact hf_bound d
          · simp
      _ ≤ 1 / (K : ℝ) := sum_inv_sq_tail K hK
  let c : ℝ := ∑' d, f d
  have hc_pos : 0 < c := by
    have hc_eq : c = ∑ d ∈ Finset.range (3 + 1), f d + ∑' d : ℕ, (if 3 < d then f d else 0) :=
      (tsum_split_gt hf_summ 3).2
    have hf0 : f 0 = 0 := by simp [f]
    have hf1 : f 1 = 1 := by simp [f]
    have hf2 : f 2 = -1 / 4 := by
      simp only [f, OfNat.ofNat_ne_zero, ↓reduceIte, ArithmeticFunction.moebius_apply_prime Nat.prime_two]
      norm_num
    have hf3 : f 3 = -1 / 9 := by
      simp only [f, OfNat.ofNat_ne_zero, ↓reduceIte, ArithmeticFunction.moebius_apply_prime Nat.prime_three]
      norm_num
    have hrange : ∑ d ∈ Finset.range (3 + 1), f d = f 0 + f 1 + f 2 + f 3 := by
      simp [Finset.sum_range_succ]
    have htail := (abs_le.mp (htail_bound 3 (by norm_num))).1
    push_cast at htail
    rw [hc_eq, hrange, hf0, hf1, hf2, hf3]
    linarith
  refine ⟨c, hc_pos, 3, by norm_num, fun Y => ?_⟩
  by_cases hY0 : Y = 0
  · subst hY0; simp
  have hY1 : 1 ≤ Y := by omega
  let K := Nat.sqrt Y
  have hK1 : 1 ≤ K := Nat.sqrt_pos.mpr (by omega)
  have hcard : (((Finset.Icc 1 Y).filter Squarefree).card : ℝ) =
      ∑ d ∈ Finset.Icc 1 K, (ArithmeticFunction.moebius d : ℝ) * ((Y / d ^ 2 : ℕ) : ℝ) := by
    have h1 : (((Finset.Icc 1 Y).filter Squarefree).card : ℝ) =
        ∑ n ∈ Finset.Icc 1 Y, (if Squarefree n then (1 : ℝ) else 0) := by
      rw [Finset.sum_boole]
    rw [h1]
    have h2 : ∑ n ∈ Finset.Icc 1 Y, (if Squarefree n then (1 : ℝ) else 0) =
        ∑ n ∈ Finset.Icc 1 Y, ∑ d ∈ (Finset.Icc 1 K).filter (fun d => d ^ 2 ∣ n),
          (ArithmeticFunction.moebius d : ℝ) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [Finset.mem_Icc] at hn
      rw [← sum_moebius_sq_dvd n hn.1]
      congr 1
      ext d
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hd1, hdn⟩, hd2⟩
        refine ⟨⟨hd1, ?_⟩, hd2⟩
        have hsq : d ^ 2 ≤ Y := (Nat.le_of_dvd (by omega) hd2).trans hn.2
        exact Nat.le_sqrt.mpr (by simpa [sq] using hsq)
      · rintro ⟨⟨hd1, hdK⟩, hd2⟩
        exact ⟨⟨hd1, (Nat.le_self_pow (by norm_num : 2 ≠ 0) d).trans (Nat.le_of_dvd (by omega) hd2)⟩, hd2⟩
    rw [h2]
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [Finset.mem_Icc] at hd
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 1
    have hcnt : ((Finset.Icc 1 Y).filter (fun n => d ^ 2 ∣ n)).card = Y / d ^ 2 := by
      have hbij : (Finset.Icc 1 Y).filter (fun n => d ^ 2 ∣ n) =
          (Finset.Icc 1 (Y / d ^ 2)).image (fun m => d ^ 2 * m) := by
        ext n
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
        constructor
        · rintro ⟨⟨hn1, hnY⟩, ⟨m, rfl⟩⟩
          have hd2_pos : 0 < d ^ 2 := pow_pos (by omega) 2
          refine ⟨m, ⟨?_, ?_⟩, rfl⟩
          · rcases Nat.eq_zero_or_pos m with hm0 | hm0
            · subst hm0; simp at hn1
            · exact hm0
          · exact (Nat.le_div_iff_mul_le hd2_pos).mpr (by linarith)
        · rintro ⟨m, ⟨hm1, hmY⟩, rfl⟩
          have hd2_pos : 0 < d ^ 2 := pow_pos (by omega) 2
          refine ⟨⟨by nlinarith, ?_⟩, ⟨m, rfl⟩⟩
          exact (Nat.le_div_iff_mul_le hd2_pos).mp hmY |> fun h => by linarith
      rw [hbij, Finset.card_image_of_injective]
      · simp
      · intro a b hab
        exact Nat.eq_of_mul_eq_mul_left (pow_pos (by omega) 2 : 0 < d ^ 2) hab
    exact_mod_cast hcnt
  rw [hcard]
  have hc_split : c = (∑ d ∈ Finset.Icc 1 K, f d) + ∑' d : ℕ, (if K < d then f d else 0) := by
    have hK_sum : c = ∑ d ∈ Finset.range (K + 1), f d + ∑' d : ℕ, (if K < d then f d else 0) :=
      (tsum_split_gt hf_summ K).2
    have hrange : ∑ d ∈ Finset.range (K + 1), f d = ∑ d ∈ Finset.Icc 1 K, f d := by
      rw [Finset.sum_range_eq_add_Ico _ (by omega : 0 < K + 1)]
      have : f 0 = 0 := by simp [f]
      rw [this, zero_add]
      congr 1 <;> (ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega)
    rw [← hrange]; exact hK_sum
  have hmain_err : |∑ d ∈ Finset.Icc 1 K, (ArithmeticFunction.moebius d : ℝ) * ((Y / d ^ 2 : ℕ) : ℝ) -
      (∑ d ∈ Finset.Icc 1 K, f d) * (Y : ℝ)| ≤ K := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    calc |∑ d ∈ Finset.Icc 1 K, ((ArithmeticFunction.moebius d : ℝ) * ((Y / d ^ 2 : ℕ) : ℝ) - f d * Y)|
        ≤ ∑ d ∈ Finset.Icc 1 K, |(ArithmeticFunction.moebius d : ℝ) * ((Y / d ^ 2 : ℕ) : ℝ) - f d * Y| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d ∈ Finset.Icc 1 K, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro d hd
          rw [Finset.mem_Icc] at hd
          have hd0 : d ≠ 0 := by omega
          simp only [f, hd0, ↓reduceIte]
          have hrew : (ArithmeticFunction.moebius d : ℝ) * ((Y / d ^ 2 : ℕ) : ℝ) -
              (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2 * Y =
              (ArithmeticFunction.moebius d : ℝ) * (((Y / d ^ 2 : ℕ) : ℝ) - (Y : ℝ) / (d : ℝ) ^ 2) := by ring
          rw [hrew, abs_mul]
          have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
          have hfl_err : |((Y / d ^ 2 : ℕ) : ℝ) - (Y : ℝ) / (d : ℝ) ^ 2| ≤ 1 := by
            have hd2_pos : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
            have hle1 : ((Y / d ^ 2 : ℕ) : ℝ) ≤ (Y : ℝ) / (d : ℝ) ^ 2 := by
              rw [le_div_iff₀ hd2_pos]
              exact_mod_cast Nat.div_mul_le_self Y (d ^ 2)
            have hle2 : (Y : ℝ) / (d : ℝ) ^ 2 - 1 ≤ ((Y / d ^ 2 : ℕ) : ℝ) := by
              rw [sub_le_iff_le_add, div_le_iff₀ hd2_pos]
              have hmod : (Y : ℝ) = ((Y / d ^ 2 : ℕ) : ℝ) * (d : ℝ) ^ 2 + ((Y % d ^ 2 : ℕ) : ℝ) := by
                exact_mod_cast (Nat.div_add_mod' Y (d ^ 2)).symm
              have hrem : ((Y % d ^ 2 : ℕ) : ℝ) < (d : ℝ) ^ 2 := by
                exact_mod_cast Nat.mod_lt Y (by positivity : 0 < d ^ 2)
              linarith
            rw [abs_le]; constructor <;> linarith
          calc |(ArithmeticFunction.moebius d : ℝ)| * |((Y / d ^ 2 : ℕ) : ℝ) - (Y : ℝ) / (d : ℝ) ^ 2|
              ≤ 1 * 1 := mul_le_mul hmu hfl_err (abs_nonneg _) zero_le_one
            _ = 1 := one_mul 1
      _ = K := by simp
  have htail_err : |∑' d, if K < d then f d else 0| * (Y : ℝ) ≤ 2 * Real.sqrt Y := by
    have ht1 : |∑' d, if K < d then f d else 0| ≤ 1 / (K : ℝ) := htail_bound K hK1
    have hK_ge : Real.sqrt Y / 2 ≤ K := by
      have hlt : Y < (K + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt Y
      have hlt_r : (Y : ℝ) < ((K : ℝ) + 1) ^ 2 := by exact_mod_cast hlt
      have hsq_le : Real.sqrt Y ≤ (K : ℝ) + 1 := by
        rw [Real.sqrt_le_left (by positivity)]
        exact hlt_r.le
      have hK_r : (1 : ℝ) ≤ K := by exact_mod_cast hK1
      linarith
    calc |∑' d, if K < d then f d else 0| * (Y : ℝ)
        ≤ (1 / (K : ℝ)) * (Y : ℝ) := mul_le_mul_of_nonneg_right ht1 (Nat.cast_nonneg Y)
      _ ≤ (1 / (Real.sqrt Y / 2)) * (Y : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg Y)
          exact one_div_le_one_div_of_le (by positivity) hK_ge
      _ = 2 * Real.sqrt Y := by
          have hsq : Real.sqrt Y * Real.sqrt Y = (Y : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg Y)
          have hpos : 0 < Real.sqrt Y := Real.sqrt_pos.mpr (by positivity)
          field_simp; linarith
  have hK_le : (K : ℝ) ≤ Real.sqrt Y := by
    rw [Real.le_sqrt (Nat.cast_nonneg K) (Nat.cast_nonneg Y)]
    exact_mod_cast Nat.sqrt_le' Y
  have hrew : ∑ d ∈ Finset.Icc 1 K, (ArithmeticFunction.moebius d : ℝ) * ((Y / d ^ 2 : ℕ) : ℝ) -
      c * (Y : ℝ) =
      (∑ d ∈ Finset.Icc 1 K, (ArithmeticFunction.moebius d : ℝ) * ((Y / d ^ 2 : ℕ) : ℝ) -
        (∑ d ∈ Finset.Icc 1 K, f d) * (Y : ℝ)) -
      (∑' d, if K < d then f d else 0) * (Y : ℝ) := by
    rw [hc_split]; ring
  rw [hrew]
  calc |(∑ d ∈ Finset.Icc 1 K, (ArithmeticFunction.moebius d : ℝ) * ((Y / d ^ 2 : ℕ) : ℝ) -
        (∑ d ∈ Finset.Icc 1 K, f d) * (Y : ℝ)) -
        (∑' d, if K < d then f d else 0) * (Y : ℝ)|
      ≤ |∑ d ∈ Finset.Icc 1 K, (ArithmeticFunction.moebius d : ℝ) * ((Y / d ^ 2 : ℕ) : ℝ) -
          (∑ d ∈ Finset.Icc 1 K, f d) * (Y : ℝ)| +
        |(∑' d, if K < d then f d else 0) * (Y : ℝ)| := abs_sub _ _
    _ = |∑ d ∈ Finset.Icc 1 K, (ArithmeticFunction.moebius d : ℝ) * ((Y / d ^ 2 : ℕ) : ℝ) -
          (∑ d ∈ Finset.Icc 1 K, f d) * (Y : ℝ)| +
        |∑' d, if K < d then f d else 0| * (Y : ℝ) := by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg Y : (0 : ℝ) ≤ (Y : ℝ))]
    _ ≤ K + 2 * Real.sqrt Y := add_le_add hmain_err htail_err
    _ ≤ 3 * Real.sqrt Y := by linarith

private lemma sample_count (sf : Bool) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ Y : ℕ,
      |(((Finset.Icc 1 Y).filter (sample sf)).card : ℝ) - c * (Y : ℝ)| ≤ C * Real.sqrt Y := by
  cases sf with
  | false =>
    refine ⟨1, zero_lt_one, 0, le_rfl, fun Y => ?_⟩
    have : (Finset.Icc 1 Y).filter (sample false) = Finset.Icc 1 Y := by
      ext n; simp [sample]
    rw [this]; simp
  | true =>
    obtain ⟨c, hc, C, hC, h⟩ := squarefree_count
    refine ⟨c, hc, C, hC, fun Y => ?_⟩
    have : (Finset.Icc 1 Y).filter (sample true) = (Finset.Icc 1 Y).filter Squarefree := by
      ext n; simp [sample]
    rw [this]; exact h Y

private lemma prob_sample_tendsto (sf : Bool) {c C : ℝ}
    (hcnt : ∀ Y : ℕ, |(((Finset.Icc 1 Y).filter (sample sf)).card : ℝ) - c * (Y : ℝ)| ≤ C * Real.sqrt Y) :
    Tendsto (fun X : ℕ => prob (sample sf) X / (X : ℝ)) atTop (𝓝 c) := by
  have hdiff : ∀ X : ℕ, 2 ≤ X →
      |prob (sample sf) X / (X : ℝ) - c| ≤ (C * Real.sqrt X + 1) / (X : ℝ) := by
    intro X hX
    have hX_pos : (0 : ℝ) < X := by positivity
    have hIcc : (Finset.Icc 1 X).filter (sample sf) =
        insert 1 ((Finset.Icc 2 X).filter (sample sf)) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
      constructor
      · rintro ⟨⟨h1, h2⟩, hs⟩
        by_cases hn1 : n = 1
        · exact Or.inl hn1
        · exact Or.inr ⟨⟨by omega, h2⟩, hs⟩
      · rintro (rfl | ⟨⟨h1, h2⟩, hs⟩)
        · exact ⟨⟨le_rfl, by omega⟩, fun _ => squarefree_one⟩
        · exact ⟨⟨by omega, h2⟩, hs⟩
    have hcard_eq : (((Finset.Icc 1 X).filter (sample sf)).card : ℝ) = prob (sample sf) X + 1 := by
      rw [hIcc, Finset.card_insert_of_notMem (by simp), prob]
      push_cast; ring
    have h1 := hcnt X
    rw [hcard_eq] at h1
    have h2 : |prob (sample sf) X - c * X| ≤ C * Real.sqrt X + 1 := by
      have : prob (sample sf) X - c * X = (prob (sample sf) X + 1 - c * X) - 1 := by ring
      rw [this]
      exact (abs_sub _ _).trans (by linarith [abs_one (α := ℝ)])
    have h3 : prob (sample sf) X / (X : ℝ) - c = (prob (sample sf) X - c * X) / (X : ℝ) := by
      field_simp
    rw [h3, abs_div, abs_of_pos hX_pos]
    exact div_le_div_of_nonneg_right h2 hX_pos.le
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlim : Tendsto (fun X : ℕ => (C * Real.sqrt X + 1) / (X : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun X : ℕ => C / Real.sqrt X + 1 / (X : ℝ)) atTop (𝓝 (0 + 0)) := by
      apply Tendsto.add
      · exact tendsto_const_nhds.div_atTop
          (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      · exact tendsto_one_div_atTop_nhds_zero_nat
    simp only [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with X hX
    have hX_pos : (0 : ℝ) < X := by positivity
    have hsq : Real.sqrt X * Real.sqrt X = (X : ℝ) := Real.mul_self_sqrt hX_pos.le
    have hsq_ne : Real.sqrt X ≠ 0 := (Real.sqrt_pos.mpr hX_pos).ne'
    field_simp
    linear_combination (-C) * hsq
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ε hε
  refine ⟨max N 2, fun X hX => ?_⟩
  rw [Real.dist_eq]
  have h1 := hdiff X (le_of_max_le_right hX)
  have h2 := hN X (le_of_max_le_left hX)
  rw [Real.dist_eq, sub_zero] at h2
  exact lt_of_le_of_lt h1 (lt_of_le_of_lt (le_abs_self _) h2)

private lemma cofactor_sample_count_ge (sf : Bool) {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hcnt : ∀ Y : ℕ, |(((Finset.Icc 1 Y).filter (sample sf)).card : ℝ) - c * (Y : ℝ)| ≤ C * Real.sqrt Y)
    {k : ℕ} (p : Fin k → ℕ) (hp_prime : ∀ i, (p i).Prime) (hp_inj : Function.Injective p)
    {Z : ℝ} (hZ : 0 < Z) (hp_ge : ∀ i, Z ≤ (p i : ℝ))
    (L U : ℕ) (hLU : L ≤ U) :
    c * ((U : ℝ) - (L : ℝ)) - 2 * C * Real.sqrt U - (k : ℝ) * (U : ℝ) / Z - c ≤
      (((Finset.Icc (L + 1) U).filter (fun m => sample sf ((∏ i, p i) * m))).card : ℝ) := by
  have hP_sf : Squarefree (∏ i, p i) := by
    have hprod : ∏ i, p i = ∏ q ∈ Finset.univ.image p, q := by
      rw [Finset.prod_image (fun a _ b _ h => hp_inj h)]
    rw [hprod]
    have hnd : ∀ s : Finset ℕ, (∀ q ∈ s, q.Prime) → Squarefree (∏ q ∈ s, q) := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp [squarefree_one]
      | insert a s ha ih =>
        rw [Finset.prod_insert ha]
        have ha_p : a.Prime := hs a (Finset.mem_insert_self a s)
        have hs_p : ∀ q ∈ s, q.Prime := fun q hq => hs q (Finset.mem_insert_of_mem hq)
        have hcop : Nat.Coprime a (∏ q ∈ s, q) := by
          rw [Nat.Prime.coprime_iff_not_dvd ha_p]
          intro hdvd
          obtain ⟨q, hqs, haq⟩ := ha_p.prime.exists_mem_finset_dvd hdvd
          have hq_p : q.Prime := hs_p q hqs
          have : a = q := (Nat.prime_dvd_prime_iff_eq ha_p hq_p).mp haq
          exact ha (this ▸ hqs)
        exact (Nat.squarefree_mul hcop).mpr ⟨ha_p.squarefree, ih hs_p⟩
    exact hnd _ (fun q hq => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq; exact hp_prime i)
  have hbad_le : (((Finset.Icc (L + 1) U).filter (fun m => sample sf m ∧ ¬ sample sf ((∏ i, p i) * m))).card : ℝ) ≤
      (k : ℝ) * (U : ℝ) / Z := by
    have hsub : (Finset.Icc (L + 1) U).filter (fun m => sample sf m ∧ ¬ sample sf ((∏ i, p i) * m)) ⊆
        Finset.univ.biUnion (fun i : Fin k => (Finset.Icc 1 U).filter (fun m => p i ∣ m)) := by
      intro m hm
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_biUnion, Finset.mem_univ, true_and] at hm ⊢
      rcases hm with ⟨⟨hmL, hmU⟩, hsm, hns⟩
      cases sf with
      | false => simp [sample] at hns
      | true =>
        simp only [sample, true_implies] at hsm hns
        have hnotcop : ¬ Nat.Coprime (∏ i, p i) m := fun hcop =>
          hns ((Nat.squarefree_mul hcop).mpr ⟨hP_sf, hsm⟩)
        have hnot_all : ¬ ∀ i : Fin k, ¬ (p i ∣ m) := by
          intro hall
          apply hnotcop
          apply Nat.Coprime.prod_left
          intro i _
          exact (hp_prime i).coprime_iff_not_dvd.mpr (hall i)
        push Not at hnot_all
        obtain ⟨i, hi⟩ := hnot_all
        exact ⟨i, ⟨by omega, hmU⟩, hi⟩
    have hcard_le : ((Finset.Icc (L + 1) U).filter (fun m => sample sf m ∧ ¬ sample sf ((∏ i, p i) * m))).card ≤
        ∑ i : Fin k, ((Finset.Icc 1 U).filter (fun m => p i ∣ m)).card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hcard_r : (((Finset.Icc (L + 1) U).filter (fun m => sample sf m ∧ ¬ sample sf ((∏ i, p i) * m))).card : ℝ) ≤
        ∑ i : Fin k, (((Finset.Icc 1 U).filter (fun m => p i ∣ m)).card : ℝ) := by
      exact_mod_cast hcard_le
    refine hcard_r.trans ?_
    calc ∑ i : Fin k, (((Finset.Icc 1 U).filter (fun m => p i ∣ m)).card : ℝ)
        ≤ ∑ _i : Fin k, (U : ℝ) / Z := by
          apply Finset.sum_le_sum
          intro i _
          have hdiv_card : ((Finset.Icc 1 U).filter (fun m => p i ∣ m)).card = U / p i := by
            have hbij : (Finset.Icc 1 U).filter (fun m => p i ∣ m) =
                (Finset.Icc 1 (U / p i)).image (fun r => p i * r) := by
              ext m
              simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
              constructor
              · rintro ⟨⟨hm1, hmU⟩, ⟨r, rfl⟩⟩
                refine ⟨r, ⟨?_, (Nat.le_div_iff_mul_le (hp_prime i).pos).mpr (by linarith)⟩, rfl⟩
                by_contra hr0; push Not at hr0
                have : r = 0 := by omega
                subst this; omega
              · rintro ⟨r, ⟨hr1, hrU⟩, rfl⟩
                have hp_pos := (hp_prime i).pos
                refine ⟨⟨by nlinarith, ?_⟩, ⟨r, rfl⟩⟩
                exact (Nat.le_div_iff_mul_le hp_pos).mp hrU |> fun h => by linarith
            rw [hbij, Finset.card_image_of_injective _ (fun a b hab =>
              Nat.eq_of_mul_eq_mul_left (hp_prime i).pos hab)]
            simp
          rw [hdiv_card]
          have h1 : ((U / p i : ℕ) : ℝ) ≤ (U : ℝ) / (p i : ℝ) := by
            rw [le_div_iff₀ (Nat.cast_pos.mpr (hp_prime i).pos)]
            exact_mod_cast Nat.div_mul_le_self U (p i)
          exact h1.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg U) hZ (hp_ge i))
      _ = (k : ℝ) * (U : ℝ) / Z := by simp [mul_div_assoc]
  have hdiff_set : ((Finset.Icc (L + 1) U).filter (sample sf)).card ≤
      ((Finset.Icc (L + 1) U).filter (fun m => sample sf ((∏ i, p i) * m))).card +
      ((Finset.Icc (L + 1) U).filter (fun m => sample sf m ∧ ¬ sample sf ((∏ i, p i) * m))).card := by
    have hsub : (Finset.Icc (L + 1) U).filter (sample sf) ⊆
        (Finset.Icc (L + 1) U).filter (fun m => sample sf ((∏ i, p i) * m)) ∪
        (Finset.Icc (L + 1) U).filter (fun m => sample sf m ∧ ¬ sample sf ((∏ i, p i) * m)) := by
      intro m hm
      simp only [Finset.mem_filter, Finset.mem_union] at hm ⊢
      by_cases h : sample sf ((∏ i, p i) * m)
      · exact Or.inl ⟨hm.1, h⟩
      · exact Or.inr ⟨hm.1, hm.2, h⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hdiff_r : (((Finset.Icc (L + 1) U).filter (sample sf)).card : ℝ) ≤
      (((Finset.Icc (L + 1) U).filter (fun m => sample sf ((∏ i, p i) * m))).card : ℝ) +
      (((Finset.Icc (L + 1) U).filter (fun m => sample sf m ∧ ¬ sample sf ((∏ i, p i) * m))).card : ℝ) := by
    exact_mod_cast hdiff_set
  have hIcc_split : (((Finset.Icc (L + 1) U).filter (sample sf)).card : ℝ) =
      (((Finset.Icc 1 U).filter (sample sf)).card : ℝ) -
      (((Finset.Icc 1 L).filter (sample sf)).card : ℝ) := by
    have hunion : (Finset.Icc 1 U).filter (sample sf) =
        (Finset.Icc 1 L).filter (sample sf) ∪ (Finset.Icc (L + 1) U).filter (sample sf) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union]
      constructor
      · rintro ⟨⟨h1, h2⟩, hs⟩
        by_cases hL : m ≤ L
        · exact Or.inl ⟨⟨h1, hL⟩, hs⟩
        · exact Or.inr ⟨⟨by omega, h2⟩, hs⟩
      · rintro (⟨⟨h1, h2⟩, hs⟩ | ⟨⟨h1, h2⟩, hs⟩)
        · exact ⟨⟨h1, h2.trans hLU⟩, hs⟩
        · exact ⟨⟨by omega, h2⟩, hs⟩
    have hdisj : Disjoint ((Finset.Icc 1 L).filter (sample sf))
        ((Finset.Icc (L + 1) U).filter (sample sf)) := by
      rw [Finset.disjoint_left]
      intro m hm1 hm2
      simp only [Finset.mem_filter, Finset.mem_Icc] at hm1 hm2
      omega
    have hcard_add := Finset.card_union_of_disjoint hdisj
    rw [← hunion] at hcard_add
    have hcard_add_r : (((Finset.Icc 1 U).filter (sample sf)).card : ℝ) =
        (((Finset.Icc 1 L).filter (sample sf)).card : ℝ) +
        (((Finset.Icc (L + 1) U).filter (sample sf)).card : ℝ) := by
      exact_mod_cast hcard_add
    linarith
  have hU_err := (abs_le.mp (hcnt U)).1
  have hL_err := (abs_le.mp (hcnt L)).2
  have hsqL : Real.sqrt L ≤ Real.sqrt U := Real.sqrt_le_sqrt (by exact_mod_cast hLU)
  nlinarith

/-! ### Section 3: Size-Biased Prime Weight Sum Bound -/

private noncomputable def pWeight {k : ℕ} (X : ℝ) (p : Fin k → ℕ) : ℝ :=
  ∏ i : Fin k, Real.log (p i) / (Real.log X - ∑ j ∈ Finset.Iio i, Real.log (p j))

private noncomputable def validTuples (k n : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset (fun _ : Fin k => n.primeFactors)).filter
    (fun p => Function.Injective p ∧ (∏ i, p i) ∣ n)

private lemma sum_log_primeFactors_le (n : ℕ) (hn : 1 ≤ n) :
    ∑ p ∈ n.primeFactors, Real.log p ≤ Real.log n := by
  have hprod_dvd : ∏ p ∈ n.primeFactors, p ∣ n := Nat.prod_primeFactors_dvd n
  have hprod_le : (∏ p ∈ n.primeFactors, (p : ℝ)) ≤ (n : ℝ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd (by omega) hprod_dvd
  have hprod_pos : 0 < ∏ p ∈ n.primeFactors, (p : ℝ) := by
    apply Finset.prod_pos
    intro p hp
    exact Nat.cast_pos.mpr (Nat.mem_primeFactors.mp hp).1.pos
  rw [← Real.log_prod (fun p hp => Nat.cast_ne_zero.mpr (Nat.mem_primeFactors.mp hp).1.ne_zero)]
  exact Real.log_le_log hprod_pos hprod_le

private lemma sum_pWeight_le_one : ∀ (k n : ℕ), 2 ≤ n →
    ∑ p ∈ validTuples k n, pWeight (n : ℝ) p ≤ 1
  | 0, n, _ => by
    simp only [validTuples, pWeight, Finset.univ_eq_empty, Finset.prod_empty]
    have hcard : ((Fintype.piFinset (fun _ : Fin 0 => n.primeFactors)).filter
        (fun p => Function.Injective p ∧ (1 : ℕ) ∣ n)).card ≤ 1 := by
      have : Fintype.card (Fin 0 → ℕ) = 1 := by simp
      calc _ ≤ (Fintype.piFinset (fun _ : Fin 0 => n.primeFactors)).card := Finset.card_filter_le _ _
        _ = 1 := by simp
    have : ∑ _p ∈ (Fintype.piFinset (fun _ : Fin 0 => n.primeFactors)).filter
        (fun p => Function.Injective p ∧ (1 : ℕ) ∣ n), (1 : ℝ) ≤ 1 := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast hcard
    exact this
  | k + 1, n, hn => by
    have hlogn_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hsplit : ∑ p ∈ validTuples (k + 1) n, pWeight (n : ℝ) p ≤
        ∑ q ∈ n.primeFactors,
          (Real.log q / Real.log n) *
            (if 2 ≤ n / q then ∑ p' ∈ validTuples k (n / q), pWeight ((n / q : ℕ) : ℝ) p' else 1) := by
      let f : (Fin (k + 1) → ℕ) → ℕ := fun p => p 0
      rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := n.primeFactors)
        (fun p hp => by
          simp only [validTuples, Finset.mem_filter, Fintype.mem_piFinset] at hp
          exact hp.1 0)]
      apply Finset.sum_le_sum
      intro q hq
      have hq_prime : q.Prime := (Nat.mem_primeFactors.mp hq).1
      have hq_dvd : q ∣ n := (Nat.mem_primeFactors.mp hq).2.1
      have hnq_pos : 1 ≤ n / q := Nat.div_pos (Nat.le_of_dvd (by omega) hq_dvd) hq_prime.pos
      have hlog_nq : Real.log ((n / q : ℕ) : ℝ) = Real.log n - Real.log q := by
        have hmul : ((n / q : ℕ) : ℝ) * (q : ℝ) = (n : ℝ) := by
          exact_mod_cast Nat.div_mul_cancel hq_dvd
        rw [← hmul, Real.log_mul (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr hq_prime.ne_zero)]
        ring
      by_cases hnq2 : 2 ≤ n / q
      · rw [if_pos hnq2, Finset.mul_sum]
        let e : (Fin (k + 1) → ℕ) → (Fin k → ℕ) := fun p i => p i.succ
        have hinj : Set.InjOn e ↑((validTuples (k + 1) n).filter (fun p => p 0 = q)) := by
          intro p1 hp1 p2 hp2 heq
          simp only [Finset.mem_coe, Finset.mem_filter] at hp1 hp2
          ext i
          refine Fin.cases ?_ (fun j => congr_fun heq j) i
          rw [hp1.2, hp2.2]
        have hmaps : ∀ p ∈ (validTuples (k + 1) n).filter (fun p => p 0 = q),
            e p ∈ validTuples k (n / q) := by
          intro p hp
          simp only [Finset.mem_filter, validTuples, Fintype.mem_piFinset] at hp ⊢
          rcases hp with ⟨⟨hp_mem, hp_inj, hp_dvd⟩, hp0⟩
          have hprod_eq : ∏ i : Fin (k + 1), p i = q * ∏ j : Fin k, p j.succ := by
            rw [Fin.prod_univ_succ, hp0]
          rw [hprod_eq] at hp_dvd
          have hdvd' : (∏ j : Fin k, p j.succ) ∣ n / q := by
            obtain ⟨m, hm⟩ := hp_dvd
            refine ⟨m, ?_⟩
            have h1 : q * ((∏ j : Fin k, p j.succ) * m) = q * (n / q) := by
              rw [Nat.mul_div_cancel' hq_dvd]; linarith
            exact Nat.eq_of_mul_eq_mul_left hq_prime.pos h1 |> Eq.symm
          refine ⟨fun j => ?_, fun a b hab => Fin.succ_injective _ (hp_inj hab), hdvd'⟩
          rw [Nat.mem_primeFactors]
          have hjp : (p j.succ).Prime := (Nat.mem_primeFactors.mp (hp_mem j.succ)).1
          exact ⟨hjp, (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)).trans hdvd', by omega⟩
        have hval : ∀ p ∈ (validTuples (k + 1) n).filter (fun p => p 0 = q),
            pWeight (n : ℝ) p = (Real.log q / Real.log n) * pWeight ((n / q : ℕ) : ℝ) (e p) := by
          intro p hp
          simp only [Finset.mem_filter] at hp
          simp only [pWeight, Fin.prod_univ_succ, hp.2, fin_Iio_zero, Finset.sum_empty, sub_zero]
          congr 1
          refine Finset.prod_congr rfl fun i _ => ?_
          have hIio : ∑ j ∈ Finset.Iio i.succ, Real.log (p j) =
              Real.log q + ∑ j ∈ Finset.Iio i, Real.log (p j.succ) := by
            have hset : Finset.Iio i.succ = insert 0 ((Finset.Iio i).map ⟨Fin.succ, Fin.succ_injective _⟩) := by
              ext x
              simp only [Finset.mem_Iio, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk]
              refine Fin.cases ?_ (fun y => ?_) x
              · simp [Fin.succ_pos]
              · simp [Fin.succ_ne_zero]
            rw [hset, Finset.sum_insert (by simp), Finset.sum_map, hp.2]
            rfl
          rw [hIio, hlog_nq]
          dsimp only [e]
          ring
        calc ∑ p ∈ (validTuples (k + 1) n).filter (fun p => p 0 = q), pWeight (n : ℝ) p
            = ∑ p ∈ (validTuples (k + 1) n).filter (fun p => p 0 = q),
                (Real.log q / Real.log n) * pWeight ((n / q : ℕ) : ℝ) (e p) :=
              Finset.sum_congr rfl hval
          _ = ∑ p' ∈ ((validTuples (k + 1) n).filter (fun p => p 0 = q)).image e,
                (Real.log q / Real.log n) * pWeight ((n / q : ℕ) : ℝ) p' := by
              rw [Finset.sum_image (fun a ha b hb h => hinj ha hb h)]
          _ ≤ ∑ p' ∈ validTuples k (n / q),
                (Real.log q / Real.log n) * pWeight ((n / q : ℕ) : ℝ) p' := by
              apply Finset.sum_le_sum_of_subset_of_nonneg
              · intro p' hp'
                obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hp'
                exact hmaps p hp
              · intro p' hp' _
                have hq_log : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq_prime.one_lt.le)
                refine mul_nonneg (div_nonneg hq_log hlogn_pos.le) ?_
                simp only [validTuples, Finset.mem_filter, Fintype.mem_piFinset] at hp'
                apply Finset.prod_nonneg
                intro i _
                have hip : (p' i).Prime := (Nat.mem_primeFactors.mp (hp'.1 i)).1
                have hlog_pi : 0 ≤ Real.log (p' i) := Real.log_nonneg (by exact_mod_cast hip.one_lt.le)
                apply div_nonneg hlog_pi
                have hsub_dvd : (∏ j ∈ Finset.Iio i, p' j) ∣ n / q :=
                  (Finset.prod_dvd_prod_of_subset _ Finset.univ _ (Finset.subset_univ _)).trans hp'.2.2
                have hsub_le : (∏ j ∈ Finset.Iio i, (p' j : ℝ)) ≤ ((n / q : ℕ) : ℝ) := by
                  rw [← Nat.cast_prod]
                  exact_mod_cast Nat.le_of_dvd (by omega) hsub_dvd
                have hsub_pos : 0 < ∏ j ∈ Finset.Iio i, (p' j : ℝ) := by
                  apply Finset.prod_pos; intro j _
                  exact Nat.cast_pos.mpr (Nat.mem_primeFactors.mp (hp'.1 j)).1.pos
                have hlog_le : ∑ j ∈ Finset.Iio i, Real.log (p' j) ≤ Real.log ((n / q : ℕ) : ℝ) := by
                  rw [← Real.log_prod (fun j _ => Nat.cast_ne_zero.mpr (Nat.mem_primeFactors.mp (hp'.1 j)).1.ne_zero)]
                  exact Real.log_le_log hsub_pos hsub_le
                linarith
      · rw [if_neg hnq2, mul_one]
        have hnq1 : n / q = 1 := by omega
        have hqn : q = n := by
          have := Nat.div_mul_cancel hq_dvd
          rw [hnq1, one_mul] at this
          exact this
        by_cases hk0 : k = 0
        · subst hk0
          have hcard : ((validTuples 1 n).filter (fun p => p 0 = q)).card ≤ 1 := by
            refine Finset.card_le_one.mpr fun p1 hp1 p2 hp2 => ?_
            simp only [Finset.mem_filter] at hp1 hp2
            funext i
            rw [Fin.eq_zero i, hp1.2, hp2.2]
          have hI0 : Finset.Iio (0 : Fin 1) = ∅ := fin_Iio_zero
          calc ∑ p ∈ (validTuples 1 n).filter (fun p => p 0 = q), pWeight (n : ℝ) p
              = ∑ _p ∈ (validTuples 1 n).filter (fun p => p 0 = q), (Real.log q / Real.log n) := by
                refine Finset.sum_congr rfl fun p hp => ?_
                simp only [Finset.mem_filter] at hp
                simp [pWeight, hp.2, hI0]
            _ ≤ Real.log q / Real.log n := by
                rw [Finset.sum_const, nsmul_eq_mul]
                have hq_log : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq_prime.one_lt.le)
                have h1 : (((validTuples 1 n).filter (fun p => p 0 = q)).card : ℝ) ≤ 1 := by
                  exact_mod_cast hcard
                nlinarith [div_nonneg hq_log hlogn_pos.le]
        · have hempty : (validTuples (k + 1) n).filter (fun p => p 0 = q) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro p hp
            simp only [Finset.mem_filter, validTuples, Fintype.mem_piFinset] at hp
            rcases hp with ⟨⟨hp_mem, _, hp_dvd⟩, hp0⟩
            have hprod_eq : ∏ i : Fin (k + 1), p i = q * ∏ j : Fin k, p j.succ := by
              rw [Fin.prod_univ_succ, hp0]
            rw [hprod_eq, hqn] at hp_dvd
            have h1 : n * ∏ j : Fin k, p j.succ ≤ n := Nat.le_of_dvd (by omega) hp_dvd
            have hge2 : 2 ≤ ∏ j : Fin k, p j.succ := by
              have h0 : (⟨0, by omega⟩ : Fin k) ∈ Finset.univ := Finset.mem_univ _
              have hp0' : (p (Fin.succ ⟨0, by omega⟩)).Prime :=
                (Nat.mem_primeFactors.mp (hp_mem _)).1
              calc 2 ≤ p (Fin.succ ⟨0, by omega⟩) := hp0'.two_le
                _ ≤ ∏ j : Fin k, p j.succ := by
                  refine Nat.le_of_dvd ?_ (Finset.dvd_prod_of_mem _ h0)
                  exact Finset.prod_pos fun j _ => (Nat.mem_primeFactors.mp (hp_mem j.succ)).1.pos
            nlinarith
          rw [hempty, Finset.sum_empty]
          exact div_nonneg (Real.log_nonneg (by exact_mod_cast hq_prime.one_lt.le)) hlogn_pos.le
    calc ∑ p ∈ validTuples (k + 1) n, pWeight (n : ℝ) p
        ≤ ∑ q ∈ n.primeFactors,
            (Real.log q / Real.log n) *
              (if 2 ≤ n / q then ∑ p' ∈ validTuples k (n / q), pWeight ((n / q : ℕ) : ℝ) p' else 1) := hsplit
      _ ≤ ∑ q ∈ n.primeFactors, (Real.log q / Real.log n) * 1 := by
          apply Finset.sum_le_sum
          intro q hq
          have hq_prime : q.Prime := (Nat.mem_primeFactors.mp hq).1
          apply mul_le_mul_of_nonneg_left _ (div_nonneg (Real.log_nonneg (by exact_mod_cast hq_prime.one_lt.le)) hlogn_pos.le)
          split_ifs with hnq2
          · exact sum_pWeight_le_one k (n / q) hnq2
          · exact le_rfl
      _ = (∑ q ∈ n.primeFactors, Real.log q) / Real.log n := by
          simp_rw [mul_one]; rw [Finset.sum_div]
      _ ≤ 1 := by
          rw [div_le_one hlogn_pos]
          exact sum_log_primeFactors_le n (by omega)

/-! ### Section 4: Box Lower Bound on the Discrete Side -/

private noncomputable def uCoord {k : ℕ} (X : ℝ) (p : Fin k → ℕ) (i : Fin k) : ℝ :=
  Real.log (p i) / (Real.log X - ∑ j ∈ Finset.Iio i, Real.log (p j))

private lemma piece_uCoord {k : ℕ} {X : ℝ} (hX : 1 < X) (p : Fin k → ℕ)
    (hrem : ∀ i : Fin k, 0 < Real.log X - ∑ j ∈ Finset.Iio i, Real.log (p j)) (i : Fin k) :
    piece (uCoord X p) i = Real.log (p i) / Real.log X := by
  have hlogX : 0 < Real.log X := Real.log_pos hX
  have hprod : ∀ m : ℕ, (hm : m ≤ k) →
      ∏ j ∈ Finset.univ.filter (fun j : Fin k => (j : ℕ) < m), (1 - uCoord X p j) =
        (Real.log X - ∑ j ∈ Finset.univ.filter (fun j : Fin k => (j : ℕ) < m), Real.log (p j)) / Real.log X := by
    intro m hm
    induction m with
    | zero =>
      simp only [Nat.not_lt_zero, Finset.filter_false, Finset.prod_empty, Finset.sum_empty, sub_zero]
      exact (div_self hlogX.ne').symm
    | succ m ih =>
      let idx : Fin k := ⟨m, hm⟩
      have hfilt : Finset.univ.filter (fun j : Fin k => (j : ℕ) < m + 1) =
          insert idx (Finset.univ.filter (fun j : Fin k => (j : ℕ) < m)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]
        show (j : ℕ) < m + 1 ↔ (j : ℕ) = m ∨ (j : ℕ) < m
        omega
      have hnotmem : idx ∉ Finset.univ.filter (fun j : Fin k => (j : ℕ) < m) := by simp [idx]
      rw [hfilt, Finset.prod_insert hnotmem, Finset.sum_insert hnotmem, ih (Nat.le_of_succ_le hm)]
      have hIio_eq : Finset.Iio idx = Finset.univ.filter (fun j : Fin k => (j : ℕ) < m) := by
        ext j; simp only [Finset.mem_Iio, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, idx]
      have hden_pos : 0 < Real.log X - ∑ j ∈ Finset.Iio idx, Real.log (p j) := hrem idx
      rw [← hIio_eq]
      dsimp only [uCoord]
      have hden_ne : Real.log X - ∑ j ∈ Finset.Iio idx, Real.log (p j) ≠ 0 := hden_pos.ne'
      field_simp; ring
  have hIio_i : Finset.Iio i = Finset.univ.filter (fun j : Fin k => (j : ℕ) < (i : ℕ)) := by
    ext j; simp only [Finset.mem_Iio, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
  have hpr := hprod i.val i.isLt.le
  rw [← hIio_i] at hpr
  have hden_ne : Real.log X - ∑ j ∈ Finset.Iio i, Real.log (p j) ≠ 0 := (hrem i).ne'
  have hlogX_ne : Real.log X ≠ 0 := hlogX.ne'
  rw [show piece (uCoord X p) i = uCoord X p i * ∏ j ∈ Finset.Iio i, (1 - uCoord X p j) from rfl, hpr,
    show uCoord X p i = Real.log (p i) / (Real.log X - ∑ j ∈ Finset.Iio i, Real.log (p j)) from rfl]
  field_simp

private noncomputable def boxTuplesR {k : ℕ} (Y : ℝ) (a b : Fin k → ℝ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset (fun _ : Fin k => Nat.primesLE ⌊Y⌋₊)).filter
    (fun p => ∀ i : Fin k, a i < uCoord Y p i ∧ uCoord Y p i ≤ b i)

private lemma boxTuplesR_rem_pos {k : ℕ} {Y : ℝ} {a b : Fin k → ℝ} {η : ℝ}
    (hY : 1 < Y) (hη : 0 < η) (hb : ∀ i, b i ≤ 1 - η)
    {p : Fin k → ℕ} (hp : p ∈ boxTuplesR Y a b) :
    ∀ m : ℕ, m ≤ k →
      η ^ m * Real.log Y ≤
        Real.log Y - ∑ j ∈ Finset.univ.filter (fun j : Fin k => (j : ℕ) < m), Real.log (p j) := by
  have hlogY : 0 < Real.log Y := Real.log_pos hY
  simp only [boxTuplesR, Finset.mem_filter, Fintype.mem_piFinset] at hp
  intro m hm
  induction m with
  | zero => simp
  | succ m ih =>
    let idx : Fin k := ⟨m, hm⟩
    have hfilt : Finset.univ.filter (fun j : Fin k => (j : ℕ) < m + 1) =
        insert idx (Finset.univ.filter (fun j : Fin k => (j : ℕ) < m)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]
      show (j : ℕ) < m + 1 ↔ (j : ℕ) = m ∨ (j : ℕ) < m
      omega
    have hnotmem : idx ∉ Finset.univ.filter (fun j : Fin k => (j : ℕ) < m) := by simp [idx]
    have hIio_eq : Finset.Iio idx = Finset.univ.filter (fun j : Fin k => (j : ℕ) < m) := by
      ext j; simp only [Finset.mem_Iio, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, idx]
    rw [hfilt, Finset.sum_insert hnotmem, ← hIio_eq]
    have hprev := ih (Nat.le_of_succ_le hm)
    rw [← hIio_eq] at hprev
    have hprev_pos : 0 < Real.log Y - ∑ j ∈ Finset.Iio idx, Real.log (p j) :=
      lt_of_lt_of_le (by positivity) hprev
    have hub : uCoord Y p idx ≤ 1 - η := (hp.2 idx).2.trans (hb idx)
    dsimp only [uCoord] at hub
    rw [div_le_iff₀ hprev_pos] at hub
    have hstep : η * (Real.log Y - ∑ j ∈ Finset.Iio idx, Real.log (p j)) ≤
        Real.log Y - (Real.log (p idx) + ∑ j ∈ Finset.Iio idx, Real.log (p j)) := by linarith
    calc η ^ (m + 1) * Real.log Y = η * (η ^ m * Real.log Y) := by ring
      _ ≤ η * (Real.log Y - ∑ j ∈ Finset.Iio idx, Real.log (p j)) :=
          mul_le_mul_of_nonneg_left hprev hη.le
      _ ≤ _ := hstep

private lemma boxTuplesR_prime_ge {k : ℕ} {Y : ℝ} {a b : Fin k → ℝ} {η : ℝ}
    (hY : 1 < Y) (hη : 0 < η) (ha : ∀ i, η ≤ a i) (hb : ∀ i, b i ≤ 1 - η)
    {p : Fin k → ℕ} (hp : p ∈ boxTuplesR Y a b) (i : Fin k) :
    Y ^ (η ^ (k + 1)) ≤ (p i : ℝ) := by
  have hlogY : 0 < Real.log Y := Real.log_pos hY
  have hη1 : η ≤ 1 := by
    have hp_mem := (Finset.mem_filter.mp hp).2 i
    have := (ha i).trans ((hp_mem.1.le.trans hp_mem.2).trans (hb i))
    linarith
  have hrem := boxTuplesR_rem_pos hY hη hb hp i.val i.isLt.le
  have hIio : Finset.Iio i = Finset.univ.filter (fun j : Fin k => (j : ℕ) < i.val) := by
    ext j; simp only [Finset.mem_Iio, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
  rw [← hIio] at hrem
  have hrem_pos : 0 < Real.log Y - ∑ j ∈ Finset.Iio i, Real.log (p j) :=
    lt_of_lt_of_le (by positivity) hrem
  have hlb : η < uCoord Y p i := lt_of_le_of_lt (ha i) ((Finset.mem_filter.mp hp).2 i).1
  dsimp only [uCoord] at hlb
  rw [lt_div_iff₀ hrem_pos] at hlb
  have hpow_le : η ^ (k + 1) ≤ η ^ (i.val + 1) :=
    pow_le_pow_of_le_one hη.le hη1 (Nat.succ_le_succ i.isLt.le)
  have hlogp : η ^ (k + 1) * Real.log Y ≤ Real.log (p i) := by
    calc η ^ (k + 1) * Real.log Y ≤ η ^ (i.val + 1) * Real.log Y :=
          mul_le_mul_of_nonneg_right hpow_le hlogY.le
      _ = η * (η ^ i.val * Real.log Y) := by ring
      _ ≤ η * (Real.log Y - ∑ j ∈ Finset.Iio i, Real.log (p j)) :=
          mul_le_mul_of_nonneg_left hrem hη.le
      _ ≤ Real.log (p i) := hlb.le
  have hp_pos : (0 : ℝ) < p i := by
    have := (Nat.mem_primesLE.mp ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp hp).1) i)).2
    exact Nat.cast_pos.mpr this.pos
  rw [← Real.exp_log hp_pos, Real.rpow_def_of_pos (by linarith : 0 < Y)]
  exact Real.exp_le_exp.mpr (by linarith)

private lemma boxSumR_bound : ∀ (k : ℕ) (η : ℝ), 0 < η → η < 1 →
    ∃ Y0 : ℝ, 2 ≤ Y0 ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ (a b : Fin k → ℝ),
      (∀ i, η ≤ a i ∧ a i < b i ∧ b i ≤ 1 - η) →
      ∀ Y : ℝ, Y0 ≤ Y →
        |∑ p ∈ boxTuplesR Y a b, (1 / ∏ i, (p i : ℝ)) * pWeight Y p - ∏ i, (b i - a i)| ≤
          M / Real.log Y := by
  intro k
  induction k with
  | zero =>
    intro η _ _
    refine ⟨2, le_rfl, 0, le_rfl, fun a b _ Y _ => ?_⟩
    have huniv : boxTuplesR Y a b = Finset.univ := by
      ext p; simp [boxTuplesR, Fintype.mem_piFinset]
    rw [huniv]
    simp [pWeight]
  | succ k ih =>
    intro η hη hη1
    obtain ⟨C, hC_nonneg, hC⟩ := mertens_first
    obtain ⟨Y0k, hY0k2, Mk, hMk_nonneg, hMk⟩ := ih η hη hη1
    let Y0 := max 2 (Real.exp (Real.log Y0k / η))
    have hY0_ge2 : 2 ≤ Y0 := le_max_left _ _
    refine ⟨Y0, hY0_ge2, 2 * C + Mk / η + 2 * C * Mk / (η * Real.log 2), by positivity,
      fun a b hab Y hY => ?_⟩
    have hY2 : 2 ≤ Y := hY0_ge2.trans hY
    have hY1 : 1 < Y := by linarith
    have hlogY : 0 < Real.log Y := Real.log_pos hY1
    have hlog2 : Real.log 2 ≤ Real.log Y := Real.log_le_log (by norm_num) hY2
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    let a' : Fin k → ℝ := fun i => a i.succ
    let b' : Fin k → ℝ := fun i => b i.succ
    have hab' : ∀ i : Fin k, η ≤ a' i ∧ a' i < b' i ∧ b' i ≤ 1 - η := fun i => hab i.succ
    let S0 := (Nat.primesLE ⌊Y ^ (b 0)⌋₊).filter (fun q : ℕ => Y ^ (a 0) < (q : ℝ))
    have hsplit : ∑ p ∈ boxTuplesR Y a b, (1 / ∏ i, (p i : ℝ)) * pWeight Y p =
        ∑ q ∈ S0, (Real.log q / ((q : ℝ) * Real.log Y)) *
          ∑ p' ∈ boxTuplesR (Y / q) a' b', (1 / ∏ i, (p' i : ℝ)) * pWeight (Y / q) p' := by
      let f : (Fin (k + 1) → ℕ) → ℕ := fun p => p 0
      rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := S0)]
      · refine Finset.sum_congr rfl fun q hq => ?_
        simp only [S0, Finset.mem_filter, Nat.mem_primesLE] at hq
        have hq_prime : q.Prime := hq.1.2
        have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq_prime.pos
        have hq_le : (q : ℝ) ≤ Y ^ (b 0) :=
          (Nat.le_floor_iff (Real.rpow_nonneg (by linarith) _)).mp hq.1.1
        have hYq_pos : 0 < Y / q := div_pos (by linarith) hq_pos
        have hlog_Yq : Real.log (Y / q) = Real.log Y - Real.log q :=
          Real.log_div (by linarith) hq_pos.ne'
        rw [Finset.mul_sum]
        let e : (Fin (k + 1) → ℕ) → (Fin k → ℕ) := fun p i => p i.succ
        have hbij : ((boxTuplesR Y a b).filter (fun p => p 0 = q)).image e =
            boxTuplesR (Y / q) a' b' := by
          ext p'
          simp only [Finset.mem_image, Finset.mem_filter, boxTuplesR, Fintype.mem_piFinset]
          constructor
          · rintro ⟨p, ⟨⟨hp_le, hp_box⟩, hp0⟩, rfl⟩
            refine ⟨fun i => ?_, fun i => ?_⟩
            · have hi_prime : (p i.succ).Prime := (Nat.mem_primesLE.mp (hp_le i.succ)).2
              rw [Nat.mem_primesLE]
              refine ⟨?_, hi_prime⟩
              apply (Nat.le_floor_iff hYq_pos.le).mpr
              have hrem_i := boxTuplesR_rem_pos hY1 hη (fun j => (hab j).2.2)
                (Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr hp_le, hp_box⟩) (i.succ.val + 1) i.succ.isLt
              have hlog_pi_le : Real.log (p i.succ) ≤ Real.log Y - Real.log q := by
                have h0_mem : (0 : Fin (k + 1)) ∈ Finset.univ.filter (fun j : Fin (k + 1) => (j : ℕ) < i.succ.val + 1) := by
                  simp
                have his_mem : i.succ ∈ Finset.univ.filter (fun j : Fin (k + 1) => (j : ℕ) < i.succ.val + 1) := by
                  simp
                have hne : (0 : Fin (k + 1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
                have hsum_ge : Real.log q + Real.log (p i.succ) ≤
                    ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) => (j : ℕ) < i.succ.val + 1), Real.log (p j) := by
                  have hsub : ({0, i.succ} : Finset (Fin (k + 1))) ⊆
                      Finset.univ.filter (fun j : Fin (k + 1) => (j : ℕ) < i.succ.val + 1) := by
                    intro x hx
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                    rcases hx with rfl | rfl <;> assumption
                  have hnonneg : ∀ j ∈ Finset.univ.filter (fun j : Fin (k + 1) => (j : ℕ) < i.succ.val + 1),
                      0 ≤ Real.log (p j) := fun j _ =>
                    Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp (hp_le j)).2.one_lt.le)
                  calc Real.log q + Real.log (p i.succ)
                      = ∑ j ∈ ({0, i.succ} : Finset (Fin (k + 1))), Real.log (p j) := by
                        rw [Finset.sum_pair hne, hp0]
                    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j hj _ => hnonneg j hj)
                have hrem_nn : 0 ≤ η ^ (i.succ.val + 1) * Real.log Y := by positivity
                linarith
              rw [← hlog_Yq] at hlog_pi_le
              rw [← Real.exp_log (Nat.cast_pos.mpr hi_prime.pos : (0 : ℝ) < p i.succ), ← Real.exp_log hYq_pos]
              exact Real.exp_le_exp.mpr hlog_pi_le
            · have hu := hp_box i.succ
              have hu_eq : uCoord Y p i.succ = uCoord (Y / q) (e p) i := by
                dsimp only [uCoord, e]
                have hIio : ∑ j ∈ Finset.Iio i.succ, Real.log (p j) =
                    Real.log q + ∑ j ∈ Finset.Iio i, Real.log (p j.succ) := by
                  have hset : Finset.Iio i.succ =
                      insert 0 ((Finset.Iio i).map ⟨Fin.succ, Fin.succ_injective _⟩) := by
                    ext x
                    simp only [Finset.mem_Iio, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk]
                    refine Fin.cases ?_ (fun y => ?_) x
                    · simp [Fin.succ_pos]
                    · simp [Fin.succ_ne_zero]
                  rw [hset, Finset.sum_insert (by simp), Finset.sum_map, hp0]; rfl
                rw [hIio, hlog_Yq]; ring
              rw [← hu_eq]; exact hu
          · rintro ⟨hp'_le, hp'_box⟩
            let p : Fin (k + 1) → ℕ := Fin.cons q p'
            refine ⟨p, ⟨⟨fun i => ?_, fun i => ?_⟩, by simp [p]⟩, by ext i; simp [e, p]⟩
            · refine Fin.cases ?_ (fun j => ?_) i
              · simp only [p, Fin.cons_zero, Nat.mem_primesLE]
                refine ⟨?_, hq_prime⟩
                apply (Nat.le_floor_iff (by linarith)).mpr
                calc (q : ℝ) ≤ Y ^ (b 0) := hq_le
                  _ ≤ Y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY1.le (by linarith [(hab 0).2.2])
                  _ = Y := Real.rpow_one Y
              · simp only [p, Fin.cons_succ, Nat.mem_primesLE]
                have hj := Nat.mem_primesLE.mp (hp'_le j)
                refine ⟨?_, hj.2⟩
                apply (Nat.le_floor_iff (by linarith)).mpr
                have hj_le : (p' j : ℝ) ≤ Y / q := (Nat.le_floor_iff hYq_pos.le).mp hj.1
                have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq_prime.one_lt.le
                exact hj_le.trans (div_le_self (by linarith) hq1)
            · refine Fin.cases ?_ (fun j => ?_) i
              · simp only [p, uCoord, Fin.cons_zero, fin_Iio_zero, Finset.sum_empty, sub_zero]
                constructor
                · rw [lt_div_iff₀ hlogY]
                  have := Real.log_lt_log (Real.rpow_pos_of_pos (by linarith) _) hq.2
                  rw [Real.log_rpow (by linarith)] at this
                  linarith
                · rw [div_le_iff₀ hlogY]
                  have := Real.log_le_log hq_pos hq_le
                  rw [Real.log_rpow (by linarith)] at this
                  linarith
              · have hu_eq : uCoord Y p j.succ = uCoord (Y / q) p' j := by
                  dsimp only [uCoord]
                  have hIio : ∑ l ∈ Finset.Iio j.succ, Real.log (p l) =
                      Real.log q + ∑ l ∈ Finset.Iio j, Real.log (p' l) := by
                    have hset : Finset.Iio j.succ =
                        insert 0 ((Finset.Iio j).map ⟨Fin.succ, Fin.succ_injective _⟩) := by
                      ext x
                      simp only [Finset.mem_Iio, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk]
                      refine Fin.cases ?_ (fun y => ?_) x
                      · simp [Fin.succ_pos]
                      · simp [Fin.succ_ne_zero]
                    rw [hset, Finset.sum_insert (by simp), Finset.sum_map]
                    simp [p]
                  rw [hIio, hlog_Yq]; simp [p]; ring
                rw [hu_eq]; exact hp'_box j
        rw [← hbij, Finset.sum_image]
        · refine Finset.sum_congr rfl fun p hp => ?_
          simp only [Finset.mem_filter] at hp
          simp only [pWeight, Fin.prod_univ_succ, hp.2, fin_Iio_zero, Finset.sum_empty, sub_zero]
          have htail : ∏ i : Fin k, Real.log (p i.succ) / (Real.log Y - ∑ j ∈ Finset.Iio i.succ, Real.log (p j)) =
              pWeight (Y / q) (e p) := by
            dsimp only [pWeight, e]
            refine Finset.prod_congr rfl fun i _ => ?_
            have hIio : ∑ j ∈ Finset.Iio i.succ, Real.log (p j) =
                Real.log q + ∑ j ∈ Finset.Iio i, Real.log (p j.succ) := by
              have hset : Finset.Iio i.succ =
                  insert 0 ((Finset.Iio i).map ⟨Fin.succ, Fin.succ_injective _⟩) := by
                ext x
                simp only [Finset.mem_Iio, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk]
                refine Fin.cases ?_ (fun y => ?_) x
                · simp [Fin.succ_pos]
                · simp [Fin.succ_ne_zero]
              rw [hset, Finset.sum_insert (by simp), Finset.sum_map, hp.2]; rfl
            rw [hIio, hlog_Yq]; ring
          rw [htail]
          have hprod_e : ∏ i : Fin k, ((e p i : ℕ) : ℝ) = ∏ i : Fin k, (p i.succ : ℝ) := rfl
          show _ = Real.log q / ((q : ℝ) * Real.log Y) *
            ((1 / ∏ i : Fin k, ((e p i : ℕ) : ℝ)) * pWeight (Y / q) (e p))
          rw [hprod_e]; ring
        · intro p1 hp1 p2 hp2 heq
          simp only [Finset.mem_coe, Finset.mem_filter] at hp1 hp2
          ext i
          refine Fin.cases ?_ (fun j => congr_fun heq j) i
          rw [hp1.2, hp2.2]
      · intro p hp
        simp only [boxTuplesR, Finset.mem_filter, Fintype.mem_piFinset] at hp
        simp only [S0, f, Finset.mem_filter, Nat.mem_primesLE]
        have hp0_prime : (p 0).Prime := (Nat.mem_primesLE.mp (hp.1 0)).2
        have hp0_pos : (0 : ℝ) < p 0 := Nat.cast_pos.mpr hp0_prime.pos
        have hu0 := hp.2 0
        simp only [uCoord, fin_Iio_zero, Finset.sum_empty, sub_zero] at hu0
        refine ⟨⟨?_, hp0_prime⟩, ?_⟩
        · apply (Nat.le_floor_iff (Real.rpow_nonneg (by linarith) _)).mpr
          rw [← Real.exp_log hp0_pos, Real.rpow_def_of_pos (by linarith : 0 < Y)]
          apply Real.exp_le_exp.mpr
          have := (div_le_iff₀ hlogY).mp hu0.2
          linarith
        · rw [← Real.exp_log hp0_pos, Real.rpow_def_of_pos (by linarith : 0 < Y)]
          apply Real.exp_lt_exp.mpr
          have := (lt_div_iff₀ hlogY).mp hu0.1
          linarith
    rw [hsplit]
    have houter := mertens_interval hC hY1 (hη.le.trans (hab 0).1) (hab 0).2.1.le
    have houter_nonneg : ∀ q ∈ S0, 0 ≤ Real.log q / ((q : ℝ) * Real.log Y) := by
      intro q hq
      have hqp := (Nat.mem_primesLE.mp (Finset.mem_filter.mp hq).1).2
      have : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hqp.one_lt.le)
      positivity
    have hprod_le_1 : ∏ i : Fin k, (b' i - a' i) ≤ 1 := by
      calc ∏ i : Fin k, (b' i - a' i) ≤ ∏ _i : Fin k, (1 : ℝ) := by
            apply Finset.prod_le_prod
            · intro i _; linarith [(hab' i).2.1]
            · intro i _; linarith [(hab' i).1, (hab' i).2.2]
        _ = 1 := by simp
    have hprod_nn : 0 ≤ ∏ i : Fin k, (b' i - a' i) :=
      Finset.prod_nonneg fun i _ => by linarith [(hab' i).2.1]
    have hba0_le_1 : b 0 - a 0 ≤ 1 := by linarith [(hab 0).1, (hab 0).2.2]
    have hinner : ∀ q ∈ S0,
        |∑ p' ∈ boxTuplesR (Y / q) a' b', (1 / ∏ i, (p' i : ℝ)) * pWeight (Y / q) p' -
          ∏ i, (b' i - a' i)| ≤ Mk / (η * Real.log Y) := by
      intro q hq
      simp only [S0, Finset.mem_filter, Nat.mem_primesLE] at hq
      have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq.1.2.pos
      have hq_le : (q : ℝ) ≤ Y ^ (b 0) :=
        (Nat.le_floor_iff (Real.rpow_nonneg (by linarith) _)).mp hq.1.1
      have hlogq : Real.log q ≤ (1 - η) * Real.log Y := by
        have := Real.log_le_log hq_pos (hq_le.trans (Real.rpow_le_rpow_of_exponent_le hY1.le (hab 0).2.2))
        rw [Real.log_rpow (by linarith)] at this
        linarith
      have hlog_Yq_ge : η * Real.log Y ≤ Real.log (Y / q) := by
        rw [Real.log_div (by linarith) hq_pos.ne']
        linarith
      have hYq_ge : Y0k ≤ Y / q := by
        have hY_exp : Real.exp (Real.log Y0k / η) ≤ Y := (le_max_right _ _).trans hY
        have hlogY_ge : Real.log Y0k / η ≤ Real.log Y := by
          rw [← Real.log_exp (Real.log Y0k / η)]
          exact Real.log_le_log (Real.exp_pos _) hY_exp
        have hlog_le : Real.log Y0k ≤ Real.log (Y / q) := by
          have := (div_le_iff₀ hη).mp hlogY_ge
          linarith
        rw [← Real.exp_log (by linarith : 0 < Y0k), ← Real.exp_log (div_pos (by linarith) hq_pos)]
        exact Real.exp_le_exp.mpr hlog_le
      exact (hMk a' b' hab' (Y / q) hYq_ge).trans
        (div_le_div_of_nonneg_left hMk_nonneg (by positivity) hlog_Yq_ge)
    let P' := ∏ i : Fin k, (b' i - a' i)
    have hrew : ∑ q ∈ S0, (Real.log q / ((q : ℝ) * Real.log Y)) *
        ∑ p' ∈ boxTuplesR (Y / q) a' b', (1 / ∏ i, (p' i : ℝ)) * pWeight (Y / q) p' -
        ∏ i : Fin (k + 1), (b i - a i) =
        (∑ q ∈ S0, (Real.log q / ((q : ℝ) * Real.log Y)) *
          (∑ p' ∈ boxTuplesR (Y / q) a' b', (1 / ∏ i, (p' i : ℝ)) * pWeight (Y / q) p' - P')) +
        ((∑ q ∈ S0, Real.log q / ((q : ℝ) * Real.log Y)) - (b 0 - a 0)) * P' := by
      rw [Fin.prod_univ_succ]
      simp only [P', a', b']
      have : ∑ q ∈ S0, Real.log q / ((q : ℝ) * Real.log Y) *
          (∑ p' ∈ boxTuplesR (Y / q) (fun i => a i.succ) (fun i => b i.succ),
            (1 / ∏ i, (p' i : ℝ)) * pWeight (Y / q) p' - ∏ i : Fin k, (b i.succ - a i.succ)) =
          ∑ q ∈ S0, (Real.log q / ((q : ℝ) * Real.log Y) *
            ∑ p' ∈ boxTuplesR (Y / q) (fun i => a i.succ) (fun i => b i.succ),
              (1 / ∏ i, (p' i : ℝ)) * pWeight (Y / q) p' -
            Real.log q / ((q : ℝ) * Real.log Y) * ∏ i : Fin k, (b i.succ - a i.succ)) := by
        refine Finset.sum_congr rfl fun q _ => by ring
      rw [this, Finset.sum_sub_distrib, ← Finset.sum_mul]
      ring
    rw [hrew]
    have hterm1 : |∑ q ∈ S0, (Real.log q / ((q : ℝ) * Real.log Y)) *
        (∑ p' ∈ boxTuplesR (Y / q) a' b', (1 / ∏ i, (p' i : ℝ)) * pWeight (Y / q) p' - P')| ≤
        (1 + 2 * C / Real.log Y) * (Mk / (η * Real.log Y)) := by
      calc _ ≤ ∑ q ∈ S0, |(Real.log q / ((q : ℝ) * Real.log Y)) *
            (∑ p' ∈ boxTuplesR (Y / q) a' b', (1 / ∏ i, (p' i : ℝ)) * pWeight (Y / q) p' - P')| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ q ∈ S0, (Real.log q / ((q : ℝ) * Real.log Y)) * (Mk / (η * Real.log Y)) := by
            apply Finset.sum_le_sum
            intro q hq
            rw [abs_mul, abs_of_nonneg (houter_nonneg q hq)]
            exact mul_le_mul_of_nonneg_left (hinner q hq) (houter_nonneg q hq)
        _ = (∑ q ∈ S0, Real.log q / ((q : ℝ) * Real.log Y)) * (Mk / (η * Real.log Y)) :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ (1 + 2 * C / Real.log Y) * (Mk / (η * Real.log Y)) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            have := (abs_le.mp houter).2
            linarith
    have hterm2 : |((∑ q ∈ S0, Real.log q / ((q : ℝ) * Real.log Y)) - (b 0 - a 0)) * P'| ≤
        2 * C / Real.log Y := by
      rw [abs_mul, abs_of_nonneg hprod_nn]
      calc _ ≤ (2 * C / Real.log Y) * 1 :=
            mul_le_mul houter hprod_le_1 hprod_nn (by positivity)
        _ = 2 * C / Real.log Y := mul_one _
    have hcomb : (1 + 2 * C / Real.log Y) * (Mk / (η * Real.log Y)) + 2 * C / Real.log Y ≤
        (2 * C + Mk / η + 2 * C * Mk / (η * Real.log 2)) / Real.log Y := by
      have hstep : 2 * C / Real.log Y * (Mk / (η * Real.log Y)) ≤
          (2 * C * Mk / (η * Real.log 2)) / Real.log Y := by
        have hrew2 : 2 * C / Real.log Y * (Mk / (η * Real.log Y)) =
            (2 * C * Mk / (η * Real.log Y)) / Real.log Y := by ring
        rw [hrew2]
        apply div_le_div_of_nonneg_right _ hlogY.le
        exact div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left hlog2 hη.le)
      have hrew3 : (2 * C + Mk / η + 2 * C * Mk / (η * Real.log 2)) / Real.log Y =
          2 * C / Real.log Y + Mk / (η * Real.log Y) + (2 * C * Mk / (η * Real.log 2)) / Real.log Y := by
        field_simp
      rw [hrew3]
      linarith
    exact (abs_add_le _ _).trans (by linarith)

/-! ### Section 5: Continuous Side (mass k, Cauchy, Limits, and Grid Decomposition) -/

private lemma piece_nonneg {k : ℕ} {u : Fin k → ℝ} (hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1) (i : Fin k) :
    0 ≤ piece u i := by
  apply mul_nonneg (hu i).1
  apply Finset.prod_nonneg
  intro j _
  linarith [(hu j).2]

private lemma piece_le_rem_prefix {k k' : ℕ} (hk : k ≤ k') {u : Fin k' → ℝ}
    (hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1) (i : Fin k') (hi : k ≤ i.val) :
    piece u i ≤ ∏ j : Fin k, (1 - u (Fin.castLE hk j)) := by
  dsimp only [piece]
  have h1 : u i * ∏ j ∈ Finset.Iio i, (1 - u j) ≤ 1 * ∏ j ∈ Finset.Iio i, (1 - u j) := by
    apply mul_le_mul_of_nonneg_right (hu i).2
    exact Finset.prod_nonneg fun j _ => by linarith [(hu j).2]
  rw [one_mul] at h1
  refine h1.trans ?_
  have hsub : Finset.univ.map ⟨Fin.castLE hk, Fin.castLE_injective hk⟩ ⊆ Finset.Iio i := by
    intro x hx
    simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and] at hx
    rcases hx with ⟨j, rfl⟩
    simp only [Finset.mem_Iio, Fin.lt_def, Fin.coe_castLE]
    exact lt_of_lt_of_le j.isLt hi
  have hprod_le : ∏ j ∈ Finset.Iio i, (1 - u j) ≤
      ∏ j ∈ Finset.univ.map ⟨Fin.castLE hk, Fin.castLE_injective hk⟩, (1 - u j) := by
    rw [← Finset.prod_sdiff hsub]
    have hsdiff_le : ∏ j ∈ Finset.Iio i \ Finset.univ.map ⟨Fin.castLE hk, Fin.castLE_injective hk⟩,
        (1 - u j) ≤ 1 :=
      Finset.prod_le_one (fun j _ => by linarith [(hu j).2]) (fun j _ => by linarith [(hu j).1])
    have hnn : 0 ≤ ∏ j ∈ Finset.univ.map ⟨Fin.castLE hk, Fin.castLE_injective hk⟩, (1 - u j) :=
      Finset.prod_nonneg fun j _ => by linarith [(hu j).2]
    nlinarith
  simpa [Finset.prod_map] using hprod_le

private lemma volume_unit_cube (k : ℕ) :
    volume {u : Fin k → ℝ | ∀ i, u i ∈ Set.Icc (0 : ℝ) 1} = 1 := by
  have hset : {u : Fin k → ℝ | ∀ i, u i ∈ Set.Icc (0 : ℝ) 1} =
      Set.univ.pi (fun _ : Fin k => Set.Icc (0 : ℝ) 1) := by
    ext u; simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
  rw [hset, volume_pi_pi]
  simp [Real.volume_Icc]

private lemma volume_rem_ge (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    volume {u : Fin k → ℝ | (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) ∧ δ ≤ ∏ i, (1 - u i)} ≤
      ENNReal.ofReal ((1 / 2) ^ k / δ) := by
  let g : ℝ → ℝ := (Set.Icc (0 : ℝ) 1).indicator (fun t => 1 - t)
  let f : (Fin k → ℝ) → ℝ := fun u => ∏ i : Fin k, g (u i)
  have hg_int : Integrable g volume := by
    have hcont : ContinuousOn (fun t : ℝ => 1 - t) (Set.Icc 0 1) :=
      (continuous_const.sub continuous_id).continuousOn
    exact hcont.integrableOn_Icc.integrable_indicator measurableSet_Icc
  have hf_int : Integrable f volume := Integrable.fin_nat_prod (fun _ => hg_int)
  have hf_nn : 0 ≤ᵐ[volume] f := Filter.Eventually.of_forall fun u => by
    apply Finset.prod_nonneg
    intro i _
    dsimp only [g]
    by_cases h : u i ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem h]; linarith [h.2]
    · rw [Set.indicator_of_notMem h]
  have hint_g : ∫ t : ℝ, g t = 1 / 2 := by
    dsimp only [g]
    rw [integral_indicator measurableSet_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      (Continuous.intervalIntegrable (u := fun t : ℝ => t) continuous_id 0 1)]
    norm_num [integral_id]
  have hint_f : ∫ u : Fin k → ℝ, f u = (1 / 2) ^ k := by
    dsimp only [f]
    rw [integral_fin_nat_prod_volume_eq_prod]
    simp [hint_g]
  have hsub : {u : Fin k → ℝ | (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) ∧ δ ≤ ∏ i, (1 - u i)} ⊆
      {u : Fin k → ℝ | δ ≤ f u} := by
    intro u ⟨hu, hle⟩
    dsimp only [Set.mem_ofPred_eq, f, g]
    have heq : ∏ i : Fin k, (Set.Icc (0 : ℝ) 1).indicator (fun t => 1 - t) (u i) = ∏ i, (1 - u i) := by
      refine Finset.prod_congr rfl fun i _ => Set.indicator_of_mem (hu i) _
    rw [heq]; exact hle
  have hmarkov := mul_meas_ge_le_integral_of_nonneg hf_nn hf_int δ
  rw [hint_f] at hmarkov
  have hfin : volume {u : Fin k → ℝ | (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) ∧ δ ≤ ∏ i, (1 - u i)} ≠ ⊤ := by
    have hle : volume {u : Fin k → ℝ | (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) ∧ δ ≤ ∏ i, (1 - u i)} ≤
        volume {u : Fin k → ℝ | ∀ i, u i ∈ Set.Icc (0 : ℝ) 1} := measure_mono fun u hu => hu.1
    rw [volume_unit_cube] at hle
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hle
  have hmeas_le : (volume {u : Fin k → ℝ | (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) ∧ δ ≤ ∏ i, (1 - u i)}).toReal ≤
      (1 / 2) ^ k / δ := by
    have h1 : (volume {u : Fin k → ℝ | (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) ∧ δ ≤ ∏ i, (1 - u i)}).toReal ≤
        (volume {u : Fin k → ℝ | δ ≤ f u}).toReal := by
      have hfin2 : volume {u : Fin k → ℝ | δ ≤ f u} ≠ ⊤ := by
        have hsub_cube : {u : Fin k → ℝ | δ ≤ f u} ⊆ {u : Fin k → ℝ | ∀ i, u i ∈ Set.Icc (0 : ℝ) 1} := by
          intro u hu i
          by_contra hi
          have hf0 : f u = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)
          have hu' : δ ≤ f u := hu
          linarith
        have hle2 := measure_mono (μ := (volume : Measure (Fin k → ℝ))) hsub_cube
        rw [volume_unit_cube] at hle2
        exact ne_top_of_le_ne_top ENNReal.one_ne_top hle2
      exact ENNReal.toReal_mono hfin2 (measure_mono hsub)
    rw [le_div_iff₀ hδ]
    have hmk : δ * (volume {u : Fin k → ℝ | δ ≤ f u}).toReal ≤ (1 / 2) ^ k := hmarkov
    have := mul_le_mul_of_nonneg_left h1 hδ.le
    linarith
  rw [← ENNReal.ofReal_toReal hfin]
  exact ENNReal.ofReal_le_ofReal hmeas_le

private lemma volume_cylinder_succ {k : ℕ} (Q : (Fin k → ℝ) → Prop) :
    volume {u : Fin (k + 1) → ℝ | (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) ∧ Q (fun j : Fin k => u j.castSucc)} =
      volume {v : Fin k → ℝ | (∀ j, v j ∈ Set.Icc (0 : ℝ) 1) ∧ Q v} := by
  have hmp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) (Fin.last k)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) (Fin.last k)
  have he1 : ∀ u : Fin (k + 1) → ℝ, (e u).1 = u (Fin.last k) := fun u => rfl
  have he2 : ∀ u : Fin (k + 1) → ℝ, (e u).2 = fun j : Fin k => u j.castSucc := by
    intro u; funext j
    show u ((Fin.last k).succAbove j) = u j.castSucc
    rw [Fin.succAbove_last_apply]
  have hpre : {u : Fin (k + 1) → ℝ | (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) ∧ Q (fun j : Fin k => u j.castSucc)} =
      e ⁻¹' (Set.Icc (0 : ℝ) 1 ×ˢ {v : Fin k → ℝ | (∀ j, v j ∈ Set.Icc (0 : ℝ) 1) ∧ Q v}) := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod, he1, he2]
    constructor
    · rintro ⟨hu, hS⟩
      exact ⟨hu (Fin.last k), ⟨fun j => hu j.castSucc, hS⟩⟩
    · rintro ⟨hlast, ⟨hcast, hS⟩⟩
      refine ⟨fun i => ?_, hS⟩
      exact Fin.lastCases hlast hcast i
  rw [hpre, hmp.measure_preimage_equiv, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
  simp

private lemma volume_cylinder {k k' : ℕ} (hk : k ≤ k') (Q : (Fin k → ℝ) → Prop) :
    volume {u : Fin k' → ℝ | (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) ∧ Q (fun j : Fin k => u (Fin.castLE hk j))} =
      volume {v : Fin k → ℝ | (∀ j, v j ∈ Set.Icc (0 : ℝ) 1) ∧ Q v} := by
  induction k', hk using Nat.le_induction with
  | base =>
    congr 1 <;> (ext u; simp)
  | succ m hm ih =>
    have hrew : {u : Fin (m + 1) → ℝ | (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) ∧
        Q (fun j : Fin k => u (Fin.castLE (Nat.le_succ_of_le hm) j))} =
      {u : Fin (m + 1) → ℝ | (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) ∧
        (fun w : Fin m → ℝ => Q (fun j : Fin k => w (Fin.castLE hm j))) (fun j : Fin m => u j.castSucc)} := by
      ext u; simp [Fin.castSucc_castLE]
    rw [hrew, volume_cylinder_succ (fun w : Fin m → ℝ => Q (fun j : Fin k => w (Fin.castLE hm j)))]
    exact ih

private lemma mass_diff_le_of_stable (P : ∀ {k : ℕ}, (Fin k → ℝ) → Prop) {δ : ℝ} (hδ : 0 < δ)
    (hstab : ∀ {k k' : ℕ} (hk : k ≤ k') (u : Fin k' → ℝ),
      (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) →
      ∏ j : Fin k, (1 - u (Fin.castLE hk j)) < δ →
      (P (piece u) ↔ P (piece (fun j : Fin k => u (Fin.castLE hk j)))))
    {k k' : ℕ} (hk : k ≤ k') :
    |mass k' P - mass k P| ≤ (1 / 2) ^ k / δ := by
  let A1 := {u : Fin k' → ℝ | (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) ∧ P (piece u)}
  let A2 := {u : Fin k' → ℝ | (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) ∧ P (piece (fun j : Fin k => u (Fin.castLE hk j)))}
  let E := {u : Fin k' → ℝ | (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) ∧ δ ≤ ∏ j : Fin k, (1 - u (Fin.castLE hk j))}
  have hA2_vol : (volume A2).toReal = mass k P := by
    dsimp only [A2, mass]
    rw [volume_cylinder hk (fun v : Fin k → ℝ => P (piece v))]
  have hE_vol : volume E ≤ ENNReal.ofReal ((1 / 2) ^ k / δ) := by
    dsimp only [E]
    rw [volume_cylinder hk (fun v : Fin k → ℝ => δ ≤ ∏ j : Fin k, (1 - v j))]
    exact volume_rem_ge k hδ
  have hsub1 : A1 ⊆ A2 ∪ E := by
    intro u ⟨hu, hP⟩
    by_cases hrem : ∏ j : Fin k, (1 - u (Fin.castLE hk j)) < δ
    · exact Or.inl ⟨hu, (hstab hk u hu hrem).mp hP⟩
    · exact Or.inr ⟨hu, not_lt.mp hrem⟩
  have hsub2 : A2 ⊆ A1 ∪ E := by
    intro u ⟨hu, hP⟩
    by_cases hrem : ∏ j : Fin k, (1 - u (Fin.castLE hk j)) < δ
    · exact Or.inl ⟨hu, (hstab hk u hu hrem).mpr hP⟩
    · exact Or.inr ⟨hu, not_lt.mp hrem⟩
  have hfin_cube : volume {u : Fin k' → ℝ | ∀ i, u i ∈ Set.Icc (0 : ℝ) 1} ≠ ⊤ := by
    rw [volume_unit_cube]; exact ENNReal.one_ne_top
  have hfin1 : volume A1 ≠ ⊤ := ne_top_of_le_ne_top hfin_cube
    (measure_mono (t := {u : Fin k' → ℝ | ∀ i, u i ∈ Set.Icc (0 : ℝ) 1}) fun u hu => hu.1)
  have hfin2 : volume A2 ≠ ⊤ := ne_top_of_le_ne_top hfin_cube
    (measure_mono (t := {u : Fin k' → ℝ | ∀ i, u i ∈ Set.Icc (0 : ℝ) 1}) fun u hu => hu.1)
  have hfinE : volume E ≠ ⊤ := ne_top_of_le_ne_top hfin_cube
    (measure_mono (t := {u : Fin k' → ℝ | ∀ i, u i ∈ Set.Icc (0 : ℝ) 1}) fun u hu => hu.1)
  have hle1 : (volume A1).toReal ≤ (volume A2).toReal + (volume E).toReal := by
    have h := (measure_mono (μ := volume) hsub1).trans (measure_union_le A2 E)
    have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin2, hfinE⟩) h
    rwa [ENNReal.toReal_add hfin2 hfinE] at htr
  have hle2 : (volume A2).toReal ≤ (volume A1).toReal + (volume E).toReal := by
    have h := (measure_mono (μ := volume) hsub2).trans (measure_union_le A1 E)
    have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin1, hfinE⟩) h
    rwa [ENNReal.toReal_add hfin1 hfinE] at htr
  have hE_real : (volume E).toReal ≤ (1 / 2) ^ k / δ := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hE_vol
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  dsimp only [mass] at hA2_vol ⊢
  rw [← hA2_vol, abs_le]
  constructor <;> linarith

private lemma mass_tendsto_of_stable (P : ∀ {k : ℕ}, (Fin k → ℝ) → Prop) {δ : ℝ} (hδ : 0 < δ)
    (hstab : ∀ {k k' : ℕ} (hk : k ≤ k') (u : Fin k' → ℝ),
      (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) →
      ∏ j : Fin k, (1 - u (Fin.castLE hk j)) < δ →
      (P (piece u) ↔ P (piece (fun j : Fin k => u (Fin.castLE hk j))))) :
    ∃ L : ℝ, Tendsto (fun k => mass k P) atTop (𝓝 L) ∧
      ∀ k : ℕ, |mass k P - L| ≤ (1 / 2) ^ k / δ := by
  have hcauchy : CauchySeq (fun k => mass k P) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hlim : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k / δ) atTop (𝓝 (0 / δ)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).div_const δ
    rw [zero_div] at hlim
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    have hbound : ∀ a b : ℕ, N ≤ a → a ≤ b → |mass b P - mass a P| < ε := by
      intro a b ha hab
      have h1 := mass_diff_le_of_stable P hδ hstab hab
      have h2 := hN a ha
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
      exact lt_of_le_of_lt h1 h2
    rcases le_total m n with hmn | hnm
    · rw [abs_sub_comm]; exact hbound m n hm hmn
    · exact hbound n m hn hnm
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨L, hL, fun k => ?_⟩
  have hlim : Tendsto (fun k' : ℕ => |mass k' P - mass k P|) atTop (𝓝 |L - mass k P|) :=
    (hL.sub_const _).abs
  have hle : |L - mass k P| ≤ (1 / 2) ^ k / δ :=
    le_of_tendsto hlim (by
      filter_upwards [eventually_ge_atTop k] with k' hk'
      exact mass_diff_le_of_stable P hδ hstab hk')
  rwa [abs_sub_comm] at hle

private lemma piece_castLE {k k' : ℕ} (hk : k ≤ k') (u : Fin k' → ℝ) (j : Fin k) :
    piece (fun l : Fin k => u (Fin.castLE hk l)) j = piece u (Fin.castLE hk j) := by
  dsimp only [piece]
  congr 1
  have hmap : Finset.Iio (Fin.castLE hk j) =
      (Finset.Iio j).map ⟨Fin.castLE hk, Fin.castLE_injective hk⟩ := by
    ext x
    simp only [Finset.mem_Iio, Finset.mem_map, Function.Embedding.coeFn_mk, Fin.lt_def, Fin.coe_castLE]
    constructor
    · intro hx
      refine ⟨⟨x.val, lt_trans hx j.isLt⟩, hx, by ext; simp⟩
    · rintro ⟨l, hl, rfl⟩; exact hl
  rw [hmap, Finset.prod_map]
  rfl

private lemma pcuts_stable (s t : ℝ) :
    ∀ {k k' : ℕ} (hk : k ≤ k') (u : Fin k' → ℝ),
      (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) →
      ∏ j : Fin k, (1 - u (Fin.castLE hk j)) < min s t →
      (pcuts s t (piece u) ↔ pcuts s t (piece (fun j : Fin k => u (Fin.castLE hk j)))) := by
  intro k k' hk u hu hrem
  have hs : ∏ j : Fin k, (1 - u (Fin.castLE hk j)) < s := lt_of_lt_of_le hrem (min_le_left _ _)
  have ht : ∏ j : Fin k, (1 - u (Fin.castLE hk j)) < t := lt_of_lt_of_le hrem (min_le_right _ _)
  simp only [pcuts, piece_castLE]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun j => h1 (Fin.castLE hk j), fun i j hi hj =>
      Fin.castLE_injective hk (h2 _ _ hi hj)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => ?_, fun i j hi hj => ?_⟩
    · by_cases hik : i.val < k
      · exact h1 ⟨i.val, hik⟩
      · exact (piece_le_rem_prefix hk hu i (not_lt.mp hik)).trans hs.le
    · have hik : i.val < k := by
        by_contra hnot
        linarith [piece_le_rem_prefix hk hu i (not_lt.mp hnot)]
      have hjk : j.val < k := by
        by_contra hnot
        linarith [piece_le_rem_prefix hk hu j (not_lt.mp hnot)]
      have heq := h2 ⟨i.val, hik⟩ ⟨j.val, hjk⟩ hi hj
      exact Fin.ext (congr_arg (fun x : Fin k => x.val) heq)

private lemma phits_stable (ε : ℝ) :
    ∀ {k k' : ℕ} (hk : k ≤ k') (u : Fin k' → ℝ),
      (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) →
      ∏ j : Fin k, (1 - u (Fin.castLE hk j)) < 1 / 4 - ε →
      (phits ε (piece u) ↔ phits ε (piece (fun j : Fin k => u (Fin.castLE hk j)))) := by
  intro k k' hk u hu hrem
  simp only [phits, piece_castLE]
  constructor
  · rintro ⟨i, hi⟩
    have hik : i.val < k := by
      by_contra hnot
      have hle := piece_le_rem_prefix hk hu i (not_lt.mp hnot)
      linarith [hi.1]
    exact ⟨⟨i.val, hik⟩, hi⟩
  · rintro ⟨j, hj⟩
    exact ⟨Fin.castLE hk j, hj⟩

private lemma phits_mass_ge (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 4) (k : ℕ) (hk : 1 ≤ k) :
    2 * ε ≤ mass k (phits ε) := by
  have h1 : mass 1 (phits ε) = 2 * ε := by
    dsimp only [mass]
    have hset : {u : Fin 1 → ℝ | (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) ∧ phits ε (piece u)} =
        Set.univ.pi (fun _ : Fin 1 => Set.Ioo (1 / 4 - ε) (1 / 4 + ε)) := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Ioo,
        phits, mid, piece]
      constructor
      · rintro ⟨_, ⟨i, hi⟩⟩ j
        rw [Subsingleton.elim j 0]
        rw [Subsingleton.elim i 0] at hi
        simpa [fin_Iio_zero] using hi
      · intro h
        refine ⟨fun i => ⟨by linarith [(h i).1], by linarith [(h i).2]⟩,
          ⟨0, by simpa [fin_Iio_zero] using h 0⟩⟩
    rw [hset, volume_pi_pi]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton, Real.volume_Ioo]
    rw [ENNReal.toReal_ofReal (by linarith)]
    ring
  rw [← h1]
  dsimp only [mass]
  have hsub : {u : Fin k → ℝ | (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) ∧
      phits ε (piece (fun j : Fin 1 => u (Fin.castLE hk j)))} ⊆
      {u : Fin k → ℝ | (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) ∧ phits ε (piece u)} := by
    intro u ⟨hu, ⟨j, hj⟩⟩
    rw [piece_castLE] at hj
    exact ⟨hu, ⟨Fin.castLE hk j, hj⟩⟩
  have hfin : volume {u : Fin k → ℝ | (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) ∧ phits ε (piece u)} ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [volume_unit_cube]; exact ENNReal.one_ne_top)
      (measure_mono (t := {u : Fin k → ℝ | ∀ i, u i ∈ Set.Icc (0 : ℝ) 1}) fun u hu => hu.1)
  have hcyl := volume_cylinder hk (fun v : Fin 1 → ℝ => phits ε (piece v))
  rw [← hcyl]
  exact ENNReal.toReal_mono hfin (measure_mono hsub)

private lemma volume_slab {k : ℕ} (i : Fin k) {η r : ℝ} (hη : 0 < η) (hη1 : η < 1) (hr : 0 ≤ r)
    (g : (Fin k → ℝ) → ℝ)
    (hg_indep : ∀ u v : Fin k → ℝ, (∀ j ≠ i, u j = v j) → g u = g v)
    (hg_meas : Measurable g) :
    volume {u : Fin k → ℝ | (∀ j, u j ∈ Set.Icc η (1 - η)) ∧ |piece u i - g u| ≤ r} ≤
      ENNReal.ofReal (2 * r / η ^ k) := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ m =>
    have hmp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i
    let S := {u : Fin (m + 1) → ℝ | (∀ j, u j ∈ Set.Icc η (1 - η)) ∧ |piece u i - g u| ≤ r}
    have hS_meas : MeasurableSet S := by
      have h1 : MeasurableSet {u : Fin (m + 1) → ℝ | ∀ j, u j ∈ Set.Icc η (1 - η)} := by
        have : {u : Fin (m + 1) → ℝ | ∀ j, u j ∈ Set.Icc η (1 - η)} =
            Set.univ.pi (fun _ => Set.Icc η (1 - η)) := by
          ext u; simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
        rw [this]
        exact MeasurableSet.univ_pi (fun _ => measurableSet_Icc)
      have hpiece_meas : Measurable (fun u : Fin (m + 1) → ℝ => piece u i) := by
        dsimp only [piece]
        refine (measurable_pi_apply i).mul ?_
        exact Finset.measurable_prod _ fun j _ => measurable_const.sub (measurable_pi_apply j)
      exact h1.inter (measurableSet_le (hpiece_meas.sub hg_meas).abs measurable_const)
    have hpre : S = e ⁻¹' (e '' S) := (e.preimage_image S).symm
    change volume S ≤ _
    rw [hpre, hmp.measure_preimage_equiv, Measure.volume_eq_prod]
    have heS_meas : MeasurableSet (e '' S) := (e.measurableSet_image).mpr hS_meas
    rw [Measure.prod_apply_symm heS_meas]
    have hslice : ∀ y : Fin m → ℝ,
        volume ((fun t : ℝ => (t, y)) ⁻¹' (e '' S)) ≤
          if (∀ j : Fin m, y j ∈ Set.Icc η (1 - η)) then ENNReal.ofReal (2 * r / η ^ (m + 1)) else 0 := by
      intro y
      split_ifs with hy
      · let u0 := e.symm (0, y)
        let P := ∏ j ∈ Finset.Iio i, (1 - u0 j)
        let c := g u0
        have hP_ge : η ^ (m + 1) ≤ P := by
          have hcard : (Finset.Iio i).card ≤ m + 1 :=
            (Finset.card_le_univ _).trans (by simp)
          have hterm : ∀ j ∈ Finset.Iio i, η ≤ 1 - u0 j := by
            intro j hj
            have hji : j ≠ i := ne_of_lt (Finset.mem_Iio.mp hj)
            obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hji
            have : u0 (i.succAbove l) = y l := by
              simp [u0, e, MeasurableEquiv.piFinSuccAbove_symm_apply]
            rw [this]; linarith [(hy l).2]
          calc η ^ (m + 1) ≤ η ^ (Finset.Iio i).card :=
                pow_le_pow_of_le_one hη.le hη1.le hcard
            _ = ∏ _j ∈ Finset.Iio i, η := by simp
            _ ≤ ∏ j ∈ Finset.Iio i, (1 - u0 j) :=
                Finset.prod_le_prod (fun _ _ => hη.le) hterm
        have hP_pos : 0 < P := lt_of_lt_of_le (by positivity) hP_ge
        have hsub : ((fun t : ℝ => (t, y)) ⁻¹' (e '' S)) ⊆ Set.Icc ((c - r) / P) ((c + r) / P) := by
          intro t ht
          simp only [Set.mem_preimage, Set.mem_image] at ht
          rcases ht with ⟨u, hu, heu⟩
          have hu_eq : u = e.symm (t, y) := by rw [← heu, e.symm_apply_apply]
          have hsame : ∀ j ≠ i, u j = u0 j := by
            intro j hji
            obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hji
            rw [hu_eq]
            simp [u0, e, MeasurableEquiv.piFinSuccAbove_symm_apply]
          have hgui : g u = c := hg_indep u u0 hsame
          have hui : u i = t := by
            rw [hu_eq]; simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
          have hpiece_eq : piece u i = t * P := by
            dsimp only [piece, P]
            rw [hui]
            congr 1
            refine Finset.prod_congr rfl fun j hj => ?_
            rw [hsame j (ne_of_lt (Finset.mem_Iio.mp hj))]
          have habs := hu.2
          rw [hpiece_eq, hgui, abs_le] at habs
          simp only [Set.mem_Icc, div_le_iff₀ hP_pos, le_div_iff₀ hP_pos]
          constructor <;> linarith
        calc volume ((fun t : ℝ => (t, y)) ⁻¹' (e '' S))
            ≤ volume (Set.Icc ((c - r) / P) ((c + r) / P)) := measure_mono hsub
          _ = ENNReal.ofReal ((c + r) / P - (c - r) / P) := Real.volume_Icc
          _ = ENNReal.ofReal (2 * r / P) := by congr 1; ring
          _ ≤ ENNReal.ofReal (2 * r / η ^ (m + 1)) :=
              ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (by linarith) (by positivity) hP_ge)
      · have hempty : ((fun t : ℝ => (t, y)) ⁻¹' (e '' S)) = ∅ := by
          ext t
          simp only [Set.mem_preimage, Set.mem_image, Set.mem_empty_iff_false, iff_false]
          rintro ⟨u, hu, heu⟩
          apply hy
          intro j
          have hu_eq : u = e.symm (t, y) := by rw [← heu, e.symm_apply_apply]
          have : y j = u (i.succAbove j) := by
            rw [hu_eq]; simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
          rw [this]; exact hu.1 (i.succAbove j)
        rw [hempty, measure_empty]
    calc ∫⁻ y, volume ((fun t : ℝ => (t, y)) ⁻¹' (e '' S))
        ≤ ∫⁻ y, (if (∀ j : Fin m, y j ∈ Set.Icc η (1 - η)) then
            ENNReal.ofReal (2 * r / η ^ (m + 1)) else 0) := lintegral_mono hslice
      _ = ENNReal.ofReal (2 * r / η ^ (m + 1)) *
            volume {y : Fin m → ℝ | ∀ j : Fin m, y j ∈ Set.Icc η (1 - η)} := by
          have hmeas_c : MeasurableSet {y : Fin m → ℝ | ∀ j : Fin m, y j ∈ Set.Icc η (1 - η)} := by
            have : {y : Fin m → ℝ | ∀ j : Fin m, y j ∈ Set.Icc η (1 - η)} =
                Set.univ.pi (fun _ => Set.Icc η (1 - η)) := by
              ext y; simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
            rw [this]
            exact MeasurableSet.univ_pi (fun _ => measurableSet_Icc)
          have hind : (fun y : Fin m → ℝ => if (∀ j : Fin m, y j ∈ Set.Icc η (1 - η)) then
              ENNReal.ofReal (2 * r / η ^ (m + 1)) else 0) =
              {y : Fin m → ℝ | ∀ j : Fin m, y j ∈ Set.Icc η (1 - η)}.indicator
                (fun _ => ENNReal.ofReal (2 * r / η ^ (m + 1))) := by
            ext y; simp [Set.indicator]
          rw [hind, lintegral_indicator hmeas_c, lintegral_const, Measure.restrict_apply_univ]
      _ ≤ ENNReal.ofReal (2 * r / η ^ (m + 1)) * 1 := by
          gcongr
          calc volume {y : Fin m → ℝ | ∀ j : Fin m, y j ∈ Set.Icc η (1 - η)}
              ≤ volume {y : Fin m → ℝ | ∀ j : Fin m, y j ∈ Set.Icc (0 : ℝ) 1} :=
                measure_mono fun y hy j => ⟨by linarith [(hy j).1], by linarith [(hy j).2]⟩
            _ = 1 := volume_unit_cube m
      _ = ENNReal.ofReal (2 * r / η ^ (m + 1)) := mul_one _

private lemma prod_sub_abs_le {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, f i ∈ Set.Icc (0 : ℝ) 1) (hg : ∀ i ∈ s, g i ∈ Set.Icc (0 : ℝ) 1) :
    |∏ i ∈ s, f i - ∏ i ∈ s, g i| ≤ ∑ i ∈ s, |f i - g i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    have hrew : f a * ∏ i ∈ s, f i - g a * ∏ i ∈ s, g i =
        (f a - g a) * ∏ i ∈ s, f i + g a * (∏ i ∈ s, f i - ∏ i ∈ s, g i) := by ring
    rw [hrew]
    have hfa : f a ∈ Set.Icc (0 : ℝ) 1 := hf a (Finset.mem_insert_self a s)
    have hga : g a ∈ Set.Icc (0 : ℝ) 1 := hg a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, f i ∈ Set.Icc (0 : ℝ) 1 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hgs : ∀ i ∈ s, g i ∈ Set.Icc (0 : ℝ) 1 := fun i hi => hg i (Finset.mem_insert_of_mem hi)
    have hpf_nn : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => (hfs i hi).1
    have hpf_le : ∏ i ∈ s, f i ≤ 1 := Finset.prod_le_one (fun i hi => (hfs i hi).1) (fun i hi => (hfs i hi).2)
    calc |(f a - g a) * ∏ i ∈ s, f i + g a * (∏ i ∈ s, f i - ∏ i ∈ s, g i)|
        ≤ |(f a - g a) * ∏ i ∈ s, f i| + |g a * (∏ i ∈ s, f i - ∏ i ∈ s, g i)| := abs_add_le _ _
      _ = |f a - g a| * ∏ i ∈ s, f i + g a * |∏ i ∈ s, f i - ∏ i ∈ s, g i| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hpf_nn, abs_of_nonneg hga.1]
      _ ≤ |f a - g a| * 1 + 1 * |∏ i ∈ s, f i - ∏ i ∈ s, g i| := by
          gcongr
          exact hga.2
      _ = |f a - g a| + |∏ i ∈ s, f i - ∏ i ∈ s, g i| := by ring
      _ ≤ |f a - g a| + ∑ i ∈ s, |f i - g i| := by linarith [ih hfs hgs]

private lemma piece_lipschitz {k : ℕ} {u v : Fin k → ℝ} {h : ℝ}
    (hu : ∀ j, u j ∈ Set.Icc (0 : ℝ) 1) (hv : ∀ j, v j ∈ Set.Icc (0 : ℝ) 1)
    (huv : ∀ j, |u j - v j| ≤ h) (i : Fin k) :
    |piece u i - piece v i| ≤ (k : ℝ) * h := by
  dsimp only [piece]
  have hrew : u i * ∏ j ∈ Finset.Iio i, (1 - u j) - v i * ∏ j ∈ Finset.Iio i, (1 - v j) =
      (u i - v i) * ∏ j ∈ Finset.Iio i, (1 - u j) +
        v i * (∏ j ∈ Finset.Iio i, (1 - u j) - ∏ j ∈ Finset.Iio i, (1 - v j)) := by ring
  rw [hrew]
  have hp_nn : 0 ≤ ∏ j ∈ Finset.Iio i, (1 - u j) :=
    Finset.prod_nonneg fun j _ => by linarith [(hu j).2]
  have hp_le : ∏ j ∈ Finset.Iio i, (1 - u j) ≤ 1 :=
    Finset.prod_le_one (fun j _ => by linarith [(hu j).2]) (fun j _ => by linarith [(hu j).1])
  have hprod_diff : |∏ j ∈ Finset.Iio i, (1 - u j) - ∏ j ∈ Finset.Iio i, (1 - v j)| ≤
      ∑ j ∈ Finset.Iio i, |u j - v j| := by
    have := prod_sub_abs_le (Finset.Iio i) (fun j => 1 - u j) (fun j => 1 - v j)
      (fun j _ => ⟨by linarith [(hu j).2], by linarith [(hu j).1]⟩)
      (fun j _ => ⟨by linarith [(hv j).2], by linarith [(hv j).1]⟩)
    refine this.trans_eq ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    have : (1 - u j) - (1 - v j) = -(u j - v j) := by ring
    rw [this, abs_neg]
  have hsum_le : ∑ j ∈ Finset.Iio i, |u j - v j| ≤ ((Finset.Iio i).card : ℝ) * h := by
    calc ∑ j ∈ Finset.Iio i, |u j - v j| ≤ ∑ _j ∈ Finset.Iio i, h := Finset.sum_le_sum fun j _ => huv j
      _ = ((Finset.Iio i).card : ℝ) * h := by simp
  have hcard_lt : (Finset.Iio i).card + 1 ≤ k := by
    have : (Finset.Iio i).card = i.val := by simp [Fin.card_Iio]
    rw [this]; exact i.isLt
  have hh_nn : 0 ≤ h := (abs_nonneg _).trans (huv i)
  calc |(u i - v i) * ∏ j ∈ Finset.Iio i, (1 - u j) +
        v i * (∏ j ∈ Finset.Iio i, (1 - u j) - ∏ j ∈ Finset.Iio i, (1 - v j))|
      ≤ |(u i - v i) * ∏ j ∈ Finset.Iio i, (1 - u j)| +
        |v i * (∏ j ∈ Finset.Iio i, (1 - u j) - ∏ j ∈ Finset.Iio i, (1 - v j))| := abs_add_le _ _
    _ = |u i - v i| * ∏ j ∈ Finset.Iio i, (1 - u j) +
        v i * |∏ j ∈ Finset.Iio i, (1 - u j) - ∏ j ∈ Finset.Iio i, (1 - v j)| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hp_nn, abs_of_nonneg (hv i).1]
    _ ≤ h * 1 + 1 * (((Finset.Iio i).card : ℝ) * h) := by
        have h1 : |u i - v i| * ∏ j ∈ Finset.Iio i, (1 - u j) ≤ h * 1 :=
          mul_le_mul (huv i) hp_le hp_nn hh_nn
        have h2 : v i * |∏ j ∈ Finset.Iio i, (1 - u j) - ∏ j ∈ Finset.Iio i, (1 - v j)| ≤
            1 * (((Finset.Iio i).card : ℝ) * h) :=
          mul_le_mul (hv i).2 (hprod_diff.trans hsum_le) (abs_nonneg _) zero_le_one
        linarith
    _ = (((Finset.Iio i).card + 1 : ℕ) : ℝ) * h := by push_cast; ring
    _ ≤ (k : ℝ) * h := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_lt) hh_nn

/-! ### Section 6: Grid Approximation and Bridge to Discrete Density -/

private noncomputable def gridBoxA {k M : ℕ} (η : ℝ) (m : Fin k → Fin M) (i : Fin k) : ℝ :=
  η + ((m i : ℕ) : ℝ) * ((1 - 2 * η) / (M : ℝ))

private noncomputable def gridBoxB {k M : ℕ} (η : ℝ) (m : Fin k → Fin M) (i : Fin k) : ℝ :=
  η + (((m i : ℕ) + 1 : ℕ) : ℝ) * ((1 - 2 * η) / (M : ℝ))

private lemma gridBox_mem_disjoint {k M : ℕ} {η : ℝ} (hη : 0 < η) (hη2 : η < 1 / 2)
    (hM : 0 < M) {m1 m2 : Fin k → Fin M} (hne : m1 ≠ m2)
    {u : Fin k → ℝ}
    (h1 : ∀ i, gridBoxA η m1 i < u i ∧ u i ≤ gridBoxB η m1 i)
    (h2 : ∀ i, gridBoxA η m2 i < u i ∧ u i ≤ gridBoxB η m2 i) : False := by
  have hstep : 0 < (1 - 2 * η) / (M : ℝ) := div_pos (by linarith) (Nat.cast_pos.mpr hM)
  obtain ⟨i, hi⟩ : ∃ i, m1 i ≠ m2 i := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  have hlt_or : (m1 i : ℕ) < (m2 i : ℕ) ∨ (m2 i : ℕ) < (m1 i : ℕ) :=
    lt_or_gt_of_ne (fun h => hi (Fin.ext h))
  rcases hlt_or with hlt | hlt
  · have hle : ((m1 i : ℕ) + 1 : ℕ) ≤ (m2 i : ℕ) := hlt
    have hle_r : (((m1 i : ℕ) + 1 : ℕ) : ℝ) ≤ ((m2 i : ℕ) : ℝ) := by exact_mod_cast hle
    have hB_le_A : gridBoxB η m1 i ≤ gridBoxA η m2 i := by
      dsimp only [gridBoxA, gridBoxB]; nlinarith
    linarith [(h1 i).2, (h2 i).1]
  · have hle : ((m2 i : ℕ) + 1 : ℕ) ≤ (m1 i : ℕ) := hlt
    have hle_r : (((m2 i : ℕ) + 1 : ℕ) : ℝ) ≤ ((m1 i : ℕ) : ℝ) := by exact_mod_cast hle
    have hB_le_A : gridBoxB η m2 i ≤ gridBoxA η m1 i := by
      dsimp only [gridBoxA, gridBoxB]; nlinarith
    linarith [(h2 i).2, (h1 i).1]

private lemma gridBox_volume {k M : ℕ} {η : ℝ} (hη2 : η < 1 / 2) (hM : 0 < M) (m : Fin k → Fin M) :
    volume {u : Fin k → ℝ | ∀ i, gridBoxA η m i < u i ∧ u i ≤ gridBoxB η m i} =
      ENNReal.ofReal (∏ i : Fin k, (gridBoxB η m i - gridBoxA η m i)) := by
  have hstep : 0 < (1 - 2 * η) / (M : ℝ) := div_pos (by linarith) (Nat.cast_pos.mpr hM)
  have hset : {u : Fin k → ℝ | ∀ i, gridBoxA η m i < u i ∧ u i ≤ gridBoxB η m i} =
      Set.univ.pi (fun i => Set.Ioc (gridBoxA η m i) (gridBoxB η m i)) := by
    ext u; simp [Set.mem_pi, Set.mem_Ioc]
  rw [hset, volume_pi_pi]
  simp_rw [Real.volume_Ioc]
  rw [ENNReal.ofReal_prod_of_nonneg]
  intro i _
  dsimp only [gridBoxA, gridBoxB]; push_cast; nlinarith

private lemma grid_cover_volume {k M : ℕ} {η : ℝ} (hη : 0 < η) (hη2 : η < 1 / 2) (hM : 0 < M) :
    volume ({u : Fin k → ℝ | ∀ i, u i ∈ Set.Icc (0 : ℝ) 1} \
      ⋃ m : Fin k → Fin M, {u : Fin k → ℝ | ∀ i, gridBoxA η m i < u i ∧ u i ≤ gridBoxB η m i}) ≤
      ENNReal.ofReal (2 * (k : ℝ) * η) := by
  have hstep : 0 < (1 - 2 * η) / (M : ℝ) := div_pos (by linarith) (Nat.cast_pos.mpr hM)
  have hsub : {u : Fin k → ℝ | ∀ i, u i ∈ Set.Icc (0 : ℝ) 1} \
      ⋃ m : Fin k → Fin M, {u : Fin k → ℝ | ∀ i, gridBoxA η m i < u i ∧ u i ≤ gridBoxB η m i} ⊆
      ⋃ i : Fin k, {u : Fin k → ℝ | (∀ j, u j ∈ Set.Icc (0 : ℝ) 1) ∧ (u i ≤ η ∨ 1 - η < u i)} := by
    intro u ⟨hu, hnot⟩
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hnot ⊢
    by_contra hall
    push Not at hall
    have hgt : ∀ i, η < u i ∧ u i ≤ 1 - η := fun i => (hall i) hu
    let m : Fin k → Fin M := fun i =>
      ⟨min (M - 1) ⌊(u i - η) / ((1 - 2 * η) / (M : ℝ))⌋₊, by omega⟩
    -- Actually, use Nat.ceil ((u i - η) / step) - 1 so that A < u i ≤ B!
    let m' : Fin k → Fin M := fun i =>
      ⟨Nat.ceil ((u i - η) / ((1 - 2 * η) / (M : ℝ))) - 1, by
        have hpos : 0 < (u i - η) / ((1 - 2 * η) / (M : ℝ)) :=
          div_pos (by linarith [(hgt i).1]) hstep
        have hle : (u i - η) / ((1 - 2 * η) / (M : ℝ)) ≤ (M : ℝ) := by
          rw [div_le_iff₀ hstep]
          have : (M : ℝ) * ((1 - 2 * η) / (M : ℝ)) = 1 - 2 * η := by
            have hMne : (M : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM).ne'
            field_simp
          linarith [(hgt i).2]
        have hceil_le : Nat.ceil ((u i - η) / ((1 - 2 * η) / (M : ℝ))) ≤ M :=
          Nat.ceil_le.mpr hle
        have hceil_pos : 1 ≤ Nat.ceil ((u i - η) / ((1 - 2 * η) / (M : ℝ))) :=
          Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hpos).ne'
        omega⟩
    apply hnot; refine ⟨m', ?_⟩
    intro i
    have hpos : 0 < (u i - η) / ((1 - 2 * η) / (M : ℝ)) :=
      div_pos (by linarith [(hgt i).1]) hstep
    have hceil_pos : 1 ≤ Nat.ceil ((u i - η) / ((1 - 2 * η) / (M : ℝ))) :=
      Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hpos).ne'
    dsimp only [gridBoxA, gridBoxB, m']
    constructor
    · have hlt : ((Nat.ceil ((u i - η) / ((1 - 2 * η) / (M : ℝ))) - 1 : ℕ) : ℝ) <
          (u i - η) / ((1 - 2 * η) / (M : ℝ)) := by
        by_contra hge; push Not at hge
        have := Nat.ceil_le.mpr hge
        omega
      have := (lt_div_iff₀ hstep).mp hlt
      linarith
    · have hle := Nat.le_ceil ((u i - η) / ((1 - 2 * η) / (M : ℝ)))
      have heq : (Nat.ceil ((u i - η) / ((1 - 2 * η) / (M : ℝ))) - 1 + 1 : ℕ) =
          Nat.ceil ((u i - η) / ((1 - 2 * η) / (M : ℝ))) := by omega
      rw [heq]
      have := (div_le_iff₀ hstep).mp hle
      linarith
  have hsingle : ∀ i : Fin k,
      volume {u : Fin k → ℝ | (∀ j, u j ∈ Set.Icc (0 : ℝ) 1) ∧ (u i ≤ η ∨ 1 - η < u i)} ≤
        ENNReal.ofReal (2 * η) := by
    intro i
    have hsub2 : {u : Fin k → ℝ | (∀ j, u j ∈ Set.Icc (0 : ℝ) 1) ∧ (u i ≤ η ∨ 1 - η < u i)} ⊆
        Set.univ.pi (fun j => if j = i then Set.Icc (0 : ℝ) η else Set.Icc (0 : ℝ) 1) ∪
        Set.univ.pi (fun j => if j = i then Set.Icc (1 - η) 1 else Set.Icc (0 : ℝ) 1) := by
      intro u ⟨hu, hbd⟩
      rcases hbd with hle | hgt
      · left; intro j _; dsimp only; split_ifs with hji
        · subst hji; exact ⟨(hu j).1, hle⟩
        · exact hu j
      · right; intro j _; dsimp only; split_ifs with hji
        · subst hji; exact ⟨hgt.le, (hu j).2⟩
        · exact hu j
    have hv1 : volume (Set.univ.pi (fun j : Fin k => if j = i then Set.Icc (0 : ℝ) η else Set.Icc (0 : ℝ) 1)) =
        ENNReal.ofReal η := by
      rw [volume_pi_pi]
      rw [Finset.prod_eq_single i]
      · simp [Real.volume_Icc]
      · intro j _ hji; simp [hji, Real.volume_Icc]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hv2 : volume (Set.univ.pi (fun j : Fin k => if j = i then Set.Icc (1 - η) 1 else Set.Icc (0 : ℝ) 1)) =
        ENNReal.ofReal η := by
      rw [volume_pi_pi]
      rw [Finset.prod_eq_single i]
      · simp [Real.volume_Icc]
      · intro j _ hji; simp [hji, Real.volume_Icc]
      · intro h; exact absurd (Finset.mem_univ i) h
    calc volume _ ≤ _ := (measure_mono hsub2).trans (measure_union_le _ _)
      _ = ENNReal.ofReal η + ENNReal.ofReal η := by rw [hv1, hv2]
      _ = ENNReal.ofReal (2 * η) := by rw [← ENNReal.ofReal_add hη.le hη.le]; ring_nf
  calc volume _ ≤ ∑ i : Fin k, volume {u : Fin k → ℝ | (∀ j, u j ∈ Set.Icc (0 : ℝ) 1) ∧ (u i ≤ η ∨ 1 - η < u i)} :=
        (measure_mono hsub).trans (measure_iUnion_fintype_le _ _)
    _ ≤ ∑ _i : Fin k, ENNReal.ofReal (2 * η) := Finset.sum_le_sum fun i _ => hsingle i
    _ = (k : ENNReal) * ENNReal.ofReal (2 * η) := by simp
    _ = ENNReal.ofReal (2 * (k : ℝ) * η) := by
        rw [← ENNReal.ofReal_natCast k, ← ENNReal.ofReal_mul (Nat.cast_nonneg k)]
        congr 1; ring

set_option maxHeartbeats 800000 in
private lemma discrete_box_lower_bound (sf : Bool) {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hcnt : ∀ Y : ℕ, |(((Finset.Icc 1 Y).filter (sample sf)).card : ℝ) - c * (Y : ℝ)| ≤ C * Real.sqrt Y)
    {k : ℕ} {η : ℝ} (hη : 0 < η) (hη1 : η < 1)
    (a b : Fin k → ℝ) (hab : ∀ i, η ≤ a i ∧ a i < b i ∧ b i ≤ 1 - η)
    (hinj_piece : ∀ u : Fin k → ℝ, (∀ i, a i < u i ∧ u i ≤ b i) → Function.Injective (piece u))
    (P : ℕ → Prop)
    (hP_box : ∀ᶠ X : ℕ in atTop, ∀ p ∈ boxTuplesR (X : ℝ) a b, ∀ n ∈ Finset.Icc (Nat.ceil ((X : ℝ) / Real.log X)) X,
      (∏ i, p i) ∣ n → P n)
    (γ : ℝ) (hγ : 0 < γ) :
    ∀ᶠ X : ℕ in atTop,
      (∏ i, (b i - a i)) - γ ≤
        (∑ n ∈ (Finset.Icc (Nat.ceil ((X : ℝ) / Real.log X)) X).filter (fun n => sample sf n ∧ P n),
          ∑ p ∈ (boxTuplesR (X : ℝ) a b).filter (fun p => (∏ i, p i) ∣ n), pWeight (n : ℝ) p) /
        prob (sample sf) X := by
  obtain ⟨Y0, hY02, M, hM_nn, hM⟩ := boxSumR_bound k η hη hη1
  have hprob_lim := prob_sample_tendsto sf hcnt
  have hbox_lim : Tendsto (fun X : ℕ => ∑ p ∈ boxTuplesR (X : ℝ) a b, (1 / ∏ i, (p i : ℝ)) * pWeight (X : ℝ) p)
      atTop (𝓝 (∏ i, (b i - a i))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hlog_lim : Tendsto (fun X : ℕ => M / Real.log X) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.mp hlog_lim ε hε
    refine ⟨max N1 (Nat.ceil Y0), fun X hX => ?_⟩
    rw [Real.dist_eq]
    have hXY0 : Y0 ≤ (X : ℝ) := (Nat.le_ceil Y0).trans (by exact_mod_cast (le_of_max_le_right hX))
    have h1 := hM a b hab (X : ℝ) hXY0
    have h2 := hN1 X (le_of_max_le_left hX)
    rw [Real.dist_eq, sub_zero] at h2
    exact lt_of_le_of_lt h1 (lt_of_le_of_lt (le_abs_self _) h2)
  -- For large X, let err(X) be the relative error in the cofactor count, tending to 0
  have herr_lim : Tendsto (fun X : ℕ =>
      (1 / Real.log X) + (2 * C / c) / (X : ℝ) ^ (η ^ k / 2) +
      ((k : ℝ) / c) / (X : ℝ) ^ (η ^ (k + 1)) + 3 / (X : ℝ) ^ (η ^ k)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun X : ℕ => 1 / Real.log X) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have h2 : Tendsto (fun X : ℕ => (2 * C / c) / (X : ℝ) ^ (η ^ k / 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_rpow_atTop (by positivity : 0 < η ^ k / 2)).comp tendsto_natCast_atTop_atTop)
    have h3 : Tendsto (fun X : ℕ => ((k : ℝ) / c) / (X : ℝ) ^ (η ^ (k + 1))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_rpow_atTop (by positivity : 0 < η ^ (k + 1))).comp tendsto_natCast_atTop_atTop)
    have h4 : Tendsto (fun X : ℕ => 3 / (X : ℝ) ^ (η ^ k)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_rpow_atTop (by positivity : 0 < η ^ k)).comp tendsto_natCast_atTop_atTop)
    simpa using ((h1.add h2).add h3).add h4
  have hprod_lim : Tendsto (fun X : ℕ =>
      (c * (1 - ((1 / Real.log X) + (2 * C / c) / (X : ℝ) ^ (η ^ k / 2) +
        ((k : ℝ) / c) / (X : ℝ) ^ (η ^ (k + 1)) + 3 / (X : ℝ) ^ (η ^ k))) /
        (prob (sample sf) X / (X : ℝ))) *
      (∑ p ∈ boxTuplesR (X : ℝ) a b, (1 / ∏ i, (p i : ℝ)) * pWeight (X : ℝ) p))
      atTop (𝓝 (∏ i, (b i - a i))) := by
    have hnum : Tendsto (fun X : ℕ => c * (1 - ((1 / Real.log X) + (2 * C / c) / (X : ℝ) ^ (η ^ k / 2) +
        ((k : ℝ) / c) / (X : ℝ) ^ (η ^ (k + 1)) + 3 / (X : ℝ) ^ (η ^ k)))) atTop (𝓝 c) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ)).sub herr_lim).const_mul c
    have hrat : Tendsto (fun X : ℕ =>
        c * (1 - ((1 / Real.log X) + (2 * C / c) / (X : ℝ) ^ (η ^ k / 2) +
          ((k : ℝ) / c) / (X : ℝ) ^ (η ^ (k + 1)) + 3 / (X : ℝ) ^ (η ^ k))) /
        (prob (sample sf) X / (X : ℝ))) atTop (𝓝 1) := by
      have h := hnum.div hprob_lim hc.ne'
      rw [div_self hc.ne'] at h
      exact h
    simpa [one_mul] using hrat.mul hbox_lim
  have hbig_X : ∀ᶠ X : ℕ in atTop,
      3 ≤ X ∧ 2 ≤ Real.log X ∧ 2 ≤ (X : ℝ) ^ (η ^ k) ∧
      0 < prob (sample sf) X ∧
      (1 / Real.log X) + (2 * C / c) / (X : ℝ) ^ (η ^ k / 2) +
        ((k : ℝ) / c) / (X : ℝ) ^ (η ^ (k + 1)) + 3 / (X : ℝ) ^ (η ^ k) ≤ 1 ∧
      (∏ i, (b i - a i)) - γ ≤
        (c * (1 - ((1 / Real.log X) + (2 * C / c) / (X : ℝ) ^ (η ^ k / 2) +
          ((k : ℝ) / c) / (X : ℝ) ^ (η ^ (k + 1)) + 3 / (X : ℝ) ^ (η ^ k))) /
          (prob (sample sf) X / (X : ℝ))) *
        (∑ p ∈ boxTuplesR (X : ℝ) a b, (1 / ∏ i, (p i : ℝ)) * pWeight (X : ℝ) p) := by
    have h1 : ∀ᶠ X : ℕ in atTop, 3 ≤ X := eventually_ge_atTop 3
    have h2 : ∀ᶠ X : ℕ in atTop, 2 ≤ Real.log X :=
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 2)
    have h3 : ∀ᶠ X : ℕ in atTop, 2 ≤ (X : ℝ) ^ (η ^ k) :=
      ((tendsto_rpow_atTop (by positivity : 0 < η ^ k)).comp tendsto_natCast_atTop_atTop).eventually
        (eventually_ge_atTop 2)
    have h4 : ∀ᶠ X : ℕ in atTop, 0 < prob (sample sf) X := by
      filter_upwards [hprob_lim.eventually (Ioi_mem_nhds hc), eventually_ge_atTop 1] with X hX hX1
      have hX_pos : (0 : ℝ) < X := by positivity
      exact (div_pos_iff_of_pos_right hX_pos).mp hX
    have h5 : ∀ᶠ X : ℕ in atTop,
        (1 / Real.log X) + (2 * C / c) / (X : ℝ) ^ (η ^ k / 2) +
          ((k : ℝ) / c) / (X : ℝ) ^ (η ^ (k + 1)) + 3 / (X : ℝ) ^ (η ^ k) ≤ 1 :=
      herr_lim.eventually (Iic_mem_nhds zero_lt_one)
    have h6 : ∀ᶠ X : ℕ in atTop,
        (∏ i, (b i - a i)) - γ ≤
          (c * (1 - ((1 / Real.log X) + (2 * C / c) / (X : ℝ) ^ (η ^ k / 2) +
            ((k : ℝ) / c) / (X : ℝ) ^ (η ^ (k + 1)) + 3 / (X : ℝ) ^ (η ^ k))) /
            (prob (sample sf) X / (X : ℝ))) *
          (∑ p ∈ boxTuplesR (X : ℝ) a b, (1 / ∏ i, (p i : ℝ)) * pWeight (X : ℝ) p) :=
      hprod_lim.eventually (Ici_mem_nhds (by linarith))
    filter_upwards [h1, h2, h3, h4, h5, h6] with X h1 h2 h3 h4 h5 h6
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  filter_upwards [hP_box, hbig_X] with X hPX ⟨hX3, hlogX2, hXpow2, hprob_pos, herr_le1, htarget⟩
  have hX1 : (1 : ℝ) < X := by exact_mod_cast (by omega : 1 < X)
  have hX_pos : (0 : ℝ) < X := by linarith
  have hlogX_pos : 0 < Real.log X := by linarith
  refine htarget.trans ?_
  rw [div_div_eq_mul_div, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hprob_pos.le
  -- Swap sum over n and p, then bound each p's cofactor count from below
  have hswap : ∑ p ∈ boxTuplesR (X : ℝ) a b,
      pWeight (X : ℝ) p *
        (((Finset.Icc (Nat.ceil ((X : ℝ) / Real.log X)) X).filter
          (fun n => sample sf n ∧ (∏ i, p i) ∣ n)).card : ℝ) ≤
      ∑ n ∈ (Finset.Icc (Nat.ceil ((X : ℝ) / Real.log X)) X).filter (fun n => sample sf n ∧ P n),
        ∑ p ∈ (boxTuplesR (X : ℝ) a b).filter (fun p => (∏ i, p i) ∣ n), pWeight (n : ℝ) p := by
    have hstep1 : ∑ p ∈ boxTuplesR (X : ℝ) a b,
        pWeight (X : ℝ) p *
          (((Finset.Icc (Nat.ceil ((X : ℝ) / Real.log X)) X).filter
            (fun n => sample sf n ∧ (∏ i, p i) ∣ n)).card : ℝ) =
        ∑ p ∈ boxTuplesR (X : ℝ) a b,
          ∑ n ∈ (Finset.Icc (Nat.ceil ((X : ℝ) / Real.log X)) X).filter
            (fun n => sample sf n ∧ (∏ i, p i) ∣ n), pWeight (X : ℝ) p := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hstep1]
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro n hn
    by_cases hsn : sample sf n
    · by_cases hPn : P n
      · rw [if_pos ⟨hsn, hPn⟩]
        apply Finset.sum_le_sum
        intro p hp
        by_cases hdvd : (∏ i, p i) ∣ n
        · rw [if_pos ⟨hsn, hdvd⟩, if_pos hdvd]
          -- pWeight X p ≤ pWeight n p because n ≤ X and denominators are positive!
          dsimp only [pWeight]
          have hn_mem := Finset.mem_Icc.mp hn
          have hn_le_X : (n : ℝ) ≤ (X : ℝ) := by exact_mod_cast hn_mem.2
          have hlogn_le : Real.log n ≤ Real.log X :=
            Real.log_le_log (by
              have : 1 ≤ Nat.ceil ((X : ℝ) / Real.log X) :=
                Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (div_pos hX_pos hlogX_pos)).ne'
              have : 1 ≤ n := this.trans hn_mem.1
              positivity) hn_le_X
          have hlogn_ge : Real.log X - Real.log (Real.log X) ≤ Real.log n := by
            have h1 : (X : ℝ) / Real.log X ≤ n :=
              (Nat.le_ceil _).trans (by exact_mod_cast hn_mem.1)
            have h2 := Real.log_le_log (div_pos hX_pos hlogX_pos) h1
            rwa [Real.log_div hX_pos.ne' hlogX_pos.ne'] at h2
          apply Finset.prod_le_prod
          · intro i _
            have hip := (Nat.mem_primesLE.mp ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp hp).1) i)).2
            have hrem := boxTuplesR_rem_pos hX1 hη (fun j => (hab j).2.2) hp i.val i.isLt.le
            have hIio : Finset.Iio i = Finset.univ.filter (fun j : Fin k => (j : ℕ) < i.val) := by
              ext j; simp only [Finset.mem_Iio, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
            rw [← hIio] at hrem
            have hden_pos : 0 < Real.log X - ∑ j ∈ Finset.Iio i, Real.log (p j) :=
              lt_of_lt_of_le (by positivity) hrem
            exact div_nonneg (Real.log_nonneg (by exact_mod_cast hip.one_lt.le)) hden_pos.le
          · intro i _
            have hip := (Nat.mem_primesLE.mp ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp hp).1) i)).2
            have hlogpi_nn : 0 ≤ Real.log (p i) := Real.log_nonneg (by exact_mod_cast hip.one_lt.le)
            have hrem_n_pos : 0 < Real.log n - ∑ j ∈ Finset.Iio i, Real.log (p j) := by
              have hsub_dvd : (∏ j ∈ Finset.Iio i, p j) * p i ∣ n := by
                have hsub : insert i (Finset.Iio i) ⊆ Finset.univ := Finset.subset_univ _
                have h1 : (∏ j ∈ insert i (Finset.Iio i), p j) ∣ ∏ j : Fin k, p j :=
                  Finset.prod_dvd_prod_of_subset _ _ _ hsub
                rw [Finset.prod_insert (by simp), mul_comm] at h1
                exact h1.trans hdvd
              have hn_pos : 0 < n := by
                have : 1 ≤ Nat.ceil ((X : ℝ) / Real.log X) :=
                  Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (div_pos hX_pos hlogX_pos)).ne'
                omega
              have hprod_le : (∏ j ∈ Finset.Iio i, (p j : ℝ)) * (p i : ℝ) ≤ (n : ℝ) := by
                rw [← Nat.cast_prod, ← Nat.cast_mul]
                exact_mod_cast Nat.le_of_dvd hn_pos hsub_dvd
              have hprod_pos : 0 < ∏ j ∈ Finset.Iio i, (p j : ℝ) := by
                apply Finset.prod_pos; intro j _
                have := (Nat.mem_primesLE.mp ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp hp).1) j)).2.pos
                positivity
              have hpi_gt1 : (1 : ℝ) < p i := by exact_mod_cast hip.one_lt
              have hstrict : (∏ j ∈ Finset.Iio i, (p j : ℝ)) < (n : ℝ) := by nlinarith
              have hlog_lt := Real.log_lt_log hprod_pos hstrict
              rw [Real.log_prod (fun j _ => by
                have := (Nat.mem_primesLE.mp ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp hp).1) j)).2.pos
                positivity)] at hlog_lt
              linarith
            exact div_le_div_of_nonneg_left hlogpi_nn hrem_n_pos (by linarith)
        · rw [if_neg (by tauto), if_neg hdvd]
      · rw [if_neg (by tauto)]
        rw [Finset.sum_eq_zero]
        intro p hp
        rw [if_neg]
        rintro ⟨_, hdvd⟩
        exact hPn (hPX p hp n hn hdvd)
    · rw [if_neg (by tauto), Finset.sum_eq_zero]
      intro p _
      rw [if_neg (by tauto)]
  refine le_trans ?_ hswap
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  have hp_prime : ∀ i, (p i).Prime := fun i =>
    (Nat.mem_primesLE.mp ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp hp).1) i)).2
  have hp_rem : ∀ i : Fin k, 0 < Real.log X - ∑ j ∈ Finset.Iio i, Real.log (p j) := by
    intro i
    have hrem := boxTuplesR_rem_pos hX1 hη (fun j => (hab j).2.2) hp i.val i.isLt.le
    have hIio : Finset.Iio i = Finset.univ.filter (fun j : Fin k => (j : ℕ) < i.val) := by
      ext j; simp only [Finset.mem_Iio, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
    rw [← hIio] at hrem
    exact lt_of_lt_of_le (by positivity) hrem
  have hp_inj : Function.Injective p := by
    intro i j hij
    have hu_in : ∀ l, a l < uCoord (X : ℝ) p l ∧ uCoord (X : ℝ) p l ≤ b l :=
      (Finset.mem_filter.mp hp).2
    apply hinj_piece (uCoord (X : ℝ) p) hu_in
    rw [piece_uCoord hX1 p hp_rem i, piece_uCoord hX1 p hp_rem j, hij]
  have hp_weight_nn : 0 ≤ pWeight (X : ℝ) p := by
    apply Finset.prod_nonneg
    intro i _
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast (hp_prime i).one_lt.le)) (hp_rem i).le
  have hP_pos : (0 : ℝ) < (∏ i, p i : ℕ) := by
    have : 0 < ∏ i, p i := Finset.prod_pos fun i _ => (hp_prime i).pos
    positivity
  have hP_cast : ((∏ i, p i : ℕ) : ℝ) = ∏ i, (p i : ℝ) := by rw [Nat.cast_prod]
  -- Bound X / P ≥ X ^ (η ^ k) ≥ 2
  have hXP_ge : (X : ℝ) ^ (η ^ k) ≤ (X : ℝ) / (∏ i, (p i : ℝ)) := by
    have hrem := boxTuplesR_rem_pos hX1 hη (fun j => (hab j).2.2) hp k le_rfl
    have hall : Finset.univ.filter (fun j : Fin k => (j : ℕ) < k) = Finset.univ := by
      ext j; simp [j.isLt]
    rw [hall] at hrem
    have hlog_div : Real.log ((X : ℝ) / (∏ i, (p i : ℝ))) = Real.log X - ∑ i : Fin k, Real.log (p i) := by
      rw [Real.log_div hX_pos.ne' (by rw [← hP_cast]; exact hP_pos.ne'),
        Real.log_prod (fun i _ => by have := (hp_prime i).pos; positivity)]
    rw [Real.rpow_def_of_pos hX_pos, ← Real.exp_log (div_pos hX_pos (by rw [← hP_cast]; exact hP_pos))]
    apply Real.exp_le_exp.mpr
    rw [hlog_div]; linarith
  let U := X / ∏ i, p i
  let L := ⌊(X : ℝ) / ((∏ i, (p i : ℝ)) * Real.log X)⌋₊
  have hU_ge : (X : ℝ) / (∏ i, (p i : ℝ)) - 1 ≤ (U : ℝ) := by
    have hmod : (X : ℝ) = (U : ℝ) * (∏ i, (p i : ℝ)) + ((X % ∏ i, p i : ℕ) : ℝ) := by
      rw [← hP_cast]; exact_mod_cast (Nat.div_add_mod' X (∏ i, p i)).symm
    have hrem_lt : ((X % ∏ i, p i : ℕ) : ℝ) < ∏ i, (p i : ℝ) := by
      rw [← hP_cast]; exact_mod_cast Nat.mod_lt X (Finset.prod_pos fun i _ => (hp_prime i).pos)
    rw [sub_le_iff_le_add, div_le_iff₀ (by rw [← hP_cast]; exact hP_pos)]
    linarith
  have hU_le : (U : ℝ) ≤ (X : ℝ) / (∏ i, (p i : ℝ)) := by
    rw [le_div_iff₀ (by rw [← hP_cast]; exact hP_pos), ← hP_cast]
    exact_mod_cast Nat.div_mul_le_self X (∏ i, p i)
  have hL_le : (L : ℝ) ≤ (X : ℝ) / ((∏ i, (p i : ℝ)) * Real.log X) :=
    Nat.floor_le (div_nonneg hX_pos.le (mul_nonneg (by rw [← hP_cast]; exact hP_pos.le) hlogX_pos.le))
  have hLU : L ≤ U := by
    have h1 : (L : ℝ) ≤ (U : ℝ) := by
      have hdiv2 : (X : ℝ) / ((∏ i, (p i : ℝ)) * Real.log X) ≤ (X : ℝ) / (∏ i, (p i : ℝ)) / 2 := by
        rw [div_div]
        exact div_le_div_of_nonneg_left hX_pos.le (by rw [← hP_cast]; positivity)
          (mul_le_mul_of_nonneg_left hlogX2 (by rw [← hP_cast]; exact hP_pos.le))
      linarith
    exact_mod_cast h1
  -- Injection from m ∈ Icc (L + 1) U with sample sf (P * m) into n ∈ Icc (ceil(X / log X)) X with sample sf n ∧ P ∣ n
  have hcard_ge : ((Finset.Icc (L + 1) U).filter (fun m => sample sf ((∏ i, p i) * m))).card ≤
      ((Finset.Icc (Nat.ceil ((X : ℝ) / Real.log X)) X).filter (fun n => sample sf n ∧ (∏ i, p i) ∣ n)).card := by
    have hinj_m : Set.InjOn (fun m => (∏ i, p i) * m)
        ↑((Finset.Icc (L + 1) U).filter (fun m => sample sf ((∏ i, p i) * m))) :=
      fun a _ b _ h => Nat.eq_of_mul_eq_mul_left (Finset.prod_pos fun i _ => (hp_prime i).pos) h
    rw [← Finset.card_image_of_injOn hinj_m]
    apply Finset.card_le_card
    intro n hn
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    rcases hn with ⟨m, ⟨⟨hmL, hmU⟩, hsm⟩, rfl⟩
    refine ⟨⟨?_, ?_⟩, hsm, ⟨m, rfl⟩⟩
    · apply Nat.ceil_le.mpr
      have hm_gt : (X : ℝ) / ((∏ i, (p i : ℝ)) * Real.log X) < (m : ℝ) := by
        have h1 : (L : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hmL
        have h2 := Nat.lt_floor_add_one ((X : ℝ) / ((∏ i, (p i : ℝ)) * Real.log X))
        exact lt_of_lt_of_le h2 h1
      rw [div_lt_iff₀ (mul_pos (by rw [← hP_cast]; exact hP_pos) hlogX_pos)] at hm_gt
      rw [Nat.cast_mul, hP_cast, div_le_iff₀ hlogX_pos]
      linarith
    · calc (∏ i, p i) * m ≤ (∏ i, p i) * U := Nat.mul_le_mul_left _ hmU
        _ ≤ X := by rw [mul_comm]; exact Nat.div_mul_le_self X (∏ i, p i)
  have hZ_pos : 0 < (X : ℝ) ^ (η ^ (k + 1)) := Real.rpow_pos_of_pos hX_pos _
  have hp_ge_Z : ∀ i, (X : ℝ) ^ (η ^ (k + 1)) ≤ (p i : ℝ) :=
    boxTuplesR_prime_ge hX1 hη (fun i => (hab i).1) (fun i => (hab i).2.2) hp
  have hcof := cofactor_sample_count_ge sf hc hC hcnt p hp_prime hp_inj hZ_pos hp_ge_Z L U hLU
  have hcard_ge_r : (((Finset.Icc (L + 1) U).filter (fun m => sample sf ((∏ i, p i) * m))).card : ℝ) ≤
      (((Finset.Icc (Nat.ceil ((X : ℝ) / Real.log X)) X).filter
        (fun n => sample sf n ∧ (∏ i, p i) ∣ n)).card : ℝ) := by exact_mod_cast hcard_ge
  let R := (X : ℝ) / (∏ i, (p i : ℝ))
  have hR_pos : 0 < R := div_pos hX_pos (by rw [← hP_cast]; exact hP_pos)
  have hR_ge : (X : ℝ) ^ (η ^ k) ≤ R := hXP_ge
  have hR_ge2 : 2 ≤ R := hXpow2.trans hR_ge
  have hsqrtU : Real.sqrt U ≤ R / (X : ℝ) ^ (η ^ k / 2) := by
    have hsqR : Real.sqrt U ≤ Real.sqrt R := Real.sqrt_le_sqrt hU_le
    have hR_half : (X : ℝ) ^ (η ^ k / 2) ≤ Real.sqrt R := by
      rw [Real.le_sqrt (by positivity) hR_pos.le, ← Real.rpow_two, ← Real.rpow_mul hX_pos.le]
      have : η ^ k / 2 * 2 = η ^ k := by ring
      rw [this]; exact hR_ge
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hX_pos _)]
    calc Real.sqrt U * (X : ℝ) ^ (η ^ k / 2) ≤ Real.sqrt R * Real.sqrt R :=
          mul_le_mul hsqR hR_half (by positivity) (Real.sqrt_nonneg _)
      _ = R := Real.mul_self_sqrt hR_pos.le
  have hlower_cof : c * (1 - ((1 / Real.log X) + (2 * C / c) / (X : ℝ) ^ (η ^ k / 2) +
        ((k : ℝ) / c) / (X : ℝ) ^ (η ^ (k + 1)) + 3 / (X : ℝ) ^ (η ^ k))) * R ≤
      c * ((U : ℝ) - (L : ℝ)) - 2 * C * Real.sqrt U - (k : ℝ) * (U : ℝ) / (X : ℝ) ^ (η ^ (k + 1)) - c := by
    have h1 : R / Real.log X = (1 / Real.log X) * R := by ring
    have h2 : (L : ℝ) ≤ (1 / Real.log X) * R := by
      calc (L : ℝ) ≤ (X : ℝ) / ((∏ i, (p i : ℝ)) * Real.log X) := hL_le
        _ = (1 / Real.log X) * R := by dsimp only [R]; ring
    have h3 : 2 * C * Real.sqrt U ≤ c * ((2 * C / c) / (X : ℝ) ^ (η ^ k / 2)) * R := by
      have hrew : c * ((2 * C / c) / (X : ℝ) ^ (η ^ k / 2)) * R =
          2 * C * (R / (X : ℝ) ^ (η ^ k / 2)) := by field_simp
      rw [hrew]
      exact mul_le_mul_of_nonneg_left hsqrtU (by linarith)
    have h4 : (k : ℝ) * (U : ℝ) / (X : ℝ) ^ (η ^ (k + 1)) ≤
        c * (((k : ℝ) / c) / (X : ℝ) ^ (η ^ (k + 1))) * R := by
      have hrew : c * (((k : ℝ) / c) / (X : ℝ) ^ (η ^ (k + 1))) * R =
          (k : ℝ) * R / (X : ℝ) ^ (η ^ (k + 1)) := by field_simp
      rw [hrew]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hU_le (Nat.cast_nonneg k)) hZ_pos.le
    have h5 : 2 * c ≤ c * (3 / (X : ℝ) ^ (η ^ k)) * R := by
      have hdiv : 1 ≤ R / (X : ℝ) ^ (η ^ k) :=
        (one_le_div (Real.rpow_pos_of_pos hX_pos _)).mpr hR_ge
      have hrew : c * (3 / (X : ℝ) ^ (η ^ k)) * R = 3 * c * (R / (X : ℝ) ^ (η ^ k)) := by ring
      rw [hrew]; nlinarith
    have h6 : c * (R - 1 - (L : ℝ)) ≤ c * ((U : ℝ) - (L : ℝ)) := by
      have hUR : R - 1 ≤ (U : ℝ) := hU_ge
      nlinarith
    have h7 : c * (1 - ((1 / Real.log X) + (2 * C / c) / (X : ℝ) ^ (η ^ k / 2) +
          ((k : ℝ) / c) / (X : ℝ) ^ (η ^ (k + 1)) + 3 / (X : ℝ) ^ (η ^ k))) * R =
        c * R - c * ((1 / Real.log X) * R) - c * ((2 * C / c) / (X : ℝ) ^ (η ^ k / 2)) * R -
        c * (((k : ℝ) / c) / (X : ℝ) ^ (η ^ (k + 1))) * R - c * (3 / (X : ℝ) ^ (η ^ k)) * R := by ring
    have h2c : c * (L : ℝ) ≤ c * ((1 / Real.log X) * R) := mul_le_mul_of_nonneg_left h2 hc.le
    linarith [h2c, h3, h4, h5, h6, h7]
  have hgoal_p : (c * (1 - ((1 / Real.log X) + (2 * C / c) / (X : ℝ) ^ (η ^ k / 2) +
        ((k : ℝ) / c) / (X : ℝ) ^ (η ^ (k + 1)) + 3 / (X : ℝ) ^ (η ^ k))) * (X : ℝ)) *
      ((1 / ∏ i, (p i : ℝ)) * pWeight (X : ℝ) p) ≤
      pWeight (X : ℝ) p *
        (((Finset.Icc (Nat.ceil ((X : ℝ) / Real.log X)) X).filter
          (fun n => sample sf n ∧ (∏ i, p i) ∣ n)).card : ℝ) := by
    have hrew : (c * (1 - ((1 / Real.log X) + (2 * C / c) / (X : ℝ) ^ (η ^ k / 2) +
          ((k : ℝ) / c) / (X : ℝ) ^ (η ^ (k + 1)) + 3 / (X : ℝ) ^ (η ^ k))) * (X : ℝ)) *
        ((1 / ∏ i, (p i : ℝ)) * pWeight (X : ℝ) p) =
        pWeight (X : ℝ) p * (c * (1 - ((1 / Real.log X) + (2 * C / c) / (X : ℝ) ^ (η ^ k / 2) +
          ((k : ℝ) / c) / (X : ℝ) ^ (η ^ (k + 1)) + 3 / (X : ℝ) ^ (η ^ k))) * R) := by
      dsimp only [R]; ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_left (hlower_cof.trans (hcof.trans hcard_ge_r)) hp_weight_nn
  exact hgoal_p

private lemma discrete_liminf_ge_of_grid (sf : Bool) {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hcnt : ∀ Y : ℕ, |(((Finset.Icc 1 Y).filter (sample sf)).card : ℝ) - c * (Y : ℝ)| ≤ C * Real.sqrt Y)
    {k M : ℕ} {η : ℝ} (hη : 0 < η) (hη2 : η < 1 / 2) (hM : 0 < M)
    (F : Finset (Fin k → Fin M))
    (hinj : ∀ m ∈ F, ∀ u : Fin k → ℝ, (∀ i, gridBoxA η m i < u i ∧ u i ≤ gridBoxB η m i) →
      Function.Injective (piece u))
    (P : ℕ → Prop)
    (hP : ∀ m ∈ F, ∀ᶠ X : ℕ in atTop, ∀ p ∈ boxTuplesR (X : ℝ) (gridBoxA η m) (gridBoxB η m),
      ∀ n ∈ Finset.Icc (Nat.ceil ((X : ℝ) / Real.log X)) X, (∏ i, p i) ∣ n → P n)
    (γ : ℝ) (hγ : 0 < γ) :
    ∀ᶠ X : ℕ in atTop,
      (∑ m ∈ F, ∏ i : Fin k, (gridBoxB η m i - gridBoxA η m i)) - γ ≤
        prob (fun n => sample sf n ∧ P n) X / prob (sample sf) X := by
  by_cases hF : F = ∅
  · subst hF
    filter_upwards [eventually_ge_atTop 2] with X _
    have hnn : 0 ≤ prob (fun n => sample sf n ∧ P n) X / prob (sample sf) X := by
      unfold prob; exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    simp only [Finset.sum_empty]
    linarith
  have hF_pos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hF).card_pos
  have hη1 : η < 1 := by linarith
  have hstep : 0 < (1 - 2 * η) / (M : ℝ) := div_pos (by linarith) (Nat.cast_pos.mpr hM)
  have hbox_each : ∀ m ∈ F, ∀ᶠ X : ℕ in atTop,
      (∏ i : Fin k, (gridBoxB η m i - gridBoxA η m i)) - γ / (F.card : ℝ) ≤
        (∑ n ∈ (Finset.Icc (Nat.ceil ((X : ℝ) / Real.log X)) X).filter (fun n => sample sf n ∧ P n),
          ∑ p ∈ (boxTuplesR (X : ℝ) (gridBoxA η m) (gridBoxB η m)).filter (fun p => (∏ i, p i) ∣ n),
            pWeight (n : ℝ) p) /
        prob (sample sf) X := by
    intro m hm
    apply discrete_box_lower_bound sf hc hC hcnt hη hη1 (gridBoxA η m) (gridBoxB η m)
    · intro i
      dsimp only [gridBoxA, gridBoxB]
      refine ⟨?_, ?_, ?_⟩
      · have : (0 : ℝ) ≤ (m i : ℕ) := Nat.cast_nonneg _
        nlinarith
      · push_cast; nlinarith
      · have hle : ((m i : ℕ) + 1 : ℕ) ≤ M := (m i).isLt
        have hle_r : (((m i : ℕ) + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hle
        have hmul : (M : ℝ) * ((1 - 2 * η) / (M : ℝ)) = 1 - 2 * η := by
          have hMne : (M : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM).ne'
          field_simp
        nlinarith
    · exact hinj m hm
    · exact hP m hm
    · exact div_pos hγ hF_pos
  have hall : ∀ᶠ X : ℕ in atTop, ∀ m ∈ F,
      (∏ i : Fin k, (gridBoxB η m i - gridBoxA η m i)) - γ / (F.card : ℝ) ≤
        (∑ n ∈ (Finset.Icc (Nat.ceil ((X : ℝ) / Real.log X)) X).filter (fun n => sample sf n ∧ P n),
          ∑ p ∈ (boxTuplesR (X : ℝ) (gridBoxA η m) (gridBoxB η m)).filter (fun p => (∏ i, p i) ∣ n),
            pWeight (n : ℝ) p) /
        prob (sample sf) X :=
    (Filter.eventually_all_finset F).mpr hbox_each
  have hprob_lim := prob_sample_tendsto sf hcnt
  have hprob_pos : ∀ᶠ X : ℕ in atTop, 0 < prob (sample sf) X := by
    filter_upwards [hprob_lim.eventually (Ioi_mem_nhds hc), eventually_ge_atTop 1] with X hX hX1
    exact (div_pos_iff_of_pos_right (by positivity : (0 : ℝ) < X)).mp hX
  have hceil_ge2 : ∀ᶠ X : ℕ in atTop, 2 ≤ Nat.ceil ((X : ℝ) / Real.log X) := by
    have hlim : Tendsto (fun X : ℕ => (X : ℝ) / Real.log X) atTop atTop := by
      have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
        simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      have h2 := h1.comp tendsto_natCast_atTop_atTop
      have hinv : Tendsto (fun X : ℕ => (Real.log X / (X : ℝ))⁻¹) atTop atTop :=
        Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h2 (by
          filter_upwards [eventually_ge_atTop 2] with X hX
          exact div_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < X))) (by positivity)))
      refine hinv.congr' ?_
      filter_upwards [eventually_ge_atTop 2] with X _
      simp [inv_div]
    filter_upwards [hlim.eventually (eventually_ge_atTop 2)] with X hX
    exact_mod_cast hX.trans (Nat.le_ceil _)
  filter_upwards [hall, hprob_pos, hceil_ge2, eventually_ge_atTop 3] with X hX hprobX hceil2 hX3
  have hX1 : (1 : ℝ) < X := by exact_mod_cast (by omega : 1 < X)
  have hsum_le : (∑ m ∈ F, ∏ i : Fin k, (gridBoxB η m i - gridBoxA η m i)) - γ ≤
      (∑ m ∈ F, ∑ n ∈ (Finset.Icc (Nat.ceil ((X : ℝ) / Real.log X)) X).filter (fun n => sample sf n ∧ P n),
        ∑ p ∈ (boxTuplesR (X : ℝ) (gridBoxA η m) (gridBoxB η m)).filter (fun p => (∏ i, p i) ∣ n),
          pWeight (n : ℝ) p) /
      prob (sample sf) X := by
    have h1 := Finset.sum_le_sum hX
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hF_pos.ne',
      ← Finset.sum_div] at h1
    exact h1
  refine hsum_le.trans ?_
  apply div_le_div_of_nonneg_right _ hprobX.le
  rw [Finset.sum_comm]
  calc ∑ n ∈ (Finset.Icc (Nat.ceil ((X : ℝ) / Real.log X)) X).filter (fun n => sample sf n ∧ P n),
        ∑ m ∈ F, ∑ p ∈ (boxTuplesR (X : ℝ) (gridBoxA η m) (gridBoxB η m)).filter (fun p => (∏ i, p i) ∣ n),
          pWeight (n : ℝ) p
      ≤ ∑ n ∈ (Finset.Icc (Nat.ceil ((X : ℝ) / Real.log X)) X).filter (fun n => sample sf n ∧ P n),
          (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro n hn
        have hn_mem := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
        have hn2 : 2 ≤ n := hceil2.trans hn_mem.1
        -- Pairwise disjointness of boxTuplesR for distinct m ∈ F, and inclusion into validTuples k n
        have hdisj : Set.PairwiseDisjoint (F : Set (Fin k → Fin M))
            (fun m => (boxTuplesR (X : ℝ) (gridBoxA η m) (gridBoxB η m)).filter (fun p => (∏ i, p i) ∣ n)) := by
          intro m1 _ m2 _ hne
          simp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          simp only [Finset.mem_filter, boxTuplesR] at hp1 hp2
          exact gridBox_mem_disjoint hη hη2 hM hne hp1.1.2 hp2.1.2
        rw [← Finset.sum_biUnion hdisj]
        have hsub_valid : F.biUnion (fun m =>
            (boxTuplesR (X : ℝ) (gridBoxA η m) (gridBoxB η m)).filter (fun p => (∏ i, p i) ∣ n)) ⊆
            validTuples k n := by
          intro p hp
          simp only [Finset.mem_biUnion, Finset.mem_filter, boxTuplesR, Fintype.mem_piFinset] at hp
          rcases hp with ⟨m, hmF, ⟨hp_le, hp_box⟩, hdvd⟩
          simp only [validTuples, Finset.mem_filter, Fintype.mem_piFinset]
          have hp_prime : ∀ i, (p i).Prime := fun i => (Nat.mem_primesLE.mp (hp_le i)).2
          have hp_rem : ∀ i : Fin k, 0 < Real.log X - ∑ j ∈ Finset.Iio i, Real.log (p j) := by
            intro i
            have hrem := boxTuplesR_rem_pos hX1 hη (fun j => by
              dsimp only [gridBoxB]
              have hle : ((m j : ℕ) + 1 : ℕ) ≤ M := (m j).isLt
              have hle_r : (((m j : ℕ) + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hle
              have hmul : (M : ℝ) * ((1 - 2 * η) / (M : ℝ)) = 1 - 2 * η := by
                have hMne : (M : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM).ne'
                field_simp
              nlinarith) (Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr hp_le, hp_box⟩) i.val i.isLt.le
            have hIio : Finset.Iio i = Finset.univ.filter (fun j : Fin k => (j : ℕ) < i.val) := by
              ext j; simp only [Finset.mem_Iio, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
            rw [← hIio] at hrem
            have hlogX : 0 < Real.log X := Real.log_pos hX1
            exact lt_of_lt_of_le (by positivity) hrem
          refine ⟨fun i => ?_, fun i j hij => ?_, hdvd⟩
          · rw [Nat.mem_primeFactors]
            exact ⟨hp_prime i, (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).trans hdvd, by omega⟩
          · apply hinj m hmF (uCoord (X : ℝ) p) hp_box
            rw [piece_uCoord hX1 p hp_rem i, piece_uCoord hX1 p hp_rem j, hij]
        have hnonneg : ∀ p ∈ validTuples k n, 0 ≤ pWeight (n : ℝ) p := by
          intro p hp
          simp only [validTuples, Finset.mem_filter, Fintype.mem_piFinset] at hp
          apply Finset.prod_nonneg
          intro i _
          have hip := (Nat.mem_primeFactors.mp (hp.1 i)).1
          apply div_nonneg (Real.log_nonneg (by exact_mod_cast hip.one_lt.le))
          have hsub_dvd : (∏ j ∈ Finset.Iio i, p j) ∣ n :=
            (Finset.prod_dvd_prod_of_subset _ Finset.univ _ (Finset.subset_univ _)).trans hp.2.2
          have hprod_le : (∏ j ∈ Finset.Iio i, (p j : ℝ)) ≤ (n : ℝ) := by
            rw [← Nat.cast_prod]; exact_mod_cast Nat.le_of_dvd (by omega) hsub_dvd
          have hprod_pos : 0 < ∏ j ∈ Finset.Iio i, (p j : ℝ) := by
            apply Finset.prod_pos; intro j _
            have := (Nat.mem_primeFactors.mp (hp.1 j)).1.pos; positivity
          have hlog_le : ∑ j ∈ Finset.Iio i, Real.log (p j) ≤ Real.log n := by
            rw [← Real.log_prod (fun j _ => by have := (Nat.mem_primeFactors.mp (hp.1 j)).1.pos; positivity)]
            exact Real.log_le_log hprod_pos hprod_le
          linarith
        exact (Finset.sum_le_sum_of_subset_of_nonneg hsub_valid (fun p hp _ => hnonneg p hp)).trans
          (sum_pWeight_le_one k n hn2)
    _ = (((Finset.Icc (Nat.ceil ((X : ℝ) / Real.log X)) X).filter (fun n => sample sf n ∧ P n)).card : ℝ) := by
        simp
    _ ≤ prob (fun n => sample sf n ∧ P n) X := by
        unfold prob
        exact_mod_cast Finset.card_le_card (fun n hn => by
          simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
          exact ⟨⟨hceil2.trans hn.1.1, hn.1.2⟩, hn.2⟩)

/-! ### Section 7: Combining Everything for Our Three Predicates -/

set_option maxHeartbeats 1600000 in
private lemma transfer_predicate {ε s t : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4) (hs : 0 < s) (ht : 0 < t)
    (P : ℕ → Prop) (Q : ∀ {k : ℕ}, (Fin k → ℝ) → Prop) (L : ℝ)
    (hQ_meas : ∀ k : ℕ, MeasurableSet {u : Fin k → ℝ | Q (piece u)})
    (hL : ∀ k : ℕ, |mass k Q - L| ≤ (1 / 2) ^ k / min s (min t (1 / 4 - ε)))
    (hQ_margin : ∀ (k : ℕ) (v w : Fin k → ℝ) (ρ : ℝ), 0 < ρ →
      (∀ i, |v i - w i| < ρ) →
      (∀ i, |v i - s| > ρ ∧ |v i - t| > ρ ∧ |v i - (1 / 4 - ε)| > ρ ∧ |v i - (1 / 4 + ε)| > ρ) →
      (Q v ↔ Q w))
    (hP_from_Q : ∀ (k : ℕ) (n : ℕ) (p : Fin k → ℕ), 2 ≤ n →
      (∀ i, (p i).Prime) → Function.Injective p → (∏ i, p i) ∣ n →
      (∀ q ∈ n.primeFactors, (∀ i, q ≠ p i) → size n q < min s (min t (1 / 4 - ε))) →
      (P n ↔ Q (fun i => size n (p i))))
    (sf : Bool) :
    Tendsto (fun X : ℕ => prob (fun n => sample sf n ∧ P n) X / prob (sample sf) X) atTop (𝓝 L) := by
  obtain ⟨c, hc, C, hC, hcnt⟩ := sample_count sf
  let δ := min s (min t (1 / 4 - ε))
  have hδ : 0 < δ := lt_min hs (lt_min ht (by linarith))
  have hliminf : ∀ (P' : ℕ → Prop) (Q' : ∀ {k : ℕ}, (Fin k → ℝ) → Prop) (L' : ℝ),
      (∀ k : ℕ, |mass k Q' - L'| ≤ (1 / 2) ^ k / δ) →
      (∀ (k : ℕ) (v w : Fin k → ℝ) (ρ : ℝ), 0 < ρ →
        (∀ i, |v i - w i| < ρ) →
        (∀ i, |v i - s| > ρ ∧ |v i - t| > ρ ∧ |v i - (1 / 4 - ε)| > ρ ∧ |v i - (1 / 4 + ε)| > ρ) →
        (Q' v ↔ Q' w)) →
      (∀ (k : ℕ) (n : ℕ) (p : Fin k → ℕ), 2 ≤ n →
        (∀ i, (p i).Prime) → Function.Injective p → (∏ i, p i) ∣ n →
        (∀ q ∈ n.primeFactors, (∀ i, q ≠ p i) → size n q < δ) →
        (P' n ↔ Q' (fun i => size n (p i)))) →
      ∀ γ : ℝ, 0 < γ → ∀ᶠ X : ℕ in atTop,
        L' - γ ≤ prob (fun n => sample sf n ∧ P' n) X / prob (sample sf) X := by
    intro P' Q' L' hL' hQ'_margin hP'_from_Q γ hγ
    -- Step 1: Choose k large enough that (1/2)^k / (δ/4) < γ / 10
    have hpow_lim : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k / (δ / 4)) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).div_const (δ / 4)
    obtain ⟨k, hk1, hk_tail⟩ : ∃ k : ℕ, 1 ≤ k ∧ (1 / 2 : ℝ) ^ k / (δ / 4) < γ / 10 := by
      have h1 := hpow_lim.eventually (Iio_mem_nhds (by positivity : 0 < γ / 10))
      obtain ⟨k, hk⟩ := (h1.and (eventually_ge_atTop 1)).exists
      exact ⟨k, hk.2, hk.1⟩
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
    have hmass_err : |mass k Q' - L'| < γ / 10 := by
      have h1 := hL' k
      have h2 : (1 / 2 : ℝ) ^ k / δ ≤ (1 / 2 : ℝ) ^ k / (δ / 4) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      linarith
    -- Step 2: Choose η > 0 small enough that η < 1/4 and 2 * k * η < γ / 10
    let η : ℝ := min (1 / 8) (γ / (40 * (k : ℝ)))
    have hη : 0 < η := lt_min (by norm_num) (by positivity)
    have hη2 : η < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hη1 : η < 1 := by linarith
    have hη_bound : 2 * (k : ℝ) * η < γ / 10 := by
      have hle : η ≤ γ / (40 * (k : ℝ)) := min_le_right _ _
      have hmul : 2 * (k : ℝ) * η ≤ 2 * (k : ℝ) * (γ / (40 * (k : ℝ))) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
      have hsimp : 2 * (k : ℝ) * (γ / (40 * (k : ℝ))) = γ / 20 := by field_simp; ring
      linarith
    -- Step 3: Choose M large enough that mesh h = (1 - 2*η)/M makes bad slabs < γ / 10 and k*h < δ/4
    have hM_exists : ∃ M : ℕ, 1 ≤ M ∧
        (k : ℝ) * ((1 - 2 * η) / (M : ℝ)) < δ / 4 ∧
        ((4 * (k : ℝ) + (k : ℝ) * (k : ℝ)) * (4 * ((k : ℝ) * ((1 - 2 * η) / (M : ℝ))) / η ^ k)) < γ / 10 := by
      let A1 := (k : ℝ) * (1 - 2 * η)
      let A2 := (4 * (k : ℝ) + (k : ℝ) * (k : ℝ)) * (4 * A1 / η ^ k)
      have hlim1 : Tendsto (fun M : ℕ => A1 / (M : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hlim2 : Tendsto (fun M : ℕ => A2 / (M : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hev := ((hlim1.eventually (Iio_mem_nhds (by positivity : 0 < δ / 4))).and
        (hlim2.eventually (Iio_mem_nhds (by positivity : 0 < γ / 10)))).and (eventually_ge_atTop 1)
      obtain ⟨M, ⟨h1, h2⟩, h3⟩ := hev.exists
      refine ⟨M, h3, ?_, ?_⟩
      · have hrew : (k : ℝ) * ((1 - 2 * η) / (M : ℝ)) = A1 / (M : ℝ) := by dsimp only [A1]; ring
        rw [hrew]; exact h1
      · have hrew : (4 * (k : ℝ) + (k : ℝ) * (k : ℝ)) * (4 * ((k : ℝ) * ((1 - 2 * η) / (M : ℝ))) / η ^ k) =
            A2 / (M : ℝ) := by dsimp only [A2, A1]; ring
        rw [hrew]; exact h2
    obtain ⟨M, hM1, hkh_lt, hslab_lt⟩ := hM_exists
    let h := (1 - 2 * η) / (M : ℝ)
    let ρ := (k : ℝ) * h
    have hh_pos : 0 < h := div_pos (by linarith) (Nat.cast_pos.mpr hM1)
    have hρ_pos : 0 < ρ := mul_pos hk_pos hh_pos
    -- Define the bad set in [η, 1 - η]^k
    let BadRem := {u : Fin k → ℝ | (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) ∧ δ / 4 ≤ ∏ i, (1 - u i)}
    let BadVal (c0 : ℝ) (i : Fin k) :=
      {u : Fin k → ℝ | (∀ j, u j ∈ Set.Icc η (1 - η)) ∧ |piece u i - c0| ≤ 2 * ρ}
    let BadEq (i j : Fin k) :=
      {u : Fin k → ℝ | (∀ l, u l ∈ Set.Icc η (1 - η)) ∧ |piece u i - piece u j| ≤ 2 * ρ}
    let BadAll : Set (Fin k → ℝ) :=
      BadRem ∪
      (⋃ i : Fin k, BadVal s i) ∪ (⋃ i : Fin k, BadVal t i) ∪
      (⋃ i : Fin k, BadVal (1 / 4 - ε) i) ∪ (⋃ i : Fin k, BadVal (1 / 4 + ε) i) ∪
      (⋃ i : Fin k, ⋃ j : Fin k, if j < i then BadEq i j else ∅)
    have hBadAll_vol : volume BadAll ≤ ENNReal.ofReal (γ / 5) := by
      have hrem_v : volume BadRem ≤ ENNReal.ofReal ((1 / 2) ^ k / (δ / 4)) :=
        volume_rem_ge k (by positivity)
      have hval_v : ∀ c0 : ℝ, volume (⋃ i : Fin k, BadVal c0 i) ≤
          ENNReal.ofReal ((k : ℝ) * (4 * ρ / η ^ k)) := by
        intro c0
        calc volume (⋃ i : Fin k, BadVal c0 i)
            ≤ ∑ i : Fin k, volume (BadVal c0 i) := measure_iUnion_fintype_le _ _
          _ ≤ ∑ _i : Fin k, ENNReal.ofReal (2 * (2 * ρ) / η ^ k) :=
              Finset.sum_le_sum fun i _ =>
                volume_slab i hη hη1 (r := 2 * ρ) (by positivity) (fun _ => c0) (fun _ _ _ => rfl) measurable_const
          _ = ENNReal.ofReal ((k : ℝ) * (4 * ρ / η ^ k)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg k)]
              congr 1; ring
      have heq_v : volume (⋃ i : Fin k, ⋃ j : Fin k, if j < i then BadEq i j else ∅) ≤
          ENNReal.ofReal (((k : ℝ) * (k : ℝ)) * (4 * ρ / η ^ k)) := by
        calc volume (⋃ i : Fin k, ⋃ j : Fin k, if j < i then BadEq i j else ∅)
            ≤ ∑ i : Fin k, volume (⋃ j : Fin k, if j < i then BadEq i j else ∅) :=
              measure_iUnion_fintype_le _ _
          _ ≤ ∑ i : Fin k, ∑ j : Fin k, volume (if j < i then BadEq i j else ∅) :=
              Finset.sum_le_sum fun i _ => measure_iUnion_fintype_le _ _
          _ ≤ ∑ _i : Fin k, ∑ _j : Fin k, ENNReal.ofReal (4 * ρ / η ^ k) := by
              apply Finset.sum_le_sum; intro i _
              apply Finset.sum_le_sum; intro j _
              split_ifs with hji
              · have hindep : ∀ u v : Fin k → ℝ, (∀ l ≠ i, u l = v l) → piece u j = piece v j := by
                  intro u v huv
                  dsimp only [piece]
                  rw [huv j (ne_of_lt hji)]
                  congr 1
                  refine Finset.prod_congr rfl fun l hl => ?_
                  rw [huv l (ne_of_lt (lt_trans (Finset.mem_Iio.mp hl) hji))]
                have hmeas : Measurable (fun u : Fin k → ℝ => piece u j) :=
                  (measurable_pi_apply j).mul (Finset.measurable_prod _ fun l _ =>
                    measurable_const.sub (measurable_pi_apply l))
                have hv := volume_slab i hη hη1 (r := 2 * ρ) (by positivity) (fun u => piece u j) hindep hmeas
                have h4 : 2 * (2 * ρ) / η ^ k = 4 * ρ / η ^ k := by ring
                rw [h4] at hv
                exact hv
              · simp
          _ = ENNReal.ofReal (((k : ℝ) * (k : ℝ)) * (4 * ρ / η ^ k)) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                ← mul_assoc]
              rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg k),
                ← ENNReal.ofReal_mul (by positivity)]
      have htot : volume BadAll ≤
          volume BadRem +
          volume (⋃ i : Fin k, BadVal s i) + volume (⋃ i : Fin k, BadVal t i) +
          volume (⋃ i : Fin k, BadVal (1 / 4 - ε) i) + volume (⋃ i : Fin k, BadVal (1 / 4 + ε) i) +
          volume (⋃ i : Fin k, ⋃ j : Fin k, if j < i then BadEq i j else ∅) := by
        dsimp only [BadAll]
        calc volume _ ≤ volume (BadRem ∪ (⋃ i, BadVal s i) ∪ (⋃ i, BadVal t i) ∪
              (⋃ i, BadVal (1 / 4 - ε) i) ∪ (⋃ i, BadVal (1 / 4 + ε) i)) +
              volume (⋃ i, ⋃ j, if j < i then BadEq i j else ∅) := measure_union_le _ _
          _ ≤ _ := by
              gcongr
              calc volume _ ≤ volume (BadRem ∪ (⋃ i, BadVal s i) ∪ (⋃ i, BadVal t i) ∪
                    (⋃ i, BadVal (1 / 4 - ε) i)) + volume (⋃ i, BadVal (1 / 4 + ε) i) := measure_union_le _ _
                _ ≤ _ := by
                    gcongr
                    calc volume _ ≤ volume (BadRem ∪ (⋃ i, BadVal s i) ∪ (⋃ i, BadVal t i)) +
                          volume (⋃ i, BadVal (1 / 4 - ε) i) := measure_union_le _ _
                      _ ≤ _ := by
                          gcongr
                          calc volume _ ≤ volume (BadRem ∪ (⋃ i, BadVal s i)) +
                                volume (⋃ i, BadVal t i) := measure_union_le _ _
                            _ ≤ _ := by gcongr; exact measure_union_le _ _
      refine htot.trans ?_
      calc _ ≤ ENNReal.ofReal ((1 / 2) ^ k / (δ / 4)) +
            ENNReal.ofReal ((k : ℝ) * (4 * ρ / η ^ k)) + ENNReal.ofReal ((k : ℝ) * (4 * ρ / η ^ k)) +
            ENNReal.ofReal ((k : ℝ) * (4 * ρ / η ^ k)) + ENNReal.ofReal ((k : ℝ) * (4 * ρ / η ^ k)) +
            ENNReal.ofReal (((k : ℝ) * (k : ℝ)) * (4 * ρ / η ^ k)) := by
            gcongr
            · exact hval_v s
            · exact hval_v t
            · exact hval_v (1 / 4 - ε)
            · exact hval_v (1 / 4 + ε)
        _ = ENNReal.ofReal ((1 / 2) ^ k / (δ / 4) +
            (4 * (k : ℝ) + (k : ℝ) * (k : ℝ)) * (4 * ρ / η ^ k)) := by
            repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; ring
        _ ≤ ENNReal.ofReal (γ / 5) := ENNReal.ofReal_le_ofReal (by dsimp only [ρ, h]; linarith)
    -- Step 4: Select the Finset F of grid boxes containing a good Q'-point
    let Box (m : Fin k → Fin M) : Set (Fin k → ℝ) :=
      {u : Fin k → ℝ | ∀ i, gridBoxA η m i < u i ∧ u i ≤ gridBoxB η m i}
    classical
    let F : Finset (Fin k → Fin M) :=
      Finset.univ.filter (fun m => ∃ u0 ∈ Box m, u0 ∉ BadAll ∧ Q' (piece u0))
    -- Bound ∑_{m ∈ F} vol(Box m) ≥ mass k Q' - γ / 2
    have hF_vol : mass k Q' - 3 * γ / 10 ≤ ∑ m ∈ F, ∏ i : Fin k, (gridBoxB η m i - gridBoxA η m i) := by
      have hsub : {u : Fin k → ℝ | (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) ∧ Q' (piece u)} ⊆
          (⋃ m ∈ F, Box m) ∪ BadAll ∪
          ({u : Fin k → ℝ | ∀ i, u i ∈ Set.Icc (0 : ℝ) 1} \ ⋃ m : Fin k → Fin M, Box m) := by
        intro u ⟨hu, hQu⟩
        by_cases hbad : u ∈ BadAll
        · exact Or.inl (Or.inr hbad)
        · by_cases hcov : u ∈ ⋃ m : Fin k → Fin M, Box m
          · rw [Set.mem_iUnion] at hcov
            obtain ⟨m, hm⟩ := hcov
            left; left
            rw [Set.mem_iUnion₂]
            refine ⟨m, ?_, hm⟩
            simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨u, hm, hbad, hQu⟩
          · exact Or.inr ⟨hu, hcov⟩
      have hvol_F : volume (⋃ m ∈ F, Box m) ≤
          ENNReal.ofReal (∑ m ∈ F, ∏ i : Fin k, (gridBoxB η m i - gridBoxA η m i)) := by
        calc volume (⋃ m ∈ F, Box m)
            ≤ ∑ m ∈ F, volume (Box m) := measure_biUnion_finset_le F Box
          _ = ∑ m ∈ F, ENNReal.ofReal (∏ i : Fin k, (gridBoxB η m i - gridBoxA η m i)) := by
              refine Finset.sum_congr rfl fun m _ => gridBox_volume hη2 hM1 m
          _ = ENNReal.ofReal (∑ m ∈ F, ∏ i : Fin k, (gridBoxB η m i - gridBoxA η m i)) := by
              rw [ENNReal.ofReal_sum_of_nonneg]
              intro m _
              apply Finset.prod_nonneg; intro i _
              dsimp only [gridBoxA, gridBoxB]; push_cast; nlinarith
      have hcov_vol : volume ({u : Fin k → ℝ | ∀ i, u i ∈ Set.Icc (0 : ℝ) 1} \ ⋃ m : Fin k → Fin M, Box m) ≤
          ENNReal.ofReal (γ / 10) :=
        (grid_cover_volume hη hη2 hM1).trans (ENNReal.ofReal_le_ofReal hη_bound.le)
      have hmeas_le : volume {u : Fin k → ℝ | (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) ∧ Q' (piece u)} ≤
          ENNReal.ofReal ((∑ m ∈ F, ∏ i : Fin k, (gridBoxB η m i - gridBoxA η m i)) + 3 * γ / 10) := by
        calc volume _ ≤ volume ((⋃ m ∈ F, Box m) ∪ BadAll) +
              volume ({u : Fin k → ℝ | ∀ i, u i ∈ Set.Icc (0 : ℝ) 1} \ ⋃ m : Fin k → Fin M, Box m) :=
            (measure_mono hsub).trans (measure_union_le _ _)
          _ ≤ volume (⋃ m ∈ F, Box m) + volume BadAll +
              volume ({u : Fin k → ℝ | ∀ i, u i ∈ Set.Icc (0 : ℝ) 1} \ ⋃ m : Fin k → Fin M, Box m) := by
            gcongr; exact measure_union_le _ _
          _ ≤ ENNReal.ofReal (∑ m ∈ F, ∏ i : Fin k, (gridBoxB η m i - gridBoxA η m i)) +
              ENNReal.ofReal (γ / 5) + ENNReal.ofReal (γ / 10) := by
            gcongr
          _ = ENNReal.ofReal ((∑ m ∈ F, ∏ i : Fin k, (gridBoxB η m i - gridBoxA η m i)) + 3 * γ / 10) := by
            rw [← ENNReal.ofReal_add (Finset.sum_nonneg fun m _ => Finset.prod_nonneg fun i _ => by
                dsimp only [gridBoxA, gridBoxB]; push_cast; nlinarith) (by positivity),
              ← ENNReal.ofReal_add (by
                have : 0 ≤ ∑ m ∈ F, ∏ i : Fin k, (gridBoxB η m i - gridBoxA η m i) :=
                  Finset.sum_nonneg fun m _ => Finset.prod_nonneg fun i _ => by
                    dsimp only [gridBoxA, gridBoxB]; push_cast; nlinarith
                linarith) (by positivity)]
            congr 1; ring
      have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_le
      rw [ENNReal.toReal_ofReal (by
        have : 0 ≤ ∑ m ∈ F, ∏ i : Fin k, (gridBoxB η m i - gridBoxA η m i) :=
          Finset.sum_nonneg fun m _ => Finset.prod_nonneg fun i _ => by
            dsimp only [gridBoxA, gridBoxB]; push_cast; nlinarith
        linarith)] at htr
      dsimp only [mass]
      linarith
    -- Step 5: Verify injectivity and P' implication on every box m ∈ F
    have hbox_in_Icc : ∀ m : Fin k → Fin M, ∀ u ∈ Box m, ∀ i, u i ∈ Set.Icc η (1 - η) := by
      intro m u hu i
      have hi := hu i
      dsimp only [gridBoxA, gridBoxB] at hi
      have h1 : (0 : ℝ) ≤ (m i : ℕ) := Nat.cast_nonneg _
      have h2 : (((m i : ℕ) + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (m i).isLt
      have hmul : (M : ℝ) * ((1 - 2 * η) / (M : ℝ)) = 1 - 2 * η := by
        have hMne : (M : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM1).ne'
        field_simp
      exact ⟨by nlinarith, by nlinarith⟩
    have hbox_close : ∀ m : Fin k → Fin M, ∀ u ∈ Box m, ∀ v ∈ Box m, ∀ i, |u i - v i| ≤ h := by
      intro m u hu v hv i
      have h1 := hu i; have h2 := hv i
      have hdiff : gridBoxB η m i - gridBoxA η m i = h := by
        dsimp only [gridBoxA, gridBoxB, h]; push_cast; ring
      rw [abs_le]; constructor <;> linarith
    have hinj_F : ∀ m ∈ F, ∀ u : Fin k → ℝ, (∀ i, gridBoxA η m i < u i ∧ u i ≤ gridBoxB η m i) →
        Function.Injective (piece u) := by
      intro m hm u hu i j hij
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hm
      obtain ⟨u0, hu0, hu0_good, _⟩ := hm
      by_contra hne
      have hu_Icc : ∀ l, u l ∈ Set.Icc (0 : ℝ) 1 := fun l =>
        ⟨by linarith [(hbox_in_Icc m u hu l).1], by linarith [(hbox_in_Icc m u hu l).2]⟩
      have hu0_Icc : ∀ l, u0 l ∈ Set.Icc (0 : ℝ) 1 := fun l =>
        ⟨by linarith [(hbox_in_Icc m u0 hu0 l).1], by linarith [(hbox_in_Icc m u0 hu0 l).2]⟩
      have hli := piece_lipschitz hu_Icc hu0_Icc (hbox_close m u hu u0 hu0) i
      have hlj := piece_lipschitz hu_Icc hu0_Icc (hbox_close m u hu u0 hu0) j
      have hdist : |piece u0 i - piece u0 j| ≤ 2 * ρ := by
        have hrew : piece u0 i - piece u0 j = (piece u0 i - piece u i) + (piece u j - piece u0 j) := by
          rw [hij]; ring
        rw [hrew]
        have := abs_add_le (piece u0 i - piece u i) (piece u j - piece u0 j)
        rw [abs_sub_comm (piece u0 i) (piece u i)] at this
        dsimp only [ρ]; linarith
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · apply hu0_good
        right
        rw [Set.mem_iUnion]; refine ⟨j, ?_⟩
        rw [Set.mem_iUnion]; refine ⟨i, ?_⟩
        rw [if_pos hlt]
        refine ⟨hbox_in_Icc m u0 hu0, ?_⟩
        rw [abs_sub_comm]; exact hdist
      · apply hu0_good
        right
        rw [Set.mem_iUnion]; refine ⟨i, ?_⟩
        rw [Set.mem_iUnion]; refine ⟨j, ?_⟩
        rw [if_pos hgt]
        exact ⟨hbox_in_Icc m u0 hu0, hdist⟩
    have hP_F : ∀ m ∈ F, ∀ᶠ X : ℕ in atTop,
        ∀ p ∈ boxTuplesR (X : ℝ) (gridBoxA η m) (gridBoxB η m),
        ∀ n ∈ Finset.Icc (Nat.ceil ((X : ℝ) / Real.log X)) X, (∏ i, p i) ∣ n → P' n := by
      intro m hm
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hm
      obtain ⟨u0, hu0, hu0_good, hu0_Q⟩ := hm
      have hloglog_lim : Tendsto (fun X : ℕ => Real.log (Real.log X) / (Real.log X - Real.log (Real.log X)))
          atTop (𝓝 0) := by
        have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
          simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
        have h2 := h1.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
        have h3 : Tendsto (fun X : ℕ => (Real.log (Real.log X) / Real.log X) /
            (1 - Real.log (Real.log X) / Real.log X)) atTop (𝓝 (0 / (1 - 0))) :=
          h2.div (tendsto_const_nhds.sub h2) (by norm_num)
        simp only [sub_zero, div_one, zero_div] at h3
        refine h3.congr' ?_
        filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 2)] with X hX
        simp only [Function.comp_apply] at hX
        have hlogX_ne : Real.log X ≠ 0 := by linarith
        field_simp
      have hbig : ∀ᶠ X : ℕ in atTop,
          3 ≤ X ∧ 2 ≤ Real.log X ∧ 2 ≤ Nat.ceil ((X : ℝ) / Real.log X) ∧
          Real.log (Real.log X) ≤ Real.log X / 2 ∧
          Real.log (Real.log X) / (Real.log X - Real.log (Real.log X)) < ρ := by
        have h1 : ∀ᶠ X : ℕ in atTop, 3 ≤ X := eventually_ge_atTop 3
        have h2 : ∀ᶠ X : ℕ in atTop, 2 ≤ Real.log X :=
          (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 2)
        have h3 : ∀ᶠ X : ℕ in atTop, 2 ≤ Nat.ceil ((X : ℝ) / Real.log X) := by
          have hlim : Tendsto (fun X : ℕ => (X : ℝ) / Real.log X) atTop atTop := by
            have ha : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
              simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
            have hb := ha.comp tendsto_natCast_atTop_atTop
            have hc := Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hb (by
              filter_upwards [eventually_ge_atTop 2] with X hX
              exact div_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < X))) (by positivity)))
            refine hc.congr' ?_
            filter_upwards [eventually_ge_atTop 2] with X _; simp [inv_div]
          filter_upwards [hlim.eventually (eventually_ge_atTop 2)] with X hX
          exact_mod_cast hX.trans (Nat.le_ceil _)
        have h4 : ∀ᶠ X : ℕ in atTop, Real.log (Real.log X) ≤ Real.log X / 2 := by
          have ha : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
            simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
          have hb := ha.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
          filter_upwards [hb.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)), h2] with X hX hlog
          simp only [Function.comp_apply] at hX
          have := (div_le_iff₀ (by linarith : 0 < Real.log X)).mp hX
          linarith
        have h5 := hloglog_lim.eventually (Iio_mem_nhds hρ_pos)
        filter_upwards [h1, h2, h3, h4, h5] with X h1 h2 h3 h4 h5
        exact ⟨h1, h2, h3, h4, h5⟩
      filter_upwards [hbig] with X ⟨hX3, hlogX2, hceil2, hll_half, hll_ρ⟩ p hp n hn hdvd
      have hX1 : (1 : ℝ) < X := by exact_mod_cast (by omega : 1 < X)
      have hX_pos : (0 : ℝ) < X := by linarith
      have hn_mem := Finset.mem_Icc.mp hn
      have hn2 : 2 ≤ n := hceil2.trans hn_mem.1
      have hlogn_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hlogn_le : Real.log n ≤ Real.log X :=
        Real.log_le_log (by positivity) (by exact_mod_cast hn_mem.2)
      have hlogn_ge : Real.log X - Real.log (Real.log X) ≤ Real.log n := by
        have h1 : (X : ℝ) / Real.log X ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn_mem.1)
        have h2 := Real.log_le_log (div_pos hX_pos (by linarith)) h1
        rwa [Real.log_div hX_pos.ne' (by linarith)] at h2
      have hu_box : uCoord (X : ℝ) p ∈ Box m := (Finset.mem_filter.mp hp).2
      have hp_prime : ∀ i, (p i).Prime := fun i =>
        (Nat.mem_primesLE.mp ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp hp).1) i)).2
      have hp_rem : ∀ i : Fin k, 0 < Real.log X - ∑ j ∈ Finset.Iio i, Real.log (p j) := by
        intro i
        have hrem := boxTuplesR_rem_pos hX1 hη (fun j => by
          dsimp only [gridBoxB]
          have hle : (((m j : ℕ) + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (m j).isLt
          have hmul : (M : ℝ) * ((1 - 2 * η) / (M : ℝ)) = 1 - 2 * η := by
            have hMne : (M : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM1).ne'
            field_simp
          nlinarith) hp i.val i.isLt.le
        have hIio : Finset.Iio i = Finset.univ.filter (fun j : Fin k => (j : ℕ) < i.val) := by
          ext j; simp only [Finset.mem_Iio, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
        rw [← hIio] at hrem
        exact lt_of_lt_of_le (by positivity) hrem
      have hp_inj : Function.Injective p := by
        intro i j hij
        apply hinj_F m (by simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨u0, hu0, hu0_good, hu0_Q⟩)
          (uCoord (X : ℝ) p) hu_box
        rw [piece_uCoord hX1 p hp_rem i, piece_uCoord hX1 p hp_rem j, hij]
      -- Show remaining primes q ∉ range p have size n q < δ
      have hrem_primes : ∀ q ∈ n.primeFactors, (∀ i, q ≠ p i) → size n q < δ := by
        intro q hq hq_ne
        have hq_prime : q.Prime := (Nat.mem_primeFactors.mp hq).1
        have hq_dvd_n : q ∣ n := (Nat.mem_primeFactors.mp hq).2.1
        have hcop : Nat.Coprime q (∏ i, p i) := by
          apply Nat.Coprime.prod_right
          intro i _
          exact (Nat.coprime_primes hq_prime (hp_prime i)).mpr (hq_ne i)
        have hq_dvd_cof : q ∣ n / ∏ i, p i := by
          have hmul_dvd : q * ∏ i, p i ∣ n := hcop.mul_dvd_of_dvd_of_dvd hq_dvd_n hdvd
          obtain ⟨r, hr⟩ := hmul_dvd
          refine ⟨r, ?_⟩
          have hP_pos : 0 < ∏ i, p i := Finset.prod_pos fun i _ => (hp_prime i).pos
          have h1 : (∏ i, p i) * (n / ∏ i, p i) = (∏ i, p i) * (q * r) := by
            rw [Nat.mul_div_cancel' hdvd]; linarith
          exact Nat.eq_of_mul_eq_mul_left hP_pos h1
        have hcof_pos : 0 < n / ∏ i, p i :=
          Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (Finset.prod_pos fun i _ => (hp_prime i).pos)
        have hq_le_cof : (q : ℝ) ≤ (X : ℝ) / (∏ i, (p i : ℝ)) := by
          have h1 : q ≤ n / ∏ i, p i := Nat.le_of_dvd hcof_pos hq_dvd_cof
          have h2 : (n / ∏ i, p i : ℕ) ≤ X / ∏ i, p i := Nat.div_le_div_right hn_mem.2
          have h3 : ((X / ∏ i, p i : ℕ) : ℝ) ≤ (X : ℝ) / (∏ i, (p i : ℝ)) := by
            have hP_pos : 0 < ∏ i, (p i : ℝ) := Finset.prod_pos fun i _ => by have := (hp_prime i).pos; positivity
            rw [le_div_iff₀ hP_pos, ← Nat.cast_prod]
            exact_mod_cast Nat.div_mul_le_self X (∏ i, p i)
          have h12 : (q : ℝ) ≤ ((X / ∏ i, p i : ℕ) : ℝ) := by exact_mod_cast (h1.trans h2)
          exact h12.trans h3
        have hlog_cof : Real.log ((X : ℝ) / (∏ i, (p i : ℝ))) =
            (∏ i : Fin k, (1 - uCoord (X : ℝ) p i)) * Real.log X := by
          have hprod_id : ∀ m' : ℕ, (hm' : m' ≤ k) →
              ∏ j ∈ Finset.univ.filter (fun j : Fin k => (j : ℕ) < m'), (1 - uCoord (X : ℝ) p j) =
                (Real.log X - ∑ j ∈ Finset.univ.filter (fun j : Fin k => (j : ℕ) < m'), Real.log (p j)) / Real.log X := by
            intro m' hm'
            induction m' with
            | zero => simp; exact (div_self (by linarith)).symm
            | succ m' ih' =>
              let idx : Fin k := ⟨m', hm'⟩
              have hfilt : Finset.univ.filter (fun j : Fin k => (j : ℕ) < m' + 1) =
                  insert idx (Finset.univ.filter (fun j : Fin k => (j : ℕ) < m')) := by
                ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, idx]; omega
              have hnotmem : idx ∉ Finset.univ.filter (fun j : Fin k => (j : ℕ) < m') := by simp [idx]
              have hIio : Finset.Iio idx = Finset.univ.filter (fun j : Fin k => (j : ℕ) < m') := by
                ext j; simp only [Finset.mem_Iio, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, idx]
              rw [hfilt, Finset.prod_insert hnotmem, Finset.sum_insert hnotmem, ih' (Nat.le_of_succ_le hm'), ← hIio]
              dsimp only [uCoord]
              have hden_ne : Real.log X - ∑ j ∈ Finset.Iio idx, Real.log (p j) ≠ 0 := (hp_rem idx).ne'
              field_simp; ring
          have hall := hprod_id k le_rfl
          have huniv : Finset.univ.filter (fun j : Fin k => (j : ℕ) < k) = Finset.univ := by
            ext j; simp [j.isLt]
          rw [huniv] at hall
          have hP_pos : 0 < ∏ i, (p i : ℝ) := Finset.prod_pos fun i _ => by have := (hp_prime i).pos; positivity
          rw [Real.log_div hX_pos.ne' hP_pos.ne', Real.log_prod (fun i _ => by have := (hp_prime i).pos; positivity),
            hall, div_mul_cancel₀ _ (by linarith)]
        have hrem_u0 : ∏ i : Fin k, (1 - u0 i) < δ / 4 := by
          by_contra hge; push Not at hge
          apply hu0_good
          left; left; left; left; left
          exact ⟨fun i => ⟨by linarith [(hbox_in_Icc m u0 hu0 i).1], by linarith [(hbox_in_Icc m u0 hu0 i).2]⟩, hge⟩
        have hrem_diff : |∏ i : Fin k, (1 - uCoord (X : ℝ) p i) - ∏ i : Fin k, (1 - u0 i)| ≤ ρ := by
          have h1 := prod_sub_abs_le Finset.univ (fun i => 1 - uCoord (X : ℝ) p i) (fun i => 1 - u0 i)
            (fun i _ => ⟨by linarith [(hbox_in_Icc m _ hu_box i).2], by linarith [(hbox_in_Icc m _ hu_box i).1]⟩)
            (fun i _ => ⟨by linarith [(hbox_in_Icc m u0 hu0 i).2], by linarith [(hbox_in_Icc m u0 hu0 i).1]⟩)
          refine h1.trans ?_
          calc ∑ i : Fin k, |(1 - uCoord (X : ℝ) p i) - (1 - u0 i)|
              = ∑ i : Fin k, |uCoord (X : ℝ) p i - u0 i| := by
                refine Finset.sum_congr rfl fun i _ => ?_
                have : (1 - uCoord (X : ℝ) p i) - (1 - u0 i) = -(uCoord (X : ℝ) p i - u0 i) := by ring
                rw [this, abs_neg]
            _ ≤ ∑ _i : Fin k, h := Finset.sum_le_sum fun i _ => hbox_close m _ hu_box u0 hu0 i
            _ = ρ := by simp [ρ]
        have hrem_u : ∏ i : Fin k, (1 - uCoord (X : ℝ) p i) < δ / 2 := by
          have := (abs_le.mp hrem_diff).2
          dsimp only [ρ, h] at this hkh_lt; linarith
        dsimp only [size]
        rw [div_lt_iff₀ hlogn_pos]
        have hlogq_le : Real.log q ≤ (∏ i : Fin k, (1 - uCoord (X : ℝ) p i)) * Real.log X := by
          rw [← hlog_cof]
          have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq_prime.pos
          exact Real.log_le_log hq_pos hq_le_cof
        have hlogn_half : Real.log X / 2 ≤ Real.log n := by linarith
        nlinarith
      rw [hP'_from_Q k n p hn2 hp_prime hp_inj hdvd hrem_primes]
      -- Show Q' (fun i => size n (p i)) ↔ Q' (piece u0)
      have hclose_sz : ∀ i : Fin k, |piece u0 i - size n (p i)| < 2 * ρ := by
        intro i
        have hu_Icc : ∀ l, uCoord (X : ℝ) p l ∈ Set.Icc (0 : ℝ) 1 := fun l =>
          ⟨by linarith [(hbox_in_Icc m _ hu_box l).1], by linarith [(hbox_in_Icc m _ hu_box l).2]⟩
        have hu0_Icc : ∀ l, u0 l ∈ Set.Icc (0 : ℝ) 1 := fun l =>
          ⟨by linarith [(hbox_in_Icc m u0 hu0 l).1], by linarith [(hbox_in_Icc m u0 hu0 l).2]⟩
        have h1 : |piece u0 i - piece (uCoord (X : ℝ) p) i| ≤ ρ := by
          rw [abs_sub_comm]
          exact piece_lipschitz hu_Icc hu0_Icc (hbox_close m _ hu_box u0 hu0) i
        have h2 : |piece (uCoord (X : ℝ) p) i - size n (p i)| < ρ := by
          rw [piece_uCoord hX1 p hp_rem i]
          dsimp only [size]
          have hlogpi_nn : 0 ≤ Real.log (p i) := Real.log_nonneg (by exact_mod_cast (hp_prime i).one_lt.le)
          have hlogpi_le : Real.log (p i) ≤ Real.log X :=
            Real.log_le_log (by have := (hp_prime i).pos; positivity)
              ((Nat.le_floor_iff hX_pos.le).mp (Nat.mem_primesLE.mp ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp hp).1) i)).1)
          have hge0 : 0 ≤ Real.log (p i) / Real.log n - Real.log (p i) / Real.log X :=
            sub_nonneg.mpr (div_le_div_of_nonneg_left hlogpi_nn hlogn_pos hlogn_le)
          rw [abs_sub_comm, abs_of_nonneg hge0]
          have hrew : Real.log (p i) / Real.log n - Real.log (p i) / Real.log X =
              (Real.log (p i) / Real.log X) * ((Real.log X - Real.log n) / Real.log n) := by
            have h1 : Real.log n ≠ 0 := hlogn_pos.ne'
            have h2 : Real.log X ≠ 0 := by linarith
            field_simp
          rw [hrew]
          have hfrac_le1 : Real.log (p i) / Real.log X ≤ 1 := (div_le_one (by linarith)).mpr hlogpi_le
          have hdiff_le : (Real.log X - Real.log n) / Real.log n ≤
              Real.log (Real.log X) / (Real.log X - Real.log (Real.log X)) := by
            calc (Real.log X - Real.log n) / Real.log n
                ≤ Real.log (Real.log X) / Real.log n :=
                  div_le_div_of_nonneg_right (by linarith) hlogn_pos.le
              _ ≤ Real.log (Real.log X) / (Real.log X - Real.log (Real.log X)) :=
                  div_le_div_of_nonneg_left (Real.log_nonneg (by linarith)) (by linarith) hlogn_ge
          calc (Real.log (p i) / Real.log X) * ((Real.log X - Real.log n) / Real.log n)
              ≤ 1 * ((Real.log X - Real.log n) / Real.log n) :=
                mul_le_mul_of_nonneg_right hfrac_le1 (div_nonneg (by linarith) hlogn_pos.le)
            _ = (Real.log X - Real.log n) / Real.log n := one_mul _
            _ ≤ Real.log (Real.log X) / (Real.log X - Real.log (Real.log X)) := hdiff_le
            _ < ρ := hll_ρ
        have htri := abs_sub_le (piece u0 i) (piece (uCoord (X : ℝ) p) i) (size n (p i))
        linarith
      have hu0_margin : ∀ i : Fin k,
          |piece u0 i - s| > 2 * ρ ∧ |piece u0 i - t| > 2 * ρ ∧
          |piece u0 i - (1 / 4 - ε)| > 2 * ρ ∧ |piece u0 i - (1 / 4 + ε)| > 2 * ρ := by
        intro i
        refine ⟨?_, ?_, ?_, ?_⟩
        · by_contra hle; push Not at hle; apply hu0_good
          left; left; left; left; right; rw [Set.mem_iUnion]; exact ⟨i, hbox_in_Icc m u0 hu0, hle⟩
        · by_contra hle; push Not at hle; apply hu0_good
          left; left; left; right; rw [Set.mem_iUnion]; exact ⟨i, hbox_in_Icc m u0 hu0, hle⟩
        · by_contra hle; push Not at hle; apply hu0_good
          left; left; right; rw [Set.mem_iUnion]; exact ⟨i, hbox_in_Icc m u0 hu0, hle⟩
        · by_contra hle; push Not at hle; apply hu0_good
          left; right; rw [Set.mem_iUnion]; exact ⟨i, hbox_in_Icc m u0 hu0, hle⟩
      exact (hQ'_margin k (piece u0) (fun i => size n (p i)) (2 * ρ) (by linarith) hclose_sz hu0_margin).mp hu0_Q
    -- Step 6: Apply discrete_liminf_ge_of_grid
    filter_upwards [discrete_liminf_ge_of_grid sf hc hC hcnt hη hη2 hM1 F hinj_F P' hP_F (γ / 2) (by positivity)] with X hX
    have h1 := (abs_lt.mp hmass_err).1
    linarith
  -- Now apply hliminf to both P and ¬P!
  rw [Metric.tendsto_atTop]
  intro γ hγ
  have hlow := hliminf P Q L hL hQ_margin hP_from_Q (γ / 2) (by positivity)
  have hhigh_neg : ∀ᶠ X : ℕ in atTop,
      (1 - L) - γ / 2 ≤ prob (fun n => sample sf n ∧ ¬ P n) X / prob (sample sf) X := by
    apply hliminf (fun n => ¬ P n) (fun v => ¬ Q v) (1 - L)
    · intro k
      have hcomp : mass k (fun v => ¬ Q v) = 1 - mass k Q := by
        dsimp only [mass]
        have hdisj : Disjoint {u : Fin k → ℝ | (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) ∧ Q (piece u)}
            {u : Fin k → ℝ | (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) ∧ ¬ Q (piece u)} := by
          rw [Set.disjoint_left]; intro u h1 h2; exact h2.2 h1.2
        have hunion : {u : Fin k → ℝ | (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) ∧ Q (piece u)} ∪
            {u : Fin k → ℝ | (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) ∧ ¬ Q (piece u)} =
            {u : Fin k → ℝ | ∀ i, u i ∈ Set.Icc (0 : ℝ) 1} := by
          ext u; simp only [Set.mem_union, Set.mem_ofPred_eq]; tauto
        have hcube_meas : MeasurableSet {u : Fin k → ℝ | ∀ i, u i ∈ Set.Icc (0 : ℝ) 1} := by
          have : {u : Fin k → ℝ | ∀ i, u i ∈ Set.Icc (0 : ℝ) 1} =
              Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1) := by
            ext u; simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
          rw [this]; exact MeasurableSet.univ_pi fun _ => measurableSet_Icc
        have hmeas_neg : MeasurableSet {u : Fin k → ℝ | (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) ∧ ¬ Q (piece u)} :=
          hcube_meas.inter (hQ_meas k).compl
        have hadd := measure_union (μ := volume) hdisj hmeas_neg
        rw [hunion, volume_unit_cube] at hadd
        have hfin1 : volume {u : Fin k → ℝ | (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) ∧ Q (piece u)} ≠ ⊤ :=
          ne_top_of_le_ne_top (by rw [volume_unit_cube]; exact ENNReal.one_ne_top)
            (measure_mono (t := {u : Fin k → ℝ | ∀ i, u i ∈ Set.Icc (0 : ℝ) 1}) fun u hu => hu.1)
        have hfin2 : volume {u : Fin k → ℝ | (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) ∧ ¬ Q (piece u)} ≠ ⊤ :=
          ne_top_of_le_ne_top (by rw [volume_unit_cube]; exact ENNReal.one_ne_top)
            (measure_mono (t := {u : Fin k → ℝ | ∀ i, u i ∈ Set.Icc (0 : ℝ) 1}) fun u hu => hu.1)
        have htr := congr_arg ENNReal.toReal hadd
        rw [ENNReal.toReal_one, ENNReal.toReal_add hfin1 hfin2] at htr
        linarith
      rw [hcomp]
      have : 1 - mass k Q - (1 - L) = -(mass k Q - L) := by ring
      rw [this, abs_neg]
      exact hL k
    · intro k v w ρ hρ hvw hmarg
      exact not_congr (hQ_margin k v w ρ hρ hvw hmarg)
    · intro k n p hn2 hp_p hp_inj hdvd hrem
      exact not_congr (hP_from_Q k n p hn2 hp_p hp_inj hdvd hrem)
    · positivity
  have hprob_lim := prob_sample_tendsto sf hcnt
  have hprob_pos : ∀ᶠ X : ℕ in atTop, 0 < prob (sample sf) X := by
    filter_upwards [hprob_lim.eventually (Ioi_mem_nhds hc), eventually_ge_atTop 1] with X hX _
    exact (div_pos_iff_of_pos_right (by positivity : (0 : ℝ) < X)).mp hX
  have hev : ∀ᶠ X : ℕ in atTop, dist (prob (fun n => sample sf n ∧ P n) X / prob (sample sf) X) L < γ := by
    filter_upwards [hlow, hhigh_neg, hprob_pos] with X h1 h2 hpos
    have hsum1 : prob (fun n => sample sf n ∧ P n) X / prob (sample sf) X +
        prob (fun n => sample sf n ∧ ¬ P n) X / prob (sample sf) X = 1 := by
      rw [← add_div, div_eq_one_iff_eq hpos.ne']
      unfold prob
      have hunion : (Finset.Icc 2 X).filter (fun n => sample sf n ∧ P n) ∪
          (Finset.Icc 2 X).filter (fun n => sample sf n ∧ ¬ P n) =
          (Finset.Icc 2 X).filter (sample sf) := by
        ext n; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      have hdisj : Disjoint ((Finset.Icc 2 X).filter (fun n => sample sf n ∧ P n))
          ((Finset.Icc 2 X).filter (fun n => sample sf n ∧ ¬ P n)) := by
        rw [Finset.disjoint_left]; intro n h1 h2
        simp only [Finset.mem_filter] at h1 h2; exact h2.2.2 h1.2.2
      rw [← hunion, Finset.card_union_of_disjoint hdisj, Nat.cast_add]
      congr 2 <;> congr 1 <;> ext n <;> simp
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  exact eventually_atTop.mp hev

private lemma measurable_piece_apply {k : ℕ} (i : Fin k) :
    Measurable (fun u : Fin k → ℝ => piece u i) :=
  (measurable_pi_apply i).mul
    (Finset.measurable_prod _ fun j _ => measurable_const.sub (measurable_pi_apply j))

private lemma measurableSet_pcuts {k : ℕ} (s t : ℝ) :
    MeasurableSet {u : Fin k → ℝ | pcuts s t (piece u)} := by
  have h1 : {u : Fin k → ℝ | pcuts s t (piece u)} =
      (⋂ i : Fin k, {u | piece u i ≤ s}) ∩
      (⋂ i : Fin k, ⋂ j : Fin k, if i = j then Set.univ else {u | piece u i ≤ t} ∪ {u | piece u j ≤ t}) := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, pcuts]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun i j => ?_⟩
      split_ifs with hij
      · exact Set.mem_univ u
      · simp only [Set.mem_union, Set.mem_ofPred_eq]
        by_contra hnot; push Not at hnot
        exact hij (h2 i j hnot.1 hnot.2)
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun i j hi hj => ?_⟩
      by_contra hij
      have h := h2 i j
      rw [if_neg hij] at h
      rcases h with hle | hle <;> (simp only [Set.mem_ofPred_eq] at hle; linarith)
  rw [h1]
  refine (MeasurableSet.iInter fun i => measurableSet_le (measurable_piece_apply i) measurable_const).inter ?_
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
  split_ifs
  · exact MeasurableSet.univ
  · exact (measurableSet_le (measurable_piece_apply i) measurable_const).union
      (measurableSet_le (measurable_piece_apply j) measurable_const)

private lemma measurableSet_phits {k : ℕ} (ε : ℝ) :
    MeasurableSet {u : Fin k → ℝ | phits ε (piece u)} := by
  have h1 : {u : Fin k → ℝ | phits ε (piece u)} =
      ⋃ i : Fin k, ({u | 1 / 4 - ε < piece u i} ∩ {u | piece u i < 1 / 4 + ε}) := by
    ext u; simp [phits, mid]
  rw [h1]
  exact MeasurableSet.iUnion fun i =>
    (measurableSet_lt measurable_const (measurable_piece_apply i)).inter
      (measurableSet_lt (measurable_piece_apply i) measurable_const)

private lemma pcuts_margin {ε s t : ℝ} (k : ℕ) (v w : Fin k → ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (hvw : ∀ i, |v i - w i| < ρ)
    (hmarg : ∀ i, |v i - s| > ρ ∧ |v i - t| > ρ ∧ |v i - (1 / 4 - ε)| > ρ ∧ |v i - (1 / 4 + ε)| > ρ) :
    pcuts s t v ↔ pcuts s t w := by
  have hle_s : ∀ i, v i ≤ s ↔ w i ≤ s := fun i => by
    have h1 := abs_lt.mp (hvw i)
    have h2 := lt_abs.mp (hmarg i).1
    constructor <;> intro h <;> rcases h2 with h2 | h2 <;> linarith
  have hlt_t : ∀ i, t < v i ↔ t < w i := fun i => by
    have h1 := abs_lt.mp (hvw i)
    have h2 := lt_abs.mp (hmarg i).2.1
    constructor <;> intro h <;> rcases h2 with h2 | h2 <;> linarith
  simp only [pcuts, hle_s, hlt_t]

private lemma phits_margin {ε s t : ℝ} (k : ℕ) (v w : Fin k → ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (hvw : ∀ i, |v i - w i| < ρ)
    (hmarg : ∀ i, |v i - s| > ρ ∧ |v i - t| > ρ ∧ |v i - (1 / 4 - ε)| > ρ ∧ |v i - (1 / 4 + ε)| > ρ) :
    phits ε v ↔ phits ε w := by
  have hmid : ∀ i, mid ε (v i) ↔ mid ε (w i) := fun i => by
    have h1 := abs_lt.mp (hvw i)
    have h2 := lt_abs.mp (hmarg i).2.2.1
    have h3 := lt_abs.mp (hmarg i).2.2.2
    simp only [mid]
    constructor <;> rintro ⟨ha, hb⟩ <;> constructor <;>
      (first | rcases h2 with h2 | h2; linarith; linarith | rcases h3 with h3 | h3; linarith; linarith)
  simp only [phits, hmid]

private lemma cutoff_from_pcuts {ε s t : ℝ} (k : ℕ) (n : ℕ) (p : Fin k → ℕ) (hn2 : 2 ≤ n)
    (hp_prime : ∀ i, (p i).Prime) (hp_inj : Function.Injective p) (hdvd : (∏ i, p i) ∣ n)
    (hrem : ∀ q ∈ n.primeFactors, (∀ i, q ≠ p i) → size n q < min s (min t (1 / 4 - ε))) :
    cutoff s t n ↔ pcuts s t (fun i => size n (p i)) := by
  have hmem : ∀ i, p i ∈ n.primeFactors := fun i => by
    rw [Nat.mem_primeFactors]
    exact ⟨hp_prime i, (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).trans hdvd, by omega⟩
  simp only [cutoff, pcuts]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun i => h1 (p i) (hmem i), fun i j hi hj => hp_inj (h2 (p i) (hmem i) (p j) (hmem j) hi hj)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun q hq => ?_, fun q1 hq1 q2 hq2 h1t h2t => ?_⟩
    · by_cases hex : ∃ i, q = p i
      · obtain ⟨i, rfl⟩ := hex; exact h1 i
      · push Not at hex
        exact (lt_of_lt_of_le (hrem q hq hex) (min_le_left _ _)).le
    · have hex1 : ∃ i, q1 = p i := by
        by_contra hnot; push Not at hnot
        have := lt_of_lt_of_le (hrem q1 hq1 hnot) ((min_le_right _ _).trans (min_le_left _ _))
        linarith
      have hex2 : ∃ j, q2 = p j := by
        by_contra hnot; push Not at hnot
        have := lt_of_lt_of_le (hrem q2 hq2 hnot) ((min_le_right _ _).trans (min_le_left _ _))
        linarith
      obtain ⟨i, rfl⟩ := hex1
      obtain ⟨j, rfl⟩ := hex2
      rw [h2 i j h1t h2t]

private lemma hits_from_phits {ε s t : ℝ} (k : ℕ) (n : ℕ) (p : Fin k → ℕ) (hn2 : 2 ≤ n)
    (hp_prime : ∀ i, (p i).Prime) (_hp_inj : Function.Injective p) (hdvd : (∏ i, p i) ∣ n)
    (hrem : ∀ q ∈ n.primeFactors, (∀ i, q ≠ p i) → size n q < min s (min t (1 / 4 - ε))) :
    hits ε n ↔ phits ε (fun i => size n (p i)) := by
  have hmem : ∀ i, p i ∈ n.primeFactors := fun i => by
    rw [Nat.mem_primeFactors]
    exact ⟨hp_prime i, (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).trans hdvd, by omega⟩
  simp only [hits, phits]
  constructor
  · rintro ⟨q, hq, hmid⟩
    have hex : ∃ i, q = p i := by
      by_contra hnot; push Not at hnot
      have := lt_of_lt_of_le (hrem q hq hnot) ((min_le_right _ _).trans (min_le_right _ _))
      linarith [hmid.1]
    obtain ⟨i, rfl⟩ := hex
    exact ⟨i, hmid⟩
  · rintro ⟨i, hi⟩
    exact ⟨p i, hmem i, hi⟩

end OMA.P_mo_334159

theorem OMA.solution : type_of% @OMA.S_mo_334159.main := by
  intro ε s t hε0 hε1 hs ht
  let δ := min s (min t (1 / 4 - ε))
  have hδ : 0 < δ := lt_min hs (lt_min ht (by linarith))
  have hstab_cuts : ∀ {k k' : ℕ} (hk : k ≤ k') (u : Fin k' → ℝ),
      (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) →
      ∏ j : Fin k, (1 - u (Fin.castLE hk j)) < δ →
      (pcuts s t (piece u) ↔ pcuts s t (piece (fun j : Fin k => u (Fin.castLE hk j)))) := by
    intro k k' hk u hu hrem
    apply OMA.P_mo_334159.pcuts_stable s t hk u hu
    exact lt_of_lt_of_le hrem (le_min (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _)))
  have hstab_hits : ∀ {k k' : ℕ} (hk : k ≤ k') (u : Fin k' → ℝ),
      (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) →
      ∏ j : Fin k, (1 - u (Fin.castLE hk j)) < δ →
      (phits ε (piece u) ↔ phits ε (piece (fun j : Fin k => u (Fin.castLE hk j)))) := by
    intro k k' hk u hu hrem
    apply OMA.P_mo_334159.phits_stable ε hk u hu
    exact lt_of_lt_of_le hrem ((min_le_right _ _).trans (min_le_right _ _))
  have hstab_both : ∀ {k k' : ℕ} (hk : k ≤ k') (u : Fin k' → ℝ),
      (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) →
      ∏ j : Fin k, (1 - u (Fin.castLE hk j)) < δ →
      ((pcuts s t (piece u) ∧ phits ε (piece u)) ↔
       (pcuts s t (piece (fun j : Fin k => u (Fin.castLE hk j))) ∧
        phits ε (piece (fun j : Fin k => u (Fin.castLE hk j))))) := fun hk u hu hrem =>
    and_congr (hstab_cuts hk u hu hrem) (hstab_hits hk u hu hrem)
  obtain ⟨A, hA_lim, hA_rate⟩ := OMA.P_mo_334159.mass_tendsto_of_stable (pcuts s t) hδ hstab_cuts
  obtain ⟨B, hB_lim, hB_rate⟩ := OMA.P_mo_334159.mass_tendsto_of_stable (fun v => pcuts s t v ∧ phits ε v) hδ hstab_both
  obtain ⟨D, hD_lim, hD_rate⟩ := OMA.P_mo_334159.mass_tendsto_of_stable (phits ε) hδ hstab_hits
  have hD_pos : 0 < D := by
    have hge : 2 * ε ≤ D :=
      ge_of_tendsto hD_lim (by
        filter_upwards [eventually_ge_atTop 1] with k hk
        exact OMA.P_mo_334159.phits_mass_ge ε hε0 hε1 k hk)
    linarith
  refine ⟨A, B, D, hD_pos, hA_lim, hB_lim, hD_lim, fun sf => ?_⟩
  have hA_sf := OMA.P_mo_334159.transfer_predicate hε0 hε1 hs ht
    (cutoff s t) (pcuts s t) A (fun k => OMA.P_mo_334159.measurableSet_pcuts s t)
    hA_rate (fun k v w ρ hρ hvw hm => OMA.P_mo_334159.pcuts_margin k v w ρ hρ hvw hm)
    (fun k n p hn2 hpp hpi hd hrem => OMA.P_mo_334159.cutoff_from_pcuts k n p hn2 hpp hpi hd hrem) sf
  have hB_sf := OMA.P_mo_334159.transfer_predicate hε0 hε1 hs ht
    (fun n => cutoff s t n ∧ hits ε n) (fun v => pcuts s t v ∧ phits ε v) B
    (fun k => (OMA.P_mo_334159.measurableSet_pcuts s t).inter (OMA.P_mo_334159.measurableSet_phits ε))
    hB_rate
    (fun k v w ρ hρ hvw hm =>
      and_congr (OMA.P_mo_334159.pcuts_margin k v w ρ hρ hvw hm)
        (OMA.P_mo_334159.phits_margin k v w ρ hρ hvw hm))
    (fun k n p hn2 hpp hpi hd hrem =>
      and_congr (OMA.P_mo_334159.cutoff_from_pcuts k n p hn2 hpp hpi hd hrem)
        (OMA.P_mo_334159.hits_from_phits k n p hn2 hpp hpi hd hrem)) sf
  have hD_sf := OMA.P_mo_334159.transfer_predicate hε0 hε1 hs ht
    (hits ε) (phits ε) D (fun k => OMA.P_mo_334159.measurableSet_phits ε)
    hD_rate (fun k v w ρ hρ hvw hm => OMA.P_mo_334159.phits_margin k v w ρ hρ hvw hm)
    (fun k n p hn2 hpp hpi hd hrem => OMA.P_mo_334159.hits_from_phits k n p hn2 hpp hpi hd hrem) sf
  refine ⟨hA_sf, ?_⟩
  have hdiv := hB_sf.div hD_sf hD_pos.ne'
  obtain ⟨c, hc, C, hC, hcnt⟩ := OMA.P_mo_334159.sample_count sf
  have hprob_lim := OMA.P_mo_334159.prob_sample_tendsto sf hcnt
  have hprob_pos : ∀ᶠ X : ℕ in atTop, 0 < prob (sample sf) X := by
    filter_upwards [hprob_lim.eventually (Ioi_mem_nhds hc), eventually_ge_atTop 1] with X hX _
    exact (div_pos_iff_of_pos_right (by positivity : (0 : ℝ) < X)).mp hX
  refine hdiv.congr' ?_
  filter_upwards [hprob_pos] with X hpos
  simp only [Pi.div_apply]
  exact div_div_div_cancel_right₀ hpos.ne' _ _
