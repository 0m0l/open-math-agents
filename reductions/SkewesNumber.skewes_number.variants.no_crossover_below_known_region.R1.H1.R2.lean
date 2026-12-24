import OMAReductions.R_SkewesNumber_skewes_number_variants_no_crossover_below_known_region_R1
import Mathlib

/-!
-- Credit: @MBimrose

# Reduction `SkewesNumber...no_crossover_below_known_region.R1.H1.R2`

Theta splits at the published verification ranges.  The target `R1.H1` is the
prime-counting bound `π(n) ≤ li(n)` for `2 ≤ n ≤ 10^19`.

* `H1`: Chebyshev theta bound on primes in `(10^5, 10^7]` (proved in the
  repository by `proofs/...R2.H1.R1.H1.R1.H1.lean`).
* `H2`: the theta bound on primes in `(10^7, 10^10]` (published estimate).
* `H3`: the theta bound on primes in `(10^10, 10^19]`.
* `H4`: the finite initial facts: theta bound on `(1, 10^5]`, the elementary
  prime-counting seed on `[2,32]`, and the positive surplus at `32`; these are
  proved lemmas of the merged reduction
  `SkewesNumber...skewes_crossover_known_bounds.R2`.

Idea: Mathlib's Abel summation identity
`Chebyshev.primeCounting_eq_theta_div_log_add_integral` expresses `π` through
`θ`; subtracting its values at `n` and `32`, and using `θ(t) ≤ t` on `[32,n]`,
turns the theta bounds into `π(n) < li(n)`.  The Lean proof below is written
anew for this reduction.
-/

namespace OMA.R_SkewesNumber_skewes_number_variants_no_crossover_below_known_region_R1_H1_R2

open Real Set MeasureTheory
open scoped Interval

/-- Theta bound on primes in `(10^5, 10^7]`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 10 ^ 5 < p → p ≤ 10 ^ 7 → Chebyshev.theta p ≤ p

/-- Theta bound on primes in `(10^7, 10^10]`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 10 ^ 7 < p → p ≤ 10 ^ 10 → Chebyshev.theta p ≤ p

/-- Theta bound on primes in `(10^10, 10^19]`. -/
def H3 : Prop :=
  ∀ p : ℕ, p.Prime → 10 ^ 10 < p → p ≤ 10 ^ 19 → Chebyshev.theta p ≤ p

/-- Finite initial facts (all proved in the merged `R2` reduction). -/
def H4 : Prop :=
  (∀ n : ℕ, 1 < n → n ≤ 10 ^ 5 → Chebyshev.theta n ≤ n) ∧
  (∀ n : ℕ, 2 ≤ n → n ≤ 32 → (Nat.primeCounting n : ℝ) < Real.logIntegral n) ∧
  0 < Real.logIntegral 32 - (Nat.primeCounting 32 : ℝ) -
    ((32 : ℝ) - Chebyshev.theta 32) / log 32

lemma aux_theta_succ (n : ℕ) :
    Chebyshev.theta (n + 1 : ℕ) = Chebyshev.theta n +
      if (n + 1).Prime then log (n + 1 : ℕ) else 0 := by
  rw [Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE_log,
    Nat.primesLE_succ]
  split <;> simp_all [Finset.sum_insert, Nat.notMem_primesLE, add_comm]

lemma aux_inv_log_integrable {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ => 1 / log t) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  intro t ht
  exact (continuousAt_const.div (Real.continuousAt_log (by linarith [ht.1]))
    (Real.log_pos (by linarith [ht.1])).ne').continuousWithinAt

lemma aux_inv_log_sq_integrable {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ => 1 / (log t) ^ 2) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  intro t ht
  have hpos : 0 < log t := Real.log_pos (by linarith [ht.1])
  have hcont : ContinuousAt (fun t : ℝ => 1 / (log t) ^ 2) t :=
    (continuousAt_const : ContinuousAt (fun _ : ℝ => (1 : ℝ)) t).div
      ((Real.continuousAt_log (by linarith [ht.1] : t ≠ 0)).pow 2)
      (pow_ne_zero 2 hpos.ne')
  exact hcont.continuousWithinAt

lemma aux_theta_of_h (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) :
    ∀ n : ℕ, 32 ≤ n → n ≤ 10 ^ 19 → Chebyshev.theta n ≤ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn32 hnN
    by_cases hn32eq : n = 32
    · subst n
      exact h4.1 32 (by norm_num) (by norm_num)
    · by_cases hp : n.Prime
      · by_cases h5 : n ≤ 10 ^ 5
        · exact h4.1 n hp.one_lt h5
        · have hn5 : 10 ^ 5 < n := by omega
          by_cases h7 : n ≤ 10 ^ 7
          · exact h1 n hp hn5 h7
          · have hn7 : 10 ^ 7 < n := by omega
            by_cases h10 : n ≤ 10 ^ 10
            · exact h2 n hp hn7 h10
            · have hn10 : 10 ^ 10 < n := by omega
              exact h3 n hp hn10 hnN
      · have hn33 : 32 < n := by omega
        have hm : n - 1 + 1 = n := by omega
        rw [← hm, aux_theta_succ]
        have hnp : ¬ (n - 1 + 1).Prime := by rwa [hm]
        rw [if_neg hnp, add_zero]
        exact (ih (n - 1) (by omega) (by omega) (by omega)).trans (by exact_mod_cast (show n - 1 ≤ n - 1 + 1 by omega))

lemma aux_logIntegral_sub_32 {n : ℕ} (hn : 32 ≤ n) :
    Real.logIntegral n - Real.logIntegral 32 =
      n / log n - 32 / log 32 +
        ∫ t in (32 : ℝ)..n, 1 / (log t) ^ 2 := by
  have h32R : (32 : ℝ) ≤ n := by exact_mod_cast hn
  have hli : Real.logIntegral n - Real.logIntegral 32 =
      ∫ t in (32 : ℝ)..n, 1 / log t := by
    unfold Real.logIntegral
    rw [add_sub_add_left_eq_sub]
    exact intervalIntegral.integral_interval_sub_left
      (aux_inv_log_integrable (a := (2 : ℝ)) (b := (n : ℝ)) (by norm_num) (by linarith [h32R] : (2 : ℝ) ≤ n))
      (aux_inv_log_integrable (a := (2 : ℝ)) (b := (32 : ℝ)) (by norm_num) (by norm_num))
  have hFTC : (∫ t in (32 : ℝ)..n,
      (1 / log t - 1 / (log t) ^ 2)) = n / log n - 32 / log 32 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => t / log t)
    · intro t ht
      rw [Set.uIcc_of_le h32R] at ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have hlog : log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
      have hd := (hasDerivAt_id t).div (Real.hasDerivAt_log ht0) hlog
      have hderiv : (1 * log t - t * t⁻¹) / log t ^ 2 =
          1 / log t - 1 / (log t) ^ 2 := by
        field_simp [ht0]
      rw [← hderiv]
      exact hd
    · exact (aux_inv_log_integrable (a := (32 : ℝ)) (b := (n : ℝ)) (by norm_num) h32R).sub
        (aux_inv_log_sq_integrable (a := (32 : ℝ)) (b := (n : ℝ)) (by norm_num) h32R)
  have hsplit : (∫ t in (32 : ℝ)..n, (1 / log t - 1 / (log t) ^ 2)) =
      (∫ t in (32 : ℝ)..n, 1 / log t) -
        ∫ t in (32 : ℝ)..n, 1 / (log t) ^ 2 := by
    exact intervalIntegral.integral_sub
      (aux_inv_log_integrable (a := (32 : ℝ)) (b := (n : ℝ)) (by norm_num) h32R)
      (aux_inv_log_sq_integrable (a := (32 : ℝ)) (b := (n : ℝ)) (by norm_num) h32R)
  linarith

lemma aux_theta_le_real {n : ℕ} (hN : n ≤ 10 ^ 19)
    (hθ : ∀ m : ℕ, 32 ≤ m → m ≤ 10 ^ 19 → Chebyshev.theta m ≤ m)
    {t : ℝ} (ht : t ∈ Set.Icc (32 : ℝ) n) : Chebyshev.theta t ≤ t := by
  rw [Chebyshev.theta_eq_theta_coe_floor]
  have hfl32 : 32 ≤ ⌊t⌋₊ := by
    rw [Nat.le_floor_iff (by linarith [ht.1])]
    exact ht.1
  have hflnR : (⌊t⌋₊ : ℝ) ≤ n :=
    (Nat.floor_le (by linarith [ht.1])).trans ht.2
  have hfln : ⌊t⌋₊ ≤ n := by exact_mod_cast hflnR
  exact (hθ ⌊t⌋₊ hfl32 (hfln.trans hN)).trans
    (Nat.floor_le (by linarith [ht.1]))

lemma aux_pi_lt_li_of_theta (n : ℕ) (hn : 32 ≤ n) (hN : n ≤ 10 ^ 19)
    (hθ : ∀ m : ℕ, 32 ≤ m → m ≤ 10 ^ 19 → Chebyshev.theta m ≤ m)
    (hseed : 0 < Real.logIntegral 32 - (Nat.primeCounting 32 : ℝ) -
      ((32 : ℝ) - Chebyshev.theta 32) / log 32) :
    (Nat.primeCounting n : ℝ) < Real.logIntegral n := by
  have h32R : (32 : ℝ) ≤ n := by exact_mod_cast hn
  have hn2R : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  let f : ℝ → ℝ := fun t => Chebyshev.theta t / (t * log t ^ 2)
  have hint_n : IntervalIntegrable f volume (2 : ℝ) n := by
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hn2R).2
      (Chebyshev.integrableOn_theta_div_id_mul_log_sq (n : ℝ))
  have hint_32 : IntervalIntegrable f volume (2 : ℝ) 32 := by
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (2 : ℝ) ≤ 32)).2
      (Chebyshev.integrableOn_theta_div_id_mul_log_sq (32 : ℝ))
  have hAbel_n := Chebyshev.primeCounting_eq_theta_div_log_add_integral
    (x := (n : ℝ)) hn2R
  have hAbel_32 := Chebyshev.primeCounting_eq_theta_div_log_add_integral
    (x := (32 : ℝ)) (by norm_num)
  have hfloor_n : ⌊(n : ℝ)⌋₊ = n := Nat.floor_natCast n
  have hfloor_32 : ⌊(32 : ℝ)⌋₊ = 32 := Nat.floor_natCast 32
  rw [hfloor_n] at hAbel_n
  rw [hfloor_32] at hAbel_32
  have htheta_n_real : Chebyshev.theta (n : ℝ) = Chebyshev.theta n := by
    rw [Chebyshev.theta_eq_theta_coe_floor, hfloor_n]
  have htheta_32_real : Chebyshev.theta (32 : ℝ) = Chebyshev.theta 32 := by
    rw [Chebyshev.theta_eq_theta_coe_floor, hfloor_32]
  have hint_diff : (∫ t in (2 : ℝ)..n, f t) - (∫ t in (2 : ℝ)..32, f t) =
      ∫ t in (32 : ℝ)..n, f t := by
    simpa [f] using intervalIntegral.integral_interval_sub_left hint_n hint_32
  have hdiff : (Nat.primeCounting n : ℝ) - (Nat.primeCounting 32 : ℝ) =
      Chebyshev.theta (n : ℝ) / log (n : ℝ) -
        Chebyshev.theta (32 : ℝ) / log (32 : ℝ) +
        ∫ t in (32 : ℝ)..n, f t := by
    linarith
  have htheta_n : Chebyshev.theta (n : ℝ) ≤ n := by
    rw [htheta_n_real]
    exact hθ n hn hN
  have hlogn : 0 < log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hθn_div : Chebyshev.theta (n : ℝ) / log (n : ℝ) ≤ n / log (n : ℝ) := by
    exact div_le_div_of_nonneg_right htheta_n hlogn.le
  have hg_int : IntervalIntegrable (fun t : ℝ => 1 / (log t) ^ 2) volume (32 : ℝ) n := by
    exact aux_inv_log_sq_integrable (by norm_num) h32R
  have hf_int : IntervalIntegrable f volume (32 : ℝ) n := by
    have hn_int : IntegrableOn f (Set.Icc (2 : ℝ) n) volume :=
      Chebyshev.integrableOn_theta_div_id_mul_log_sq (n : ℝ)
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le h32R).2
      (hn_int.mono_set (Set.Icc_subset_Icc (by norm_num) (le_refl (n : ℝ))))
  have hpoint : ∀ t ∈ Set.Icc (32 : ℝ) n,
      f t ≤ 1 / (log t) ^ 2 := by
    intro t ht
    have htpos : 0 < t := by linarith [ht.1]
    have hlogt : 0 < log t := Real.log_pos (by linarith [ht.1])
    have hden : 0 < t * log t ^ 2 := by positivity
    have hth := aux_theta_le_real hN hθ ht
    have h1 : f t ≤ t / (t * log t ^ 2) := by
      exact div_le_div_of_nonneg_right hth hden.le
    have h2 : t / (t * log t ^ 2) = 1 / (log t) ^ 2 := by
      field_simp [htpos.ne']
    exact h1.trans_eq h2
  have hint_le : (∫ t in (32 : ℝ)..n, f t) ≤
      ∫ t in (32 : ℝ)..n, 1 / (log t) ^ 2 := by
    refine intervalIntegral.integral_mono_on h32R hf_int hg_int hpoint
  have hli := aux_logIntegral_sub_32 hn
  have hπdiff : (Nat.primeCounting n : ℝ) - (Nat.primeCounting 32 : ℝ) ≤
      n / log (n : ℝ) - Chebyshev.theta 32 / log (32 : ℝ) +
        ∫ t in (32 : ℝ)..n, 1 / (log t) ^ 2 := by
    have htheta_32_real' : Chebyshev.theta (32 : ℝ) = Chebyshev.theta 32 := htheta_32_real
    linarith
  have hfinal : (Nat.primeCounting n : ℝ) < Real.logIntegral n := by
    have hlog32 : 0 < log (32 : ℝ) := Real.log_pos (by norm_num)
    have hineq : (Nat.primeCounting n : ℝ) - (Nat.primeCounting 32 : ℝ) ≤
        (Real.logIntegral n - Real.logIntegral 32) +
          (32 - Chebyshev.theta 32) / log (32 : ℝ) := by
      rw [sub_div]
      linarith
    have hs := hseed
    linarith
  exact hfinal

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_SkewesNumber_skewes_number_variants_no_crossover_below_known_region_R1.H1 := by
  intro h1 h2 h3 h4 n hn hnN
  have hθ := aux_theta_of_h h1 h2 h3 h4
  by_cases hsmall : n ≤ 32
  · exact (h4.2.1 n hn hsmall).le
  · have hn32 : 32 ≤ n := by omega
    exact (aux_pi_lt_li_of_theta n hn32 hnN hθ h4.2.2).le

end OMA.R_SkewesNumber_skewes_number_variants_no_crossover_below_known_region_R1_H1_R2
