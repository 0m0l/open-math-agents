import FormalConjectures.ErdosProblems.«368»

open Polynomial Filter Finset Nat

namespace OMA

lemma small_euler_prod (ε : ℝ) (hε : 0 < ε) :
    ∃ s : Finset ℕ, 2 ∈ s ∧ (∀ p ∈ s, p.Prime) ∧ ∏ p ∈ s, (1 - (p : ℝ)⁻¹) < ε := by
  obtain ⟨N, hN, h2⟩ := ((((not_summable_iff_tendsto_nat_atTop_of_nonneg
    (Set.indicator_nonneg fun _ _ => by positivity)).mp not_summable_one_div_on_primes).eventually_gt_atTop
    (-Real.log ε)).and (eventually_gt_atTop 2)).exists
  refine ⟨(range N).filter Nat.Prime, by simp [h2, prime_two], fun p hp => (mem_filter.1 hp).2,
    (prod_le_prod (fun p hp => ?_) fun p _ => Real.one_sub_le_exp_neg _).trans_lt ?_⟩
  · simp [inv_le_one_of_one_le₀, (mem_filter.1 hp).2.one_le]
  rw [← Real.exp_sum, sum_neg_distrib, ← Real.exp_log hε, Real.exp_lt_exp]
  simp [Set.indicator, sum_filter] at hN ⊢
  linarith

lemma key {d q : ℕ} (hd : 0 < d) (hq : q.Prime) (h : q ∣ (2 ^ d - 1) * (2 ^ d - 1 + 1)) :
    q ≤ 4 ^ φ d := by
  have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  have h4 := le_self_pow (totient_pos.2 hd).ne' 4
  rcases hq.dvd_mul.1 h with h | h
  · have := congrArg (eval (2 : ℤ)) (prod_cyclotomic_eq_X_pow_sub_one hd ℤ)
    simp only [eval_prod, eval_sub, eval_pow, eval_X, eval_one] at this
    obtain ⟨e, he, hqe⟩ := ((prime_iff_prime_int.1 hq).dvd_finsetProd_iff _).1 (by rw [this]; exact_mod_cast h)
    have h3 := cyclotomic.eval_apply (2 : ℤ) e (Int.castRingHom ℝ)
    have h5 := cyclotomic_eval_le_add_one_pow_totient (one_lt_two : (1 : ℝ) < 2) e
    simp at h3
    rw [h3] at h5
    have h6 := (Int.cast_le (R := ℝ).2 (Int.le_of_dvd (cyclotomic_pos' _ one_lt_two) hqe)).trans h5
    have h7 : φ e ≤ φ d := le_of_dvd (totient_pos.2 hd) (totient_dvd_of_dvd (dvd_of_mem_divisors he))
    norm_num at h6
    exact_mod_cast h6.trans ((pow_le_pow_right₀ (by norm_num) h7).trans (pow_le_pow_left₀ (by norm_num) (by norm_num : (3 : ℝ) ≤ 4) _))
  · rw [Nat.sub_add_cancel h1] at h
    have := le_of_dvd two_pos (hq.dvd_of_dvd_pow h)
    omega

end OMA

theorem OMA.solution : type_of% @Erdos368.erdos_368.variants.subpower := by
  intro δ hδ
  obtain ⟨s, hs2, hsP, hsε⟩ := OMA.small_euler_prod (δ / 4) (by positivity)
  rw [frequently_atTop]
  intro a
  set d := (∏ p ∈ s, p) ^ (a + 1) with hd
  have : 2 ^ (a + 1) ≤ d := Nat.pow_le_pow_left (single_le_prod' (fun p hp => (hsP p hp).one_le) hs2) _
  have : a + 1 < 2 ^ (a + 1) := Nat.lt_two_pow_self
  have : d < 2 ^ d := Nat.lt_two_pow_self
  refine ⟨2 ^ d - 1, by omega, ?_⟩
  have h := congrArg (Rat.cast : ℚ → ℝ) (totient_eq_mul_prod_factors d)
  rw [hd, primeFactors_pow _ (by omega), primeFactors_prod hsP, ← hd] at h
  push_cast at h
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast (by omega : 2 ≤ d)
  calc (Erdos368.F (2 ^ d - 1) : ℝ) ≤ (2 : ℝ) ^ ((2 * φ d : ℕ) : ℝ) := by
        rw [Real.rpow_natCast, pow_mul]
        exact_mod_cast OMA.key (by omega) (prime_maxPrimeFac_of_one_lt _
          (one_lt_mul_iff.2 ⟨by omega, by omega, by omega⟩)) maxPrimeFac_dvd
    _ ≤ 2 ^ (((d - 1 : ℕ) : ℝ) * δ) := by
        gcongr
        · norm_num
        push_cast [Nat.cast_sub (by omega : 1 ≤ d), h]
        nlinarith
    _ = ((2 : ℝ) ^ (d - 1)) ^ δ := by rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
    _ ≤ _ := Real.rpow_le_rpow (by positivity)
        (by exact_mod_cast Nat.le_sub_one_of_lt (Nat.pow_lt_pow_right one_lt_two (by omega))) hδ.le
