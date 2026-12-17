import FormalConjectures.ErdosProblems.«382»

/-! Shortened proof of the Ramachandra variant of Erdos 382.
Argument: let k = v - u with k > v^(1/2+ε). As in the incumbent, the largest prime p of the
product over [u,v] satisfies p ≤ k (if p > k it divides only one factor m, so p^2 ≤ m ≤ v < k^2),
hence every prime factor q of C(v,k) is at most k (via the descending factorial). New step: since
2k < v (Erdos382.lt_two_mul_of_largestPrimeRepeated), Mathlib's factorization_choose_of_lt_three_mul
also excludes primes in (v/3, k], so all prime factors are at most m = min k (v/3). Then
17^m ≤ 2*4^m*C(3m,m) ≤ 2*4^m*C(v,k) ≤ 2*4^m*v^sqrt(v)*4^m, contradicting log v = o(v^ε) and
log v = o(√v). This replaces the incumbent's Chebyshev/Stirling prime-in-(3v/4,v] machinery.
Reused from the incumbent: the overall reduction to a binomial bound, the upper bound lemma
choose_upper (sqrt split of prime factors, primorial_le_four_pow; generalized from k to m), the
Vandermonde-step induction pattern of choose_lower (here for C(3m,m) with base 17/4), the
largest-prime-repeated argument of repeated_bound (inlined), prime_in_product (inlined), and the
final rpow/isLittleO_log_rpow_atTop manipulation of the main theorem. -/

open Finset Filter Real Asymptotics



private theorem lower (m : ℕ) : 17^m ≤ 2*4^m*(3*m).choose m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases h : m < 3
    · interval_cases m <;> decide
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 3 := ⟨m - 3, by omega⟩
    have h := single_le_sum (f := fun ij : ℕ × ℕ => (3*j).choose ij.1 * (9:ℕ).choose ij.2)
      (fun i _ => Nat.zero_le _) (show (j,3) ∈ antidiagonal (j+3) by simp)
    rw [← Nat.add_choose_eq] at h
    change (3*j).choose j * 84 ≤ _ at h
    rw [show 3*(j+3) = 3*j+9 by ring, pow_add, pow_add]
    nlinarith [ih j (by omega), Nat.mul_le_mul_left (4^j) h, Nat.zero_le (4^j*(3*j).choose j)]

private theorem choose_upper {v k m : ℕ} (hv : 0 < v) (hk : k ≤ v)
    (fac : ∀ p ∈ (v.choose k).primeFactors, p ≤ m) : v.choose k ≤ v^v.sqrt*4^m := by
  let T := (v.choose k).primeFactors
  let A := T.filter (· ≤ v.sqrt)
  let B := T.filter (fun p => ¬ p ≤ v.sqrt)
  let w (p : ℕ) := p^(v.choose k).factorization p
  have split : (∏ p ∈ A, w p)*(∏ p ∈ B, w p) = v.choose k := by
    rw [prod_filter_mul_prod_filter_not]
    exact Nat.prod_factorization_pow_eq_self (Nat.choose_pos hk).ne'
  have ac : A.card ≤ v.sqrt := by
    simpa using card_le_card (show A ⊆ Icc 1 v.sqrt from fun p hp =>
      mem_Icc.2 ⟨(Nat.prime_of_mem_primeFactors (mem_filter.1 hp).1).pos, (mem_filter.1 hp).2⟩)
  have ha : ∏ p ∈ A, w p ≤ v^v.sqrt := calc
    _ ≤ ∏ _p ∈ A, v := prod_le_prod' fun _ _ => Nat.pow_factorization_choose_le hv
    _ ≤ _ := by simpa using Nat.pow_le_pow_right hv ac
  have hb : ∏ p ∈ B, w p ≤ 4^m := calc
    _ ≤ ∏ p ∈ B, p := prod_le_prod' fun p hp => (Nat.pow_le_pow_right
      (Nat.prime_of_mem_primeFactors (mem_filter.1 hp).1).pos (Nat.factorization_choose_le_one
        (Nat.sqrt_lt'.1 (lt_of_not_ge (mem_filter.1 hp).2)))).trans_eq (pow_one p)
    _ ≤ ∏ p ∈ m.primesLE, p := prod_le_prod_of_subset_of_one_le'
      (fun p hp => Nat.mem_primesLE.2 ⟨fac p (mem_filter.1 hp).1,
        Nat.prime_of_mem_primeFactors (mem_filter.1 hp).1⟩)
      (fun _ hp _ => (Nat.prime_of_mem_primesLE hp).pos)
    _ ≤ _ := primorial_le_four_pow m
  exact split ▸ Nat.mul_le_mul ha hb




theorem OMA.solution : type_of% @Erdos382.erdos_382.variants.ramachandra := by
  intro ε hε
  have hc : 0 < log 17 - 2*log 4 := by
    have := log_lt_log (by norm_num) (show (4:ℝ)^2 < 17 by norm_num)
    rw [log_pow] at this
    push_cast at this
    linarith
  set c := log 17 - 2*log 4 with hcd
  have tend := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [((isLittleO_log_rpow_atTop hε).comp_tendsto tend).bound (by positivity : 0 < c/24),
    ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp_tendsto tend).bound
      (by positivity : 0 < c/24),
    (tendsto_sqrt_atTop.comp tend).eventually_ge_atTop (24/c), eventually_ge_atTop 16]
    with v l1 l2 hA hv16
  intro u h
  have hu2 := Erdos382.lt_two_mul_of_largestPrimeRepeated h
  obtain ⟨hu, huv, -, hrep⟩ := h
  obtain ⟨k, hk⟩ : ∃ k, k = v - u := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = min k (v/3) := ⟨_, rfl⟩
  rw [← hk]
  have hvR : (0:ℝ) < v := by exact_mod_cast (show 0 < v by omega)
  have hv1 : (1:ℝ) ≤ v := by exact_mod_cast (show 1 ≤ v by omega)
  have he : 1 ≤ (v:ℝ)^ε := one_le_rpow hv1 hε.le
  by_contra! bad
  rw [rpow_add hvR, ← sqrt_eq_rpow] at bad
  have hsk : √(v:ℝ) < k := lt_of_le_of_lt (le_mul_of_one_le_right (sqrt_nonneg _) he) bad
  have hsq : v < k^2 := by
    exact_mod_cast (show (v:ℝ) < (k:ℝ)^2 by nlinarith [sq_sqrt hvR.le, sqrt_nonneg (v:ℝ)])
  have hp0 : (∏ m ∈ Icc u v, m) ≠ 0 := prod_ne_zero_iff.mpr fun m hm => by
    have := (mem_Icc.mp hm).1; omega
  have pk : Nat.maxPrimeFac (∏ m ∈ Icc u v, m) ≤ k := by
    generalize hpd : Nat.maxPrimeFac (∏ m ∈ Icc u v, m) = p at hrep
    by_contra! e
    have hp : p.Prime := hpd ▸ Nat.prime_maxPrimeFac_of_one_lt _ ((show 1 < v by omega).trans_le
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hp0) (dvd_prod_of_mem _ (mem_Icc.2 ⟨huv, le_rfl⟩))))
    obtain ⟨m, hm, hpm⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1
      (hpd ▸ Nat.maxPrimeFac_dvd : p ∣ ∏ m ∈ Icc u v, m)
    rw [← mul_prod_erase _ _ hm] at hrep
    have := mem_Icc.1 hm
    have hc : Nat.Coprime (p^2) (∏ x ∈ (Icc u v).erase m, x) := Nat.Coprime.prod_right fun x hx =>
      (hp.coprime_iff_not_dvd.2 fun hx' => by
        obtain ⟨neq, hx⟩ := mem_erase.1 hx
        have := mem_Icc.1 hx
        rcases neq.lt_or_gt with g | g
        · exact absurd (Nat.le_of_dvd (by omega) (Nat.dvd_sub hpm hx')) (by omega)
        · exact absurd (Nat.le_of_dvd (by omega) (Nat.dvd_sub hx' hpm)) (by omega)).pow_left 2
    have := Nat.le_of_dvd (by omega) (hc.dvd_of_dvd_mul_right hrep)
    have := Nat.pow_lt_pow_left e two_ne_zero
    omega
  have hkv : k ≤ v := by omega
  have factors (q : ℕ) (hq : q ∈ (v.choose k).primeFactors) : q ≤ m := by
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hh : q ∣ v.descFactorial k := Nat.descFactorial_eq_factorial_mul_choose v k ▸
      dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hq) _
    rw [Nat.descFactorial_eq_prod_range] at hh
    obtain ⟨i, hi, hd⟩ := (Prime.dvd_finsetProd_iff hqp.prime _).1 hh
    have qk := (Nat.le_maxPrimeFac hp0 hqp (hd.trans (dvd_prod_of_mem _ (mem_Icc.2
      ⟨by have := mem_range.1 hi; omega, by omega⟩)))).trans pk
    by_contra! h3
    have := hqp.factorization_pos_of_dvd (Nat.choose_pos hkv).ne' (Nat.dvd_of_mem_primeFactors hq)
    rw [Nat.factorization_choose_of_lt_three_mul (by omega) qk (by omega) (by omega)] at this
    exact lt_irrefl 0 this
  have mono : ∀ j, m ≤ j → j ≤ k → v.choose m ≤ v.choose j := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j _ ih => exact fun h4 =>
        (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  have cc := (lower m).trans (Nat.mul_le_mul_left _ ((Nat.choose_le_choose m (by omega)).trans
    ((mono k (by omega) le_rfl).trans (choose_upper (by omega) hkv factors))))
  have cr : (17:ℝ)^m ≤ 2*4^m*((v:ℝ)^v.sqrt*4^m) := by exact_mod_cast cc
  have l := log_le_log (by positivity) cr
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)] at l
  simp only [log_pow] at l
  have hL := log_nonneg hv1
  have sv : √(v:ℝ) * √(v:ℝ) = v := mul_self_sqrt hvR.le
  change ‖log (v:ℝ)‖ ≤ c/24 * ‖(v:ℝ)^ε‖ at l1
  change ‖log (v:ℝ)‖ ≤ c/24 * ‖(v:ℝ)^(1/2:ℝ)‖ at l2
  change 24/c ≤ √(v:ℝ) at hA
  rw [← sqrt_eq_rpow, norm_of_nonneg hL, norm_of_nonneg (sqrt_nonneg _)] at l2
  rw [norm_of_nonneg hL, norm_of_nonneg (by positivity)] at l1
  rw [div_le_iff₀ hc] at hA
  have hm' : (m:ℝ)*c = m*log 17 - 2*(m*log 4) := by rw [hcd]; ring
  have F1 : (m:ℝ)*c ≤ 1 + √(v:ℝ)*log v := by
    nlinarith [mul_le_mul_of_nonneg_right (nat_sqrt_le_real_sqrt (a := v)) hL, log_two_lt_d9]
  rcases (by omega : m = k ∨ v ≤ 6*m) with h1 | h1
  · subst h1
    nlinarith [mul_le_mul_of_nonneg_left l1 (sqrt_nonneg (v:ℝ)), mul_lt_mul_of_pos_right bad hc,
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (sqrt_nonneg (v:ℝ)) he) hc.le]
  · have h6 : (v:ℝ) ≤ 6*m := by exact_mod_cast h1
    have P1 := mul_le_mul_of_nonneg_left l2 (sqrt_nonneg (v:ℝ))
    have P3 := mul_le_mul_of_nonneg_left hA (sqrt_nonneg (v:ℝ))
    rw [mul_left_comm, sv] at P1
    rw [← mul_assoc, sv] at P3
    nlinarith [mul_le_mul_of_nonneg_right h6 hc.le, one_le_sqrt.mpr hv1]
