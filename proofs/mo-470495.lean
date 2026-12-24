import OMAStatements.S_mo_470495
open OMA.S_mo_470495
open scoped ENNReal
namespace OMAAux_S_mo_470495
open scoped ENNReal
open ArithmeticFunction
lemma swapdiv (g h : ℕ → ℝ≥0∞) (h0 : h 0 = 0) :
    ∑' n, (∑ d ∈ n.divisors, g d) * h n = ∑' d, if d = 0 then 0 else g d * ∑' m, h (d * m) := by
  have e : ∀ n, (∑ d ∈ n.divisors, g d) * h n = ∑' d, if d ∈ n.divisors then g d * h n else 0 := by
    intro n
    rw [tsum_eq_sum (s := n.divisors) (fun d hd => if_neg hd), Finset.sum_mul]
    exact Finset.sum_congr rfl fun d hd => (if_pos hd).symm
  simp only [e]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun d => ?_
  split_ifs with hd
  · refine ENNReal.tsum_eq_zero.mpr fun n => if_neg fun hn => ?_
    rw [Nat.mem_divisors] at hn
    rw [hd, zero_dvd_iff] at hn
    exact hn.2 hn.1
  · rw [← ENNReal.tsum_mul_left]
    have hinj : Function.Injective (fun m => d * m) := fun a b hab =>
      Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd) hab
    rw [← hinj.tsum_eq]
    · refine tsum_congr fun m => ?_
      by_cases hm : m = 0
      · subst hm
        simp [h0]
      · rw [if_pos]
        exact Nat.mem_divisors.mpr ⟨dvd_mul_right d m, mul_ne_zero hd hm⟩
    · intro n hn
      rw [Function.mem_support] at hn
      by_cases hmem : d ∈ n.divisors
      · obtain ⟨m, hm⟩ := (Nat.mem_divisors.mp hmem).1
        exact ⟨m, hm.symm⟩
      · exact absurd (if_neg hmem) hn
lemma tsum_shift (f : ℕ → ℝ≥0∞) (h0 : f 0 = 0) : ∑' n, f n = ∑' n, f (n+1) := by
  rw [tsum_eq_zero_add' ENNReal.summable, h0, zero_add]
lemma omega_card (n : ℕ) : cardFactors n = (n.divisors.filter IsPrimePow).card := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p k hp =>
    rw [cardFactors_apply_prime_pow hp]
    have e : (p^k).divisors.filter IsPrimePow = (Finset.range k).image (fun i => p^(i+1)) := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨⟨hd, _⟩, hpp⟩
        obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd
        cases i with
        | zero => exact absurd (pow_zero p ▸ hpp) not_isPrimePow_one
        | succ i => exact ⟨i, by omega, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨pow_dvd_pow p (by omega), pow_ne_zero _ hp.ne_zero⟩,
          hp.isPrimePow.pow (Nat.succ_ne_zero i)⟩
    rw [e, Finset.card_image_of_injective, Finset.card_range]
    intro i j hij
    exact Nat.succ_injective (Nat.pow_right_injective hp.two_le hij)
  | coprime a b ha hb hab iha ihb =>
    rw [cardFactors_mul (by omega) (by omega), Nat.mul_divisors_filter_prime_pow hab,
      Finset.filter_union, Finset.card_union_of_disjoint (Nat.disjoint_divisors_filter_isPrimePow hab),
      iha, ihb]
theorem main_aux :
    ∀ s : ℝ, 1 < s →
      ((∑' n : ℕ, ENNReal.ofReal ((ArithmeticFunction.cardFactors n : ℝ) / (n : ℝ)^s)) =
        ENNReal.ofReal (riemannZeta (s : ℂ)).re *
          ∑' k : ℕ, ENNReal.ofReal
            ((Nat.totient (k + 1) : ℝ) / (k + 1) *
              Real.log (riemannZeta ((s * (k + 1) : ℝ) : ℂ)).re)) ∧
      (∑' n : ℕ, ENNReal.ofReal ((ArithmeticFunction.cardFactors n : ℝ) / (n : ℝ)^s)) ≠ ⊤  := by
  intro s hs
  set a : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (1 / (n:ℝ)^s) with ha
  have hs0 : s ≠ 0 := by linarith
  have a0 : a 0 = 0 := by simp [ha, Real.zero_rpow hs0]
  have amul : ∀ m n, a (m*n) = a m * a n := by
    intro m n
    simp only [ha]
    rw [← ENNReal.ofReal_mul (by positivity), Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), one_div_mul_one_div]
  have apow : ∀ m k, a (m^k) = a m ^ k := by
    intro m k
    induction k with
    | zero => simp [ha]
    | succ k ih => rw [pow_succ, amul, ih, pow_succ]
  have hzeta : ∀ t : ℝ, 1 < t → (riemannZeta (t:ℂ)).re = ∑' n : ℕ, 1 / (n:ℝ)^t := by
    intro t ht
    rw [zeta_eq_tsum_one_div_nat_cpow (by simpa using ht)]
    have e : ∀ n : ℕ, 1 / (n:ℂ)^(t:ℂ) = ((1 / (n:ℝ)^t : ℝ) : ℂ) := by
      intro n
      push_cast [Complex.ofReal_cpow (Nat.cast_nonneg n)]
      rfl
    simp only [e]
    rw [← Complex.ofReal_tsum, Complex.ofReal_re]
  set Z : ℝ≥0∞ := ∑' n, a n with hZ
  have hZr : ENNReal.ofReal (riemannZeta (s:ℂ)).re = Z := by
    rw [hzeta s hs, ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (Real.summable_one_div_nat_rpow.mpr hs)]
  have hZfin : Z ≠ ⊤ := by
    rw [← hZr]; exact ENNReal.ofReal_ne_top
  set P : ℝ≥0∞ := ∑' p : Nat.Primes, ∑' k : ℕ, a p ^ (k+1) with hP
  let g : ℕ → ℝ≥0∞ := fun d => if IsPrimePow d then 1 else 0
  have hLHS : (∑' n : ℕ, ENNReal.ofReal ((cardFactors n : ℝ) / (n : ℝ)^s)) = Z * ∑' d, g d * a d := by
    have e : ∀ n : ℕ, ENNReal.ofReal ((cardFactors n : ℝ) / (n : ℝ)^s) = (∑ d ∈ n.divisors, g d) * a n := by
      intro n
      rw [div_eq_mul_one_div, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, omega_card]
      simp only [g, Finset.sum_boole]
      rfl
    simp only [e]
    rw [swapdiv g a a0, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun d => ?_
    split_ifs with hd
    · subst hd; simp [a0]
    · simp only [amul]
      rw [ENNReal.tsum_mul_left, ← hZ]
      ring
  have hg : ∑' d, g d * a d = P := by
    have h1 : ∑' d, g d * a d = ∑' q : {n : ℕ // IsPrimePow n}, a q := by
      rw [show (∑' q : {n : ℕ // IsPrimePow n}, a q) = ∑' d, Set.indicator {n : ℕ | IsPrimePow n} a d from
        tsum_subtype {n : ℕ | IsPrimePow n} a]
      refine tsum_congr fun d => ?_
      simp only [g, Set.indicator_apply, Set.mem_setOf_eq, ite_mul, one_mul, zero_mul]
    rw [h1, ← Nat.Primes.prodNatEquiv.tsum_eq, ENNReal.tsum_prod', hP]
    refine tsum_congr fun p => tsum_congr fun k => ?_
    rw [Nat.Primes.prodNatEquiv_apply]
    exact apow _ _
  have hlog : ∀ k : ℕ, ENNReal.ofReal (Real.log (riemannZeta ((s * (k + 1) : ℝ) : ℂ)).re)
      = ∑' p : Nat.Primes, ∑' m : ℕ, a p ^ ((k+1)*(m+1)) * ((m+1 : ℕ) : ℝ≥0∞)⁻¹ := by
    intro k
    set t : ℝ := s * (k+1) with ht
    have ht1 : 1 < t := by
      have : (1:ℝ) ≤ (k:ℝ)+1 := by have := (Nat.cast_nonneg k : (0:ℝ) ≤ k); linarith
      calc (1:ℝ) < s := hs
        _ = s * 1 := (mul_one s).symm
        _ ≤ t := mul_le_mul_of_nonneg_left this (by linarith)
    set x : Nat.Primes → ℝ := fun p => (p:ℝ) ^ (-t) with hx
    have hx0 : ∀ p, 0 < x p := fun p => Real.rpow_pos_of_pos (by exact_mod_cast p.prop.pos) _
    have hx1 : ∀ p, x p < 1 := fun p =>
      Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.prop.one_lt) (by linarith)
    have hsum : Summable (fun p => -Real.log (1 - x p)) := by
      have h1 : Summable x := Nat.Primes.summable_rpow.mpr (by linarith)
      have h2 := Real.summable_log_one_add_of_summable h1.neg
      simp only [← sub_eq_add_neg] at h2
      exact h2.neg
    have hre : (riemannZeta (t:ℂ)).re = Real.exp (∑' p, -Real.log (1 - x p)) := by
      have h1 := riemannZeta_eulerProduct_exp_log (s := (t:ℂ)) (by simpa using ht1)
      have e : ∀ p : Nat.Primes, -Complex.log (1 - (p:ℂ) ^ (-(t:ℂ))) = ((-Real.log (1 - x p) : ℝ) : ℂ) := by
        intro p
        have e1 : (p:ℂ) ^ (-(t:ℂ)) = (x p : ℂ) := by
          simp only [hx]
          rw [Complex.ofReal_cpow (Nat.cast_nonneg _)]
          push_cast
          rfl
        rw [e1, Complex.ofReal_neg, Complex.ofReal_log (by linarith [hx1 p]), Complex.ofReal_sub, Complex.ofReal_one]
      simp only [e] at h1
      rw [← Complex.ofReal_tsum, ← Complex.ofReal_exp] at h1
      rw [← h1, Complex.ofReal_re]
    have hnn : ∀ p, 0 ≤ -Real.log (1 - x p) := fun p =>
      neg_nonneg.mpr (Real.log_nonpos (by linarith [hx1 p]) (by linarith [hx0 p]))
    rw [hre, Real.log_exp, ENNReal.ofReal_tsum_of_nonneg hnn hsum]
    refine tsum_congr fun p => ?_
    have h2 := Real.hasSum_pow_div_log_of_abs_lt_one (x := x p) (by rw [abs_of_pos (hx0 p)]; exact hx1 p)
    have hnn2 : ∀ n : ℕ, 0 ≤ x p ^ (n+1) / ((n:ℝ)+1) := fun n =>
      div_nonneg (pow_nonneg (hx0 p).le _) (by positivity)
    rw [← h2.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hnn2 h2.summable]
    refine tsum_congr fun m => ?_
    have hxa : ENNReal.ofReal (x p) = a p ^ (k+1) := by
      simp only [ha, hx]
      rw [← ENNReal.ofReal_pow (by positivity), one_div, inv_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg _),
        Real.rpow_neg (Nat.cast_nonneg _), ht]
      push_cast
      rfl
    have hm : (0:ℝ) < (m:ℝ)+1 := by positivity
    rw [div_eq_mul_inv, ENNReal.ofReal_mul (pow_nonneg (hx0 p).le _), ENNReal.ofReal_pow (hx0 p).le,
      ENNReal.ofReal_inv_of_pos hm, hxa, ← pow_mul]
    congr 2
    rw [← ENNReal.ofReal_natCast]
    push_cast
    rfl
  have hRHS : (∑' k : ℕ, ENNReal.ofReal
        ((Nat.totient (k + 1) : ℝ) / (k + 1) * Real.log (riemannZeta ((s * (k + 1) : ℝ) : ℂ)).re)) = P := by
    have e : ∀ k : ℕ, ENNReal.ofReal
        ((Nat.totient (k + 1) : ℝ) / (k + 1) * Real.log (riemannZeta ((s * (k + 1) : ℝ) : ℂ)).re)
        = ∑' p : Nat.Primes, ∑' m : ℕ, ((Nat.totient (k+1) : ℝ≥0∞) * ((k+1 : ℕ) : ℝ≥0∞)⁻¹) *
            (a p ^ ((k+1)*(m+1)) * ((m+1 : ℕ) : ℝ≥0∞)⁻¹) := by
      intro k
      have hk : (0:ℝ) < (k:ℝ)+1 := by positivity
      have e1 : ENNReal.ofReal ((Nat.totient (k + 1) : ℝ) / (k + 1))
          = (Nat.totient (k+1) : ℝ≥0∞) * ((k+1 : ℕ) : ℝ≥0∞)⁻¹ := by
        rw [div_eq_mul_inv, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_inv_of_pos hk,
          ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast (k+1), Nat.cast_add_one]
      rw [ENNReal.ofReal_mul (div_nonneg (Nat.cast_nonneg _) hk.le), e1, hlog, ← ENNReal.tsum_mul_left]
      exact tsum_congr fun p => ENNReal.tsum_mul_left.symm
    simp only [e]
    rw [ENNReal.tsum_comm, hP]
    refine tsum_congr fun p => ?_
    set y : ℝ≥0∞ := a p
    let h : ℕ → ℝ≥0∞ := fun N => if N = 0 then 0 else (N:ℝ≥0∞)⁻¹ * y ^ N
    have h0 : h 0 = 0 := if_pos rfl
    have key := swapdiv (fun d => (Nat.totient d : ℝ≥0∞)) h h0
    have k1 : ∑' n, (∑ d ∈ n.divisors, (Nat.totient d : ℝ≥0∞)) * h n = ∑' k : ℕ, y ^ (k+1) := by
      rw [tsum_shift _ (by simp [h0])]
      refine tsum_congr fun n => ?_
      rw [← Nat.cast_sum, Nat.sum_totient]
      simp only [h, if_neg (Nat.succ_ne_zero n)]
      rw [← mul_assoc, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
        (ENNReal.natCast_ne_top _), one_mul]
    rw [← k1, key, tsum_shift (fun d => if d = 0 then 0 else (Nat.totient d : ℝ≥0∞) * ∑' m, h (d*m)) (if_pos rfl)]
    refine tsum_congr fun k => ?_
    rw [if_neg (Nat.succ_ne_zero k), ← ENNReal.tsum_mul_left]
    rw [tsum_shift (fun m => (Nat.totient (k+1) : ℝ≥0∞) * h ((k+1) * m)) (by simp [h0])]
    refine tsum_congr fun m => ?_
    have hkm : (k+1) * (m+1) ≠ 0 := Nat.mul_ne_zero (Nat.succ_ne_zero _) (Nat.succ_ne_zero _)
    simp only [h, if_neg hkm]
    rw [Nat.cast_mul (k+1) (m+1), ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _))
      (Or.inl (ENNReal.natCast_ne_top _))]
    ring
  refine ⟨?_, ?_⟩
  · rw [hLHS, hg, hZr, hRHS]
  · rw [hLHS]
    refine ENNReal.mul_ne_top hZfin (ne_top_of_le_ne_top hZfin ?_)
    refine ENNReal.tsum_le_tsum fun d => ?_
    simp only [g]
    split_ifs
    · rw [one_mul]
    · rw [zero_mul]; exact zero_le
end OMAAux_S_mo_470495

theorem OMA.solution : type_of% @OMA.S_mo_470495.main := by exact @OMAAux_S_mo_470495.main_aux
