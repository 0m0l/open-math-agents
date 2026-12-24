import FormalConjectures.ErdosProblems.«377»
import Mathlib

/-!
First moment of the reciprocal-prime sum for central binomial coefficients.

Credit: @marcusbuffett. The elementary factorial estimates follow
@senamakel's Tang lower bound for Erdős 962, open-math-agents commit
d757b84b7870c7b80a9e62d5e93a293328aee0d4.

Lucas' theorem counts the admissible digits in each prime base. Partial
summation gives the reciprocal-prime mass of each band, and a geometric
bound allows passage to the limit over the bands.
-/

open Filter Finset Real MeasureTheory
open scoped Topology Classical

namespace Proof377

noncomputable section

def primeLogSum (x : ℝ) := ∑ p ∈ Nat.primesLE ⌊x⌋₊, log p / p

private lemma log_factorial (n : ℕ) :
    log n.factorial = ∑ p ∈ Nat.primesLE n, n.factorial.factorization p * log p := by
  rw [Real.log_nat_eq_sum_factorization]
  apply Finsupp.sum_of_support_subset
  · intro p hp
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
    exact Nat.mem_primesLE.2 ⟨(hp.1.dvd_factorial).1 hp.2.1, hp.1⟩
  · simp

private lemma factorial_bounds {n : ℕ} (hn : 0 < n) :
    n * log n - n ≤ log n.factorial ∧ log n.factorial ≤ n * log n := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  have hf : (0 : ℝ) < n.factorial := by positivity
  have h := log_le_log (by positivity : 0 < (n : ℝ)^n / n.factorial)
    (pow_div_factorial_le_exp (n : ℝ) hp.le n)
  rw [log_exp, log_div (pow_ne_zero _ hp.ne') hf.ne', log_pow] at h
  refine ⟨by linarith, ?_⟩
  rw [← log_pow]
  exact log_le_log hf (by exact_mod_cast Nat.factorial_le_pow n)

private lemma factorial_prime_bounds {n p : ℕ} (hp : p.Prime) (hpn : p ≤ n) :
    (n : ℝ) / p - 1 ≤ n.factorial.factorization p ∧
    (n.factorial.factorization p : ℝ) ≤ n / ((p : ℝ) - 1) := by
  have h : 1 ≤ Nat.log p n := Nat.log_pos hp.one_lt hpn
  have h₁ : n / p ≤ n.factorial.factorization p := by
    rw [Nat.factorization_factorial hp (Nat.lt_add_one (Nat.log p n))]
    simpa using (single_le_sum (f := fun i => n / p^i) (fun _ _ => Nat.zero_le _)
      (mem_Ico.2 ⟨le_rfl, Nat.lt_succ_of_le h⟩))
  constructor
  · have hfloor := (Nat.sub_one_lt_floor ((n:ℝ)/p)).le
    rw [Nat.floor_div_eq_div] at hfloor
    exact hfloor.trans (Nat.cast_le.2 h₁)
  · rw [← Nat.cast_one, ← Nat.cast_sub hp.one_le]
    exact (Nat.cast_le.2 (Nat.factorization_factorial_le_div_pred hp n)).trans Nat.cast_div_le

private def primePowerError (p : ℕ) := log p / ((p : ℝ) * (p - 1))

private lemma primePower_nonneg (p : ℕ) : 0 ≤ primePowerError p := by
  by_cases hp : 2 ≤ p
  · have : (2 : ℝ) ≤ p := by exact_mod_cast hp
    exact div_nonneg (log_nonneg (by linarith)) (mul_nonneg (by positivity) (by linarith))
  · interval_cases p <;> simp [primePowerError]

private lemma primePower_summable : Summable primePowerError := by
  refine ((summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3/2)).mul_left 4).of_nonneg_of_le
    primePower_nonneg fun n => ?_
  by_cases hn : 2 ≤ n
  · have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := by linarith
    have hl := log_le_rpow_div hn0.le (by norm_num : (0 : ℝ) < 1/2)
    have hm : (n : ℝ) ^ (1/2 : ℝ) * (n : ℝ) ^ (3/2 : ℝ) = n * n := by
      rw [← rpow_add hn0]; norm_num [pow_two]
    unfold primePowerError
    rw [← div_eq_mul_inv, div_le_div_iff₀ (mul_pos hn0 (by linarith) : 0 < (n : ℝ)*(n-1))
      (rpow_pos_of_pos hn0 _)]
    have h := mul_le_mul_of_nonneg_right hl (rpow_nonneg hn0.le (3/2 : ℝ))
    rw [div_mul_eq_mul_div, hm] at h
    nlinarith
  · interval_cases n <;> simp [primePowerError]

private lemma mertens_nat {n : ℕ} (hn : 0 < n) :
    |primeLogSum n - log n| ≤ log 4 + 1 + ∑' p, primePowerError p := by
  have hn' : (0:ℝ)<n := Nat.cast_pos.2 hn
  let f (p : ℕ) := (n:ℝ)*(log p/p) - n.factorial.factorization p*log p
  have hf (p : ℕ) (hp : p∈Nat.primesLE n) : |f p| ≤ log p + n*primePowerError p := by
    obtain ⟨hpn,hpr⟩ := Nat.mem_primesLE.1 hp
    obtain ⟨hl,hu⟩ := factorial_prime_bounds hpr hpn
    have hp' : (1:ℝ)<p := by exact_mod_cast hpr.one_lt
    have hgap : (n:ℝ)/(p-1) - n/p = n/((p:ℝ)*(p-1)) := by
      field_simp [(sub_pos.2 hp').ne', (zero_lt_one.trans hp').ne']
      ring
    have hd : 0 ≤ (n:ℝ)/((p:ℝ)*(p-1)) := div_nonneg hn'.le
      (mul_nonneg (by positivity) (sub_nonneg.2 hp'.le))
    have h := (show |(n:ℝ)/p - n.factorial.factorization p| ≤ 1 + n/((p:ℝ)*(p-1)) from
      abs_le.2 ⟨by linarith, by linarith⟩)
    have he : f p = ((n:ℝ)/p-n.factorial.factorization p)*log p := by dsimp [f]; ring
    rw [he, abs_mul, abs_of_nonneg (log_nonneg hp'.le)]
    exact (mul_le_mul_of_nonneg_right h (log_nonneg hp'.le)).trans_eq (by unfold primePowerError; ring)
  have h := (abs_sum_le_sum_abs f (Nat.primesLE n)).trans (sum_le_sum hf)
  dsimp only [f] at h
  rw [sum_sub_distrib, ← mul_sum, ← log_factorial, sum_add_distrib, ← mul_sum,
    ← Chebyshev.theta_eq_sum_primesLE_log] at h
  have he : primeLogSum n = ∑ p ∈ Nat.primesLE n, log p/p := by simp [primeLogSum]
  rw [← he] at h
  have hθ := Chebyshev.theta_le_log4_mul_x hn'.le
  have hK := primePower_summable.sum_le_tsum (Nat.primesLE n) fun p _ => primePower_nonneg p
  obtain ⟨hl,hu⟩ := factorial_bounds hn
  have hs := (abs_sub_le ((n:ℝ)*primeLogSum n) (log n.factorial) (n*log n)).trans
    (add_le_add h (show |log n.factorial - n*log n| ≤ n from abs_le.2 ⟨by linarith,by linarith⟩))
  rw [← mul_sub, abs_mul, abs_of_pos hn'] at hs
  apply le_of_mul_le_mul_left _ hn'
  nlinarith [mul_le_mul_of_nonneg_left hK hn'.le]

private lemma mertens : ∃ C ≥ (0 : ℝ), ∀ x ≥ (2 : ℝ), |primeLogSum x - log x| ≤ C := by
  let C := log 4 + 1 + (∑' p, primePowerError p)
  have hC : 0 ≤ C := (abs_nonneg _).trans (mertens_nat (n:=1) (by decide))
  have hl : 0 ≤ log 2 := log_nonneg (by norm_num)
  refine ⟨C + log 2, add_nonneg hC hl, ?_⟩
  intro x hx
  have hn : 1 ≤ ⌊x⌋₊ := (Nat.one_le_floor_iff x).2 (by linarith)
  have hn' : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hn
  have h₁ := log_le_log (by positivity : 0 < (⌊x⌋₊ : ℝ)) (Nat.floor_le (by linarith : 0 ≤ x))
  have h₂ : log x ≤ log (⌊x⌋₊ : ℝ) + log 2 := by
    rw [← log_mul (by positivity) (by norm_num)]
    exact log_le_log (by linarith) (by linarith [Nat.lt_floor_add_one x])
  have h₃ := abs_le.1 (mertens_nat hn)
  rw [primeLogSum, Nat.floor_natCast] at h₃
  rw [primeLogSum, abs_le]
  constructor <;> dsimp [C] <;> linarith [h₃.1, h₃.2]

def primeInterval (a b : ℝ) := (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime
abbrev weight (s : Finset ℕ) := ∑ p ∈ s, (1 : ℝ)/p

set_option maxHeartbeats 600000 in
lemma interval_mass_error {C a b : ℝ}
    (hC : ∀ x ≥ (2 : ℝ), |primeLogSum x - log x| ≤ C)
    (ha : 2 ≤ a) (hab : a ≤ b) :
    |weight (primeInterval a b) - (log (log b) - log (log a))| ≤ 2 * C / log a := by
  let c (p : ℕ) := if p.Prime then log p / p else 0
  let kernel (t : ℝ) := t⁻¹ / log t ^ 2
  have ht (t : ℝ) (ht : t ∈ Set.Icc a b) : 1 < t := by linarith [ht.1]
  have hk : ContinuousOn kernel (Set.Icc a b) := by
    have h₀ (t) (h : t ∈ Set.Icc a b) : t ≠ 0 := by linarith [ht t h]
    have hl (t) (h : t ∈ Set.Icc a b) : log t ≠ 0 := (log_pos (ht t h)).ne'
    dsimp [kernel]
    fun_prop (disch := grind)
  have hc (t : ℝ) : ∑ p ∈ Icc 0 ⌊t⌋₊, c p = primeLogSum t := by
    rw [primeLogSum, Nat.primesLE_eq_filter_Icc_zero, sum_filter]
  have hf : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ (fun t => (log t)⁻¹) t :=
    fun t h => differentiableOn_inv_log.differentiableAt (Ioi_mem_nhds (ht t h))
  have ha' : 0 ≤ a := by linarith
  have hAbel := sum_mul_eq_sub_sub_integral_mul c ha' hab hf (by
    simpa [deriv_inv_log, neg_div, kernel] using hk.neg.integrableOn_Icc)
  simp only [hc, deriv_inv_log, neg_div, ← intervalIntegral.integral_of_le hab] at hAbel
  have hweight : (∑ p ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, (log p)⁻¹ * c p) = weight (primeInterval a b) := by
    rw [weight, primeInterval, sum_filter]
    apply sum_congr rfl
    intro p _
    by_cases hp : p.Prime
    · have hlog := (log_pos (by exact_mod_cast hp.one_lt : (1 : ℝ) < p)).ne'
      simp [c, hp, div_eq_mul_inv, hlog]
    · simp [c, hp]
  rw [hweight] at hAbel
  simp only [neg_mul, intervalIntegral.integral_neg, sub_neg_eq_add] at hAbel
  change weight (primeInterval a b) = _ + ∫ t in a..b, kernel t * primeLogSum t at hAbel
  have hKA : IntervalIntegrable (fun t => kernel t * primeLogSum t) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    simpa only [hc] using integrableOn_mul_sum_Icc c (m:=0) ha' hk.integrableOn_Icc
  have hKL : IntervalIntegrable (fun t => kernel t * log t) volume a b := by
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2
      (hk.mul (continuousOn_log.mono ?_)).integrableOn_Icc
    intro t h
    exact (show 0 < t by linarith [ht t h]).ne'
  have hlog : (∫ t in a..b, kernel t * log t) = log (log b) - log (log a) := by
    rw [← integral_inv_div_log (by linarith : 1 < a) (by linarith : 1 < b)]
    apply intervalIntegral.integral_congr
    intro t h
    rw [Set.uIcc_of_le hab] at h
    unfold kernel
    field_simp [(log_pos (ht t h)).ne']
  have hsplit : (∫ t in a..b, kernel t * (primeLogSum t - log t)) =
      (∫ t in a..b, kernel t * primeLogSum t) - (log (log b) - log (log a)) := by
    rw [← hlog, ← intervalIntegral.integral_sub hKA hKL]
    apply intervalIntegral.integral_congr
    exact fun t _ => mul_sub ..
  have hnorm : |∫ t in a..b, kernel t * (primeLogSum t - log t)| ≤ C * ((log a)⁻¹ - (log b)⁻¹) := by
    rw [← norm_eq_abs, ← integral_inv_div_log_sq (by linarith : 1 < a) (by linarith : 1 < b),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.norm_integral_le_of_norm_le hab (Eventually.of_forall ?_)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).2 hk.integrableOn_Icc |>.const_mul C)
    intro t h
    have h₀ : 0 ≤ kernel t := by
      dsimp [kernel]
      exact div_nonneg (inv_nonneg.2 (by linarith [h.1])) (sq_nonneg _)
    rw [norm_eq_abs, abs_mul, abs_of_nonneg h₀, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hC _ (ha.trans h.1.le)) h₀
  have hend (t : ℝ) (ht : 2 ≤ t) : |(log t)⁻¹ * primeLogSum t - 1| ≤ C * (log t)⁻¹ := by
    have hl := log_pos (show 1 < t by linarith)
    rw [← inv_mul_cancel₀ hl.ne', ← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.2 hl.le), mul_comm C]
    exact mul_le_mul_of_nonneg_left (hC t ht) (inv_nonneg.2 hl.le)
  have haE := abs_le.1 (hend a ha)
  have hbE := abs_le.1 (hend b (ha.trans hab))
  have hiE := abs_le.1 (hsplit ▸ hnorm)
  rw [abs_le, div_eq_mul_inv]
  constructor <;> linarith only [hAbel, haE.1, haE.2, hbE.1, hbE.2, hiE.1, hiE.2]


abbrev good (p n : ℕ) := ¬p ∣ n.centralBinom
abbrev cnt (p x : ℕ) := Nat.count (good p) x
abbrev half (p : ℕ) := (p+1)/2
abbrev v (p : ℕ) := (half p : ℝ)/p

private lemma small_good {p i : ℕ} (hp : p.Prime) (hi : 2*i<p) : good p i := by
  simpa [good, Nat.factorization_eq_zero_iff, hp, Nat.centralBinom_ne_zero] using
    Nat.factorization_centralBinom_eq_zero_of_two_mul_lt hi

private lemma good_append {p i : ℕ} (hp : p.Prime) (hi : i<p) (q : ℕ) :
    good p (q*p+i) ↔ i < half p ∧ good p q := by
  let : Fact p.Prime := ⟨hp⟩
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n:=2*(q*p+i)) (k:=q*p+i) (p:=p)
  have he : 2*(q*p+i) = (2*q)*p+2*i := by ring
  have hdiv (a b : ℕ) : (a*p+b)/p = a+b/p := by rw [Nat.mul_comm a p, Nat.mul_add_div hp.pos]
  simp only [he, Nat.mul_add_mod_self_right, hdiv, Nat.mod_eq_of_lt hi, Nat.div_eq_of_lt hi, add_zero] at h
  change ¬p ∣ (2*(q*p+i)).choose (q*p+i) ↔ _
  rw [he, h.dvd_iff (dvd_refl p), hp.dvd_mul]
  by_cases hl : 2*i<p
  · have hhalf : i < half p := by dsimp [half]; omega
    have hgood : ¬p ∣ (2*i).choose i := small_good hp hl
    simp [Nat.mod_eq_of_lt hl, Nat.div_eq_of_lt hl, hhalf, hgood, good, Nat.centralBinom]
  · have hmod : (2*i) % p < i := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    have hhalf : ¬i < half p := by dsimp [half]; omega
    simp [Nat.choose_eq_zero_of_lt hmod, hhalf]

private lemma count_mul {p : ℕ} (hp : p.Prime) (q : ℕ) : cnt p (q*p) = cnt p q * half p := by
  have block (q : ℕ) : Nat.count (fun i => good p (q*p+i)) p = if good p q then half p else 0 := by
    rw [Nat.count_eq_card_filter_range]
    have he : (range p).filter (fun i => good p (q*p+i)) =
        (range (half p)).filter (fun _ => good p q) := by
      ext i
      have hh : half p ≤ p := by dsimp [half]; omega
      simp only [mem_filter, mem_range]
      by_cases hi : i < p
      · rw [good_append hp hi]; simp [hi]
      · exact iff_of_false (fun h => hi h.1) (fun h => hi (h.1.trans_le hh))
    rw [he]
    by_cases hq : good p q <;> simp [hq]
  induction q with
  | zero => simp
  | succ q ih =>
    simp only [Nat.succ_mul, cnt, Nat.count_add, Nat.count_succ, block] at *
    rw [ih]
    split_ifs <;> simp [add_mul]

private lemma count_pow {p : ℕ} (hp : p.Prime) (q k : ℕ) : cnt p (q*p^k) = cnt p q * half p ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ←mul_assoc, count_mul hp, ih, pow_succ, mul_assoc]

private lemma v_bounds {p : ℕ} (hp : 0<p) :
    (1/2 : ℝ) ≤ v p ∧ v p ≤ (1 + (1:ℝ)/p)/2 := by
  have h₁ : (p : ℝ) ≤ 2 * (half p : ℝ) := by exact_mod_cast (show p ≤ 2*half p by dsimp [half]; omega)
  have h₂ : 2 * (half p : ℝ) ≤ (p : ℝ)+1 := by exact_mod_cast (show 2*half p ≤ p+1 by dsimp [half]; omega)
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have he : (1+1/(p:ℝ))/2*p = (p+1)/2 := by
    rw [div_mul_eq_mul_div, add_mul, one_mul, div_mul_cancel₀ _ hp'.ne']
  unfold v
  rw [le_div_iff₀ hp', div_le_iff₀ hp', he]
  constructor <;> linarith

private lemma v_le_one {p : ℕ} (hp : p.Prime) : v p ≤ 1 := by
  have h : (1:ℝ)/p ≤ 1 := (div_le_one (Nat.cast_pos.2 hp.pos)).2 (by exact_mod_cast hp.one_le)
  linarith [(v_bounds hp.pos).2]

private lemma v_pow_error {p : ℕ} (hp : p.Prime) (k : ℕ) :
    |v p^k - (1/2:ℝ)^k| ≤ (k:ℝ)/p := by
  have hv := v_bounds hp.pos
  have hm : max |v p| |(1/2:ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (by positivity : 0 ≤ v p), abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    exact max_le (v_le_one hp) (by norm_num)
  have he : |v p - 1/2| ≤ (1:ℝ)/p := by
    rw [abs_of_nonneg (sub_nonneg.2 hv.1)]
    linarith [hv.2, show 0 ≤ (1:ℝ)/p by positivity]
  calc _ ≤ |v p - 1/2| * k * max |v p| |(1/2:ℝ)|^(k-1) := abs_pow_sub_pow_le ..
       _ ≤ (1/(p:ℝ))*k*1 := by
         gcongr
         exact pow_le_one₀ (le_trans (abs_nonneg _) (le_max_left ..)) hm
       _ = _ := by ring


-- The discarded prefix consists of the indices below p.
abbrev sampleCount (p x : ℕ) := cnt p x - cnt p (min p x)
abbrev sampleDensity (x p : ℕ) := (sampleCount p x:ℝ)/x

private lemma sample_bounds {p x k : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hu : p^k ≤ 2*x) (hl : 2*x < p^(k+1)) :
    sampleDensity x p ≤ 3*(3/4:ℝ)^k ∧ |sampleDensity x p-v p^k| ≤ 2*((p:ℝ)^k/x) := by
  let q := x/p^k
  have hd := pow_pos hp.pos k
  have hx : 0 < x := by omega
  have hx' : (0:ℝ)<x := Nat.cast_pos.2 hx
  have h₀ : q*p^k ≤ x := Nat.div_mul_le_self ..
  have h₁ : x < q*p^k+p^k := Nat.lt_div_mul_add hd
  have hq : 2*q ≤ p := by
    by_contra! h
    have hm := Nat.mul_le_mul_right (p^k) h.le
    rw [←pow_succ', mul_assoc] at hm
    have := Nat.mul_le_mul_left 2 h₀
    omega
  have hsmall : cnt p q = q := Nat.count_of_forall fun i hi => small_good hp (by omega)
  have hlow : q*half p^k ≤ cnt p x := by
    simpa only [count_pow hp, hsmall] using Nat.count_monotone (good p) h₀
  have hhigh : cnt p x ≤ (q+1)*half p^k := by
    have he : x ≤ (q+1)*p^k := by rw [add_mul, one_mul]; exact h₁.le
    have h : cnt p x ≤ cnt p ((q+1)*p^k) := Nat.count_monotone (good p) he
    rw [count_pow hp] at h
    exact h.trans (Nat.mul_le_mul_right _ (Nat.count_le _))
  have hfac : (p:ℝ)^k * v p^k = (half p:ℝ)^k := by
    rw [←mul_pow, mul_div_cancel₀]
    exact_mod_cast hp.ne_zero
  have hL : (q:ℝ)*(half p:ℝ)^k ≤ cnt p x := by exact_mod_cast hlow
  have hU : (cnt p x:ℝ) ≤ ((q:ℝ)+1)*(half p:ℝ)^k := by exact_mod_cast hhigh
  rw [← hfac, ← mul_assoc] at hL hU
  have h₀' : (q:ℝ)*(p:ℝ)^k ≤ x := by exact_mod_cast h₀
  have h₁' : (x:ℝ) ≤ q*(p:ℝ)^k+p^k := by exact_mod_cast h₁.le
  have ha : 0 ≤ v p^k := by positivity
  have hL' : ((x:ℝ)-p^k)*v p^k ≤ cnt p x :=
    (mul_le_mul_of_nonneg_right (by linarith) ha).trans hL
  have hU' : (cnt p x:ℝ) ≤ ((x:ℝ)+p^k)*v p^k :=
    hU.trans (mul_le_mul_of_nonneg_right (by linarith [h₀']) ha)
  constructor
  · have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hv : v p ≤ 3/4 := by
      linarith [(v_bounds hp.pos).2, one_div_le_one_div_of_le (by norm_num) hp']
    have hu' : (p:ℝ)^k ≤ 2*x := by exact_mod_cast hu
    refine (div_le_iff₀ hx').2 ((Nat.cast_le.2 (Nat.sub_le ..)).trans
      (hU'.trans ?_))
    rw [mul_assoc, mul_comm ((3/4:ℝ)^k), ← mul_assoc]
    exact mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity) hv _) ha (by positivity)
  · have hrem : (cnt p (min p x):ℝ) ≤ (p:ℝ)^k := by
      exact_mod_cast (Nat.count_le (good p)).trans ((min_le_left p x).trans (by
        simpa only [pow_one] using Nat.pow_le_pow_right hp.pos hk))
    have he : sampleDensity x p - v p^k =
        ((sampleCount p x:ℝ) - x*v p^k)/x := by
      rw [sub_div, mul_div_cancel_left₀ _ hx'.ne']
    rw [he, abs_div, abs_of_pos hx', ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hx'.le
    rw [sampleCount, Nat.cast_sub (Nat.count_monotone _ (min_le_right p x)), abs_le]
    have hpow : (p:ℝ)^k * v p^k ≤ (p:ℝ)^k :=
      mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) (v_le_one hp))
    have hnn : 0 ≤ (cnt p (min p x):ℝ) := by positivity
    constructor <;> nlinarith only [hL', hU', hpow, hrem, hnn, show (0:ℝ) ≤ (p:ℝ)^k by positivity]

abbrev root (k : ℕ) (x : ℝ) := x^((k:ℝ)⁻¹)
abbrev band (k : ℕ) (x : ℝ) := primeInterval (root (k+1) x) (root k x)

lemma rootTop {k : ℕ} (hk : 0<k) : Tendsto (root k) atTop atTop :=
  tendsto_rpow_atTop (inv_pos.2 (Nat.cast_pos.2 hk))

lemma band_mass {k : ℕ} (hk : 0<k) :
    Tendsto (fun x : ℝ => weight (band k x)) atTop (𝓝 (log (k+1:ℕ)-log k)) := by
  obtain ⟨C, _, hC⟩ := mertens
  have hroot := rootTop (Nat.succ_pos k)
  have h := (tendsto_const_nhds.div_atTop (tendsto_log_atTop.comp hroot) :
    Tendsto (fun x => 2*C/log (root (k+1) x)) atTop (𝓝 0))
  rw [tendsto_iff_dist_tendsto_zero]
  simp_rw [Real.dist_eq]
  apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) _ h
  filter_upwards [eventually_gt_atTop (1:ℝ), hroot.eventually_ge_atTop 2] with x hx ha
  have hx' : 0 < x := by linarith
  have hk' : 0 < (k:ℝ) := Nat.cast_pos.2 hk
  have hb : root (k+1) x ≤ root k x := by
    apply rpow_le_rpow_of_exponent_le hx.le
    exact inv_anti₀ hk' (by push_cast; linarith)
  have he (j : ℕ) (hj : 0<j) : log (log (root j x)) = log (log x) - log j := by
    rw [log_rpow hx', log_mul (inv_ne_zero (Nat.cast_pos (α:=ℝ).2 hj).ne') (log_pos hx).ne', log_inv]
    ring
  rw [← show log (log (root k x)) - log (log (root (k+1) x)) =
    log (k+1:ℕ)-log k by rw [he k hk, he _ (Nat.succ_pos k)]; ring]
  exact interval_mass_error hC ha hb

lemma band_mem {k p : ℕ} {y : ℝ} (hy : 0≤y) (hk : 0<k) :
    p ∈ band k y ↔ p.Prime ∧ (p:ℝ)^k ≤ y ∧ y < (p:ℝ)^(k+1) := by
  have h (j : ℕ) (hj : 0<j) : p≤⌊root j y⌋₊ ↔ (p:ℝ)^j ≤ y := by
    rw [Nat.le_floor_iff (rpow_nonneg hy _), le_rpow_inv_iff_of_pos (Nat.cast_nonneg _) hy (Nat.cast_pos.2 hj), rpow_natCast]
  simp only [band, primeInterval, mem_filter, mem_Ioc, ←not_le, h k hk, h _ (Nat.succ_pos k)]
  grind

lemma interval_subset_primes (a b : ℝ) : primeInterval a b ⊆ Nat.primesLE ⌊b⌋₊ := by
  intro p hp
  simp only [primeInterval, mem_filter, mem_Ioc] at hp
  exact Nat.mem_primesLE.2 ⟨hp.1.2,hp.2⟩

private lemma band_bound : ∃ C ≥ (0:ℝ), ∀ k x : ℕ, 0<k → weight (band k (x:ℝ)) ≤ C := by
  obtain ⟨C,hC,hm⟩ := mertens
  have hlog2 : 0 < log 2 := log_pos (by norm_num)
  refine ⟨2+C/log 2, by positivity, ?_⟩
  intro k x hk
  let s := band k (x:ℝ)
  by_cases hs : s.Nonempty
  · let p := s.min' hs
    have hp : p ∈ s := s.min'_mem hs
    have hp' := (band_mem (Nat.cast_nonneg x) hk).1 hp
    have hpr : (2:ℝ) ≤ p := by exact_mod_cast hp'.1.two_le
    have hl := log_le_log (by norm_num : (0:ℝ)<2) hpr
    have hlog : 0 < log p := hlog2.trans_le hl
    have hs' : s ⊆ Nat.primesLE ⌊(p:ℝ)^2⌋₊ := by
      intro q hq
      obtain ⟨hqr,hqu,_⟩ := (band_mem (Nat.cast_nonneg x) hk).1 hq
      refine Nat.mem_primesLE.2 ⟨Nat.le_floor ?_,hqr⟩
      apply (pow_le_pow_iff_left₀ (Nat.cast_nonneg q) (by positivity) hk.ne').1
      rw [← pow_mul]
      exact hqu.trans (hp'.2.2.le.trans (pow_le_pow_right₀ (by linarith) (by omega)))
    have hw : log p * weight s ≤ primeLogSum ((p:ℝ)^2) := by
      rw [weight, mul_sum, primeLogSum]
      refine (sum_le_sum (fun q hq => ?_)).trans
        (sum_le_sum_of_subset_of_nonneg hs' fun q hq _ => div_nonneg
          (log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hq).one_le)) (by positivity))
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (log_le_log (by linarith)
        (by exact_mod_cast s.min'_le q hq)) (by positivity)
    have hpp : (2:ℝ) ≤ (p:ℝ)^2 := by nlinarith
    have hm' := (abs_le.1 (hm _ hpp)).2
    simp only [log_pow, Nat.cast_ofNat] at hm'
    change weight s ≤ _
    calc weight s ≤ 2+ C/log p := by
           apply le_of_mul_le_mul_left _ hlog
           rw [mul_add, mul_div_cancel₀ _ hlog.ne']
           linarith only [hm',hw]
         _ ≤ _ := add_le_add_right (div_le_div_of_nonneg_left hC hlog2 hl) _
  · have h := not_nonempty_iff_eq_empty.1 hs
    change weight s ≤ _
    rw [h]
    simp [weight]
    positivity

private lemma twice_atTop : Tendsto (fun x : ℕ => (2:ℝ)*x) atTop atTop :=
  tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)

-- Grouping at 2x makes the leading digit admissible throughout each band.
abbrev outer (k x : ℕ) := band k (2*(x:ℝ))
abbrev row (j x : ℕ) := ∑ p ∈ outer (j+1) x, sampleDensity x p * (1/p)

lemma outer_mem {k p x : ℕ} (hk : 0<k) : p ∈ outer k x ↔ p.Prime ∧ p^k ≤ 2*x ∧ 2*x < p^(k+1) := by
  rw [band_mem (by positivity) hk]
  norm_cast

private lemma row_limit (j : ℕ) :
    Tendsto (row j) atTop (𝓝 ((1/2:ℝ)^(j+1)*(log (j+1+1:ℕ)-log (j+1:ℕ)))) := by
  let s (x : ℕ) := outer (j+1) x
  let y (x : ℕ) := root (j+1) (2*(x:ℝ))
  let z (x : ℕ) := root (j+1+1) (2*(x:ℝ))
  let a := (1/2:ℝ)^(j+1)
  have hmass : Tendsto (fun x : ℕ => weight (s x)) atTop (𝓝 (log (j+1+1:ℕ)-log (j+1:ℕ))) :=
    (band_mass (Nat.succ_pos j)).comp twice_atTop
  obtain ⟨C,_,hbound⟩ := band_bound
  have hYTop : Tendsto y atTop atTop := (rootTop (Nat.succ_pos j)).comp twice_atTop
  have hπ : Tendsto (fun x : ℕ => 4*(log 4+1)/log (y x)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_log_atTop.comp hYTop)
  have hz : Tendsto (fun x : ℕ => ((j+1:ℕ):ℝ)/z x*C) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (show Tendsto (fun x : ℕ => ((j+1:ℕ):ℝ)/z x) atTop (𝓝 0) from
        tendsto_const_nhds.div_atTop ((rootTop (Nat.succ_pos (j+1))).comp twice_atTop)).mul_const C
  have herr : Tendsto (fun x : ℕ => row j x - a*weight (s x)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_eq_abs]
    apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) _ (by simpa only [zero_add] using hπ.add hz)
    filter_upwards [eventually_gt_atTop 0,
      hYTop.eventually (Chebyshev.eventually_primeCounting_le (ε:=1) (by norm_num))] with x hx hπx
    have hx' : (0:ℝ)<x := Nat.cast_pos.2 hx
    have hY : 0<y x := rpow_pos_of_pos (by positivity) _
    have hZ : 0<z x := rpow_pos_of_pos (by positivity) _
    have hy : y x ^ (j+1) = 2*(x:ℝ) := by
      dsimp [y,root]
      rw [← rpow_natCast, ← rpow_mul (by positivity), inv_mul_cancel₀ (by positivity), rpow_one]
    let b := ((j+1:ℕ):ℝ)/z x
    have hterm (p : ℕ) (hp : p∈s x) :
        |sampleDensity x p - a| * (1/p) ≤ 4/y x + b*(1/p) := by
      obtain ⟨hpr, hpk, hl⟩ := (outer_mem (Nat.succ_pos j)).1 hp
      have hp' : p ∈ primeInterval (z x) (y x) := hp
      have hm := mem_Ioc.1 (mem_filter.1 hp').1
      have hu : (p:ℝ) ≤ y x := (Nat.le_floor_iff hY.le).1 hm.2
      have hv := (v_pow_error hpr (j+1)).trans
        (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hZ ((Nat.floor_lt hZ.le).1 hm.1).le)
      have he := (abs_sub_le (sampleDensity x p) (v p^(j+1)) a).trans
        (add_le_add ((sample_bounds hpr (Nat.succ_pos j) hpk hl).2) hv)
      have htop : (2*((p:ℝ)^(j+1)/x))*(1/p) ≤ 4/y x := calc
        _ = 2*(p:ℝ)^j/x := by rw [pow_succ]; field_simp [hpr.ne_zero]
        _ ≤ 2*y x ^ j / x := by gcongr
        _ = _ := (div_eq_div_iff hx'.ne' hY.ne').2 (by rw [mul_assoc, ← pow_succ,hy]; ring)
      exact (mul_le_mul_of_nonneg_right he (by positivity)).trans (by rw [add_mul]; gcongr)
    have hsum : |row j x - a*weight (s x)| ≤ (s x).card*(4/y x) + b*weight (s x) := by
      rw [row, weight, mul_sum, ← sum_sub_distrib]
      refine (abs_sum_le_sum_abs ..).trans ?_
      have hp0 (p : ℕ) : 0 ≤ (1:ℝ)/p := by positivity
      simp_rw [← sub_mul, abs_mul, abs_of_nonneg (hp0 _)]
      have h := sum_le_sum hterm
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at h
      exact h
    have hcard : ((s x).card:ℝ) ≤ Nat.primeCounting ⌊y x⌋₊ := by
      rw [← Nat.primesLE_card_eq_primeCounting]
      exact Nat.cast_le.2 (card_le_card (interval_subset_primes (z x) (y x)))
    have hb : weight (s x) ≤ C := by
      simpa only [Nat.cast_mul,Nat.cast_ofNat] using hbound (j+1) (2*x) (Nat.succ_pos j)
    have hle := mul_le_mul_of_nonneg_right (hcard.trans hπx) (show 0 ≤ 4/y x by positivity)
    have hle' : ((s x).card:ℝ)*(4/y x) ≤ 4*(log 4+1)/log (y x) :=
      hle.trans_eq (by field_simp [hY.ne'])
    exact hsum.trans (add_le_add hle'
      (mul_le_mul_of_nonneg_left hb (by dsimp [b]; positivity)))
  simpa only [zero_add,sub_add_cancel,a] using herr.add (hmass.const_mul a)

private lemma row_bound {C : ℝ} (hC : ∀ k x : ℕ, 0<k → weight (band k (x:ℝ)) ≤ C) (j x : ℕ) :
    ‖row j x‖ ≤ 3*C*(3/4:ℝ)^(j+1) := by
  rw [norm_of_nonneg (sum_nonneg fun _ _ => by positivity)]
  have hmass : weight (outer (j+1) x) ≤ C := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hC (j+1) (2*x) (Nat.succ_pos j)
  calc row j x ≤ ∑ p ∈ outer (j+1) x, (3*(3/4:ℝ)^(j+1))*(1/p) := by
         apply sum_le_sum
         intro p hp
         obtain ⟨hpr, hu, hl⟩ := (outer_mem (Nat.succ_pos j)).1 hp
         exact mul_le_mul_of_nonneg_right (sample_bounds hpr (Nat.succ_pos j) hu hl).1
           (by positivity)
       _ ≤ _ := by
         rw [← mul_sum, mul_right_comm (3:ℝ) C]
         exact mul_le_mul_of_nonneg_left hmass (by positivity : 0 ≤ 3*(3/4:ℝ)^(j+1))

abbrev observed (x : ℕ) := ∑ n ∈ range x, Erdos377.sumInvPrimesNotDvdCentralBinom n

private lemma observed_eq (x : ℕ) : observed x = ∑ p ∈ Nat.primesLE (2*x), (sampleCount p x:ℝ)/p := by
  have hf (n : ℕ) (hn : n < x) : Erdos377.sumInvPrimesNotDvdCentralBinom n =
      ∑ p ∈ Nat.primesLE (2*x), if p≤n ∧ good p n then (1:ℝ)/p else 0 := by
    have hs : (Nat.primesLE (2*x)).filter (fun p => p≤n) = Nat.primesLE n := by
      ext p
      simp only [mem_filter, Nat.mem_primesLE]
      grind
    rw [Erdos377.sumInvPrimesNotDvdCentralBinom, ← Nat.primesLE_eq_filter_Icc_one, ← hs, sum_filter]
    exact sum_congr rfl fun p _ => by
      by_cases hp : p≤n <;> by_cases hd : p ∣ n.centralBinom <;> simp [hp, hd, good]
  rw [observed, sum_congr rfl (fun n hn => hf n (mem_range.1 hn)), sum_comm]
  apply sum_congr rfl
  intro p _
  have hs : (range (min p x)).filter (good p) ⊆ (range x).filter (good p) :=
    filter_subset_filter _ (range_mono (min_le_right p x))
  have he : (range x).filter (fun n => p≤n ∧ good p n) =
      (range x).filter (good p) \ (range (min p x)).filter (good p) := by
    ext n
    simp only [mem_filter, mem_range, Finset.mem_sdiff, lt_min_iff]
    omega
  rw [← sum_filter]
  simp only [sampleCount, Nat.count_eq_card_filter_range, he, card_sdiff_of_subset hs, sum_const, nsmul_eq_mul, mul_one_div]

private lemma fibers (x j : ℕ) :
    outer (j+1) x = (Nat.primesLE (2*x)).filter (fun p => Nat.log p (2*x)-1=j) := by
  ext p
  rw [outer_mem (Nat.succ_pos j), mem_filter, Nat.mem_primesLE]
  have hlog := Nat.log_eq_iff (b:=p) (n:=2*x) (Or.inl (Nat.succ_ne_zero j))
  constructor
  · rintro ⟨hp,h₁,h₂⟩
    have hl := hlog.2 ⟨h₁,h₂⟩
    have hpx : p ≤ p^(j+1) := by
      simpa only [pow_one] using Nat.pow_le_pow_right hp.pos (show 1 ≤ j+1 by omega)
    exact ⟨⟨hpx.trans h₁,hp⟩,by omega⟩
  · rintro ⟨⟨hpx,hp⟩,hl⟩
    have := Nat.log_pos hp.one_lt hpx
    exact ⟨hp,hlog.1 (by omega)⟩

private lemma row_sum (x : ℕ) : (∑' j : ℕ, row j x) = 1/(x:ℝ)*observed x := by
  have hm (p : ℕ) (_ : p∈Nat.primesLE (2*x)) : Nat.log p (2*x)-1 ∈ range (2*x+1) :=
    mem_range.2 (by have := Nat.log_le_self p (2*x); omega)
  rw [tsum_eq_sum (s:=range (2*x+1)) (fun j hj => ?_)]
  · simp only [row, fibers]
    rw [sum_fiberwise_of_maps_to hm, observed_eq, mul_sum]
    exact sum_congr rfl fun p _ => by unfold sampleDensity; ring
  · rw [row, fibers]
    have he : (Nat.primesLE (2*x)).filter (fun p => Nat.log p (2*x)-1=j) = ∅ :=
      filter_eq_empty_iff.2 fun p hp h => hj (h ▸ hm p hp)
    rw [he,sum_empty]

private lemma log_series : (∑' j : ℕ, (1/2:ℝ)^(j+1)*(log (j+1+1:ℕ)-log (j+1:ℕ))) =
    ∑' j : ℕ, log (j+2:ℝ)/2^(j+2) := by
  let a (n : ℕ) := log n*(1/2:ℝ)^n
  have ha : Summable a := by
    have hs := summable_pow_mul_geometric_of_norm_lt_one 1 (r:=(1/2:ℝ)) (by norm_num)
    simp only [pow_one] at hs
    apply hs.of_norm_bounded
    intro n
    cases n with
    | zero => simp [a]
    | succ n =>
      rw [norm_of_nonneg (show 0≤a (n+1) by dsimp [a]; positivity)]
      exact mul_le_mul_of_nonneg_right (log_le_self (by positivity)) (by positivity)
  have h₁ := (summable_nat_add_iff 1).2 ha
  have h₂ := (summable_nat_add_iff 2).2 ha
  have heq : (∑' j : ℕ, a (j+1)) = ∑' j : ℕ, a (j+2) := by
    rw [h₁.tsum_eq_zero_add]
    simp only [a, Nat.cast_one, log_one, zero_mul, zero_add]
  calc _ = ∑' j : ℕ, (2*a (j+2) - a (j+1)) := by
         apply tsum_congr
         intro j
         simp only [a, show j+2=(j+1)+1 by omega, pow_succ]
         ring
       _ = 2*(∑' j : ℕ, a (j+2)) - ∑' j : ℕ, a (j+1) := by
         rw [(h₂.mul_left 2).tsum_sub h₁, tsum_mul_left]
       _ = ∑' j : ℕ, a (j+2) := by rw [heq]; ring
       _ = _ := by apply tsum_congr; intro j; simp [a, div_eq_mul_inv]

private lemma observed_limit :
    Tendsto (fun x : ℕ => 1/(x:ℝ)*observed x) atTop (𝓝 (∑' j : ℕ, log (j+2:ℝ)/2^(j+2))) := by
  obtain ⟨C, _, hC⟩ := band_bound
  have hs : Summable (fun j : ℕ => 3*C*(3/4:ℝ)^(j+1)) :=
    ((summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (by norm_num) (by norm_num))).mul_left _
  have h := tendsto_tsum_of_dominated_convergence (f:=fun x j : ℕ => row j x) hs row_limit
    (Eventually.of_forall (fun x j => row_bound hC j x))
  rw [log_series] at h
  exact h.congr row_sum

end

end Proof377

open Proof377

theorem OMA.solution : type_of% @Erdos377.erdos_377.variants.limit.i := by
  intro γ hγ
  rw [hγ]
  have hrate : Tendsto (fun x : ℕ => ((x:ℝ)+1)/x) atTop (𝓝 1) := by
    simpa [add_comm] using tendsto_add_mul_div_add_mul_atTop_nhds (1:ℝ) 0 1 one_ne_zero
  have h := hrate.mul (observed_limit.comp (tendsto_add_atTop_nat 1))
  rw [one_mul] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with x hx
  have h0 : Erdos377.sumInvPrimesNotDvdCentralBinom 0 = 0 := by
    rw [Erdos377.sumInvPrimesNotDvdCentralBinom, Icc_eq_empty_of_lt Nat.zero_lt_one]
    simp
  have hobs : observed (x+1) = ∑ n ∈ Icc 1 x, Erdos377.sumInvPrimesNotDvdCentralBinom n := by
    rw [observed, Nat.range_succ_eq_Icc_zero, Icc_eq_cons_Ioc (Nat.zero_le x), sum_cons, h0, zero_add,
      ← Icc_add_one_left_eq_Ioc, zero_add]
  simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, hobs]
  field_simp [show (x:ℝ) ≠ 0 by positivity, show (x:ℝ)+1 ≠ 0 by positivity]
