-- Reduction oeis-a240568.R2 of A240568: Difference between n times the n-th prime and twice the sum of the first n primes.
-- Credit: @MBimrose
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Formalizes the proof of Mandl's conjecture as announced by J. Barkley Rosser and Lowell
-- Schoenfeld, "Sharper bounds for the Chebyshev functions theta(x) and psi(x)",
-- Mathematics of Computation 29 (1975), 243-269, DOI 10.1090/S0025-5718-1975-0457373-7
-- (p. 243 announces Mandl's inequality for n > 9); the detailed published analytic proof is
-- P. Dusart, "Autour de la fonction qui compte le nombre de nombres premiers", these,
-- Universite de Limoges, 1998, Section 1.9, Theoreme 1.14, pp. 49-51.
--
-- Route: Abel summation expresses sum_{k<=n} p_k = n p_n - integral_2^{p_n} pi(t) dt.
-- Hence Mandl's inequality 2 sum_{k<=n} p_k < n p_n follows if
--   2 integral_2^{p_n} pi(t) dt > p_n * pi(p_n).
-- The lower envelope on [599, infinity) bounds the integral via the antiderivative F below;
-- the upper envelope is used only at p_n; the finite range is the already-proved R1.H3 step.
-- The Abel-summation/antiderivative route (F = x^2/(2 log x) + 149 x^2/(200 log^2 x))
-- follows the 2026-11-28 agent note on the desk (PLAN #130072 / DEAD END #130601).
-- H1's prime-counting envelope is a weakening of explicit published bounds:
-- lower: P. Dusart (1998), Theoreme 1.10(1), pp. 36-37, pi(t) >= t/log t * (1 + 1/log t)
--   for t >= 599 (we use 0.99 t/log^2 t - t/log^3 t, which is weaker); cf. C. Axler,
--   "New bounds for the prime counting function", arXiv:1409.1780v7, Corollary 3.6, p. 7
--   (relative lower bound for x >= 468049).
-- upper: P. Dusart (1998), Theoreme 1.10(2), pi(x) <= x/log x * (1 + 1.2762/log x)
--   for x > 1.
import OMAStatements.S_oeis_a240568
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.PrimeCounting

/-!
# R2 for A240568: Abel summation from a two-sided prime-counting envelope

This scratch file formalizes a bridge from an explicit two-sided bound on the
prime-counting function `π` to Mandl's inequality `a n > 0` for `n ≥ 90000`.
The finite range `8 < n < 90000` is exposed as the hypothesis `H2`
(definitionally equal to `OMA.R_oeis_a240568_R1.H3`).
-/

namespace OMA.R_oeis_a240568_R2

open OMA.S_oeis_a240568
open MeasureTheory
open scoped Nat.Prime

/-- Real-valued prime-counting function `π(t) = # {p ≤ ⌊t⌋ : p prime}`. -/
private noncomputable def piR (t : ℝ) : ℝ := (Nat.primeCounting ⌊t⌋₊ : ℝ)

/-- A two-sided explicit prime-counting envelope on `[599, ∞)`. -/
def H1 : Prop :=
  ∀ t : ℝ, 599 ≤ t →
    t / Real.log t + (99 / 100 : ℝ) * t / (Real.log t) ^ 2
        - t / (Real.log t) ^ 3
      ≤ piR t ∧
    piR t ≤ t / Real.log t + (12762 / 10000 : ℝ) * t / (Real.log t) ^ 2

/-- Finite-range part of Mandl's inequality (`8 < n < 90000`). -/
def H2 : Prop := ∀ n : ℕ, 8 < n → n < 90000 → 0 < a n

/-- Explicit antiderivative used for the lower envelope. -/
private noncomputable def F (x : ℝ) : ℝ :=
  x ^ 2 / (2 * Real.log x) + (149 / 200 : ℝ) * x ^ 2 / (Real.log x) ^ 2

/-- Derivative of `F`. -/
private noncomputable def dF (x : ℝ) : ℝ :=
  x / Real.log x + (99 / 100 : ℝ) * x / (Real.log x) ^ 2
    - (149 / 100 : ℝ) * x / (Real.log x) ^ 3

/-- Indicator of the primes, as a real sequence. -/
private noncomputable def primeIndicator (k : ℕ) : ℝ :=
  if Nat.Prime k then 1 else 0

lemma volume_Icc_ne_top (a b : ℝ) : volume (Set.Icc a b) ≠ ⊤ := by
  rw [Real.volume_Icc]
  simp

lemma primeCounting_prime {n : ℕ} (hn : 1 ≤ n) :
    Nat.primeCounting (prime n) = n := by
  unfold prime
  rw [Nat.primeCounting_eq_primeCounting'_succ]
  change Nat.count Nat.Prime (Nat.nth Nat.Prime (n - 1) + 1) = n
  rw [Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime (n - 1)]
  omega

lemma piR_prime {n : ℕ} (hn : 1 ≤ n) : piR (prime n : ℝ) = (n : ℝ) := by
  unfold piR
  rw [Nat.floor_natCast, primeCounting_prime hn]

lemma sum_indicator_Icc (m : ℕ) :
    (∑ k ∈ Finset.Icc 0 m, primeIndicator k) = (Nat.primeCounting m : ℝ) := by
  unfold primeIndicator
  rw [← Finset.sum_filter]
  rw [← Nat.primesLE_eq_filter_Icc_zero]
  simp

lemma sum_mul_indicator_Icc (m : ℕ) :
    (∑ k ∈ Finset.Icc 0 m, (k : ℝ) * primeIndicator k) =
      ∑ p ∈ Nat.primesLE m, (p : ℝ) := by
  unfold primeIndicator
  have hrewrite : (∑ k ∈ Finset.Icc 0 m, (k : ℝ) * (if Nat.Prime k then 1 else 0)) =
      ∑ k ∈ Finset.Icc 0 m, if Nat.Prime k then (k : ℝ) else 0 := by
    apply Finset.sum_congr rfl
    intro k hk
    split_ifs <;> simp
  rw [hrewrite, ← Finset.sum_filter, ← Nat.primesLE_eq_filter_Icc_zero]

lemma primesLE_prime_eq_image_range {n : ℕ} (hn : 1 ≤ n) :
    Nat.primesLE (prime n) =
      (Finset.range n).image (fun j => Nat.nth Nat.Prime j) := by
  ext p
  rw [Nat.mem_primesLE]
  constructor
  · rintro ⟨hp_le, hp⟩
    obtain ⟨j, hj⟩ := Nat.subset_range_nth (p := Nat.Prime) hp
    refine Finset.mem_image.mpr ⟨j, ?_, hj⟩
    rw [Finset.mem_range]
    have hle : Nat.nth Nat.Prime j ≤ Nat.nth Nat.Prime (n - 1) := by
      rw [hj]
      simpa [prime] using hp_le
    have hjle : j ≤ n - 1 := (Nat.nth_le_nth Nat.infinite_setOfPred_prime).mp hle
    omega
  · rw [Finset.mem_image]
    rintro ⟨j, hj, hp⟩
    have hjlt : j < n := Finset.mem_range.mp hj
    constructor
    · rw [← hp]
      have hle : j ≤ n - 1 := by omega
      have := (Nat.nth_le_nth Nat.infinite_setOfPred_prime).mpr hle
      simpa [prime] using this
    · rw [← hp]
      exact Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime j

lemma sum_primesLE_prime {n : ℕ} (hn : 1 ≤ n) :
    (∑ p ∈ Nat.primesLE (prime n), (p : ℝ)) =
      ∑ k ∈ Finset.Icc 1 n, (prime k : ℝ) := by
  rw [primesLE_prime_eq_image_range hn]
  rw [Finset.sum_image]
  · have himage : (Finset.Icc 1 n) = (Finset.range n).image (fun j => j + 1) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_image, Finset.mem_Icc]
      constructor
      · intro hk
        exact ⟨k - 1, by omega, by omega⟩
      · rintro ⟨j, hj, rfl⟩
        omega
    rw [himage]
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro j hj
      simp [prime]
    · intro a ha b hb hab
      have ha' : a < n := Finset.mem_range.mp ha
      have hb' : b < n := Finset.mem_range.mp hb
      have hab' : a + 1 = b + 1 := hab
      omega
  · intro a ha b hb hab
    exact Nat.nth_injective Nat.infinite_setOfPred_prime hab

lemma sum_primes_eq_integral {n : ℕ} (hn : 1 ≤ n) :
    (∑ k ∈ Finset.Icc 1 n, (prime k : ℝ)) =
      (prime n : ℝ) * (n : ℝ) - ∫ t in (2 : ℝ)..(prime n : ℝ), piR t := by
  have hb2 : (2 : ℝ) ≤ (prime n : ℝ) := by
    have h := (Nat.prime_nth_prime (n - 1)).two_le
    unfold prime
    exact_mod_cast h
  have hAbel :=
    sum_mul_eq_sub_integral_mul₁ (c := primeIndicator) (f := fun t : ℝ => t)
      (by norm_num [primeIndicator]) (by norm_num [primeIndicator]) (b := (prime n : ℝ))
      (fun _ _ => differentiableAt_id)
      (by
        have h : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Icc (2 : ℝ) (prime n : ℝ)) :=
          integrableOn_const (C := (1 : ℝ)) (μ := volume) (hs := volume_Icc_ne_top _ _)
        rw [deriv_id'']
        exact h)
  have hC : (∑ k ∈ Finset.Icc 0 (prime n), primeIndicator k) = (n : ℝ) := by
    rw [sum_indicator_Icc, primeCounting_prime hn]
  have hL : (∑ k ∈ Finset.Icc 0 (prime n), (fun t : ℝ => t) k * primeIndicator k) =
      ∑ k ∈ Finset.Icc 1 n, (prime k : ℝ) := by
    rw [sum_mul_indicator_Icc, sum_primesLE_prime hn]
  have hI :
      (∫ t in Set.Ioc (2 : ℝ) (prime n : ℝ),
          deriv (fun t : ℝ => t) t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, primeIndicator k)
        = ∫ t in Set.Ioc (2 : ℝ) (prime n : ℝ), piR t := by
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    rw [deriv_id'']
    simp only [one_mul]
    unfold piR
    exact sum_indicator_Icc ⌊t⌋₊
  rw [Nat.floor_natCast] at hAbel
  rw [hL, hC, hI] at hAbel
  rwa [← intervalIntegral.integral_of_le hb2] at hAbel

-- Derivative computation for F.
lemma hasDerivAt_F {x : ℝ} (hx : 1 < x) :
    HasDerivAt F (dF x) x := by
  have hx0 : x ≠ 0 := by linarith
  have hlogpos : 0 < Real.log x := Real.log_pos hx
  have hlog : Real.log x ≠ 0 := by linarith
  have hlog_ne : (Real.log x) ^ 2 ≠ 0 := by positivity
  have hlog_deriv : HasDerivAt (fun t : ℝ => Real.log t) x⁻¹ x :=
    Real.hasDerivAt_log hx0
  have hnum1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x)
  have hden1 : HasDerivAt (fun t : ℝ => 2 * Real.log t) (2 * x⁻¹) x :=
    hlog_deriv.const_mul 2
  have hterm1 : HasDerivAt (fun t : ℝ => t ^ 2 / (2 * Real.log t))
      ((2 * x * (2 * Real.log x) - x ^ 2 * (2 * x⁻¹)) / (2 * Real.log x) ^ 2) x :=
    hnum1.div hden1 (by positivity)
  have hnum2 : HasDerivAt (fun t : ℝ => (149 / 200 : ℝ) * t ^ 2)
      ((149 / 200 : ℝ) * (2 * x)) x :=
    hnum1.const_mul (149 / 200 : ℝ)
  have hden2 : HasDerivAt (fun t : ℝ => (Real.log t) ^ 2)
      (2 * (Real.log x) ^ (2 - 1) * x⁻¹) x :=
    hlog_deriv.pow 2
  have hterm2 : HasDerivAt
      (fun t : ℝ => (149 / 200 : ℝ) * t ^ 2 / (Real.log t) ^ 2)
      (((149 / 200 : ℝ) * (2 * x) * (Real.log x) ^ 2 -
        (149 / 200 : ℝ) * x ^ 2 * (2 * (Real.log x) ^ (2 - 1) * x⁻¹)) /
          ((Real.log x) ^ 2) ^ 2) x :=
    hnum2.div hden2 hlog_ne
  have hsum : HasDerivAt
      (fun t : ℝ => t ^ 2 / (2 * Real.log t) + (149 / 200 : ℝ) * t ^ 2 / (Real.log t) ^ 2)
      ((2 * x * (2 * Real.log x) - x ^ 2 * (2 * x⁻¹)) / (2 * Real.log x) ^ 2 +
        ((149 / 200 : ℝ) * (2 * x) * (Real.log x) ^ 2 -
          (149 / 200 : ℝ) * x ^ 2 * (2 * (Real.log x) ^ (2 - 1) * x⁻¹)) /
            ((Real.log x) ^ 2) ^ 2) x :=
    hterm1.add hterm2
  have hF_eq : F = fun t : ℝ => t ^ 2 / (2 * Real.log t) +
      (149 / 200 : ℝ) * t ^ 2 / (Real.log t) ^ 2 := by
    ext t
    rfl
  rw [hF_eq]
  refine hsum.congr_deriv ?_
  unfold dF
  field_simp [hx0, hlog]
  ring

lemma deriv_F_eq {x : ℝ} (hx : 1 < x) : deriv F x = dF x :=
  (hasDerivAt_F hx).deriv

-- Numeric bounds.
lemma log_27_div_10_le_one : Real.log (27 / 10 : ℝ) ≤ 1 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h := Real.exp_one_gt_d9
  linarith

lemma log_le_of_le_pow (y : ℝ) (m : ℕ) (hy : 0 < y) (h : y ≤ (27 / 10 : ℝ) ^ m) : Real.log y ≤ m := by
  have hpow : (0 : ℝ) < (27 / 10) ^ m := by positivity
  calc
    Real.log y ≤ Real.log ((27 / 10 : ℝ) ^ m) := Real.log_le_log hy h
    _ = (m : ℝ) * Real.log (27 / 10) := by rw [Real.log_pow]
    _ ≤ (m : ℝ) * 1 := by
      exact mul_le_mul_of_nonneg_left log_27_div_10_le_one (Nat.cast_nonneg m)
    _ = (m : ℝ) := by simp

lemma one_le_log_599 : (1 : ℝ) ≤ Real.log 599 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have h := Real.exp_one_lt_d9
  norm_num at h ⊢
  linarith

lemma F_599_le : F 599 ≤ 446708 := by
  have hlog := one_le_log_599
  have hlogpos : 0 < Real.log 599 := by linarith
  unfold F
  have h1 : (599 : ℝ) ^ 2 / (2 * Real.log 599) ≤ (599 : ℝ) ^ 2 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have h2 : (149 / 200 : ℝ) * (599 : ℝ) ^ 2 / (Real.log 599) ^ 2 ≤
      (149 / 200 : ℝ) * (599 : ℝ) ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have hsq : 1 ≤ (Real.log 599) ^ 2 := by nlinarith
    nlinarith
  linarith

lemma log_le_x_div_3000 {x : ℝ} (hx : 90001 ≤ x) :
    Real.log x ≤ x / 3000 := by
  have hxpos : 0 < x := by linarith
  have h90001pos : (0 : ℝ) < 90001 := by norm_num
  have hlog90001 : Real.log 90001 ≤ 12 := by
    exact log_le_of_le_pow 90001 12 (by norm_num) (by norm_num)
  have hlogdiv := Real.log_le_sub_one_of_pos (x := x / 90001) (by positivity)
  rw [Real.log_div hxpos.ne' h90001pos.ne'] at hlogdiv
  have hmain : Real.log x ≤ 12 + x / 90001 - 1 := by linarith
  have hcompare : 12 + x / 90001 - 1 ≤ x / 3000 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 3000)]
    field_simp [h90001pos.ne']
    nlinarith
  linarith

lemma continuousOn_dF {s : Set ℝ} (hs : ∀ t ∈ s, 1 < t) : ContinuousOn dF s := by
  have hid : ContinuousOn (fun t : ℝ => t) s := continuousOn_id
  have hne : ∀ t ∈ s, t ≠ 0 := by
    intro t ht
    have ht1 : 1 < t := hs t ht
    linarith
  have hlog : ContinuousOn (fun t : ℝ => Real.log t) s := hid.log hne
  have hne_log : ∀ t ∈ s, Real.log t ≠ 0 := by
    intro t ht
    exact (Real.log_pos (hs t ht)).ne'
  have hlog2 : ContinuousOn (fun t : ℝ => (Real.log t) ^ 2) s := hlog.pow 2
  have hlog3 : ContinuousOn (fun t : ℝ => (Real.log t) ^ 3) s := hlog.pow 3
  have hne_log2 : ∀ t ∈ s, (Real.log t) ^ 2 ≠ 0 := by
    intro t ht
    have := hne_log t ht
    positivity
  have hne_log3 : ∀ t ∈ s, (Real.log t) ^ 3 ≠ 0 := by
    intro t ht
    have := hne_log t ht
    positivity
  unfold dF
  have h1 : ContinuousOn (fun t : ℝ => t / Real.log t) s := hid.div hlog hne_log
  have h2 : ContinuousOn (fun t : ℝ => (99 / 100 : ℝ) * t / (Real.log t) ^ 2) s :=
    (hid.const_mul (99 / 100 : ℝ)).div hlog2 hne_log2
  have h3 : ContinuousOn (fun t : ℝ => (149 / 100 : ℝ) * t / (Real.log t) ^ 3) s :=
    (hid.const_mul (149 / 100 : ℝ)).div hlog3 hne_log3
  exact (h1.add h2).sub h3

lemma lower_deriv_le_piR (henv : H1) {t : ℝ} (ht : 599 ≤ t) :
    dF t ≤ piR t := by
  have ht1 : 1 < t := by linarith
  have hlogpos : 0 < Real.log t := Real.log_pos ht1
  have hlow := (henv t ht).1
  set r : ℝ := t / (Real.log t) ^ 3 with hr
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  have hlow' : t / Real.log t + (99 / 100 : ℝ) * t / (Real.log t) ^ 2 - r ≤ piR t := by
    rw [hr]
    exact hlow
  have hdF_eq : dF t = t / Real.log t + (99 / 100 : ℝ) * t / (Real.log t) ^ 2
      - (149 / 100 : ℝ) * r := by
    unfold dF
    rw [hr]
    ring
  rw [hdF_eq]
  nlinarith

lemma integral_dF_le_integral_piR (henv : H1) {x : ℝ} (hx : 599 ≤ x) :
    (∫ t in (599 : ℝ)..x, dF t) ≤ ∫ t in (599 : ℝ)..x, piR t := by
  have h599x : (599 : ℝ) ≤ x := hx
  have hcont_dF : ContinuousOn (fun t : ℝ => dF t) (Set.Icc (599 : ℝ) x) :=
    continuousOn_dF (by intro t ht; linarith [ht.1])
  have hint_dF : IntervalIntegrable dF volume 599 x :=
    hcont_dF.intervalIntegrable_of_Icc h599x
  have hint_piR : IntervalIntegrable piR volume 599 x := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le h599x]
    have hbase : IntegrableOn
        (fun t : ℝ => (1 : ℝ) * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, primeIndicator k)
        (Set.Icc (599 : ℝ) x) :=
      integrableOn_mul_sum_Icc (c := primeIndicator) (a := (599 : ℝ)) (b := x)
        (m := 0) (by norm_num) (g := fun _ : ℝ => (1 : ℝ))
        (integrableOn_const (C := (1 : ℝ)) (μ := volume) (hs := volume_Icc_ne_top _ _))
    have hfun : (fun t : ℝ => (1 : ℝ) * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, primeIndicator k) = piR := by
      ext t
      simp only [one_mul]
      unfold piR
      exact sum_indicator_Icc ⌊t⌋₊
    rw [hfun] at hbase
    exact hbase
  apply intervalIntegral.integral_mono_on h599x hint_dF hint_piR
  intro t ht
  exact lower_deriv_le_piR henv ht.1

lemma integral_dF_eq {x : ℝ} (hx : 599 ≤ x) :
    (∫ t in (599 : ℝ)..x, dF t) = F x - F 599 := by
  have h599x : (599 : ℝ) ≤ x := hx
  have hderiv : ∀ t ∈ Set.uIcc (599 : ℝ) x, HasDerivAt F (dF t) t := by
    intro t ht
    have ht1 : (1 : ℝ) < t := by
      rw [Set.uIcc_of_le h599x] at ht
      linarith [ht.1]
    exact hasDerivAt_F ht1
  have hcont_dF : ContinuousOn dF (Set.uIcc (599 : ℝ) x) := by
    rw [Set.uIcc_of_le h599x]
    exact continuousOn_dF (by intro t ht; linarith [ht.1])
  have hint : IntervalIntegrable dF volume 599 x :=
    hcont_dF.intervalIntegrable
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

lemma large_case (henv : H1) {n : ℕ} (hn : 90000 ≤ n) :
    0 < a n := by
  have hn1 : 1 ≤ n := by omega
  have hb2 : (2 : ℝ) ≤ (prime n : ℝ) := by
    have h := (Nat.prime_nth_prime (n - 1)).two_le
    unfold prime
    exact_mod_cast h
  have hx599 : (599 : ℝ) ≤ (prime n : ℝ) := by
    have h := Nat.add_two_le_nth_prime (n - 1)
    have h' : 90001 ≤ prime n := by
      unfold prime
      omega
    exact_mod_cast (by linarith : 599 ≤ prime n)
  let x : ℝ := (prime n : ℝ)
  have hx90001 : (90001 : ℝ) ≤ x := by
    have h := Nat.add_two_le_nth_prime (n - 1)
    have h' : 90001 ≤ prime n := by
      unfold prime
      omega
    change (90001 : ℝ) ≤ (prime n : ℝ)
    exact_mod_cast h'
  have hx599' : (599 : ℝ) ≤ x := by
    have : (599 : ℝ) ≤ 90001 := by norm_num
    linarith
  -- Abel identity
  have hsum := sum_primes_eq_integral hn1
  -- Lower bound on integral of π from 599 to x
  have hIntLower : F x - F 599 ≤ ∫ t in (599 : ℝ)..x, piR t := by
    rw [← integral_dF_eq hx599']
    exact integral_dF_le_integral_piR henv hx599'
  -- Insertivity and split of integral 2..x
  have hsplit : (∫ t in (2 : ℝ)..x, piR t) =
      (∫ t in (2 : ℝ)..599, piR t) + ∫ t in (599 : ℝ)..x, piR t := by
    have hint2_599 : IntervalIntegrable piR volume (2 : ℝ) 599 := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)]
      have hbase : IntegrableOn
          (fun t : ℝ => (1 : ℝ) * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, primeIndicator k)
          (Set.Icc (2 : ℝ) 599) :=
        integrableOn_mul_sum_Icc (c := primeIndicator) (a := (2 : ℝ)) (b := 599)
          (m := 0) (by norm_num) (g := fun _ : ℝ => (1 : ℝ))
          (integrableOn_const (C := (1 : ℝ)) (μ := volume) (hs := volume_Icc_ne_top _ _))
      have hfun : (fun t : ℝ => (1 : ℝ) * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, primeIndicator k) = piR := by
        ext t
        simp only [one_mul]
        unfold piR
        exact sum_indicator_Icc ⌊t⌋₊
      rw [hfun] at hbase
      exact hbase
    have hint599_x : IntervalIntegrable piR volume (599 : ℝ) x := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hx599']
      have hbase : IntegrableOn
          (fun t : ℝ => (1 : ℝ) * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, primeIndicator k)
          (Set.Icc (599 : ℝ) x) :=
        integrableOn_mul_sum_Icc (c := primeIndicator) (a := (599 : ℝ)) (b := x)
          (m := 0) (by norm_num) (g := fun _ : ℝ => (1 : ℝ))
          (integrableOn_const (C := (1 : ℝ)) (μ := volume) (hs := volume_Icc_ne_top _ _))
      have hfun : (fun t : ℝ => (1 : ℝ) * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, primeIndicator k) = piR := by
        ext t
        simp only [one_mul]
        unfold piR
        exact sum_indicator_Icc ⌊t⌋₊
      rw [hfun] at hbase
      exact hbase
    exact (intervalIntegral.integral_add_adjacent_intervals hint2_599 hint599_x).symm
  -- Nonnegativity of the integral on 2..599
  have hint_low_nonneg : 0 ≤ ∫ t in (2 : ℝ)..599, piR t := by
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro t ht
    unfold piR
    exact_mod_cast Nat.zero_le _
  -- Upper bound π(x) ≤ x/log x + 1.2762 x/log²x
  have hUpperPi : piR x ≤ x / Real.log x + (12762 / 10000 : ℝ) * x / (Real.log x) ^ 2 :=
    (henv x hx599').2
  have hlogpos : 0 < Real.log x := Real.log_pos (by linarith)
  -- Numeric lower bound on x^2 / (log x)^2
  have hlogx : Real.log x ≤ x / 3000 := log_le_x_div_3000 hx90001
  have hlogxpos : 0 < Real.log x := hlogpos
  have hsq_lower : (9000000 : ℝ) ≤ x ^ 2 / (Real.log x) ^ 2 := by
    have hlog_sq_le : (Real.log x) ^ 2 ≤ (x / 3000) ^ 2 := by
      exact sq_le_sq' (by linarith [hlogxpos, hlogx]) hlogx
    have hxpos : 0 < x := by linarith
    have hdenpos : 0 < (Real.log x) ^ 2 := by positivity
    have hratio : x ^ 2 / (x / 3000) ^ 2 ≤ x ^ 2 / (Real.log x) ^ 2 := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity) hlog_sq_le
    have hcalc : x ^ 2 / (x / 3000) ^ 2 = (3000 : ℝ) ^ 2 := by
      field_simp [hxpos.ne']
    rw [hcalc] at hratio
    norm_num at hratio ⊢
    linarith
  -- Key estimate: 2(F x - F 599) > x * π(x)
  have hF_lower : F x - F 599 ≤ ∫ t in (599 : ℝ)..x, piR t := hIntLower
  have hpi_le_n : piR x = (n : ℝ) := by
    unfold x
    exact piR_prime hn1
  have hKey : x * (n : ℝ) < 2 * (F x - F 599) := by
    have hFdef : 2 * (F x - F 599) -
        x * (x / Real.log x + (12762 / 10000 : ℝ) * x / (Real.log x) ^ 2) =
        (1069 / 5000 : ℝ) * (x ^ 2 / (Real.log x) ^ 2) - 2 * F 599 := by
      unfold F
      field_simp [hlogpos.ne']
      ring
    have hcoeff : (1069 / 5000 : ℝ) * (9000000 : ℝ) = 1924200 := by norm_num
    have hF599 := F_599_le
    have hposU : 0 < 2 * (F x - F 599) -
        x * (x / Real.log x + (12762 / 10000 : ℝ) * x / (Real.log x) ^ 2) := by
      rw [hFdef]
      have hmul : (1069 / 5000 : ℝ) * (9000000 : ℝ) ≤
          (1069 / 5000 : ℝ) * (x ^ 2 / (Real.log x) ^ 2) :=
        mul_le_mul_of_nonneg_left hsq_lower (by norm_num)
      rw [hcoeff] at hmul
      linarith
    have hxpos : 0 < x := by linarith
    have hxpi : x * piR x ≤ x * (x / Real.log x +
        (12762 / 10000 : ℝ) * x / (Real.log x) ^ 2) :=
      mul_le_mul_of_nonneg_left hUpperPi (le_of_lt hxpos)
    have hpi_eq : x * piR x = x * (n : ℝ) := by rw [hpi_le_n]
    linarith
  -- Integrate
  have hInequality : x * (n : ℝ) < 2 * ∫ t in (2 : ℝ)..x, piR t := by
    have hsplit' := hsplit
    have hInt2 := hIntLower
    have hF_lower' := hF_lower
    have hnonneg := hint_low_nonneg
    -- 2∫_2^x = 2∫_2^599 + 2∫_599^x ≥ 2(Fx-F599)
    nlinarith
  -- Finish Mandl from Abel identity
  have hAbel := hsum
  have hxdef : x = (prime n : ℝ) := rfl
  have hcast : (a n : ℝ) = (prime n : ℝ) * (n : ℝ) -
      2 * ∑ k ∈ Finset.Icc 1 n, (prime k : ℝ) := by
    unfold a
    push_cast
    ring
  have hReal : 0 < (a n : ℝ) := by
    rw [hcast, hAbel]
    have hI := hInequality
    rw [hxdef] at hI
    nlinarith
  exact_mod_cast hReal

/-- Main R2 reduction: the two-sided prime-counting envelope and the finite range
imply Mandl's inequality for all `n > 8`. -/
lemma main_aux (henv : H1) (hsmall : H2) :
    ∀ n : ℕ, 8 < n → 0 < a n := by
  intro n h8
  by_cases hlt : n < 90000
  · exact hsmall n h8 hlt
  · exact large_case henv (by omega)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a240568.main := by
  intro h1 h2
  exact main_aux h1 h2

end OMA.R_oeis_a240568_R2
