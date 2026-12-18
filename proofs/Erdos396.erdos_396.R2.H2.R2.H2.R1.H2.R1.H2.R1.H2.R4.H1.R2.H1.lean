import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R4_H1_R2
import Mathlib

/-!
A lower bound for the independent reference sieve in the merged reduction
Erdos396.erdos_396.R2.H2.R2.H2.R1.H2.R1.H2.R1.H2.R4.H1.R2.

Apache-2.0 sources from main:
* proofs/Erdos396.erdos_396.R1.H2.R1.H2.R3.H2.R1.H2.R1.H1.R1.H1.lean,
  MathResearch, Jared Whalen (CodeWhale44), and the PrimeNumberTheoremAnd
  contributors (Mertens.lean, revision 55270df807213fc3584523d09e0311d7dc073ff5).
  The prime rectangles, cofactor characters, and torus equidistribution are reused here.
* proofs/Erdos396.erdos_396.R1.H2.R1.H2.R2.H2.R2.H2.lean, PairedSmallPrimes.
  The digit-box and reciprocal-prime estimates are applied to the exact carry predicate.

Two primes in disjoint exponent intervals, each exhibiting a carry, leave a cofactor
whose thirty-second power is small. The dyadic digit estimate removes the remaining
exceptional sites. For the moment tail, a finite Euler product bounds the generating
function of large prime divisors. Cauchy-Schwarz sums the cost of increasing the cutoff.
The independent reference then factors both the clean mass and the exponential moment.
-/

section
namespace Real

open Filter Asymptotics

theorem inv_log_eq_o_one : (fun x ↦ 1 / log x) =o[atTop] (fun _ ↦ (1:ℝ)) := by
    rw [isLittleO_one_iff]
    convert tendsto_log_atTop.inv_tendsto_atTop using 1
    ext; simp

end Real

namespace Mertens

open Real Finset Filter Asymptotics Topology
open ArithmeticFunction hiding log

lemma sum_Ioc_one_eq_sum_Ioc_zero {f : ℕ → ℝ} {x : ℕ} (hx : 1 ≤ x) (hf : f 1 = 0) :
    ∑ n ∈ Ioc 1 x, f n = ∑ n ∈ Ioc 0 x, f n := by
  rw [(by rfl : Ioc 0 x = Icc 1 x), ← add_sum_Ioc_eq_sum_Icc hx]
  simpa

theorem sum_log_le {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log n ≤ x * log x := by
  calc
  _ ≤ ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log x := by
    refine sum_le_sum fun n hn ↦ ?_
    simp only [mem_Ioc] at hn
    exact log_le_log (by exact_mod_cast hn.1) (Nat.le_floor_iff (by linarith)|>.mp hn.2)
  _ = ⌊x⌋₊ * log x := by simp
  _ ≤ _ := by
    gcongr
    · exact log_nonneg hx
    · exact Nat.floor_le (by linarith)

lemma integral_log_le {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, log t ≤ log b * (b - a) := by
  apply le_of_abs_le
  have : ∀ t ∈ Set.uIoc a b, ‖log t‖ ≤ log b := by
    intro t ht
    rw [Set.uIoc_of_le hab, Set.mem_Ioc] at ht
    rw [norm_of_nonneg <| log_nonneg (by linarith)]
    gcongr <;> linarith
  grw [← norm_eq_abs, intervalIntegral.norm_integral_le_of_norm_le_const this,
    abs_of_nonneg (by linarith)]

theorem sum_log_ge {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log n ≥ x * log x - 2 * x := by
  have one_le_floor : 1 ≤ ⌊x⌋₊ := by simpa
  calc
  _ = ∑ n ∈ Icc 1 ⌊ x ⌋₊, log n := by rfl
  _ = ∑ n ∈ Ico (1 + 1) (⌊ x ⌋₊ + 1), log n := by
    rw [← add_sum_Ioc_eq_sum_Icc one_le_floor]
    simp
    rfl
  _ = ∑ n ∈ Ico 1 ⌊ x ⌋₊, log ((n + 1 : ℕ)) := by
    rw [← Finset.sum_Ico_add']
  _ ≥ ∫ t in 1..⌊x⌋₊, log t := by
    convert MonotoneOn.integral_le_sum_Ico one_le_floor ?_|>.ge
    · norm_cast
    · exact StrictMonoOn.monotoneOn (strictMonoOn_log.mono fun y hy ↦ (by simp_all; linarith))
  _ = (∫ t in 1..x, log t) - ∫ t in ⌊x⌋₊..x, log t := by
    nth_rw 3 [intervalIntegral.integral_symm]
    rw [sub_neg_eq_add, intervalIntegral.integral_add_adjacent_intervals] <;> exact intervalIntegral.intervalIntegrable_log'
  _ ≥ (∫ t in 1..x, log t) - log x := by
    gcongr
    grw [integral_log_le (by simpa) (Nat.floor_le (by linarith))]
    nth_rw 2 [← mul_one (log x)]
    gcongr
    · exact log_nonneg hx
    · linarith [Nat.lt_floor_add_one x]
  _ ≥ x * log x - x - log x := by simp only [integral_log, log_one, mul_zero, sub_zero, ge_iff_le,
    tsub_le_iff_right, sub_add_cancel, le_add_iff_nonneg_right, zero_le_one]
  _ ≥ _ := by linarith [log_le_self (by linarith : 0 ≤ x)]

theorem sum_log_eq_sum_mangoldt {x : ℝ} :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, log n = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * ⌊x / d⌋₊ := by
  have : ∀ n : ℕ, log n = (Λ * zeta) n := by simp [vonMangoldt_mul_zeta]
  simp_rw [this, sum_Ioc_mul_zeta_eq_sum, ← Nat.floor_div_natCast]

noncomputable abbrev E₁Λ (x : ℝ) : ℝ := ∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d - log x

theorem E₁Λ.ge {x : ℝ} (hx : 1 ≤ x) :
    E₁Λ x  ≥ -2 := by
  unfold E₁Λ
  suffices x * ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d  ≥ x * (log x - 2) by
    linarith [le_of_mul_le_mul_left this (by linarith)]
  calc
  _ = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (x / d) := by
    rw [Finset.mul_sum]
    ring_nf
  _ ≥ ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * ⌊x / d⌋₊ := by
    gcongr
    exact Nat.floor_le <| div_nonneg (by linarith) (by linarith)
  _ ≥ x * log x - 2 * x :=
    sum_log_eq_sum_mangoldt ▸ sum_log_ge hx
  _ = _ := by ring

theorem E₁Λ.le {x : ℝ} (hx : 1 ≤ x) :
    E₁Λ x ≤ log 4 + 4 := by
  unfold E₁Λ
  suffices x * ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d ≤ x * (log x + log 4 + 4) by
    linarith [le_of_mul_le_mul_left this (by linarith)]
  calc
  _ = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (x / d) := by
    rw [Finset.mul_sum]
    ring_nf
  _ ≤ ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (⌊x / d⌋₊ + 1) := by
    gcongr
    exact Nat.lt_floor_add_one _|>.le
  _ = (∑ d ∈ Ioc 0 ⌊x⌋₊, log d) + ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d := by
    simp_rw [mul_add, mul_one]
    rw [Finset.sum_add_distrib, sum_log_eq_sum_mangoldt]
  _ ≤ x * log x + (log 4 + 4) * x := by
    gcongr
    · exact sum_log_le hx
    · exact Chebyshev.psi_le_const_mul_self (by linarith)
  _ = _ := by ring

noncomputable abbrev E₁p (x : ℝ) : ℝ := ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p - log x

theorem sum_log_prime_div_eq (x : ℝ) : ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p = log x + E₁p x := by
    grind

theorem E₁p.le_E₁Λ (x : ℝ) :
    E₁p x ≤ E₁Λ x := by
    unfold E₁p E₁Λ; rw [sum_filter]
    gcongr with p _
    split_ifs with hp
    · simp [vonMangoldt_apply_prime hp]
    have : 0 ≤ Λ p := vonMangoldt_nonneg
    positivity

theorem E₁p.le {x : ℝ} (hx : 1 ≤ x) :
    E₁p x ≤ log 4 + 4 := by
    linarith [E₁Λ.le hx, E₁p.le_E₁Λ x]

noncomputable abbrev E₁ : ℝ := ∑' p : ℕ, if p.Prime then (log p) / (p*(p-1)) else 0

lemma E₁.summand_nonneg (p : ℕ) : 0 ≤ if p.Prime then (log p) / (p*(p-1)) else 0 := by
  split_ifs with h
  · refine div_nonneg (log_natCast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) ?_)
    suffices 1 ≤ (p : ℝ) by linarith
    exact_mod_cast h.one_le
  · rfl

theorem E₁.summable : Summable (fun p : ℕ ↦ if p.Prime then (log p) / (p*(p-1)) else 0) := by
  refine (Real.summable_one_div_nat_rpow.mpr (by norm_num: 1 < (3 : ℝ) / 2)|>.const_div
    4).of_nonneg_of_le E₁.summand_nonneg fun n ↦ ?_
  split_ifs with h
  · grw [Real.log_le_rpow_div (Nat.cast_nonneg _) (by norm_num : 0 < (1 : ℝ) / 2)]
    · have denom : (n : ℝ) * ((n : ℝ) - 1) ≥ n ^ 2/ 2 := by
        rw [sq, mul_div_assoc]
        gcongr
        suffices (n : ℝ) ≥ 2 by linarith
        exact_mod_cast h.two_le
      grw [denom]
      · apply le_of_eq
        rw [← Real.rpow_natCast]
        field_simp
        rw [mul_div_assoc, ← Real.rpow_sub (mod_cast h.pos)]
        norm_num
        rw [Real.rpow_neg (Nat.cast_nonneg _)]
        field
      · exact div_pos (pow_pos (mod_cast h.pos) _) (by norm_num)
    · apply mul_nonneg (Nat.cast_nonneg _)
      suffices 1 ≤ (n : ℝ) by linarith
      exact_mod_cast h.one_le
  · positivity

theorem E₁.nonneg : E₁ ≥ 0 :=
  tsum_nonneg E₁.summand_nonneg

theorem E₁Λ.le_E₁p_add_E₁ {x : ℝ} (hx : 1 ≤ x) :
    E₁Λ x ≤ E₁p x + E₁ := by
  unfold E₁Λ E₁p
  suffices ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d ≤ ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / p + E₁ by linarith
  simp_rw [vonMangoldt_apply, ite_div, zero_div, ← sum_filter, Chebyshev.sum_PrimePow_eq_sum_sum _ (by linarith)]
  calc
  _ = ∑ k ∈ Icc 1 ⌊log x / log 2⌋₊, ∑ p ∈ Ioc 0 ⌊x ^ (1 / (k : ℝ))⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    refine sum_congr rfl fun k hk ↦ sum_congr rfl fun p hp ↦ ?_
    rw [Nat.Prime.pow_minFac (by simp_all) (by simp_all; linarith)]
  _ ≤ ∑ k ∈ Icc 1 ⌊log x / log 2⌋₊, ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    gcongr with k hk
    apply rpow_le_self_of_one_le hx
    simp only [mem_Icc] at hk
    exact div_le_one₀ (by norm_cast; linarith)|>.mpr (mod_cast hk.1)
  _ ≤ ∑ k ∈ Icc 1 (max 1 ⌊log x / log 2⌋₊), ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    apply sum_le_sum_of_subset_of_nonneg
    · gcongr
      exact le_max_right ..
    · exact fun _ _ _ ↦ sum_nonneg fun _ _ ↦ (by positivity)
  _ = ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, (log p / p) + ∑ k ∈ Ioc 1 (max 1 ⌊log x / log 2⌋₊), ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    rw [← add_sum_Ioc_eq_sum_Icc (le_max_left ..)]
    simp
  _ ≤ _ := by
    gcongr
    rw [sum_comm]
    conv => lhs; arg 2; ext p; arg 2; ext k; rw [← mul_one_div, Nat.cast_pow, ← one_div_pow]
    simp_rw [← mul_sum]
    calc
    _ ≤ ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p * (p - 1)) := by
      gcongr with p hp
      simp only [mem_filter, mem_Ioc] at hp
      conv => rhs; rw [← mul_one_div]
      gcongr
      rw [(by rfl : Ioc 1 (max 1 ⌊log x / log 2⌋₊) = Ico 2 (max 1 ⌊log x / log 2⌋₊  + 1))]
      grw [geom_sum_Ico_le_of_lt_one (by simp)]
      · apply le_of_eq
        have : (p : ℝ) ≠ 0 := by exact_mod_cast hp.1.1.ne.symm
        field
      · simpa using inv_lt_one_of_one_lt₀ (mod_cast hp.2.one_lt)
    _ ≤ _ := by
      rw [sum_filter]
      exact E₁.summable.sum_le_tsum _ fun p hp ↦ E₁.summand_nonneg p

theorem E₁p.ge {x : ℝ} (hx : 1 ≤ x) :
    E₁p x ≥ -2 - E₁ := by
    linarith [E₁Λ.le_E₁p_add_E₁ hx, E₁Λ.ge hx]

theorem E₁p.bounded : ∃ C > 0, ∀ x ≥ 1, |E₁p x| ≤ C := by
  have logPos : (0:ℝ) < log 4 := log_pos (by norm_num)
  refine ⟨log 4 + 4 + E₁, by linarith [E₁.nonneg], fun x hx ↦ abs_le.mpr ⟨?_,?_⟩⟩
  · linarith [E₁p.ge hx]
  · linarith [E₁p.le hx, E₁.nonneg]

lemma sum_Ioc_one_eq_sum_Icc_zero {f : ℕ → ℝ} {x : ℕ} (hx : 1 ≤ x) (hf1 : f 1 = 0) (hf0 : f 0 = 0) :
    ∑ n ∈ Ioc 1 x, f n = ∑ n ∈ Icc 0 x, f n := by
  rw [sum_Ioc_one_eq_sum_Ioc_zero hx hf1, ← add_sum_Ioc_eq_sum_Icc (by linarith)]
  simpa

private theorem sum_div_log_eq {x : ℝ} (hx : 2 ≤ x) (f : ℕ → ℝ) :
    ∑ n ∈ Ioc 1 ⌊ x ⌋₊, f n / log n =
      (∑ n ∈ Ioc 1 ⌊ x ⌋₊, f n) / log x + ∫ t in 2..x, (∑ n ∈ Ioc 1 ⌊ t ⌋₊, f n) / (t * log t^2) := by
  let g : ℕ → ℝ := (fun n ↦ if n < 2 then 0 else f n)
  trans ∑ n ∈ Icc 0 ⌊ x ⌋₊, (log n)⁻¹ * g n
  · rw [← sum_Ioc_one_eq_sum_Icc_zero (Nat.le_floor (by grind)) (by simp) (by simp)]
    refine sum_congr rfl fun n hn ↦ ?_
    have : ¬(n ≤ 1) := by simp_all
    simp [g, this]
    field
  rw [sum_mul_eq_sub_integral_mul₁ g (f := (fun n ↦ (log n)⁻¹)) (by simp [g]) (by simp [g])]
  · rw [intervalIntegral.integral_of_le hx, mul_comm, ← div_eq_mul_inv, ← sub_neg_eq_add]
    simp_rw [deriv_inv_log]
    congr 1
    · rw [← sum_Ioc_one_eq_sum_Icc_zero (Nat.le_floor (by grind)) (by simp [g]) (by simp [g])]
      congr 1
      refine sum_congr rfl fun n hn ↦ ?_
      simp only [mem_Ioc] at hn
      have : ¬(n ≤ 1) := by linarith
      simp [g, this]
    · rw [← MeasureTheory.integral_neg]
      refine  MeasureTheory.setIntegral_congr_fun (by measurability) fun t ht ↦ ?_
      simp only [Set.mem_Ioc] at ht
      rw [← sum_Ioc_one_eq_sum_Icc_zero (Nat.le_floor (by grind)) (by simp [g]) (by simp [g])]
      field_simp
      congr 2
      refine sum_congr rfl fun n hn ↦ ?_
      simp only [mem_Ioc] at hn
      have : ¬(n ≤ 1) := by linarith
      simp [g, this]
  · intro t ht
    simp only [Set.mem_Icc] at ht
    have : log t ≠ 0 := by simp; grind
    fun_prop (disch := grind)
  · refine ContinuousOn.integrableOn_Icc fun t ht ↦ ContinuousAt.continuousWithinAt ?_
    simp only [Set.mem_Icc] at ht
    conv => arg 1; ext x; rw [deriv_inv_log]
    have : log t ^2 ≠ 0 := by simp; grind
    fun_prop (disch := grind)

private theorem integrable_const_div_mul_log_sq {x : ℝ} (c : ℝ) (hx : 2 ≤ x) :
    MeasureTheory.IntegrableOn (fun x ↦ c / (x * log x ^ 2)) (Set.Ioi x) MeasureTheory.volume := by
  conv => arg 1; ext t; rw [← mul_one_div]
  apply MeasureTheory.Integrable.const_mul
  refine MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' ?_ ?_ tendsto_log_atTop.inv_tendsto_atTop.neg
  · intro t ht
    simp only [Set.mem_Ici] at ht
    have : log t ≠ 0 := by simp; grind
    have : DifferentiableAt ℝ (fun t ↦ -(log t)⁻¹) t := by
      fun_prop (disch := grind)
    convert! this.hasDerivAt using 1
    simp [deriv_inv_log]
    field
  · intro t ht
    simp only [Set.mem_Ioi] at ht
    exact one_div_nonneg.mpr <| mul_nonneg (by linarith) (sq_nonneg _)

private theorem integrable_E₁p_div_mul_log_sq {x : ℝ} (hx : 2 ≤ x) :
    MeasureTheory.IntegrableOn (fun x ↦ E₁p x / (x * log x ^ 2)) (Set.Ioi x) MeasureTheory.volume := by
  obtain ⟨c, hc1, hc2⟩ := E₁p.bounded
  apply MeasureTheory.Integrable.mono (integrable_const_div_mul_log_sq c hx)
  · have hm : Measurable (fun n : ℕ => ∑ p ∈ Ioc 0 n with p.Prime, log p / p) := measurable_from_top
    have hf : Measurable E₁p := (hm.comp Nat.measurable_floor).sub Real.measurable_log
    exact Measurable.aestronglyMeasurable (by fun_prop)
  · filter_upwards [MeasureTheory.ae_restrict_mem (by measurability)] with t ht
    simp only [Set.mem_Ioi] at ht
    simp only [norm_div, norm_eq_abs, norm_mul, norm_pow, sq_abs, abs_of_pos hc1]
    gcongr
    exact hc2 t (by linarith)

lemma deriv_log_log {x : ℝ} (hx : 1 < x) :
    deriv (fun t ↦ log (log t)) x = 1 / (x * log x) := by
  rw [deriv.log (differentiableAt_log (by linarith)) (by simp; grind), deriv_log]
  field

lemma integral_one_div_mul_log {x : ℝ} (hx : 2 ≤ x) :
    ∫ t in 2..x, 1 / (t * log t) = log (log x) - log (log 2) := by
  rw [← intervalIntegral.integral_deriv_eq_sub (f := fun t ↦ log (log t))]
  · refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [deriv_log_log]
    rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
    linarith
  · intro t ht
    rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
    have : log t ≠ 0 := by simp; grind
    fun_prop (disch := grind)
  · refine ContinuousOn.intervalIntegrable ?_
    apply ContinuousOn.congr (f := (fun t ↦ 1 / (t * log t)))
    · refine fun t ht ↦ ContinuousAt.continuousWithinAt ?_
      rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
      have : log t ≠ 0 := by simp; grind
      fun_prop (disch := grind)
    · intro t ht
      rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
      exact deriv_log_log (by linarith)

lemma intervalIntegrable_one_div_mul_log {x : ℝ} (hx : 2 ≤ x) :
    IntervalIntegrable (fun t ↦ 1 / (t * log t)) MeasureTheory.volume 2 x := by
  refine ContinuousOn.intervalIntegrable fun t ht ↦ ContinuousAt.continuousWithinAt ?_
  rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
  have : log t ≠ 0 := by simp; grind
  fun_prop (disch := grind)

private theorem integ_div_mul_log_sq {x : ℝ} (c : ℝ) (hx : 2 ≤ x) :
    ∫ t in Set.Ioi x, c / (t * log t^2) = c / log x := by
    convert! MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' (m := 0) (f := fun x ↦ - c / log x) ?_
      (integrable_const_div_mul_log_sq c hx) ?_ using 1
    · grind
    · intro t ht; simp at ht
      convert! HasDerivAt.fun_div (hasDerivAt_const _ (-c)) (hasDerivAt_log (by linarith)) ?_ using 1
      · grind
      simp; grind
    convert! tendsto_log_atTop.inv_tendsto_atTop.const_mul (-c) using 1
    simp

noncomputable def M : ℝ := (∫ t in Set.Ioi 2, E₁p t / (t * log t^2)) + 1 - log (log 2)

noncomputable abbrev E₂p (x : ℝ) : ℝ := ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (1:ℝ) / p - log (log x) - M

theorem sum_prime_div_eq (x : ℝ) : ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (1:ℝ) / p = log (log x) + M + E₂p x := by
    ring

theorem E₂p.eq {x : ℝ} (hx : 2 ≤ x) :
    E₂p x = E₁p x / log x - ∫ t in Set.Ioi x, E₁p t / (t * log t^2) := by
  unfold E₂p
  rw [sum_filter, ← sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp [Nat.not_prime_one])]
  have (n : ℕ) : (if Nat.Prime n then (1 : ℝ) / n else 0) = (if Nat.Prime n then log n / n else 0) / log n := by
    split_ifs with h
    · have : log n ≠ 0 := by simp; grind [h.two_le]
      field
    · simp
  simp_rw [this]
  rw [sum_div_log_eq hx, sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp), ← sum_filter]
  rw [sum_log_prime_div_eq]
  have : ∫ t in 2..x, (∑ n ∈ Ioc 1 ⌊t⌋₊, if Nat.Prime n then log ↑n / ↑n else 0) / (t * log t ^ 2) = ∫ t in 2..x, (1 / (t * log t) + E₁p t / (t * log t ^2)) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
    rw [sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp), ← sum_filter, sum_log_prime_div_eq]
    field
  rw [this, intervalIntegral.integral_add]
  · rw [integral_one_div_mul_log hx, add_div, div_self (by simp; grind)]
    unfold M
    calc
    _ = E₁p x / log x + (∫ (x : ℝ) in 2..x, E₁p x / (x * log x ^ 2)) -
      ((∫ (t : ℝ) in Set.Ioi 2, E₁p t / (t * log t ^ 2))) := by ring
    _ = _ := by
      rw [← intervalIntegral.integral_interval_add_Ioi (integrable_E₁p_div_mul_log_sq (by rfl)) (integrable_E₁p_div_mul_log_sq hx)]
      ring
  · exact intervalIntegrable_one_div_mul_log hx
  · rw [intervalIntegrable_iff, Set.uIoc_of_le hx]
    exact integrable_E₁p_div_mul_log_sq (x := 2) (by rfl)|>.mono (by grind) (by rfl)

theorem E₂p.abs_le {x : ℝ} (hx : 2 ≤ x) :
    |E₂p x| ≤ (log 4 + 6 + E₁) / log x := by
    have : 0 < log x := by apply log_pos; linarith
    rw [E₂p.eq hx, abs_le']
    constructor
    · grw [E₁p.le (by linarith)]
      have : ∫ t in Set.Ioi x, E₁p t / (t * log t^2) ≥ (- 2 - E₁) / log x := calc
        _ ≥ ∫ t in Set.Ioi x, (-2 - E₁) / (t * log t^2) := by
          apply MeasureTheory.setIntegral_mono_on (integrable_const_div_mul_log_sq (-2 - E₁) hx)
            (integrable_E₁p_div_mul_log_sq hx) (by measurability)
          intro y hy; simp at hy
          have : 1 < y := by linarith
          have : 0 < log y := log_pos this
          gcongr; exact E₁p.ge (by linarith)
        _ = _ := integ_div_mul_log_sq (-2 - E₁) hx
      grw [this]
      grind
    grw [E₁p.ge (by linarith)]
    have : ∫ t in Set.Ioi x, E₁p t / (t * log t^2) ≤ (log 4 + 4) / log x := calc
        _ ≤ ∫ t in Set.Ioi x, (log 4 + 4) / (t * log t^2) := by
          apply MeasureTheory.setIntegral_mono_on (integrable_E₁p_div_mul_log_sq hx)
            (integrable_const_div_mul_log_sq (log 4 + 4) hx) (by measurability)
          intro y hy; simp at hy
          have : 1 < y := by linarith
          have : 0 < log y := log_pos this
          gcongr; exact E₁p.le (by linarith)
        _ = _ := integ_div_mul_log_sq (log 4 + 4) hx
    grw [this]
    grind

theorem E₂p.bound : E₂p =O[atTop] (fun x ↦ 1 / log x) := by
    simp only [one_div, isBigO_iff, norm_eq_abs, norm_inv, eventually_atTop]
    use log 4 + 6 + E₁, 2
    intro x hx
    convert E₂p.abs_le hx using 1
    have : 0 < log x := by apply log_pos; linarith
    grind [abs_of_pos this]

theorem E₂p.bound' : E₂p =o[atTop] (fun _ ↦ (1:ℝ)) := E₂p.bound.trans_isLittleO inv_log_eq_o_one

end Mertens

end
namespace CodeWhale44.Dyadic396
open Finset Real Filter Topology

noncomputable def primeSum (x : ℝ) : ℝ := ∑ p∈Ioc 0 ⌊x⌋₊ with p.Prime, (1:ℝ)/p

theorem prime_band {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    Tendsto (fun x : ℝ => primeSum (x^b)-primeSum (x^a)) atTop (nhds (Real.log (b/a))) := by
  have err : Tendsto Mertens.E₂p atTop (nhds 0) :=
    (Asymptotics.isLittleO_one_iff ℝ).1 Mertens.E₂p.bound'
  have ea := err.comp (tendsto_rpow_atTop ha)
  have eb := err.comp (tendsto_rpow_atTop hb)
  have limit : Tendsto (fun x : ℝ => Real.log (b/a)+
      (Mertens.E₂p (x^b)-Mertens.E₂p (x^a))) atTop (nhds (Real.log (b/a))) := by
    simpa using (tendsto_const_nhds (x:=Real.log (b/a)) |>.add (eb.sub ea))
  apply limit.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
  have px : 0<x := by linarith
  have poslog := Real.log_pos hx
  simp only [primeSum,Mertens.sum_prime_div_eq,Real.log_rpow px,Real.log_mul ha.ne' poslog.ne',
    Real.log_mul hb.ne' poslog.ne',Real.log_div hb.ne' ha.ne']
  ring

end CodeWhale44.Dyadic396
namespace CodeWhale44.Dyadic396
open Finset Real Filter Topology

theorem prime_count_small :
    Tendsto (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊:ℝ)/x) atTop (nhds 0) := by
  have h := Chebyshev.eventually_primeCounting_le (show (0:ℝ)<1 by norm_num)
  apply squeeze_zero'
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    exact div_nonneg (by positivity) (by linarith)
  · filter_upwards [h,eventually_gt_atTop (1:ℝ)] with x big hx
    have posx : 0<x := by linarith
    calc _ ≤ ((log 4+1)*x/log x)/x := div_le_div_of_nonneg_right big posx.le
         _ = (log 4+1)/log x := by field_simp
  · exact tendsto_const_nhds.div_atTop tendsto_log_atTop

end CodeWhale44.Dyadic396
namespace CodeWhale44.Dyadic396
open Finset Nat

def band (a b : ℕ) := (Ioc a b).filter Nat.Prime
def countAll (p X : ℕ) := (2*X)/p-X/p
private theorem quotient_bounds {p : ℕ} (hp : 0<p) (Y : ℕ) :
    (((Y/p:ℕ):ℝ) ≤ (Y:ℝ)/p) ∧ (Y:ℝ)/p≤(Y/p:ℕ)+1 := by
  have rem:=Nat.mod_lt Y hp
  have dec : (p:ℝ)*(Y/p:ℕ)+(Y%p:ℕ)=(Y:ℝ) := by exact_mod_cast Nat.div_add_mod Y p
  have pos : 0<(p:ℝ) := by exact_mod_cast hp
  have maxR : ((Y%p:ℕ):ℝ)≤p := by exact_mod_cast rem.le
  have minR : (0:ℝ)≤(Y%p:ℕ) := by positivity
  constructor
  · rw [le_div_iff₀ pos]
    linarith
  · rw [div_le_iff₀ pos]
    nlinarith only [dec,maxR]
theorem all_approx {p : ℕ} (hp : 0<p) (X : ℕ) :
    |(countAll p X:ℝ)-(X:ℝ)/p|≤2 := by
  have low:=quotient_bounds hp X
  have high:=quotient_bounds hp (2*X)
  unfold countAll
  rw [Nat.cast_sub (Nat.div_le_div_right (show X≤2*X by omega)),abs_le]
  push_cast at high
  constructor <;> linarith [show 2*(X:ℝ)/p=2*((X:ℝ)/p) by ring]
end CodeWhale44.Dyadic396
section
/- Moving prime-pair rows in a dyadic interval. The finite floor errors are negligible
even on nonrectangular windows cut out by p*q ≤ 2X. -/
namespace CodeWhale44.Dyadic396
open Finset Real Filter Topology

private theorem row_card {T : Finset ℕ} {Y : ℝ}
    (h : ∀q∈T, q.Prime ∧ (q:ℝ)≤Y) : T.card ≤ Nat.primeCounting ⌊Y⌋₊ := by
  rw [←Nat.primesLE_card_eq_primeCounting]
  apply card_le_card
  intro q hq
  obtain ⟨pp,ub⟩:=h q hq
  exact Nat.mem_primesLE.mpr ⟨Nat.le_floor ub,pp⟩

theorem pair_rows_small (P : ℕ → Finset ℕ) (Q : ℕ → ℕ → Finset ℕ) (R : ℕ → ℝ) {A : ℝ}
    (hA : 0<A) (limR : Tendsto R atTop atTop)
    (mass : ∀ᶠ X in atTop, (∑p∈P X, (1:ℝ)/p) ≤ A)
    (scale : ∀ᶠ X in atTop, ∀p∈P X, 0<p ∧ R X≤2*(X:ℝ)/p)
    (prime : ∀ᶠ X in atTop, ∀p∈P X, ∀q∈Q X p, q.Prime ∧ (q:ℝ)≤2*(X:ℝ)/p) :
    Tendsto (fun X : ℕ => (∑p∈P X, ((Q X p).card:ℝ))/(X:ℝ)) atTop (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro ε pos
  have small := (Metric.tendsto_nhds.mp prime_count_small) (ε/(4*A)) (by positivity)
  obtain ⟨M,hM⟩:=eventually_atTop.1 small
  filter_upwards [mass,scale,prime,limR.eventually (eventually_ge_atTop M),eventually_gt_atTop (0:ℕ)]
    with X hmass hscale hprime hR hX
  have xp : 0<(X:ℝ) := by exact_mod_cast hX
  have each (p) (hp : p∈P X) : ((Q X p).card:ℝ) ≤ (ε/(4*A)*(2*(X:ℝ)))*(1/p) := by
    obtain ⟨pp,ub⟩:=hscale p hp
    have ppos : 0<(p:ℝ) := by exact_mod_cast pp
    let Y : ℝ := 2*(X:ℝ)/p
    have yp : 0<Y := by dsimp [Y]; positivity
    have h := hM Y (hR.trans ub)
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (by positivity) yp.le),div_lt_iff₀ yp] at h
    have c₀ : (Q X p).card ≤ Nat.primeCounting ⌊Y⌋₊ := row_card (Y:=Y) (hprime p hp)
    have c : ((Q X p).card:ℝ) ≤ Nat.primeCounting ⌊Y⌋₊ := by exact_mod_cast c₀
    calc _ ≤ (ε/(4*A))*Y := c.trans h.le
         _ = _ := by dsimp [Y]; ring
  have approx := sum_le_sum each
  rw [←mul_sum] at approx
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (sum_nonneg fun p _=>by positivity) xp.le),div_lt_iff₀ xp]
  calc _ ≤ _ := approx
       _ ≤ (ε/(4*A)*(2*(X:ℝ)))*A := by gcongr
       _ < _ := by field_simp; nlinarith [mul_pos pos xp, mul_pos (mul_pos pos xp) hA]

/-- For any window of prime divisors, every pair contributes one floor error at each endpoint. -/
theorem pair_floor_bound (X : ℕ) (P : Finset ℕ) (Q : ℕ → Finset ℕ)
    (hp : ∀p∈P, 0<p) (hq : ∀p∈P, ∀q∈Q p,0<q) :
    |(∑p∈P, ∑q∈Q p, (countAll (p*q) X:ℝ)) -
      (X:ℝ)*(∑p∈P, ∑q∈Q p, (1:ℝ)/(p*q))| ≤
      2*(∑p∈P, ((Q p).card:ℝ)) := by
  rw [mul_sum,←sum_sub_distrib,mul_sum]
  calc _ ≤ ∑p∈P, |(∑q∈Q p, (countAll (p*q) X:ℝ)) - (X:ℝ)*(∑q∈Q p, (1:ℝ)/(p*q))| :=
          abs_sum_le_sum_abs _ _
       _ ≤ _ := sum_le_sum (fun p mp=>by
         rw [mul_sum,←sum_sub_distrib]
         calc _ ≤ ∑q∈Q p, |(countAll (p*q) X:ℝ)-(X:ℝ)*(1/(p*q))| := abs_sum_le_sum_abs _ _
              _ ≤ ∑_q∈Q p,2 := sum_le_sum (fun q mq=>by
                simpa only [Nat.cast_mul,mul_one_div] using all_approx (Nat.mul_pos (hp p mp) (hq p mp q mq)) X)
              _ = _ := by simp [mul_comm])

end CodeWhale44.Dyadic396
end

section
/- Macroscopic prime-exponent rectangles for the unmarked two-prime measure. -/
namespace CodeWhale44.Dyadic396
open Finset Filter Topology Real

noncomputable def powerBand (a b : ℝ) (X : ℕ) :=
  band ⌊(X:ℝ)^a⌋₊ ⌊(X:ℝ)^b⌋₊

noncomputable def bandMass (a b : ℝ) (X : ℕ) :=
  ∑p∈powerBand a b X,(1:ℝ)/p

theorem bandMass_limit {a b : ℝ} (ha : 0<a) (hab : a≤b) :
    Tendsto (bandMass a b) atTop (nhds (log (b/a))) := by
  apply ((prime_band ha (ha.trans_le hab)).comp tendsto_natCast_atTop_atTop).congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with X hx
  have x1 : 1≤(X:ℝ) := by exact_mod_cast hx
  have le : ⌊(X:ℝ)^a⌋₊ ≤ ⌊(X:ℝ)^b⌋₊ := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le x1 hab)
  simp only [Function.comp_apply,primeSum,bandMass,powerBand,band,sum_filter]
  have id := sum_Ioc_consecutive (fun p:ℕ=>if p.Prime then (1:ℝ)/p else 0) (Nat.zero_le _) le
  linarith

theorem powerBand_floor_negligible {a b : ℝ} (ha : 0<a) (hab : a≤b) (hb : b<1)
    (Q : ℕ→ℕ→Finset ℕ)
    (hQ : ∀ᶠ X in atTop, ∀p∈powerBand a b X, ∀q∈Q X p, q.Prime ∧ (q:ℝ)≤2*(X:ℝ)/p) :
    Tendsto (fun X:ℕ => (∑p∈powerBand a b X, ∑q∈Q X p, (countAll (p*q) X:ℝ)) / X -
      (∑p∈powerBand a b X, ∑q∈Q X p, (1:ℝ)/(p*q))) atTop (nhds 0) := by
  let A:=max (log (b/a)+1) 1
  have bound := (bandMass_limit ha hab).eventually (eventually_lt_nhds (show log (b/a)<A by
    exact (lt_add_one _).trans_le (le_max_left _ _)))
  have scale : ∀ᶠ X : ℕ in atTop, ∀p∈powerBand a b X, 0<p ∧ (X:ℝ)^(1-b)≤2*(X:ℝ)/p := by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with X hx
    have x1 : 1≤(X:ℝ) := by exact_mod_cast hx
    have xp : 0<(X:ℝ) := by linarith
    intro p hp
    obtain ⟨iv,pp⟩:=mem_filter.mp hp
    have ub : (p:ℝ)≤(X:ℝ)^b := (Nat.le_floor_iff (Real.rpow_nonneg xp.le _)).1 (mem_Ioc.mp iv).2
    refine ⟨pp.pos,(le_div_iff₀ (by exact_mod_cast pp.pos)).2 ?_⟩
    calc (X:ℝ)^(1-b)*p ≤ (X:ℝ)^(1-b)*(X:ℝ)^b := by gcongr
         _ = X := by rw [←Real.rpow_add xp]; norm_num
         _ ≤ _ := by linarith
  have num := pair_rows_small (powerBand a b) Q (fun X=>(X:ℝ)^(1-b))
    (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
    ((tendsto_rpow_atTop (by linarith : 0<1-b)).comp tendsto_natCast_atTop_atTop)
    (bound.mono fun _ h=>h.le) scale hQ
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have two := num.const_mul 2
  rw [mul_zero] at two
  apply squeeze_zero' (Eventually.of_forall fun _=>abs_nonneg _) _ two
  filter_upwards [hQ,scale,eventually_gt_atTop (0:ℕ)] with X qs ps hx
  have xp : 0<(X:ℝ) := by exact_mod_cast hx
  have floor:=pair_floor_bound X _ (Q X) (fun p hp => (ps p hp).1) (fun p hp q hq => (qs p hp q hq).1.pos)
  have eq (U V : ℝ) : |U/X - V| = |U-X*V|/X := by
    rw [←show |(U-X*V)/(X:ℝ)|=|U-X*V|/X by rw [abs_div,abs_of_pos xp]]
    congr 1
    field_simp
  rw [eq]
  calc _ ≤ _ := div_le_div_of_nonneg_right floor xp.le
       _ = _ := by ring

noncomputable def rawRectangle (a b c d : ℝ) (X : ℕ) : ℝ :=
  ∑p∈powerBand a b X, ∑q∈powerBand c d X, (countAll (p*q) X:ℝ)

theorem rawRectangle_limit {a b c d : ℝ} (ha : 0<a) (ab : a≤b) (hc : 0<c) (cd : c≤d) (ceiling : b+d≤1) :
    Tendsto (fun X:ℕ=>rawRectangle a b c d X / X) atTop (nhds (log (b/a)*log (d/c))) := by
  have Q : ∀ᶠ X : ℕ in atTop, ∀p∈powerBand a b X, ∀q∈powerBand c d X, q.Prime ∧ (q:ℝ)≤2*(X:ℝ)/p := by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with X hx
    have x1 : 1≤(X:ℝ) := by exact_mod_cast hx
    have xp : 0<(X:ℝ) := by linarith
    intro p mp q mq
    obtain ⟨ipc,pc⟩:=mem_filter.mp mp
    obtain ⟨iqc,qc⟩:=mem_filter.mp mq
    have pu : (p:ℝ)≤(X:ℝ)^b := (Nat.le_floor_iff (Real.rpow_nonneg xp.le _)).1 (mem_Ioc.mp ipc).2
    have qu : (q:ℝ)≤(X:ℝ)^d := (Nat.le_floor_iff (Real.rpow_nonneg xp.le _)).1 (mem_Ioc.mp iqc).2
    refine ⟨qc,(le_div_iff₀ (by exact_mod_cast pc.pos)).2 ?_⟩
    calc (q:ℝ)*p ≤ (X:ℝ)^d*(X:ℝ)^b := by gcongr
         _ = (X:ℝ)^(b+d) := by rw [add_comm,Real.rpow_add xp]
         _ ≤ (X:ℝ)^((1:ℝ)) := Real.rpow_le_rpow_of_exponent_le x1 ceiling
         _ ≤ _ := by rw [Real.rpow_one]; linarith
  have err:=powerBand_floor_negligible ha ab (by linarith) (fun X _ => powerBand c d X) Q
  have harm:=(bandMass_limit ha ab).mul (bandMass_limit hc cd)
  have lim:=err.add harm
  rw [zero_add] at lim
  apply lim.congr
  intro X
  dsimp [rawRectangle,bandMass]
  rw [sum_mul]
  simp only [mul_sum,div_mul_div_comm,one_mul,sub_add_cancel]

end CodeWhale44.Dyadic396
section
/- Away from a coefficient-dependent bounded interval the cofactor phase has a uniform slope. -/
namespace CodeWhale44.Dyadic396
open Finset

theorem slope_gap {h k j a b δ : ℝ} (pa : 0<a) (ab : a≤b) (hh : 1≤|h|)
    (small : 2*|k|≤a*b) (ra : |h*a+k/a-j|≤δ) (rb : |h*b+k/b-j|≤δ) :
    b-a≤4*δ := by
  have pb:=pa.trans_le ab
  have m : |k/(a*b)|≤1/2 := by
    rw [abs_div, abs_of_pos (mul_pos pa pb),div_le_iff₀ (mul_pos pa pb)]
    linarith
  have slope : 1/2≤|h-k/(a*b)| := by
    have id : h=(h-k/(a*b)) + k/(a*b) := by ring
    have tr := abs_add_le (h-k/(a*b)) (k/(a*b))
    rw [←id] at tr
    linarith
  have ident : (b-a)*(h-k/(a*b))=(h*b+k/b-j)-(h*a+k/a-j) := by
    field_simp
    ring
  have upper : |(b-a)*(h-k/(a*b))|≤2*δ := by
    rw [ident]
    exact (abs_sub _ _).trans (by linarith)
  rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr ab)] at upper
  nlinarith [mul_nonneg (sub_nonneg.mpr ab) (sub_nonneg.mpr slope)]

/-- For one integer level, a well-separated frequency puts the integer q in a single short interval. -/
theorem slope_count (S : Finset ℕ) {P Z h k j δ : ℝ} (pP : 0<P) (pZ : 0<Z) (L : ℕ)
    (hh : 1≤|h|) (far : 2*|k|≤Z^2) (threshold : 4*δ*P < (L:ℝ))
    (in_box : ∀ q∈S, Z≤(q:ℝ)/P ∧ |h*((q:ℝ)/P)+k/((q:ℝ)/P)-j|≤δ) :
    S.card≤L := by
  by_cases yes : S.Nonempty
  · let a:=S.min' yes
    have ma : a∈S:=min'_mem S yes
    obtain ⟨za,ra⟩:=in_box a ma
    suffices S ⊆ Ico a (a+L) by simpa using card_le_card this
    intro b mb
    obtain ⟨zb,rb⟩:=in_box b mb
    have ab:=min'_le S b mb
    have scale : (a:ℝ)/P≤(b:ℝ)/P := by gcongr
    have sm : 2*|k|≤((a:ℝ)/P)*((b:ℝ)/P) := by
      apply far.trans
      rw [pow_two]; gcongr
    have width:=slope_gap (pZ.trans_le za) scale hh sm ra rb
    rw [←sub_div,div_le_iff₀ pP] at width
    have endp : (b:ℝ)<(a:ℝ)+(L:ℝ) := by linarith
    exact mem_Ico.mpr ⟨ab,by exact_mod_cast endp⟩
  · simp [Finset.not_nonempty_iff_eq_empty.mp yes]

end CodeWhale44.Dyadic396
end

section
/- Cofactor character sums for a finite interval. Jordan's inequality gives an
explicit bound in terms of the distance to the closest integer. -/
namespace CodeWhale44.Dyadic396
open Finset Real

noncomputable def unitPhase (t : ℝ) : ℂ := Complex.exp ((t:ℂ)*(2*π*Complex.I))

theorem unitPhase_norm (t : ℝ) : ‖unitPhase t‖ = 1 := by
  simp [unitPhase,Complex.norm_exp,Complex.mul_re,Complex.mul_im]

theorem unitPhase_shift (t : ℝ) (j : ℤ) : unitPhase (t-j) = unitPhase t := by
  unfold unitPhase
  push_cast
  rw [sub_mul,Complex.exp_sub,Complex.exp_int_mul_two_pi_mul_I,div_one]

theorem unitPhase_chord (t : ℝ) : 4*|t-round t| ≤ ‖unitPhase t-1‖ := by
  let u : ℝ := t-round t
  have ua : |u|≤1/2 := abs_sub_round t
  have bound : |π*u|≤π/2 := by rw [abs_mul,abs_of_pos pi_pos]; nlinarith [mul_le_mul_of_nonneg_left ua pi_pos.le]
  have jordan:=Real.mul_abs_le_abs_sin bound
  rw [abs_mul,abs_of_pos pi_pos] at jordan
  have simpl : 2/π*(π*|u|)=2*|u| := by field_simp
  rw [simpl] at jordan
  have arg : (u:ℂ)*(2*π*Complex.I)=Complex.I*((2*π*u:ℝ):ℂ) := by push_cast; ring
  rw [←unitPhase_shift t (round t)]
  change 4*|u|≤‖unitPhase u-1‖
  rw [unitPhase,arg,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_mul]
  rw [show (2*π*u)/2=π*u by ring]
  norm_num
  linarith

theorem cofactor_sum_bound {t δ : ℝ} (hδ : 0<δ) (apart : δ≤|t-round t|) {a b : ℕ} (ab : a≤b) :
    ‖∑r∈Ico a b,(unitPhase t)^r‖≤1/(2*δ) := by
  have chord:=unitPhase_chord t
  have nz : unitPhase t≠1 := by intro eq; rw [eq,sub_self,norm_zero] at chord; linarith
  have den : 0<‖unitPhase t-1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr nz)
  rw [geom_sum_Ico nz ab,norm_div,div_le_div_iff₀ den (by positivity)]
  have num:=norm_sub_le ((unitPhase t)^b) ((unitPhase t)^a)
  simp only [norm_pow,unitPhase_norm,one_pow] at num
  calc _ ≤ (1+1)*(2*δ) := by gcongr
       _ ≤ _ := by linarith

end CodeWhale44.Dyadic396
end

section
/- All near-integer levels in a dyadic cofactor-frequency row.
The estimate holds on arbitrary subsets of the integers, so primality of the numerator
is unnecessary for bounding the exceptional pairs. -/
namespace CodeWhale44.Dyadic396
open Finset

theorem dyadic_resonance_row (S : Finset ℕ) {P Q Z h k H δ : ℝ}
    (pP : 0<P) (pq : P≤Q) (z : 1≤Z) (far : 2*|k|≤Z^2)
    (lh : 1≤|h|) (uh : |h|≤H) (uk : |k|≤H) (d : 0≤δ)
    (bounds : ∀q∈S, Z≤(q:ℝ)/P ∧ (q:ℝ)≤2*Q)
    (bad : ∀q∈S, let t:=h*((q:ℝ)/P)+k/((q:ℝ)/P); |t-round t|≤δ) :
    (S.card:ℝ) ≤ (6*H+5)*(4*δ*Q+Q/P) := by
  classical
  let U:=Q/P
  have u : 1≤U := (one_le_div pP).2 pq
  have posH : 0≤H := (abs_nonneg _).trans uh
  let w:=2*H*U+H+1
  have posw : 0≤w := by dsimp [w]; positivity
  let M:=⌈w⌉₊
  let L:=⌊4*δ*P⌋₊+1
  let J:=Icc (-(M:ℤ)) (M:ℤ)
  let t (q : ℕ) := h*((q:ℝ)/P)+k/((q:ℝ)/P)
  have maps : (S:Set ℕ).MapsTo (fun q=>round (t q)) J := by
    intro q hq
    obtain ⟨lo,hi⟩:=bounds q hq
    have ge1:=z.trans lo
    have ps : 0<(q:ℝ)/P := lt_of_lt_of_le zero_lt_one ge1
    have upper : (q:ℝ)/P≤2*U := by dsimp [U]; rw [←mul_div_assoc]; exact div_le_div_of_nonneg_right hi pP.le
    have kk : |k|/((q:ℝ)/P)≤H := by
      apply (div_le_iff₀ ps).2
      exact uk.trans (le_mul_of_one_le_right posH ge1)
    have tt : |t q|≤2*H*U+H := by
      calc _ ≤ |h*((q:ℝ)/P)|+|k/((q:ℝ)/P)| := abs_add_le _ _
           _ ≤ H*(2*U)+H := by
             rw [abs_mul,abs_div k,abs_of_pos ps]
             exact add_le_add (mul_le_mul uh upper ps.le posH) kk
           _ = _ := by ring
    have near := abs_sub_round (t q)
    have rr : |((round (t q):ℤ):ℝ)|≤w := by
      have lower:=(abs_le.mp tt).1
      have higher:=(abs_le.mp tt).2
      obtain ⟨left,right⟩:=abs_le.mp near
      apply abs_le.mpr; dsimp [w]; constructor <;> linarith
    have cut: |((round (t q):ℤ):ℝ)|≤(M:ℝ) := rr.trans (Nat.le_ceil w)
    obtain ⟨lower,higher⟩:=abs_le.mp cut
    exact mem_Icc.mpr ⟨by exact_mod_cast lower,by exact_mod_cast higher⟩
  have each (j : ℤ) : (S.filter fun q=>round (t q)=j).card≤L := by
    apply slope_count (j:=(j:ℝ)) _ pP (by linarith : 0<Z) L lh far
    · simpa [L] using Nat.lt_floor_add_one (4*δ*P)
    · intro q mq
      obtain ⟨m,lvl⟩:=mem_filter.mp mq
      exact ⟨(bounds q m).1,by simpa only [←lvl,t] using bad q m⟩
  have nbound : S.card≤(2*M+1)*L := by
    calc _ = _ := card_eq_sum_card_fiberwise maps
         _ ≤ ∑_j∈J,L := sum_le_sum fun j _=>each j
         _ = _ := by simp [J,Int.card_Icc]; omega
  have rb : (S.card:ℝ)≤(2*(M:ℝ)+1)*(L:ℝ) := by exact_mod_cast nbound
  have maxM : (M:ℝ)≤w+1 := (Nat.ceil_lt_add_one posw).le
  have maxL : (L:ℝ)≤4*δ*P+1 := by
    dsimp [L]; push_cast; gcongr; exact Nat.floor_le (by positivity)
  have width : 2*(M:ℝ)+1≤(6*H+5)*U := by
    dsimp [w] at maxM
    nlinarith only [maxM,u,mul_nonneg posH (sub_nonneg.mpr u)]
  have prod : U*(4*δ*P+1)=4*δ*Q+Q/P := by dsimp [U]; field_simp
  calc _ ≤ _ := rb
       _ ≤ ((6*H+5)*U)*(4*δ*P+1) := by gcongr
       _ = _ := by rw [mul_assoc,prod]

end CodeWhale44.Dyadic396
end

section
/- Character sums over a fixed box of two prime divisors, averaging over the free cofactor. -/
namespace CodeWhale44.Dyadic396
open Finset Real Filter Topology

noncomputable def pairPhase (h k : ℝ) (p q : ℕ) : ℝ :=
  h*((q:ℝ)/p)+k/((q:ℝ)/p)

noncomputable def cofactorChar (h k : ℝ) (X p q : ℕ) : ℂ :=
  ∑r∈Ico (X/(p*q)+1) (2*X/(p*q)+1),(unitPhase (pairPhase h k p q))^r

noncomputable def packet (h k : ℝ) (X : ℕ) (P Q : Finset ℕ) : ℂ :=
  ∑p∈P, ∑q∈Q, cofactorChar h k X p q

theorem cofactor_char_trivial (h k : ℝ) (X p q : ℕ) (pp : 0<p) (pq : 0<q) :
    ‖cofactorChar h k X p q‖≤2*(X:ℝ)/((p:ℝ)*q) := by
  unfold cofactorChar
  calc _ ≤ ∑r∈Ico (X/(p*q)+1) (2*X/(p*q)+1),‖(unitPhase (pairPhase h k p q))^r‖ := norm_sum_le _ _
       _ ≤ ((2*X/(p*q):ℕ):ℝ) := by
         simp only [norm_pow,unitPhase_norm,one_pow,sum_const,nsmul_eq_mul,mul_one,Nat.card_Ico]
         have aux (u v : ℕ) : u+1-(v+1)≤u := by omega
         exact_mod_cast aux (2*X/(p*q)) (X/(p*q))
       _ ≤ _ := by
         apply (le_div_iff₀ (by positivity)).2
         exact_mod_cast Nat.div_mul_le_self (2*X) (p*q)

theorem cofactor_char_apart {h k δ : ℝ} {X p q : ℕ} (d : 0<δ)
    (apart : δ≤|pairPhase h k p q-round (pairPhase h k p q)|) :
    ‖cofactorChar h k X p q‖≤1/(2*δ) :=
  cofactor_sum_bound d apart (Nat.add_le_add_right (Nat.div_le_div_right (show X≤2*X by omega)) 1)

theorem packet_finite_bound (X : ℕ) (P Q : Finset ℕ) {A B F Z h k H δ : ℝ}
    (pa : 0<A) (pb : 0<B) (pz : 1≤Z) (far : 2*|k|≤Z^2)
    (lh : 1≤|h|) (uh : |h|≤H) (uk : |k|≤H) (d : 0<δ)
    (pRange : ∀p∈P,A≤(p:ℝ) ∧ (p:ℝ)≤F)
    (qRange : ∀q∈Q,B≤(q:ℝ) ∧ (q:ℝ)≤2*F)
    (separate : ∀p∈P,∀q∈Q,Z≤(q:ℝ)/p) :
    ‖packet h k X P Q‖ ≤ (P.card:ℝ)*((Q.card:ℝ)/(2*δ) +
        (6*H+5)*(4*δ*F+F/A)*(2*(X:ℝ)/(A*B))) := by
  classical
  have Hpos : 0≤H := (abs_nonneg _).trans uh
  have weight := div_nonneg (show 0≤2*(X:ℝ) by positivity) (mul_pos pa pb).le
  unfold packet
  calc _ ≤ ∑p∈P, ‖∑q∈Q, cofactorChar h k X p q‖ := norm_sum_le _ _
       _ ≤ ∑_p∈P, ((Q.card:ℝ)/(2*δ)+(6*H+5)*(4*δ*F+F/A)*(2*(X:ℝ)/(A*B))) := by
         apply sum_le_sum
         intro p pm
         obtain ⟨lower,upper⟩:=pRange p pm
         have pp:=pa.trans_le lower
         have ppN : 0<p := by exact_mod_cast pp
         let S:=Q.filter fun q => |pairPhase h k p q-round (pairPhase h k p q)|≤δ
         have sQ:S⊆Q:=filter_subset _ _
         have Sbound := dyadic_resonance_row S pp upper pz far lh uh uk d.le
           (fun q mq=>⟨separate p pm q (sQ mq),(qRange q (sQ mq)).2⟩)
           (fun q mq=>(mem_filter.mp mq).2)
         have Fpos:=pp.trans_le upper
         have sBound : (S.card:ℝ)≤(6*H+5)*(4*δ*F+F/A) := by
           apply Sbound.trans
           gcongr
         have eachGood (q) (mq : q∈Q\S) : ‖cofactorChar h k X p q‖≤1/(2*δ) := by
           apply cofactor_char_apart d
           obtain ⟨inQ,out⟩:=mem_sdiff.mp mq
           exact (lt_of_not_ge (fun bad=>out (mem_filter.mpr ⟨inQ,bad⟩))).le
         have eachBad (q) (mq : q∈S) : ‖cofactorChar h k X p q‖≤2*(X:ℝ)/(A*B) := by
           have qLow:=(qRange q (sQ mq)).1
           apply (cofactor_char_trivial h k X p q ppN (by exact_mod_cast pb.trans_le qLow)).trans
           gcongr
         have good := sum_le_sum eachGood
         have bad := sum_le_sum eachBad
         simp only [sum_const,nsmul_eq_mul] at good bad
         have size : ((Q\S).card:ℝ)≤Q.card := by exact_mod_cast card_le_card (show Q\S⊆Q from sdiff_subset)
         calc _ ≤ ∑q∈Q, ‖cofactorChar h k X p q‖ := norm_sum_le _ _
              _ = (∑q∈Q\S, ‖cofactorChar h k X p q‖)+(∑q∈S, ‖cofactorChar h k X p q‖) := (sum_sdiff sQ).symm
              _ ≤ _ := add_le_add (good.trans (by rw [mul_one_div]; gcongr)) (bad.trans (mul_le_mul_of_nonneg_right sBound weight))
       _ = _ := by simp only [sum_const,nsmul_eq_mul]

end CodeWhale44.Dyadic396
end

section
/- Fixed exponent rectangles with q separated from p and pq separated from X.
All exponents can be chosen on one fixed fine mesh before the limit X → ∞. -/
namespace CodeWhale44.Dyadic396
open Finset Filter Real Topology

theorem packet_band_bounds {a b : ℝ} {X p : ℕ} (m : p∈powerBand a b X) :
    (X:ℝ)^a<(p:ℝ) ∧ (p:ℝ)≤(X:ℝ)^b :=
  ⟨Nat.lt_of_floor_lt (mem_Ioc.mp (mem_filter.mp m).1).1,
   (Nat.le_floor_iff (Real.rpow_nonneg (by positivity) _)).1 (mem_Ioc.mp (mem_filter.mp m).1).2⟩

theorem packet_band_size (a b : ℝ) (X : ℕ) : ((powerBand a b X).card:ℝ)≤(X:ℝ)^b := by
  have cap := card_le_card (filter_subset Nat.Prime (Ioc ⌊(X:ℝ)^a⌋₊ ⌊(X:ℝ)^b⌋₊))
  rw [Nat.card_Ioc] at cap
  have := cap.trans (Nat.sub_le _ _)
  exact (show ((powerBand a b X).card:ℝ)≤(⌊(X:ℝ)^b⌋₊:ℝ) by exact_mod_cast this).trans
    (Nat.floor_le (Real.rpow_nonneg (by positivity) _))

theorem packet_separation {a b c d Z : ℝ} (bc : b<c) :
    ∀ᶠ X : ℕ in atTop, ∀p∈powerBand a b X, ∀q∈powerBand c d X, Z≤(q:ℝ)/p := by
  have grow := (tendsto_rpow_atTop (sub_pos.mpr bc)).comp tendsto_natCast_atTop_atTop
  filter_upwards [grow.eventually (eventually_ge_atTop Z),eventually_gt_atTop (0:ℕ)] with X hz hx
  have xp : 0<(X:ℝ) := by exact_mod_cast hx
  intro p mp q mq
  have pp:=packet_band_bounds mp
  have qq:=packet_band_bounds mq
  apply (show Z≤(X:ℝ)^(c-b) from hz).trans
  rw [Real.rpow_sub xp]
  gcongr
  · exact lt_of_lt_of_le (Real.rpow_pos_of_pos xp _) pp.1.le
  · exact qq.1.le
  · exact pp.2

private theorem neg_power_limit {e : ℝ} (he : e<0) :
    Tendsto (fun X:ℕ=>(X:ℝ)^e) atTop (nhds 0) := by
  simpa [Function.comp_def] using (tendsto_rpow_neg_atTop (neg_pos.mpr he)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))

private theorem exponent_model {x : ℝ} (xp : 0<x) (a b c d t H : ℝ) :
    x^b*(x^d/(2*x^(-t))+(6*H+5)*(4*x^(-t)*x^d+x^d/x^a)*(2*x/(x^a*x^c)))/x =
    1/2*x^(b+d+t-1)+8*(6*H+5)*x^((b-a)+(d-c)-t)+2*(6*H+5)*x^((b-a)+(d-c)-a) := by
  simp only [Real.rpow_add xp,Real.rpow_sub xp,Real.rpow_neg xp.le,Real.rpow_one]
  field_simp [ne_of_gt (Real.rpow_pos_of_pos xp _)]
  ring

/-- Every joint character whose first frequency is nonzero averages to zero on a
sufficiently fine exponent rectangle in the interior of the product region. -/
theorem packet_limit_first_frequency {a b c d t h k : ℝ}
    (bc : b<c) (cd : c≤d) (lh : 1≤|h|)
    (gap : b+d+t<1) (fine : (b-a)+(d-c)<t) (large : (b-a)+(d-c)<a) :
    Tendsto (fun X:ℕ=> ‖packet h k X (powerBand a b X) (powerBand c d X)‖ / X) atTop (nhds 0) := by
  let H:=max |h| |k|
  let Z:=2*H+2
  have Hpos : 0≤H := (abs_nonneg _).trans (le_max_left _ _)
  have hk : |k|≤H := le_max_right _ _
  have z : 1≤Z := by dsimp [Z]; linarith
  have far : 2*|k|≤Z^2 := by dsimp [Z]; nlinarith [sq_nonneg H]
  have er := ((neg_power_limit (e:=b+d+t-1) (by linarith)).const_mul (1/2)).add
    ((neg_power_limit (e:=(b-a)+(d-c)-t) (by linarith)).const_mul (8*(6*H+5))) |>.add
    ((neg_power_limit (e:=(b-a)+(d-c)-a) (by linarith)).const_mul (2*(6*H+5)))
  simp only [mul_zero,add_zero] at er
  apply squeeze_zero' (Eventually.of_forall fun X=>div_nonneg (norm_nonneg _) (by positivity)) _ er
  filter_upwards [packet_separation (a:=a) (d:=d) (Z:=Z) bc,eventually_ge_atTop (1:ℕ)] with X sep hx
  have x1 : 1≤(X:ℝ) := by exact_mod_cast hx
  have xp : 0<(X:ℝ) := by linarith
  have p (e:ℝ) := Real.rpow_pos_of_pos xp e
  have bd := bc.le.trans cd
  have f:=packet_finite_bound X _ _ (p a) (p c) z far lh (le_max_left _ _) hk (p (-t))
    (fun p' mp=>⟨(packet_band_bounds mp).1.le,(packet_band_bounds mp).2.trans (Real.rpow_le_rpow_of_exponent_le x1 bd)⟩)
    (fun q mq=>⟨(packet_band_bounds mq).1.le,(packet_band_bounds mq).2.trans (show (X:ℝ)^d≤2*(X:ℝ)^d by linarith [p d])⟩) sep
  rw [←exponent_model xp]
  apply div_le_div_of_nonneg_right _ xp.le
  apply f.trans
  gcongr
  · exact packet_band_size a b X
  · exact packet_band_size c d X

/-- The remaining character when only the large-prime coordinate appears. Its
rate is controlled by q²/X; this coordinate is used only below the square root. -/
theorem packet_limit_second_frequency {a b c d k : ℝ}
    (bc : b<c) (lk : 1≤|k|) (small : b+2*d-a<1) :
    Tendsto (fun X:ℕ=> ‖packet 0 k X (powerBand a b X) (powerBand c d X)‖ / X) atTop (nhds 0) := by
  have lim:=neg_power_limit (e:=b+2*d-a-1) (by linarith)
  apply squeeze_zero' (Eventually.of_forall fun _=>div_nonneg (norm_nonneg _) (by positivity)) _ lim
  filter_upwards [packet_separation (a:=a) (d:=d) (Z:=2*|k|+1) bc,eventually_gt_atTop (0:ℕ)] with X sep hx
  have xp : 0<(X:ℝ) := by exact_mod_cast hx
  have pw (e : ℝ):=Real.rpow_pos_of_pos xp e
  have localBound (p) (pm : p∈powerBand a b X) (q) (qm : q∈powerBand c d X) :
      ‖cofactorChar 0 k X p q‖≤(X:ℝ)^d/(X:ℝ)^a := by
    have pp:=packet_band_bounds pm
    have qq:=packet_band_bounds qm
    have ppos:=(pw a).trans pp.1
    have qpos:=(pw c).trans qq.1
    let z:=(q:ℝ)/p
    have zp : 0<z:=div_pos qpos ppos
    have far:=sep p pm q qm
    change 2*|k|+1≤z at far
    have eq : pairPhase 0 k p q=k/z := by simp [pairPhase,z]
    have sm : |k/z|<1/2 := by rw [abs_div,abs_of_pos zp,div_lt_iff₀ zp]; linarith
    have rnd : round (k/z)=0 := round_eq_zero_iff.2 ⟨(abs_lt.mp sm).1.le,(abs_lt.mp sm).2⟩
    have ap : (1/z)≤|pairPhase 0 k p q-round (pairPhase 0 k p q)| := by
      rw [eq,rnd,Int.cast_zero,sub_zero,abs_div,abs_of_pos zp]
      exact div_le_div_of_nonneg_right lk zp.le
    have v:=cofactor_char_apart (X:=X) (one_div_pos.mpr zp) ap
    apply v.trans
    calc 1/(2*(1/z))=z/2 := by field_simp
         _ ≤ z := by linarith
         _ ≤ _ := by dsimp [z]; exact div_le_div₀ (pw d).le qq.2 (pw a) pp.1.le
  have count : ‖packet 0 k X (powerBand a b X) (powerBand c d X)‖ ≤
      ((X:ℝ)^b)*((X:ℝ)^d)*((X:ℝ)^d/(X:ℝ)^a) := by
    calc _ ≤ ∑p∈powerBand a b X, ‖∑q∈powerBand c d X,cofactorChar 0 k X p q‖ := norm_sum_le _ _
         _ ≤ ∑_p∈powerBand a b X, ∑_q∈powerBand c d X,(X:ℝ)^d/(X:ℝ)^a := by
           exact sum_le_sum fun p mp=>(norm_sum_le _ _).trans (sum_le_sum fun q mq=>localBound p mp q mq)
         _ ≤ _ := by
           simp only [sum_const,nsmul_eq_mul]
           rw [←mul_assoc]
           gcongr <;> apply packet_band_size
  apply (div_le_div_of_nonneg_right count xp.le).trans_eq
  rw [show b+2*d-a-1=b+(d+d)-a-1 by ring]
  simp only [Real.rpow_sub xp,Real.rpow_add xp,Real.rpow_one]
  ring

end CodeWhale44.Dyadic396
end

section
/- A joint Fourier test for finite-sample probability laws on the unit torus. -/
namespace CodeWhale44.Dyadic396
open Filter Topology MeasureTheory Set

variable {D : Type*} [Fintype D]

private noncomputable def torusIntegral (μ : ProbabilityMeasure (UnitAddTorus D))
    (f : C(UnitAddTorus D, ℂ)) := ∫ t, f t ∂(μ:Measure _)

private theorem f_integrable (μ : ProbabilityMeasure (UnitAddTorus D)) (f : C(UnitAddTorus D, ℂ)) :
    Integrable f (μ:Measure _) :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem torus_lipschitz (μ : ProbabilityMeasure (UnitAddTorus D)) :
    LipschitzWith 1 (torusIntegral μ) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro f g
  simp only [NNReal.coe_one,one_mul,dist_eq_norm,torusIntegral,←integral_sub (f_integrable μ f) (f_integrable μ g)]
  simpa [Measure.real] using (norm_integral_le_of_norm_le_const
    (μ:=(μ:Measure _)) (C:=‖f-g‖) (f:=fun x=>f x-g x)
    (Eventually.of_forall fun x=>(f-g).norm_coe_le_norm x))

/-- Character convergence on all integer frequencies implies weak convergence of the
joint law. This includes empirical laws with repeated sample points. -/
theorem torus_weyl {I : Type*} {l : Filter I} (μ : I → ProbabilityMeasure (UnitAddTorus D))
    (ν : ProbabilityMeasure (UnitAddTorus D))
    (moments : ∀ h : D → ℤ, Tendsto (fun i => ∫x, UnitAddTorus.mFourier h x ∂(μ i:Measure _))
      l (nhds (∫x, UnitAddTorus.mFourier h x ∂(ν:Measure _)))) : Tendsto μ l (nhds ν) := by
  let W:=Submodule.span ℂ (range (UnitAddTorus.mFourier (d:=D)))
  have spanLim : ∀ f∈W, Tendsto (fun i=>torusIntegral (μ i) f) l (nhds (torusIntegral ν f)) := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem g hg => obtain ⟨h,rfl⟩:=hg; exact moments h
    | zero => simpa [torusIntegral] using (tendsto_const_nhds (f:=l) (x:=(0:ℂ)))
    | add g h _ _ ig ih =>
      simpa only [torusIntegral,ContinuousMap.add_apply,integral_add (f_integrable _ _) (f_integrable _ _)] using ig.add ih
    | smul c g _ ih =>
      simpa only [torusIntegral,ContinuousMap.smul_apply,smul_eq_mul,integral_const_mul] using ih.const_mul c
  have eqc := (LipschitzWith.uniformEquicontinuous (fun i=>torusIntegral (μ i)) 1 (fun _=>torus_lipschitz _)).equicontinuous
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ]
  intro f
  have full : f.toContinuousMap ∈ closure (W:Set C(UnitAddTorus D,ℂ)) := by
    rw [←Submodule.topologicalClosure_coe]
    change f.toContinuousMap ∈ (Submodule.span ℂ (range (UnitAddTorus.mFourier (d:=D)))).topologicalClosure
    rw [UnitAddTorus.span_mFourier_closure_eq_top]
    exact Submodule.mem_top
  exact (eqc f.toContinuousMap).tendsto_of_mem_closure
    ((torus_lipschitz ν).continuous.continuousAt.mono_left nhdsWithin_le_nhds) spanLim full

end CodeWhale44.Dyadic396
end

section
/- Half-open carry arcs on the unit torus. The convention includes residue zero.
The probability and null boundary statements hold in every finite dimension. -/
namespace CodeWhale44.Dyadic396
open Set MeasureTheory Filter Topology

noncomputable def halfArc : Set UnitAddCircle := ((↑) : ℝ→UnitAddCircle) '' Ico 0 (1/2)

private def innerArc : Set UnitAddCircle := ((↑) : ℝ→UnitAddCircle) '' Ioo 0 (1/2)
private def outerArc : Set UnitAddCircle := ((↑) : ℝ→UnitAddCircle) '' Icc 0 (1/2)

private theorem inner_open : IsOpen innerArc := QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
private theorem outer_closed : IsClosed outerArc := (isCompact_Icc.image (AddCircle.continuous_mk' 1)).isClosed
private theorem inner_half : innerArc⊆halfArc := image_mono Ioo_subset_Ico_self
private theorem half_outer : halfArc⊆outerArc := image_mono Ico_subset_Icc_self

theorem halfArc_measurable : MeasurableSet halfArc := by
  unfold halfArc
  rw [←Ioo_union_left (by norm_num : (0:ℝ)<1/2),image_union,image_singleton]
  exact inner_open.measurableSet.union (measurableSet_singleton _)

private theorem half_chart {x : ℝ} (hx : x∈Ioc (-1/4:ℝ) (-1/4+1)) :
    ((x:UnitAddCircle)∈halfArc) ↔ x∈Ico 0 (1/2) := by
  constructor
  · rintro ⟨y,hy,eq⟩
    have hy' : y∈Ioc (-1/4:ℝ) (-1/4+1) := ⟨by linarith [hy.1],by linarith [hy.2]⟩
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ioc hy' hx).1 eq ▸ hy
  · intro incl; exact ⟨x,incl,rfl⟩

theorem halfArc_volume : volume halfArc=ENNReal.ofReal (1/2) := by
  rw [AddCircle.add_projection_respects_measure 1 (-1/4) halfArc_measurable]
  have setEq : QuotientAddGroup.mk ⁻¹' halfArc ∩ Ioc (-1/4:ℝ) (-1/4+1) = Ico 0 (1/2) := by
    ext x
    constructor
    · rintro ⟨incl,chart⟩
      exact (half_chart chart).1 incl
    · intro incl
      have chart : x∈Ioc (-1/4:ℝ) (-1/4+1) := ⟨by linarith [incl.1],by linarith [incl.2]⟩
      exact ⟨(half_chart chart).2 incl,chart⟩
  rw [setEq,Real.volume_Ico,sub_zero]

theorem quotient_mem_half {n p : ℕ} (pp : 0<p) :
    (((n:ℝ)/p:ℝ):UnitAddCircle)∈halfArc ↔ 2*(n%p)<p := by
  have pp' : 0<(p:ℝ):=by exact_mod_cast pp
  let r:ℝ:=((n%p:ℕ):ℝ)/p
  have rem := Nat.mod_lt n pp
  have rpos : 0≤r:=by dsimp [r]; positivity
  have rlt : r<1 := (div_lt_one pp').2 (by exact_mod_cast rem)
  have id : (n:ℝ)/p=(n/p:ℕ)+r := by
    dsimp [r]
    have h : (p:ℝ)*(n/p:ℕ)+(n%p:ℕ)=n := by exact_mod_cast Nat.div_add_mod n p
    field_simp
    linarith
  have zn : (((n/p:ℕ):ℝ):UnitAddCircle)=0 := (AddCircle.coe_eq_zero_iff 1).2
    ⟨Int.ofNat (n/p),by rw [zsmul_eq_mul,mul_one]; exact Int.cast_natCast (n/p)⟩
  have basic : ((r:UnitAddCircle)∈halfArc) ↔ r<(1/2) := by
    constructor
    · rintro ⟨y,hy,eq⟩
      have hy' : y∈Ico (0:ℝ) (0+1) := ⟨hy.1,by linarith [hy.2]⟩
      have hr' : r∈Ico (0:ℝ) (0+1) := ⟨rpos,by linarith⟩
      exact (AddCircle.coe_eq_coe_iff_of_mem_Ico hy' hr').1 eq ▸ hy.2
    · intro lt; exact ⟨r,⟨rpos,lt⟩,rfl⟩
  rw [id,AddCircle.coe_add,zn,zero_add,basic]
  dsimp [r]
  rw [div_lt_iff₀ pp']
  constructor <;> intro h
  · exact_mod_cast (show 2*((n%p:ℕ):ℝ)<(p:ℝ) by linarith)
  · have hh : 2*((n%p:ℕ):ℝ)<(p:ℝ) := by exact_mod_cast h
    linarith

private theorem arc_difference (x : UnitAddCircle) (hout : x∈outerArc) (hin : x∉innerArc) :
    x=0 ∨ x=((1/2:ℝ):UnitAddCircle) := by
  obtain ⟨y,hy,rfl⟩:=hout
  have gap : ¬(0<y ∧ y<1/2) := fun inO=>hin ⟨y,inO,rfl⟩
  rcases eq_or_lt_of_le hy.1 with yz|lz
  · simp [←yz]
  · right; rw [le_antisymm hy.2 (le_of_not_gt fun lt=>gap ⟨lz,lt⟩)]

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩

local instance : NullSingletonClass (volume : Measure UnitAddCircle) := ⟨fun x=>by
  rw [←Metric.closedBall_zero (x:=x),AddCircle.volume_closedBall]
  norm_num⟩

noncomputable def torusHaar (D : Type*) [Fintype D] : ProbabilityMeasure (UnitAddTorus D) :=
  ⟨Measure.pi fun _ : D=> (volume : Measure UnitAddCircle),inferInstance⟩

def halfBox (D : Type*) : Set (UnitAddTorus D) := univ.pi fun _=>halfArc

theorem halfBox_mass (D : Type*) [Fintype D] :
    (torusHaar D:Measure _) (halfBox D) = ENNReal.ofReal (1/2)^Fintype.card D := by
  simp [torusHaar,halfBox,Measure.pi_pi,halfArc_volume]

theorem halfBox_null (D : Type*) [Fintype D] :
    (torusHaar D:Measure _) (frontier (halfBox D))=0 := by
  classical
  let low:=univ.pi (fun _ : D=>innerArc)
  let up:=univ.pi (fun _ : D=>outerArc)
  have lo : IsOpen low:=isOpen_set_pi finite_univ fun _ _=>inner_open
  have hi : IsClosed up:=isClosed_set_pi fun _ _=>outer_closed
  have lsub : low⊆halfBox D := fun _ h i hi=>inner_half (h i hi)
  have usub : halfBox D⊆up := fun _ h i hi=>half_outer (h i hi)
  have bound : frontier (halfBox D)⊆⋃i:D, {x : UnitAddTorus D | x i=0} ∪ {x : UnitAddTorus D | x i=((1/2:ℝ):UnitAddCircle)} := by
    intro x hx
    obtain ⟨inCl,outI⟩:=hx
    have inUp : x∈up:=closure_minimal usub hi inCl
    have outLow : x∉low:=fun hl=>outI ((interior_maximal lsub lo) hl)
    change ¬(∀i∈(univ:Set D),x i∈innerArc) at outLow
    push Not at outLow
    obtain ⟨i,ui,hl⟩:=outLow
    exact mem_iUnion.2 ⟨i,arc_difference _ (inUp i ui) hl⟩
  apply measure_mono_null bound (measure_iUnion_null fun i=>?_)
  apply measure_union_null
  · exact Measure.pi_hyperplane (fun _ : D=>(volume:Measure UnitAddCircle)) i (0:UnitAddCircle)
  · exact Measure.pi_hyperplane (fun _ : D=>(volume:Measure UnitAddCircle)) i ((1/2:ℝ):UnitAddCircle)

theorem torusHaar_nonzero {D : Type*} [Fintype D] {h : D→ℤ} (nz : h≠0) :
    ∫x, UnitAddTorus.mFourier h x ∂(torusHaar D:Measure _)=0 := by
  obtain ⟨i,hi⟩:=Function.ne_iff.mp nz
  change (∫x:(D→UnitAddCircle), ∏j, fourier (h j) (x j) ∂(Measure.pi fun _=>(volume:Measure UnitAddCircle)))=0
  rw [integral_fintype_prod_eq_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (integral_eq_zero_of_add_right_eq_neg (μ:=volume)
    (fourier_add_half_inv_index (show h i≠0 from hi) (by norm_num : (0:ℝ)<1)))

end CodeWhale44.Dyadic396
end

section
/- Weyl's criterion for finite pools indexed by arbitrary repeated samples, with
an external normalization X. The limiting marked fraction factors per active digit. -/
namespace CodeWhale44.Dyadic396
open Filter Topology MeasureTheory Finset
open scoped ENNReal

noncomputable def empiricalMass {A D : Type*} [Fintype D] (S : Finset A) (v : A→UnitAddTorus D) :
    Measure (UnitAddTorus D) :=
  if S.Nonempty then ((S.card:ℝ≥0∞)⁻¹) • ∑i∈S, Measure.dirac (v i) else Measure.dirac 0

noncomputable def empirical {A D : Type*} [Fintype D] (S : Finset A) (v : A→UnitAddTorus D) :
    ProbabilityMeasure (UnitAddTorus D) := ⟨empiricalMass S v,⟨by
    unfold empiricalMass
    split_ifs with h
    ·
      rw [Measure.smul_apply,Measure.finsetSum_apply]
      simp
      exact ENNReal.inv_mul_cancel (by exact_mod_cast h.card_ne_zero) (by simp)
    · simp⟩⟩

theorem empirical_integral {A D : Type*} [Fintype D] (S : Finset A) (v : A→UnitAddTorus D)
    (s : S.Nonempty) (f : C(UnitAddTorus D, ℂ)) :
    (∫ x, f x ∂(empirical S v:Measure _))=(∑i∈S,f (v i))/(S.card:ℂ) := by
  change (∫x, f x ∂(empiricalMass S v))=_
  rw [empiricalMass,if_pos s]
  rw [integral_smul_measure,integral_finsetSum_measure (fun _ _=>integrable_dirac (by simp))]
  simp [integral_dirac,div_eq_inv_mul,Complex.real_smul]

theorem empirical_count {A D : Type*} [Fintype D] (S : Finset A) (v : A→UnitAddTorus D)
    (s : S.Nonempty) (E : Set (UnitAddTorus D)) [DecidablePred (fun i=>v i∈E)] :
    (empirical S v:Measure _).real E = ((S.filter fun i=>v i∈E).card:ℝ)/(S.card:ℝ) := by
  change ((empiricalMass S v) E).toReal=_
  rw [empiricalMass,if_pos s]
  rw [Measure.smul_apply,Measure.finsetSum_apply]
  simp only [Measure.dirac_apply,Set.indicator_apply,Pi.one_apply,smul_eq_mul]
  rw [←Finset.sum_boole]
  simp [div_eq_inv_mul]

noncomputable def markedFraction {A D : Type*} [Fintype D] (X : ℕ) (S : Finset A) (v : A→UnitAddTorus D) : ℝ := by
  classical
  exact ((S.filter fun i=>v i∈halfBox D).card:ℝ)/X

theorem marked_fraction_limit {A D : Type*} [Fintype D] (S : ℕ→Finset A) (v : A→UnitAddTorus D)
    {M : ℝ} (pos : 0<M) (mass : Tendsto (fun X:ℕ=>((S X).card:ℝ)/X) atTop (nhds M))
    (chars : ∀h:D→ℤ, h≠0 → Tendsto (fun X:ℕ=>(∑i∈S X,UnitAddTorus.mFourier h (v i))/(X:ℂ))
      atTop (nhds 0)) :
    Tendsto (fun X:ℕ=>markedFraction X (S X) v) atTop (nhds ((1/2:ℝ)^Fintype.card D*M)) := by
  classical
  have nonempty : ∀ᶠ X in atTop,(S X).Nonempty := by
    filter_upwards [mass.eventually (eventually_gt_nhds pos)] with X h
    apply card_pos.1
    by_contra! zero
    have zero' : (S X).card=0:=by omega
    simp [zero'] at h
  have cm : Tendsto (fun X:ℕ=>((S X).card:ℂ)/X) atTop (nhds (M:ℂ)) := by
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto M).comp mass
  have weak : Tendsto (fun X=>empirical (S X) v) atTop (nhds (torusHaar D)) := by
    apply torus_weyl
    intro h
    by_cases zero : h=0
    · subst h
      simp only [UnitAddTorus.mFourier_zero,ContinuousMap.one_apply,integral_const,probReal_univ,one_smul]
      exact tendsto_const_nhds
    · rw [torusHaar_nonzero zero]
      have q:=(chars h zero).div cm (by exact_mod_cast pos.ne')
      rw [zero_div] at q
      apply q.congr'
      filter_upwards [nonempty,eventually_gt_atTop (0:ℕ)] with X yes xp
      rw [empirical_integral _ _ yes,Pi.div_apply,div_div_div_cancel_right₀ (show (X:ℂ)≠0 by exact_mod_cast xp.ne')]
  have raw:=ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' weak (halfBox_null D)
  have realMass:=(ENNReal.tendsto_toReal (measure_ne_top _ _)).comp raw
  rw [halfBox_mass] at realMass
  simp only [ENNReal.toReal_pow,ENNReal.toReal_ofReal (by norm_num : (0:ℝ)≤1/2)] at realMass
  apply (realMass.mul mass).congr'
  filter_upwards [nonempty] with X yes
  change (empirical (S X) v:Measure _).real (halfBox D) * (((S X).card:ℝ)/X)=_
  rw [empirical_count _ _ yes]
  unfold markedFraction
  field_simp [yes.card_ne_zero]

end CodeWhale44.Dyadic396
end

section
/- Integer prime/cofactor triples realizing the empirical character sums. -/
namespace CodeWhale44.Dyadic396
open Finset Filter Topology Real
noncomputable section

abbrev Triple := Σ _p:ℕ, Σ _q:ℕ, ℕ

def boxTriples (X : ℕ) (P Q : Finset ℕ) : Finset Triple :=
  P.sigma (fun p=>Q.sigma fun q=>Ico (X/(p*q)+1) (2*X/(p*q)+1))

theorem triples_card (a b c d : ℝ) (X : ℕ) :
    ((boxTriples X (powerBand a b X) (powerBand c d X)).card:ℝ)=rawRectangle a b c d X := by
  simp only [boxTriples,rawRectangle,card_sigma,Nat.card_Ico,Nat.add_sub_add_right,Nat.cast_sum,countAll]

def cofactorCoord (r q p : ℕ) : UnitAddCircle := (((r*q:ℕ):ℝ)/p:ℝ)
def observe2 (t : Triple) : UnitAddTorus (Fin 2) := ![cofactorCoord t.2.2 t.2.1 t.1,cofactorCoord t.2.2 t.1 t.2.1]

theorem two_character (h : Fin 2→ℤ) (p q r : ℕ) :
    UnitAddTorus.mFourier h (observe2 ⟨p,q,r⟩)=(unitPhase (pairPhase (h 0) (h 1) p q))^r := by
  simp only [UnitAddTorus.mFourier,ContinuousMap.coe_mk,Fin.prod_univ_two,observe2,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_fin_one,cofactorCoord,fourier_coe_apply,unitPhase,pairPhase,Complex.ofReal_one,div_one]
  rw [←Complex.exp_nat_mul,←Complex.exp_add]
  congr 1
  push_cast
  simp [div_eq_mul_inv]
  ring

private theorem norm_to_complex {z : ℕ→ℂ} (h : Tendsto (fun X:ℕ=>‖z X‖/X) atTop (nhds 0)) :
    Tendsto (fun X:ℕ=>z X/(X:ℂ)) atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa [norm_div] using h

theorem joint_pool_chars {a b c d t : ℝ} (bc : b<c) (cd : c≤d)
    (gap : b+d+t<1) (fine : (b-a)+(d-c)<t) (large : (b-a)+(d-c)<a) (slow : b+2*d-a<1)
    (h : Fin 2→ℤ) (nz : h≠0) :
    Tendsto (fun X:ℕ=>(∑i∈boxTriples X (powerBand a b X) (powerBand c d X),
      UnitAddTorus.mFourier h (observe2 i))/(X:ℂ)) atTop (nhds 0) := by
  simp only [boxTriples,sum_sigma,two_character]
  by_cases hz : h 0=0
  · have hn : h 1≠0 := fun hw=>nz (by ext i; fin_cases i <;> assumption)
    have lk : (1:ℝ)≤|(h 1:ℝ)| := by exact_mod_cast Int.one_le_abs hn
    simpa only [hz,Int.cast_zero,packet,cofactorChar] using
      norm_to_complex (packet_limit_second_frequency bc lk slow)
  · have lh : (1:ℝ)≤|(h 0:ℝ)| := by exact_mod_cast Int.one_le_abs hz
    exact norm_to_complex (packet_limit_first_frequency bc cd lh gap fine large)

end
end CodeWhale44.Dyadic396
end

/- Adapted from the merged Apache-2.0 proof Erdos396.erdos_396.R1.H2.R1.H2.R2.H2.R2.H2. -/
namespace Reference396
open Finset
open scoped Classical
def noCarry (p x : ℕ) : Prop := ¬∃j : ℕ, 1 ≤ j ∧ p^j ≤ 2*(x/p%p^j)
private theorem high_digit (p x i : ℕ) (hi : p ≤ 2*((x/p/p^i)%p)) : ¬noCarry p x := by
  intro hn
  apply hn
  refine ⟨i+1, by omega, ?_⟩
  rw [pow_succ, Nat.mod_mul]
  nlinarith only [Nat.mul_le_mul_left (p^i) hi,Nat.zero_le (x/p%p^i)]
-- Adapted from the smallDigitBox recursion in public proposal 45569:
-- allow an arbitrary final quotient, while each successive low digit is small.
private def box (p top : ℕ) : ℕ → Finset ℕ
  | 0 => range top
  | s+1 => ((range ((p+1)/2)) ×ˢ box p top s).image fun z => z.1+p*z.2

private lemma box_size (p top s : ℕ) : (box p top s).card ≤ ((p+1)/2)^s * top := by
  induction s with
  | zero => simp [box]
  | succ s ih =>
    calc
      _ ≤ _ := card_image_le
      _ = _ := card_product _ _
      _ ≤ _ := Nat.mul_le_mul_left _ ih
      _ = _ := by simp [card_range, pow_succ']; ring

private lemma in_box (p n top s : ℕ) (ht : n / p^s < top)
    (h : ∀ k : ℕ, 2*((n/p^k)%p) < p) : n ∈ box p top s := by
  induction s generalizing n with
  | zero => simpa [box] using ht
  | succ s ih =>
    have h0 := h 0
    simp only [pow_zero, Nat.div_one] at h0
    refine mem_image.mpr ⟨(n%p,n/p), mem_product.mpr ⟨mem_range.mpr (by omega), ih (n/p) ?_ ?_⟩,
      Nat.mod_add_div ..⟩
    · simpa [Nat.div_div_eq_div_mul, pow_succ'] using ht
    · intro k
      simpa [Nat.div_div_eq_div_mul, pow_succ'] using h (k+1)

/-- The free quotient costs at most twice its average block count once `p^j ≤ X`. -/
private theorem digit_tail (X p j : ℕ) (hp : p.Prime) (hb : 17 < p) (hj : 2 ≤ j) (hc : p^j ≤ X) :
    ((((Finset.range X).filter fun x => p ∣ x ∧ noCarry p x).card : ℕ) : ℝ) ≤
      (2*(X:ℝ)/(p:ℝ))*(10/19:ℝ)^(j-1) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  let q := p^(s+1)
  let top := X/q+1
  have hc' : q ≤ X := hc
  have hnat : ((range X).filter fun x => p ∣ x ∧ noCarry p x).card ≤ ((p+1)/2)^s * top := by
    refine (card_le_card_of_injOn (t := box p top s) (fun x => x/p) ?_ ?_).trans (box_size ..)
    · intro x hx
      obtain ⟨hr, hd, hn⟩ := mem_filter.mp hx
      apply in_box
      · rw [Nat.div_div_eq_div_mul, ← pow_succ']
        exact Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp hr).le)
      · intro k
        exact lt_of_not_ge fun hk => high_digit p x k hk hn
    · intro x hx y hy eq
      have hx' := Nat.div_mul_cancel (mem_filter.mp hx).2.1
      have hy' := Nat.div_mul_cancel (mem_filter.mp hy).2.1
      change x/p = y/p at eq
      rw [eq] at hx'
      exact hx'.symm.trans hy'
  have hpR : (0:ℝ) < p := by exact_mod_cast hp.pos
  have htopN : top*q ≤ 2*X := by
    dsimp [top]; rw [Nat.add_mul, one_mul]; linarith [Nat.div_mul_le_self X q]
  have htopR : (top:ℝ)*(p:ℝ)^(s+1) ≤ 2*(X:ℝ) := by exact_mod_cast htopN
  have h19 : 19 ≤ p := by
    by_contra! h
    have : p = 18 := by omega
    subst p; exact (by decide : ¬ Nat.Prime 18) hp
  have hbaseN : 19*((p+1)/2) ≤ 10*p := by omega
  have hbase : (((p+1)/2 : ℕ):ℝ) ≤ (10/19:ℝ)*p := by
    have : (19:ℝ)*(((p+1)/2 : ℕ):ℝ) ≤ 10*p := by exact_mod_cast hbaseN
    linarith
  rw [Nat.succ_sub_one]
  calc
    _ ≤ (((p+1)/2 : ℕ):ℝ)^s * (top:ℝ) := by exact_mod_cast hnat
    _ ≤ ((10/19:ℝ)*p)^s * top := by gcongr
    _ = (top*(p:ℝ)^(s+1)) * ((10/19:ℝ)^s / p) := by
      rw [mul_pow, pow_succ]; field_simp
    _ ≤ (2*(X:ℝ)) * ((10/19:ℝ)^s / p) := by gcongr
    _ = _ := by ring

/-- First-power terms in Legendre's formula, weighted by `log p`.
Adapted from `prime_budget` in lefttosolve2/open-math-agents merged contribution 45569. -/
private lemma factorial_budget (N : ℕ) (P : Finset ℕ) (hP : P ⊆ N.factorial.primeFactors) :
    ∑ p ∈ P, ((N/p : ℕ):ℝ) * Real.log p ≤ (N:ℝ) * Real.log N := by
  let f := N.factorial
  have each (p : ℕ) (hpP : p ∈ P) : ((N/p : ℕ):ℝ) * Real.log p ≤ (f.factorization p : ℝ) * Real.log p := by
    have hp := Nat.prime_of_mem_primeFactors (hP hpP)
    have divBound : N/p ≤ f.factorization p := by
      rw [show f = N.factorial by rfl, Nat.factorization_factorial hp (show Nat.log p N < Nat.log p N + 2 by omega)]
      simpa using (single_le_sum (f := fun i => N/p^i) (fun _ _ => Nat.zero_le _)
        (show 1 ∈ Ico 1 (Nat.log p N+2) by simp))
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast divBound) (Real.log_nonneg (by exact_mod_cast hp.one_le))
  have nz : f ≠ 0 := Nat.factorial_ne_zero _
  have prodEq : (f:ℝ) = ∏ p ∈ f.primeFactors, (p:ℝ)^(f.factorization p) := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization nz
  have logEq := congrArg Real.log prodEq
  rw [Real.log_prod (fun p hp => pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero))] at logEq
  simp only [Real.log_pow] at logEq
  calc
    _ ≤ _ := sum_le_sum each
    _ ≤ ∑ p ∈ f.primeFactors, (f.factorization p:ℝ)*Real.log p := sum_le_sum_of_subset_of_nonneg hP
      (fun p hp _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)))
    _ = Real.log f := logEq.symm
    _ ≤ Real.log ((N:ℝ)^N) := Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero nz)
      (by exact_mod_cast Nat.factorial_le_pow N)
    _ = _ := Real.log_pow ..

/-- The reciprocal mass of primes on one integer-logarithm level is bounded uniformly. -/
private theorem prime_shell (X j : ℕ) (hX : 2 ≤ X) (hj : 2 ≤ j) :
    ∑ p ∈ (Finset.range (X+1)).filter (fun p => p.Prime ∧ 17 < p ∧ Nat.log p X = j),
      (1:ℝ)/(p:ℝ) ≤ 4 := by
  classical
  let P := (range (X+1)).filter (fun p => p.Prime ∧ 17 < p ∧ Nat.log p X = j)
  change ∑ p ∈ P, (1:ℝ)/p ≤ 4
  rcases P.eq_empty_or_nonempty with he | hP
  · simp [he]
  let Z := P.max' hP
  have mem {p : ℕ} (h : p ∈ P) := (mem_filter.mp h).2
  have hz := mem (P.max'_mem hP)
  have zpos : 0 < (Z : ℝ) := by exact_mod_cast hz.1.pos
  have lpos : 0 < Real.log Z := Real.log_pos (by exact_mod_cast hz.1.one_lt)
  have budget := factorial_budget Z P (fun p hp => Nat.mem_primeFactors.mpr
    ⟨(mem hp).1, Nat.dvd_factorial (mem hp).1.pos (P.le_max' p hp), Nat.factorial_ne_zero _⟩)
  have each (p : ℕ) (hp : p ∈ P) : (1:ℝ)/p * (Z * Real.log Z) ≤ 4 * (((Z/p : ℕ):ℝ) * Real.log p) := by
    obtain ⟨prime, _, hlog⟩ := mem hp
    have hpZ : p ≤ Z := P.le_max' p hp
    have sq : Z ≤ p^2 := by
      apply (Nat.pow_le_pow_iff_left (by omega : j ≠ 0)).mp
      calc
        Z^j ≤ X := by simpa only [← hz.2.2] using Nat.pow_log_le_self Z (by omega : X ≠ 0)
        _ ≤ p^(j+1) := by simpa only [← hlog] using (Nat.lt_pow_succ_log_self prime.one_lt X).le
        _ ≤ (p^2)^j := by rw [← pow_mul]; exact Nat.pow_le_pow_right prime.pos (by omega)
    have lp : Real.log Z ≤ 2 * Real.log p := by
      simpa only [Real.log_pow, Nat.cast_ofNat] using
        (Real.log_le_log zpos (by exact_mod_cast sq : (Z:ℝ) ≤ (p:ℝ)^2))
    have pp : 0 < (p:ℝ) := by exact_mod_cast prime.pos
    have floorBound : (Z:ℝ)/p ≤ 2 * ((Z/p : ℕ):ℝ) := by
      apply (div_le_iff₀ pp).mpr
      have hq := Nat.div_pos hpZ prime.pos
      have hm := Nat.mod_lt Z prime.pos
      have hd := Nat.mod_add_div Z p
      exact_mod_cast (show Z ≤ 2 * (Z/p) * p by nlinarith [Nat.mul_le_mul_right p hq])
    calc
      _ = ((Z:ℝ)/p) * Real.log Z := by ring
      _ ≤ (2 * ((Z/p : ℕ):ℝ)) * (2 * Real.log p) := mul_le_mul floorBound lp lpos.le (by positivity)
      _ = _ := by ring
  apply (le_of_mul_le_mul_right · (mul_pos zpos lpos))
  calc
    _ = ∑ p ∈ P, (1:ℝ)/p * (Z * Real.log Z) := Finset.sum_mul ..
    _ ≤ _ := sum_le_sum each
    _ = 4 * ∑ p ∈ P, ((Z/p : ℕ):ℝ) * Real.log p := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left budget (by norm_num)

noncomputable def smallTail (X h : ℕ) := (range X).filter fun x => ∃ p : ℕ,
  p.Prime ∧ 17 < p ∧ p^h ≤ X ∧ p ∣ x ∧ noCarry p x
/-- Sum the digit-box bound over disjoint logarithm levels. -/
theorem small_tail_bound (X h : ℕ) (hX : 2 ≤ X) (hh : 2 ≤ h) :
    ((smallTail X h).card : ℝ) ≤ (152/9:ℝ)*X*(10/19:ℝ)^(h-1) := by
  let P := fun j => (range (X+1)).filter fun p => p.Prime ∧ 17 < p ∧ Nat.log p X = j
  let M := fun p => (range X).filter fun x => p ∣ x ∧ noCarry p x
  let K := range (X+1)
  let U := fun k => (P (h+k)).biUnion M
  have incl : smallTail X h ⊆ K.biUnion U := by
    intro x hx
    obtain ⟨hxX,p,hp,hb,hpow,hd,hno⟩ := mem_filter.mp hx
    have hj := Nat.le_log_of_pow_le hp.one_lt hpow
    have hjX := Nat.log_le_self p X
    have hpX : p ≤ X := (Nat.le_self_pow (by omega : h ≠ 0) p).trans hpow
    exact mem_biUnion.mpr ⟨Nat.log p X-h, mem_range.mpr (by omega), mem_biUnion.mpr
      ⟨p,mem_filter.mpr ⟨mem_range.mpr (by omega),hp,hb,by omega⟩,mem_filter.mpr ⟨hxX,hd,hno⟩⟩⟩
  let r : ℝ := 10/19
  have shell (k : ℕ) : ((U k).card : ℝ) ≤ 8*X*r^(h-1)*r^k := by
    let j := h+k
    have hj : 2 ≤ j := by dsimp [j]; omega
    calc ((U k).card : ℝ) ≤ ∑ p ∈ P j, ((M p).card : ℝ) := by exact_mod_cast (card_biUnion_le (s:=P j) (t:=M))
      _ ≤ ∑ p ∈ P j, (2*(X:ℝ)*r^(j-1))*(1/(p:ℝ)) := by
        apply sum_le_sum; intro p hm
        obtain ⟨_,hp,hb,he⟩ := mem_filter.mp hm
        have hpow := Nat.pow_log_le_self p (by omega : X ≠ 0)
        rw [he] at hpow
        calc ((M p).card : ℝ) ≤ (2*(X:ℝ)/p)*r^(j-1) := digit_tail X p j hp hb hj hpow
          _ = _ := by ring
      _ = (2*(X:ℝ)*r^(j-1)) * ∑ p ∈ P j, (1:ℝ)/p := (mul_sum ..).symm
      _ ≤ (2*(X:ℝ)*r^(j-1))*4 := mul_le_mul_of_nonneg_left (prime_shell X j hX hj) (by dsimp [r]; positivity)
      _ = _ := by rw [show j-1 = h-1+k by dsimp [j]; omega, pow_add]; ring
  have hg := (summable_geometric_of_lt_one (by norm_num : 0 ≤ r) (by norm_num : r < 1)).sum_le_tsum K
    (fun i _ => pow_nonneg (by norm_num : 0 ≤ r) i)
  rw [tsum_geometric_of_lt_one (by norm_num : 0 ≤ r) (by norm_num : r < 1)] at hg
  calc ((smallTail X h).card : ℝ) ≤ ((K.biUnion U).card : ℝ) := by exact_mod_cast card_le_card incl
    _ ≤ ∑ k ∈ K, ((U k).card : ℝ) := by exact_mod_cast (card_biUnion_le (s:=K) (t:=U))
    _ ≤ ∑ k ∈ K, 8*X*r^(h-1)*r^k := sum_le_sum fun k _ => shell k
    _ = 8*X*r^(h-1)* ∑ k ∈ K, r^k := (mul_sum ..).symm
    _ ≤ 8*X*r^(h-1)*(1-r)⁻¹ := mul_le_mul_of_nonneg_left hg (by dsimp [r]; positivity)
    _ = _ := by dsimp [r]; ring

end Reference396

namespace Reference396
open Finset
open scoped Classical

noncomputable def tagged (T D n : ℕ) : Finset ℕ :=
  n.primeFactors.filter fun p ↦ T < p ^ D ∧ noCarry p n

noncomputable def F (T D n : ℕ) : ℕ := (tagged T D n).card

noncomputable def cleanRows (T D : ℕ) : Finset ℕ :=
  (range T).filter fun u ↦ F T D (u+1) = 0

noncomputable def gen (T D B : ℕ) : ℝ :=
  ∑ u ∈ range T, (B:ℝ) ^ (F T D (u+1))

end Reference396

namespace Reference396
open CodeWhale44.Dyadic396
open Finset Filter Real Topology
open scoped Classical

noncomputable abbrev a : ℝ := 480/1000
noncomputable abbrev b : ℝ := 485/1000
noncomputable abbrev c : ℝ := 491/1000
noncomputable abbrev d : ℝ := 496/1000

noncomputable def boxSamples (X : ℕ) := boxTriples X (powerBand a b X) (powerBand c d X)
noncomputable def shift : UnitAddTorus (Fin 2) := fun _ ↦ ((1/2:ℝ):UnitAddCircle)
noncomputable def observed (t : Triple) := observe2 t + shift
noncomputable def pairs (X : ℕ) := (boxSamples X).filter fun t ↦ observed t ∈ halfBox (Fin 2)

theorem shifted_char (h : Fin 2 → ℤ) (x y : UnitAddTorus (Fin 2)) :
    UnitAddTorus.mFourier h (x+y) = UnitAddTorus.mFourier h x * UnitAddTorus.mFourier h y := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.add_apply, fourier_apply,
    zsmul_add, AddCircle.toCircle_add, Circle.coe_mul, Finset.prod_mul_distrib]

theorem pairs_dense : ∀ᶠ X : ℕ in atTop, (X:ℝ)/50000 ≤ (pairs X).card := by
  let v := log (b/a)*log (d/c)
  have l1 := one_sub_inv_le_log_of_pos (show 0<b/a by norm_num [a,b])
  have l2 := one_sub_inv_le_log_of_pos (show 0<d/c by norm_num [c,d])
  have l1' : 1/100 < log (b/a) := by exact lt_of_lt_of_le (by norm_num [a,b]) l1
  have l2' : 1/100 < log (d/c) := by exact lt_of_lt_of_le (by norm_num [c,d]) l2
  have bound : (1:ℝ)/10000 ≤ v := by
    rw [show (1:ℝ)/10000 = (1/100)*(1/100) by norm_num]
    exact (show (1/100:ℝ)*(1/100) ≤ v from mul_le_mul l1'.le l2'.le (by norm_num) (by linarith))
  have mass : Tendsto (fun X:ℕ ↦ ((boxSamples X).card:ℝ)/X) atTop (nhds v) := by
    simpa [boxSamples,triples_card,v] using (rawRectangle_limit (a:=a) (b:=b) (c:=c) (d:=d)
      (by norm_num [a]) (by norm_num [a,b]) (by norm_num [c]) (by norm_num [c,d]) (by norm_num [b,d]))
  have chars (h : Fin 2 → ℤ) (hn : h ≠ 0) := joint_pool_chars (a:=a) (b:=b) (c:=c) (d:=d)
    (t:=13/1000) (by norm_num [b,c]) (by norm_num [c,d]) (by norm_num [b,d])
    (by norm_num [a,b,c,d]) (by norm_num [a,b,c,d]) (by norm_num [a,b,d]) h hn
  have marked := marked_fraction_limit boxSamples observed (by linarith : 0<v) mass (fun h hn ↦ by
    convert (chars h hn).mul_const (UnitAddTorus.mFourier h shift) using 1
    · ext X
      simp only [observed,shifted_char,boxSamples,← sum_mul]
      ring
    · simp)
  have dense := marked.eventually (eventually_gt_nhds (show (1:ℝ)/50000 < (1/2:ℝ)^Fintype.card (Fin 2)*v by
    simp only [Fintype.card_fin]; linarith))
  filter_upwards [dense,eventually_gt_atTop (0:ℕ)] with X h hx
  change (1:ℝ)/50000 < (↑(pairs X).card:ℝ)/X at h
  exact (show (X:ℝ)/50000 ≤ (pairs X).card by
    have := (lt_div_iff₀ (show 0<(X:ℝ) by exact_mod_cast hx)).1 h
    linarith)

theorem lower_shift_incompatible (x : UnitAddCircle) (h : x + ((1/2:ℝ):UnitAddCircle) ∈ halfArc) :
    x ∉ halfArc := by
  rintro ⟨r, hr, rfl⟩
  obtain ⟨s,hs,eq⟩ := h
  have same : s = r+1/2 := by
    apply (AddCircle.coe_eq_coe_iff_of_mem_Ico (p:=(1:ℝ)) (a:=0) (by exact ⟨hs.1,by linarith [hs.2]⟩)
      (by exact ⟨by linarith [hr.1],by linarith [hr.2]⟩)).mp
    exact eq
  linarith [hr.1,hs.2]

theorem marked_digits {X p q r : ℕ} (hm : (⟨p,q,r⟩ : Triple) ∈ pairs X) :
    p ≤ 2*((r*q)%p) ∧ q ≤ 2*((r*p)%q) := by
  obtain ⟨mb,hm⟩ := mem_filter.mp hm
  obtain ⟨pp,qq,rr⟩ := (show p ∈ powerBand a b X ∧ q ∈ powerBand c d X ∧ _ from by
    simpa only [boxSamples,boxTriples,mem_sigma] using mb)
  have sel := Set.mem_univ_pi.mp hm
  have f := lower_shift_incompatible _ (sel 0)
  have g := lower_shift_incompatible _ (sel 1)
  change ((((r*q:ℕ):ℝ)/p:ℝ):UnitAddCircle) ∉ halfArc at f
  change ((((r*p:ℕ):ℝ)/q:ℝ):UnitAddCircle) ∉ halfArc at g
  exact ⟨le_of_not_gt (fun h ↦ f ((quotient_mem_half (mem_filter.mp pp).2.pos).mpr h)),
    le_of_not_gt (fun h ↦ g ((quotient_mem_half (mem_filter.mp qq).2.pos).mpr h))⟩
end Reference396

namespace Reference396
open CodeWhale44.Dyadic396 Finset Filter Real Topology
open scoped Classical

theorem avg_raw_bound (T D : ℕ) (B : ℕ) (P : Finset ℕ)
    (incl : ∀ u ∈ range T, tagged T D (u+1) ⊆ P) (pos : ∀ p ∈ P, 0 < p) :
    gen T D (B+1) ≤ T * exp ((B:ℝ) * ∑ p ∈ P, 1/(p:ℝ)) := by
  let wt (s : Finset ℕ) (u : ℕ) : ℝ := if (∏ p ∈ s, p) ∣ u+1 then (B:ℝ)^s.card else 0
  have row (u : ℕ) (hu : u ∈ range T) : ((B+1:ℕ):ℝ)^F T D (u+1) ≤ ∑ s ∈ P.powerset, wt s u := by
    let S := tagged T D (u+1)
    calc
      _ = ∏ _p ∈ S, (1+(B:ℝ)) := by simp [S,F,add_comm]
      _ = ∑ s ∈ S.powerset, wt s u := by
        rw [prod_one_add]
        apply sum_congr rfl
        intro s hs
        have sub : s ⊆ (u+1).primeFactors := (mem_powerset.mp hs).trans (filter_subset _ _)
        have dvd := (Finset.prod_dvd_prod_of_subset _ _ _ sub).trans (Nat.prod_primeFactors_dvd (u+1))
        simp [wt,dvd]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (powerset_mono.mpr (incl u hu)) (fun s _ _ ↦ by
        unfold wt; split <;> positivity)
  have col (s : Finset ℕ) (hs : s ∈ P.powerset) :
      ∑ u ∈ range T, wt s u ≤ T * ∏ p ∈ s, ((B:ℝ)/p) := by
    let q := ∏ p ∈ s, p
    have hq : 0 < q := Finset.prod_pos fun p hp ↦ pos p ((mem_powerset.mp hs) hp)
    have nn : ((T/q : ℕ):ℝ) ≤ (T:ℝ)/q := by
      apply (le_div_iff₀ (show (0:ℝ)<q by exact_mod_cast hq)).mpr
      exact_mod_cast Nat.div_mul_le_self T q
    change (∑ u ∈ range T, if q ∣ u+1 then (B:ℝ)^s.card else 0) ≤ _
    rw [← sum_filter, sum_const, Nat.card_multiples, nsmul_eq_mul, prod_div_distrib, prod_const]
    have cast : ∏ p ∈ s, (p:ℝ) = (q:ℝ) := by simp [q]
    rw [cast]
    calc _ ≤ (T/q:ℝ) * (B:ℝ)^s.card := mul_le_mul_of_nonneg_right nn (by positivity)
         _ = _ := by ring
  calc
    _ ≤ ∑ u ∈ range T, ∑ s ∈ P.powerset, wt s u := sum_le_sum row
    _ = _ := sum_comm
    _ ≤ ∑ s ∈ P.powerset, T * ∏ p ∈ s, ((B:ℝ)/p) := sum_le_sum col
    _ = T * ∏ p ∈ P, (1+(B:ℝ)/p) := by rw [← mul_sum, prod_one_add]
    _ ≤ T * ∏ p ∈ P, exp ((B:ℝ)/p) := by
      gcongr with p hp
      have := Real.add_one_le_exp ((B:ℝ)/p)
      linarith
    _ = _ := by rw [← Real.exp_sum, mul_sum]; simp [div_eq_mul_inv]

theorem gen_raw_eventually (J B : ℕ) (hJ : 1 ≤ J) :
    ∀ᶠ T : ℕ in atTop, gen T J (B+1) ≤ T * (2*(J:ℝ))^B := by
  let e := 1/(J:ℝ)
  have jp : (0:ℝ) < J := by exact_mod_cast (by omega : 0 < J)
  have ep : 0<e := by dsimp [e]; positivity
  have le : e ≤ 1 := by dsimp [e]; exact (div_le_one jp).mpr (by exact_mod_cast hJ)
  have gap : log ((1:ℝ)/e) < log (2*(J:ℝ)) := by
    rw [show (1:ℝ)/e = J by simp [e]]
    apply Real.log_lt_log jp; linarith
  filter_upwards [(bandMass_limit ep le).eventually (eventually_lt_nhds gap),eventually_gt_atTop (0:ℕ)]
    with T hmass ht
  let P := powerBand e 1 T
  have incl (u : ℕ) (hu : u ∈ range T) : tagged T J (u+1) ⊆ P := by
    intro p hp
    obtain ⟨hprime,large,_⟩ := mem_filter.mp hp
    have pp := Nat.prime_of_mem_primeFactors hprime
    have pl := Nat.le_of_mem_primeFactors hprime
    apply mem_filter.mpr
    refine ⟨mem_Ioc.mpr ⟨?_,?_⟩,pp⟩
    · apply (Nat.floor_lt' pp.ne_zero).mpr
      change (T:ℝ)^((1:ℝ)/J) < p
      rw [one_div,Real.rpow_inv_lt_iff_of_pos (by positivity) (by positivity) jp, Real.rpow_natCast]
      exact_mod_cast large
    · rw [Real.rpow_one,Nat.floor_natCast]
      exact pl.trans (Nat.succ_le_of_lt (mem_range.mp hu))
  apply (avg_raw_bound T J B P incl (fun p hp ↦ (mem_filter.mp hp).2.pos)).trans
  change (T:ℝ) * exp ((B:ℝ)*bandMass e 1 T) ≤ _
  gcongr
  rw [← Real.exp_log (show 0 < 2*(J:ℝ) by positivity), ← Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hmass.le (by positivity))
end Reference396

namespace Reference396
open CodeWhale44.Dyadic396 Finset Filter Real Topology
open scoped Classical

def value (t : Triple) : ℕ := t.1 * t.2.1 * t.2.2

theorem size_ready : ∀ᶠ X : ℕ in atTop, ∀ t ∈ pairs X,
    X < value t ∧ value t ≤ 2*X ∧ t.2.2^32 ≤ X ∧ X < t.1^32 ∧ X<t.2.1^32 ∧
    t.1 ∈ powerBand a b X ∧ t.2.1 ∈ powerBand c d X := by
  have grow := (tendsto_rpow_atTop (by norm_num [a,c] : (0:ℝ)<1/32+a+c-1)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [grow.eventually (eventually_ge_atTop 2),eventually_ge_atTop (1:ℕ)] with X big hx t ht
  rcases t with ⟨p,q,r⟩
  obtain ⟨pp,qq,rr⟩ := (show p ∈ powerBand a b X ∧ q ∈ powerBand c d X ∧ _ from by
    simpa only [boxSamples,boxTriples,mem_sigma] using (mem_filter.mp ht).1)
  obtain ⟨lo,hi⟩ := mem_Ico.mp rr
  have pos := Nat.mul_pos (mem_filter.mp pp).2.pos (mem_filter.mp qq).2.pos
  have left := (Nat.div_lt_iff_lt_mul pos).mp (by omega : X/(p*q)<r)
  have right := (Nat.le_div_iff_mul_le pos).mp (by omega : r≤2*X/(p*q))
  have xp : (1:ℝ) ≤ X := by exact_mod_cast hx
  have xp' : (0:ℝ) < X := by linarith
  have hp := packet_band_bounds pp
  have hq := packet_band_bounds qq
  have product : (2:ℝ)*X ≤ (X:ℝ)^(1/32:ℝ) * ((X:ℝ)^a*(X:ℝ)^c) := by
    rw [←Real.rpow_add xp',←Real.rpow_add xp']
    change 2 ≤ (X:ℝ)^(1/32+a+c-1) at big
    rw [Real.rpow_sub xp',Real.rpow_one,le_div_iff₀ xp'] at big
    simpa only [←add_assoc] using big
  have lower : (X:ℝ)^a*(X:ℝ)^c ≤ (p:ℝ)*q := mul_le_mul hp.1.le hq.1.le
    (Real.rpow_nonneg xp'.le _) (by positivity)
  have rr : (r:ℝ)*((p:ℝ)*q) ≤ (X:ℝ)^(1/32:ℝ) * ((p:ℝ)*q) := by
    exact (show (r:ℝ)*((p:ℝ)*q) ≤ 2*X by exact_mod_cast right).trans
      (product.trans (mul_le_mul_of_nonneg_left lower (Real.rpow_nonneg xp'.le _)))
  have rle := le_of_mul_le_mul_right rr (show (0:ℝ)<(p:ℝ)*q by exact_mod_cast pos)
  have rpow : (r:ℝ)^(32:ℕ) ≤ X := by
    rw [←Real.rpow_natCast]
    apply (Real.le_rpow_inv_iff_of_pos (by positivity) xp'.le (by norm_num)).mp
    simpa only [one_div, Nat.cast_ofNat] using rle
  have bigPr (s : ℕ) (e : ℝ) (he : 1/32 ≤ e) (lt : (X:ℝ)^e < s) : X < s^32 := by
    have lt' := (Real.rpow_le_rpow_of_exponent_le xp he).trans_lt lt
    rw [one_div,Real.rpow_inv_lt_iff_of_pos xp'.le (by positivity) (by norm_num : (0:ℝ)<32)] at lt'
    exact_mod_cast lt'
  exact ⟨by simpa [value,mul_comm r] using left,by simpa [value,mul_comm r] using right,
    by exact_mod_cast rpow,bigPr _ _ (by norm_num [a]) hp.1,bigPr _ _ (by norm_num [c]) hq.1,pp,qq⟩

theorem value_injective {X : ℕ} (hx : 1 ≤ X)
    (shape : ∀ t ∈ pairs X, X < value t ∧ value t ≤ 2*X ∧ t.2.2^32 ≤ X ∧ X < t.1^32 ∧ X<t.2.1^32 ∧
      t.1 ∈ powerBand a b X ∧ t.2.1 ∈ powerBand c d X) :
    Set.InjOn value (pairs X) := by
  rintro ⟨p,q,r⟩ h₁ ⟨p',q',r'⟩ h₂ eq
  obtain ⟨_,_,hr,hp,hq,mp,mq⟩ := shape _ h₁
  obtain ⟨lo,_,hr',hp',hq',mp',mq'⟩ := shape _ h₂
  change r'^32 ≤ X at hr'
  change X < p^32 at hp
  change X < q^32 at hq
  change p*q*r = p'*q'*r' at eq
  have pr := (mem_filter.mp mp).2
  have qr := (mem_filter.mp mq).2
  have pr' := (mem_filter.mp mp').2
  have qr' := (mem_filter.mp mq').2
  have ppq : p < q' := by
    have hs := (packet_band_bounds mp).2.trans
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hx) (by norm_num [b,c] : b≤c))
    exact_mod_cast hs.trans_lt (packet_band_bounds mq').1
  have rpos : 0<r' := by
    change X < p'*q'*r' at lo
    by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz] at lo
  have hpdiv : p ∣ p'*q'*r' := eq ▸ (dvd_mul_of_dvd_left (dvd_mul_right p q) r)
  have peq : p=p' := by
    rcases pr.dvd_mul.mp hpdiv with y|z
    · rcases pr.dvd_mul.mp y with y|z
      · exact (Nat.prime_dvd_prime_iff_eq pr pr').mp y
      · exact (ppq.ne ((Nat.prime_dvd_prime_iff_eq pr qr').mp z)).elim
    · exact ((Nat.not_lt_of_ge ((Nat.pow_le_pow_left (Nat.le_of_dvd rpos z) 32).trans hr')) hp).elim
  subst p'
  rw [Nat.mul_assoc,Nat.mul_assoc] at eq
  have eq' := Nat.eq_of_mul_eq_mul_left pr.pos eq
  have qdiv : q ∣ q'*r' := eq' ▸ dvd_mul_right q r
  have qeq : q=q' := by
    rcases qr.dvd_mul.mp qdiv with y|z
    · exact (Nat.prime_dvd_prime_iff_eq qr qr').mp y
    · exact ((Nat.not_lt_of_ge ((Nat.pow_le_pow_left (Nat.le_of_dvd rpos z) 32).trans hr')) hq).elim
  subst q'
  obtain rfl := Nat.eq_of_mul_eq_mul_left qr.pos eq'
  rfl

theorem clean_eventually (D : ℕ) : ∀ᶠ T : ℕ in atTop, (T:ℝ)/500000 ≤ (cleanRows T D).card := by
  have tend : Tendsto (fun T:ℕ ↦ T/2) atTop atTop := Nat.tendsto_div_const_atTop (by decide)
  filter_upwards [tend.eventually size_ready,tend.eventually pairs_dense,eventually_ge_atTop (17^D+4)]
    with T shape dense large
  let X := T/2
  have tl : 4≤T := (Nat.le_add_left 4 _).trans large
  have hx : 1≤X := by dsimp [X];omega
  have hXT : 2*X≤T := by dsimp [X]; omega
  let V := (pairs X).image value
  have incl : V ⊆ ((cleanRows T D).image Nat.succ) ∪ smallTail (T+1) 32 := by
    intro n hn
    obtain ⟨t,mt,rfl⟩ := mem_image.mp hn
    rcases t with ⟨p,q,r⟩
    obtain ⟨lo,hi,hr,_,_,mp,mq⟩ := shape _ mt
    let n := p*q*r
    change X<n at lo
    change n≤2*X at hi
    have hrow : n-1 ∈ range T := mem_range.mpr (by omega)
    by_cases hit : F T D n = 0
    · apply mem_union_left
      exact mem_image.mpr ⟨n-1,mem_filter.mpr ⟨hrow,by simpa [show n-1+1=n by omega] using hit⟩,
        by change n-1+1=n; omega⟩
    apply mem_union_right
    obtain ⟨l,ml⟩ := card_pos.mp (Nat.pos_of_ne_zero hit)
    obtain ⟨fac,cut,miss⟩ := mem_filter.mp ml
    have prime := Nat.prime_of_mem_primeFactors fac
    have lbig : 17<l := by
      by_contra! opp
      have := Nat.pow_le_pow_left opp D
      omega
    have dvd := Nat.dvd_of_mem_primeFactors fac
    have digs := marked_digits mt
    have pp := (mem_filter.mp mp).2
    have qp := (mem_filter.mp mq).2
    have lr : l ∣ r := by
      rcases prime.dvd_mul.mp dvd with div|div
      · rcases prime.dvd_mul.mp div with z|z
        · obtain rfl := (Nat.prime_dvd_prime_iff_eq prime pp).mp z
          exfalso; apply miss; refine ⟨1,by decide,?_⟩
          simpa [n,Nat.mul_assoc,Nat.mul_div_cancel_left _ pp.pos,mul_comm q r] using digs.1
        · obtain rfl := (Nat.prime_dvd_prime_iff_eq prime qp).mp z
          exfalso; apply miss; refine ⟨1,by decide,?_⟩
          have en : n=l*(r*p) := by dsimp [n];ring
          simpa [en,Nat.mul_div_cancel_left _ qp.pos] using digs.2
      · exact div
    have rpos : 0<r := by by_contra! hz; simp [n,show r=0 by omega] at lo
    have power := Nat.pow_le_pow_left (Nat.le_of_dvd rpos lr) 32
    exact mem_filter.mpr ⟨mem_range.mpr (by change n<T+1;omega),l,prime,lbig,by
      change r^32≤X at hr; omega,dvd,miss⟩
  have hcard := (card_le_card incl).trans (card_union_le ..)
  have vcard : V.card = (pairs X).card := card_image_of_injOn (value_injective hx shape)
  rw [vcard,card_image_of_injective _ Nat.succ_injective] at hcard
  have sm := small_tail_bound (T+1) 32 (by omega) (by decide)
  have sm' : ((smallTail (T+1) 32).card:ℝ) ≤ (T+1:ℝ)/10000000 := by
    apply sm.trans
    push_cast
    ring_nf
    linarith [show (0:ℝ) ≤ T by positivity]
  have hc : ((pairs X).card:ℝ) ≤ (cleanRows T D).card + ((smallTail (T+1) 32).card:ℝ) := by exact_mod_cast hcard
  change (X:ℝ)/50000 ≤ (pairs X).card at dense
  have proportion : (T:ℝ) ≤ 3*(X:ℝ) := by exact_mod_cast (show T≤3*X by dsimp [X];omega)
  have pos : (1:ℝ) ≤ T := by exact_mod_cast (show 1≤T by omega)
  linarith
end Reference396

namespace Reference396
open Finset Filter Real Topology
open scoped Classical

theorem gen_mono {D K : ℕ} (h : D ≤ K) (T : ℕ) : gen T D 4 ≤ gen T K 4 := by
  apply sum_le_sum
  intro u hu
  apply pow_le_pow_right₀ (by norm_num)
  apply card_le_card
  intro p hp
  obtain ⟨fac,lo,miss⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨fac,lo.trans_le (Nat.pow_le_pow_right (Nat.pos_of_mem_primeFactors fac) h),miss⟩

private theorem coeff (m : ℕ) : 36*(10/19:ℝ)^(255+m)*(2*(257+(m:ℝ)))^15 ≤ ((9/10:ℝ)^m)^2 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have localBound : (2*(257+((m:ℝ)+1)))^15 ≤ ((258/257:ℝ)*(2*(257+(m:ℝ))))^15 := by
      apply pow_le_pow_left₀ (by positivity)
      linarith [show (0:ℝ) ≤ m by positivity]
    rw [mul_pow (258/257:ℝ)] at localBound
    push_cast
    rw [show 255+(m+1)=255+m+1 by omega, pow_succ, pow_succ (9/10:ℝ)]
    calc _ ≤ 36*((10/19:ℝ)^(255+m)*(10/19)) * ((258/257:ℝ)^15*(2*(257+(m:ℝ)))^15) := by
              gcongr
         _ = (36*(10/19:ℝ)^(255+m)*(2*(257+(m:ℝ)))^15) * ((10/19)*(258/257:ℝ)^15) := by ring
         _ ≤ ((9/10:ℝ)^m)^2 * ((9/10:ℝ)^2) := mul_le_mul ih (by norm_num) (by positivity) (by positivity)
         _ = _ := by ring

private theorem increment (m : ℕ) : ∀ᶠ T : ℕ in atTop,
    gen T (256+m+1) 4 ≤ gen T (256+m) 4 + T*(9/10:ℝ)^m := by
  let J := 256+m
  filter_upwards [gen_raw_eventually (J+1) 15 (by omega),eventually_ge_atTop (17^(J+1)+1)] with T high ht
  have hT : 1≤T := (Nat.le_add_left 1 _).trans ht
  let S := (range T).filter fun u ↦ u+1 ∈ smallTail (T+1) J
  let w (u : ℕ) := (4:ℝ)^F T (J+1) (u+1)
  have hsmall : ((S.card:ℕ):ℝ) ≤ 36*T*(10/19:ℝ)^(255+m) := by
    have few := small_tail_bound (T+1) J (by omega) (by dsimp [J];omega)
    have card : S.card ≤ (smallTail (T+1) J).card := card_le_card_of_injOn Nat.succ
      (fun u hu ↦ (mem_filter.mp hu).2) (fun _ _ _ _ eq ↦ Nat.succ.inj eq)
    apply (show (S.card:ℝ) ≤ (smallTail (T+1) J).card by exact_mod_cast card).trans
    apply few.trans
    rw [show J-1=255+m by dsimp [J];omega, Nat.cast_add_one]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith [show (1:ℝ)≤T by exact_mod_cast hT]
  have hpowers : ∑ u ∈ S, w u ^ 2 ≤ T*(2*(J+1:ℝ))^15 := by
    calc _ ≤ ∑ u ∈ range T, w u ^ 2 := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦ sq_nonneg _)
         _ = gen T (J+1) 16 := by
           apply sum_congr rfl
           intro u _
           dsimp only [w]
           rw [←pow_mul, mul_comm (F T (J+1) (u+1)) 2, pow_mul]
           norm_num
         _ ≤ _ := by simpa using high
  have cc := sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1:ℝ)) w
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at cc
  have sqle := cc.trans (mul_le_mul hsmall hpowers (by positivity) (by positivity))
  have e : ((S.sum w)^2) ≤ ((T:ℝ)*(9/10:ℝ)^m)^2 := by
    calc _ ≤ _ := sqle
         _ = (T:ℝ)^2 * (36*(10/19:ℝ)^(255+m)*(2*(257+(m:ℝ)))^15) := by dsimp [J];push_cast;ring
         _ ≤ _ := by rw [mul_pow (T:ℝ) ((9/10:ℝ)^m)]; exact mul_le_mul_of_nonneg_left (coeff m) (sq_nonneg _)
  have budget := (sq_le_sq₀ (Finset.sum_nonneg fun u _ ↦ pow_nonneg (by norm_num : (0:ℝ)≤4) (F T (J+1) (u+1))) (by positivity : 0≤(T:ℝ)*(9/10:ℝ)^m)).mp e
  have split (u : ℕ) (hu : u ∈ range T) : w u ≤ (4:ℝ)^F T J (u+1) + if u ∈ S then w u else 0 := by
    split_ifs with exc
    · exact le_add_of_nonneg_left (by positivity)
    · rw [add_zero]
      have subset : tagged T (J+1) (u+1) ⊆ tagged T J (u+1) := by
        intro p hp
        obtain ⟨fac,cut,no⟩ := mem_filter.mp hp
        apply mem_filter.mpr
        refine ⟨fac,?_,no⟩
        by_contra! opp
        apply exc (mem_filter.mpr ⟨hu,?_⟩)
        have pos : 17<p := by
          by_contra! bad
          have := Nat.pow_le_pow_left bad (J+1)
          omega
        exact mem_filter.mpr ⟨mem_range.mpr (Nat.succ_lt_succ (mem_range.mp hu)),p,
          Nat.prime_of_mem_primeFactors fac,pos,by omega,Nat.dvd_of_mem_primeFactors fac,no⟩
      exact pow_le_pow_right₀ (by norm_num) (card_le_card subset)
  change ∑ u ∈ range T, w u ≤ _
  have bound := sum_le_sum split
  rw [sum_add_distrib,←sum_filter,show (range T).filter (· ∈ S) = S from by
    ext u; simp [S]] at bound
  exact bound.trans (add_le_add_right budget _)

theorem gen_eventually (D : ℕ) : ∀ᶠ T : ℕ in atTop, gen T D 4 ≤ T*200000000 := by
  have ind (m : ℕ) : ∀ᶠ T : ℕ in atTop,
      gen T (256+m) 4 ≤ T * (512^3 + ∑ i ∈ range m, (9/10:ℝ)^i) := by
    induction m with
    | zero => convert gen_raw_eventually 256 3 (by decide) using 1; norm_num
    | succ m ih =>
      filter_upwards [ih,increment m] with T base step
      rw [sum_range_succ]
      change gen T (256+m+1) 4 ≤ _
      linarith
  filter_upwards [ind D] with T high
  have series := (summable_geometric_of_lt_one (by norm_num : 0≤(9/10:ℝ)) (by norm_num : (9/10:ℝ)<1)).sum_le_tsum (range D)
    (fun i _ ↦ pow_nonneg (by norm_num) i)
  rw [tsum_geometric_of_lt_one (by norm_num : 0≤(9/10:ℝ)) (by norm_num : (9/10:ℝ)<1)] at series
  exact (gen_mono (by omega : D ≤ 256+D) T).trans (high.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))
end Reference396

namespace Reference396
open Finset
open scoped Classical

private theorem choose_weight (n m : ℕ) : (n.choose m:ℝ)*3^m ≤ 4^n := by
  by_cases h : m≤n
  · have id := add_pow (3:ℝ) 1 n
    simp only [one_pow,mul_one] at id
    have term := single_le_sum (s:=range (n+1)) (f:=fun j ↦ (3:ℝ)^j * n.choose j)
      (fun j _ ↦ by positivity) (mem_range.mpr (Nat.lt_succ_of_le h))
    rw [← id] at term
    rw [mul_comm]
    simpa only [show (3:ℝ)+1=4 by norm_num] using term
  · rw [Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero,zero_mul]; positivity

private theorem row_sieve (n h : ℕ) :
    (if n=0 then (1:ℝ) else 0) - 4^n/3^(32*h) ≤
      ∑ j ∈ range (32*h+2), (-1:ℝ)^j * n.choose j := by
  cases n with
  | zero =>
    rw [show 32*h+2=(32*h+1)+1 by omega, sum_range_succ']
    simp [Nat.choose]
  | succ n =>
    have id := Int.alternating_sum_range_choose_eq_choose (n:=n) (m:=32*h+1)
    have eq : (∑ j ∈ range (32*h+2), (-1:ℝ)^j * ((n+1).choose j:ℝ)) =
        (-1:ℝ)^(32*h+1) * n.choose (32*h+1) := by exact_mod_cast id
    rw [eq]
    have sign : (-1:ℝ)^(32*h+1) = -1 := by rw [pow_succ,pow_mul];norm_num
    rw [sign,neg_one_mul,if_neg (Nat.succ_ne_zero n),zero_sub,neg_le_neg_iff]
    apply (le_div_iff₀ (by positivity)).mpr
    calc _ ≤ (n.choose (32*h+1):ℝ)*3^(32*h+1) := by gcongr <;> norm_num
         _ ≤ 4^n := choose_weight .. 
         _ ≤ _ := by gcongr <;> norm_num

noncomputable def moment (k D T j : ℕ) : ℝ :=
  (∑ u ∈ Fintype.piFinset (fun _ : Fin (k+1) ↦ range T),
    ((∑ i : Fin (k+1), F T D (u i+1)).choose j:ℝ)) / (T:ℝ)^(k+1)

theorem window_sieve (k D T : ℕ) (ht : 0<T) :
    ((cleanRows T D).card/(T:ℝ))^(k+1) - (gen T D 4 / ((T:ℝ)*3^32))^(k+1) ≤
      ∑ j ∈ range (32*(k+1)+2), (-1:ℝ)^j * moment k D T j := by
  let R := Fintype.piFinset (fun _ : Fin (k+1) ↦ range T)
  let f (u : Fin (k+1) → ℕ) := ∑ i, F T D (u i+1)
  have clean : (∑ u ∈ R, if f u=0 then (1:ℝ) else 0) = ((cleanRows T D).card:ℝ)^(k+1) := by
    calc _ = ∑ u ∈ R, ∏ i, (if F T D (u i+1)=0 then (1:ℝ) else 0) := by
           apply sum_congr rfl
           intro u hu
           by_cases z : ∀ i, F T D (u i+1)=0
           · simp [f,z]
           · obtain ⟨i,hi⟩ := not_forall.mp z
             have nz : f u ≠ 0 := fun eq ↦ hi ((Finset.sum_eq_zero_iff.mp eq) i (mem_univ _))
             rw [if_neg nz,Finset.prod_eq_zero (mem_univ i) (if_neg hi)]
         _ = _ := by
           rw [← Finset.sum_pow' (range T) (fun u ↦ if F T D (u+1)=0 then (1:ℝ) else 0)]
           simp [cleanRows]
  have genEq : (∑ u ∈ R, (4:ℝ)^f u) = (gen T D 4)^(k+1) := by
    dsimp only [f,R,gen]
    rw [Finset.sum_pow' (range T) (fun u ↦ ((4:ℕ):ℝ)^F T D (u+1))]
    apply sum_congr rfl
    intro u _
    exact (Finset.prod_pow_eq_pow_sum ..).symm
  have total := sum_le_sum (s:=R) (fun u _ ↦ row_sieve (f u) (k+1))
  rw [sum_sub_distrib,clean,←sum_div,genEq,sum_comm] at total
  simp only [←mul_sum] at total
  unfold moment
  simp only [←mul_div_assoc,←sum_div]
  apply (le_div_iff₀ (by positivity)).mpr
  calc _ = ((cleanRows T D).card:ℝ)^(k+1) - (gen T D 4)^(k+1)/3^(32*(k+1)) := by
         rw [sub_mul,div_pow,div_pow,mul_pow,←pow_mul]
         field_simp
       _ ≤ _ := total

theorem conclude (k D T : ℕ) (ht : 0 < T)
    (hc : (T:ℝ)/500000 ≤ (cleanRows T D).card)
    (hg : gen T D 4 ≤ T*200000000) :
    1/((1000000:ℝ)^(k+1)) ≤ ∑ j ∈ range (32*(k+1)+2), (-1:ℝ)^j * moment k D T j := by
  have tp : (0:ℝ)<T := by exact_mod_cast ht
  have clean : (1/1000000:ℝ)+(1/1000000:ℝ) ≤ (cleanRows T D).card/(T:ℝ) := by
    rw [le_div_iff₀ tp]; linarith
  have genBound : gen T D 4 / ((T:ℝ)*3^32) ≤ 1/1000000 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have nonneg : 0 ≤ gen T D 4 / ((T:ℝ)*3^32) := by unfold gen; positivity
  have plus : (1/1000000:ℝ)^(k+1) + (1/1000000:ℝ)^(k+1) ≤
      ((1/1000000:ℝ)+(1/1000000:ℝ))^(k+1) := by
    rw [←two_mul,←two_mul,mul_pow]
    gcongr
    exact le_self_pow₀ (by norm_num) (by omega)
  have above := plus.trans (pow_le_pow_left₀ (by norm_num) clean (k+1))
  have below := pow_le_pow_left₀ nonneg genBound (k+1)
  have result := window_sieve k D T ht
  rw [←one_div_pow]
  linarith
end Reference396

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R4_H1_R2.H1 := by
  intro k
  refine ⟨1000000^(k+1), by positivity, fun D ↦ ?_⟩
  obtain ⟨N,ready⟩ := Filter.eventually_atTop.mp
    ((Reference396.clean_eventually D).and (Reference396.gen_eventually D))
  refine ⟨max N 1, fun T hT ↦ ?_⟩
  obtain ⟨hc,hg⟩ := ready T (by omega)
  have lower := Reference396.conclude k D T (by omega) hc hg
  unfold Reference396.moment Reference396.F Reference396.tagged Reference396.noCarry at lower
  dsimp only
  apply (Rat.cast_le (K := ℝ)).mp
  push_cast
  convert! lower using 1
  congr! 20
